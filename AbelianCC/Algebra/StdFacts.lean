import AbelianCC.Defs

/-!
# Standard facts about the Ulm filtration (paper, Lemma `lem:std` (a)–(c))

The first file of `AbelianCC/Algebra/` (general abelian group theory on top of `Defs.lean`, with
no computability). Source: the paper, §2.1, Lemma `lem:std`:

* (a) *`T_p` is isotype*: `p^ξ G ∩ T_p = p^ξ T_p` for every `ξ`, so heights of elements of `T_p`
  are the same in `T_p` and in `G` (`pUlm_inf_primary`, `mem_pUlm_primary_iff`). The same holds
  for the whole torsion subgroup `T` (`pUlm_inf_torsion`, `mem_pUlm_torsion_iff`; the paper uses it
  for `O`-modules in `lem:Mheights` (a), "a `p`-th root of a torsion element is torsion").
* (b) *Finite quotients*: if `A ≤ G` is finite then `p^ξ (G/A) = (p^ξ G + A)/A` for every `ξ`,
  including `ξ = ∞` (`pUlm_quotient_of_finite`, `pInfty_quotient_of_finite`); in particular a
  reduced `p`-group modulo a finite subgroup is a reduced `p`-group
  (`isReduced_quotient_of_finite`).
* (c) *Finite socle*: a reduced `p`-group with finite socle `G[p]` is finite
  (`finite_of_isReduced_of_finite_socle`); a `p`-group with finite socle is the direct sum of its
  divisible part and a finite group (`exists_isCompl_divisiblePart_finite`).

Also proved here, for later use (the paper uses them freely): the Ulm filtration reaches `p^∞ G`
at some ordinal (`exists_pUlm_eq_pInfty`), `p^∞ G` is `p`-divisible (`pMul_pInfty`), in a
`p`-group `p^∞ G` is the divisible part (`pInfty_eq_divisiblePart`), and a divisible subgroup is a
direct summand (`IsDivisible.exists_isCompl`).

Part (d) of `lem:std` (Kulikov's theorem) is in `Algebra/Kulikov.lean`.
-/

namespace AbelianCC

universe u

variable {G : Type u} [AddCommGroup G]

/-! ## (a) The torsion subgroup and the primary components are isotype -/

section Isotype

/-- Functoriality: a homomorphism maps `p^ξ G` into `p^ξ H`. -/
theorem map_pUlm_le {H : Type u} [AddCommGroup H] (f : G →+ H) (p : ℕ) (ξ : Ordinal.{u}) :
    (pUlm G p ξ).map f ≤ pUlm H p ξ := by
  induction ξ using WellFoundedLT.induction with
  | _ ξ ih =>
    rintro _ ⟨x, hx, rfl⟩
    have hx : x ∈ pUlm G p ξ := hx
    rw [mem_pUlm] at hx ⊢
    intro β hβ
    obtain ⟨y, hy, rfl⟩ := mem_pMul.1 (hx β hβ)
    exact mem_pMul.2 ⟨f y, ih β hβ ⟨y, hy, rfl⟩, by simp⟩

/-- A subgroup `S` such that every `p`-th root (in `G`) of an element of `S` has an integer
multiple which is again a `p`-th root lying in `S` is isotype for `p`. -/
theorem mem_pUlm_subgroup_iff (p : ℕ) (S : AddSubgroup G)
    (hS : ∀ x ∈ S, ∀ y : G, p • y = x → ∃ k : ℤ, k • y ∈ S ∧ p • (k • y) = x)
    (ξ : Ordinal.{u}) (x : S) : x ∈ pUlm S p ξ ↔ (x : G) ∈ pUlm G p ξ := by
  induction ξ using WellFoundedLT.induction generalizing x with
  | _ ξ ih =>
    constructor
    · intro hx
      exact map_pUlm_le S.subtype p ξ ⟨x, hx, rfl⟩
    · intro hx
      rw [mem_pUlm]
      intro β hβ
      obtain ⟨y, hy, hxy⟩ := mem_pMul.1 (mem_pUlm.1 hx β hβ)
      obtain ⟨k, hkS, hk⟩ := hS x x.2 y hxy
      refine mem_pMul.2 ⟨⟨k • y, hkS⟩, (ih β hβ ⟨k • y, hkS⟩).2 (zsmul_mem hy k), ?_⟩
      exact Subtype.ext (by simpa using hk)

theorem mem_pUlm_torsion_iff_aux (p : ℕ) (ξ : Ordinal.{u}) (x : torsion G) :
    x ∈ pUlm (torsion G) p ξ ↔ (x : G) ∈ pUlm G p ξ := by
  refine mem_pUlm_subgroup_iff p (torsion G) ?_ ξ x
  intro x hx y hxy
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · refine ⟨0, by simp [zero_mem], ?_⟩
    rw [← hxy]; simp
  · refine ⟨1, ?_, by simpa using hxy⟩
    obtain ⟨n, hn, hnx⟩ := mem_torsion.1 hx
    refine mem_torsion.2 ⟨n * p, Nat.mul_pos hn hp, ?_⟩
    rw [one_smul, mul_smul, hxy, hnx]

/-- `lem:std` (a) for the torsion subgroup: `p^ξ G ∩ T = p^ξ T`. -/
theorem pUlm_inf_torsion (p : ℕ) (ξ : Ordinal.{u}) :
    pUlm G p ξ ⊓ torsion G = (pUlm (torsion G) p ξ).map (torsion G).subtype := by
  ext x
  rw [AddSubgroup.mem_inf, AddSubgroup.mem_map]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨x, h2⟩, (mem_pUlm_torsion_iff_aux p ξ ⟨x, h2⟩).2 h1, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(mem_pUlm_torsion_iff_aux p ξ y).1 hy, y.2⟩

/-- Heights of torsion elements are the same in `T` and in `G`. -/
theorem mem_pUlm_torsion_iff (p : ℕ) (ξ : Ordinal.{u}) (x : torsion G) :
    x ∈ pUlm (torsion G) p ξ ↔ (x : G) ∈ pUlm G p ξ :=
  mem_pUlm_torsion_iff_aux p ξ x

/-- `p`-th roots of elements of `T_p` can be chosen in `T_p`, as integer multiples. -/
theorem exists_zsmul_root_primary (p : ℕ) [hp : Fact p.Prime] {x : G} (hx : x ∈ primary G p)
    {y : G} (hxy : p • y = x) : ∃ k : ℤ, k • y ∈ primary G p ∧ p • (k • y) = x := by
  obtain ⟨j, hj⟩ := mem_primary.1 hx
  have hy : y ∈ torsion G := by
    obtain ⟨n, hn, hnx⟩ : ∃ n : ℕ, 0 < n ∧ n • x = 0 :=
      ⟨p ^ j, pow_pos hp.out.pos j, hj⟩
    refine mem_torsion.2 ⟨n * p, Nat.mul_pos hn hp.out.pos, ?_⟩
    rw [mul_smul, hxy, hnx]
  obtain ⟨n, hn, hny⟩ := mem_torsion.1 hy
  obtain ⟨a, m, hpm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.out.one_lt.ne'
  have hcop : IsCoprime (m : ℤ) ((p ^ j : ℕ) : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    exact Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hpm).symm
  obtain ⟨u, v, huv⟩ := hcop
  refine ⟨u * m, ?_, ?_⟩
  · refine mem_primary.2 ⟨a, ?_⟩
    rw [smul_comm, mul_smul, natCast_zsmul, ← mul_smul, mul_comm, ← hnm, hny, smul_zero]
  · have key : (u * m) • x = x := by
      have hx1 : (u * m + v * ((p ^ j : ℕ) : ℤ)) • x = x := by rw [huv, one_smul]
      rw [add_smul, mul_smul v, natCast_zsmul, hj, smul_zero, add_zero] at hx1
      exact hx1
    rw [smul_comm, hxy, key]

theorem mem_pUlm_primary_iff_aux (p : ℕ) [Fact p.Prime] (ξ : Ordinal.{u}) (x : primary G p) :
    x ∈ pUlm (primary G p) p ξ ↔ (x : G) ∈ pUlm G p ξ :=
  mem_pUlm_subgroup_iff p (primary G p) (fun _ hx _ hxy => exists_zsmul_root_primary p hx hxy) ξ x

/-- `lem:std` (a): `T_p` is isotype, `p^ξ G ∩ T_p = p^ξ T_p`. -/
theorem pUlm_inf_primary (p : ℕ) [Fact p.Prime] (ξ : Ordinal.{u}) :
    pUlm G p ξ ⊓ primary G p = (pUlm (primary G p) p ξ).map (primary G p).subtype := by
  ext x
  rw [AddSubgroup.mem_inf, AddSubgroup.mem_map]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨x, h2⟩, (mem_pUlm_primary_iff_aux p ξ ⟨x, h2⟩).2 h1, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(mem_pUlm_primary_iff_aux p ξ y).1 hy, y.2⟩

/-- `lem:std` (a): heights of elements of `T_p` are the same in `T_p` and in `G`. -/
theorem mem_pUlm_primary_iff (p : ℕ) [Fact p.Prime] (ξ : Ordinal.{u}) (x : primary G p) :
    x ∈ pUlm (primary G p) p ξ ↔ (x : G) ∈ pUlm G p ξ :=
  mem_pUlm_primary_iff_aux p ξ x

end Isotype

/-! ## `p^∞ G` -/

section PInfty

/-- If `p^{α+1} G = p^α G` then the filtration is constant from `α` on. -/
theorem pUlm_eq_of_pUlm_succ_eq (p : ℕ) {α : Ordinal.{u}}
    (h : pUlm G p (Order.succ α) = pUlm G p α) : ∀ β, α ≤ β → pUlm G p β = pUlm G p α := by
  intro β
  induction β using WellFoundedLT.induction with
  | _ β ih =>
    intro hαβ
    refine le_antisymm (pUlm_anti G p hαβ) ?_
    intro x hx
    have hx' : x ∈ pMul p (pUlm G p α) := by rw [← pUlm_succ, h]; exact hx
    rw [mem_pUlm]
    intro γ hγ
    rcases lt_or_ge γ α with hγα | hαγ
    · exact pMul_mono p (pUlm_anti G p hγα.le) hx'
    · rw [ih γ hγ hαγ]; exact hx'

theorem pInfty_eq_of_pUlm_succ_eq (p : ℕ) {α : Ordinal.{u}}
    (h : pUlm G p (Order.succ α) = pUlm G p α) : pInfty G p = pUlm G p α := by
  refine le_antisymm (pInfty_le_pUlm G p α) ?_
  intro x hx
  rw [mem_pInfty]
  intro β
  rcases le_total α β with hαβ | hβα
  · rwa [pUlm_eq_of_pUlm_succ_eq p h β hαβ]
  · exact pUlm_anti G p hβα hx

theorem exists_pUlm_succ_eq (p : ℕ) :
    ∃ α : Ordinal.{u}, pUlm G p (Order.succ α) = pUlm G p α := by
  by_contra hcon
  push Not at hcon
  apply not_injective_of_ordinal (pUlm G p)
  have hsa : StrictAnti (pUlm G p) := by
    intro a b hab
    refine lt_of_le_of_ne (pUlm_anti G p hab.le) fun h => hcon a ?_
    exact le_antisymm (pUlm_anti G p (Order.le_succ a))
      (h ▸ pUlm_anti G p (Order.succ_le_of_lt hab))
  exact hsa.injective

variable (G) in
/-- The Ulm filtration stops: `p^α G = p^∞ G` for some ordinal `α`. -/
theorem exists_pUlm_eq_pInfty (p : ℕ) : ∃ α : Ordinal.{u}, pUlm G p α = pInfty G p := by
  obtain ⟨α, hα⟩ := exists_pUlm_succ_eq (G := G) p
  exact ⟨α, (pInfty_eq_of_pUlm_succ_eq p hα).symm⟩

variable (G) in
/-- `p^∞ G` is `p`-divisible: `p (p^∞ G) = p^∞ G`. -/
theorem pMul_pInfty (p : ℕ) : pMul p (pInfty G p) = pInfty G p := by
  obtain ⟨α, hα⟩ := exists_pUlm_succ_eq (G := G) p
  rw [pInfty_eq_of_pUlm_succ_eq p hα, ← pUlm_succ, hα]

/-- In a `p`-group, if `m` is prime to `p` then `x` is `m` times an integer multiple of itself. -/
theorem exists_zsmul_mul_eq (p : ℕ) [hp : Fact p.Prime] {x : G} {j m : ℕ} (hj : p ^ j • x = 0)
    (hpm : ¬ p ∣ m) : ∃ u : ℤ, (u * m) • x = x := by
  have hcop : IsCoprime (m : ℤ) ((p ^ j : ℕ) : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    exact Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hpm).symm
  obtain ⟨u, v, huv⟩ := hcop
  refine ⟨u, ?_⟩
  have hx1 : (u * m + v * ((p ^ j : ℕ) : ℤ)) • x = x := by rw [huv, one_smul]
  rw [add_smul, mul_smul v, natCast_zsmul, hj, smul_zero, add_zero] at hx1
  exact hx1

/-- In a `p`-group, a subgroup `H` with `p H = H` is divisible. -/
theorem isDivisible_of_pMul_eq (p : ℕ) [hp : Fact p.Prime] (hG : primary G p = ⊤)
    {H : AddSubgroup G} (h : pMul p H = H) : IsDivisible H := by
  have h1 : ∀ a : ℕ, ∀ x ∈ H, ∃ y ∈ H, p ^ a • y = x := by
    intro a
    induction a with
    | zero => intro x hx; exact ⟨x, hx, by simp⟩
    | succ a ih =>
      intro x hx
      rw [← h] at hx
      obtain ⟨y1, hy1, rfl⟩ := mem_pMul.1 hx
      obtain ⟨y, hy, rfl⟩ := ih y1 hy1
      exact ⟨y, hy, by rw [pow_succ', mul_smul]⟩
  have h2 : ∀ m : ℕ, ¬ p ∣ m → ∀ x ∈ H, ∃ y ∈ H, m • y = x := by
    intro m hpm x hx
    obtain ⟨j, hj⟩ := mem_primary.1 (hG ▸ AddSubgroup.mem_top x)
    obtain ⟨u, hu⟩ := exists_zsmul_mul_eq p hj hpm
    refine ⟨u • x, zsmul_mem hx u, ?_⟩
    rw [← natCast_zsmul, ← mul_smul, mul_comm]
    exact hu
  intro x hx n hn
  obtain ⟨a, m, hpm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.out.one_lt.ne'
  obtain ⟨y0, hy0, hxy0⟩ := h1 a x hx
  obtain ⟨y1, hy1, hy1'⟩ := h2 m hpm y0 hy0
  exact ⟨y1, hy1, by rw [hnm, mul_smul, hy1', hxy0]⟩

/-- In a `p`-group, `p^∞ G` is the divisible part `D(G)`. -/
theorem pInfty_eq_divisiblePart (p : ℕ) [Fact p.Prime] (hG : primary G p = ⊤) :
    pInfty G p = divisiblePart G := by
  refine le_antisymm (le_divisiblePart (isDivisible_of_pMul_eq p hG (pMul_pInfty G p))) ?_
  have key : ∀ α : Ordinal.{u}, divisiblePart G ≤ pUlm G p α := by
    intro α
    induction α using WellFoundedLT.induction with
    | _ α ih =>
      intro x hx
      rw [mem_pUlm]
      intro β hβ
      obtain ⟨y, hy, hxy⟩ := isDivisible_divisiblePart x hx p (Fact.out : p.Prime).ne_zero
      exact mem_pMul.2 ⟨y, ih β hβ hy, hxy⟩
  intro x hx
  exact mem_pInfty.2 fun α => key α hx

/-- A `p`-group is reduced iff `p^∞ G = 0`. -/
theorem isReduced_iff_pInfty_eq_bot (p : ℕ) [Fact p.Prime] (hG : primary G p = ⊤) :
    IsReduced G ↔ pInfty G p = ⊥ := by
  rw [pInfty_eq_divisiblePart p hG]
  rfl

end PInfty

/-! ## (b) Finite quotients -/

section FiniteQuotient

/-- A decreasing family of nonempty subsets of a finite set has a common element. -/
theorem exists_mem_forall_of_antitone_finite {ι α : Type*} [LinearOrder ι] {A : Set α}
    (hA : A.Finite) {a0 : α} (ha0 : a0 ∈ A) (S : ι → Set α) (hSA : ∀ i, S i ⊆ A)
    (hanti : Antitone S) (hne : ∀ i, (S i).Nonempty) : ∃ a ∈ A, ∀ i, a ∈ S i := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i0⟩⟩
  · exact ⟨a0, ha0, fun i => (hι.false i).elim⟩
  · have hex : ∃ n, ∃ i, (S i).ncard = n := ⟨_, i0, rfl⟩
    obtain ⟨istar, histar⟩ := Nat.find_spec hex
    have hmin : ∀ i, (S istar).ncard ≤ (S i).ncard := fun i => by
      rw [histar]; exact Nat.find_min' hex ⟨i, rfl⟩
    obtain ⟨a, ha⟩ := hne istar
    refine ⟨a, hSA istar ha, fun i => ?_⟩
    rcases le_total i istar with h | h
    · exact hanti h ha
    · have := Set.eq_of_subset_of_ncard_le (hanti h) (hmin i) (hA.subset (hSA istar))
      rw [this]; exact ha

/-- `lem:std` (b): for a finite subgroup `A`, `p^ξ (G/A) = (p^ξ G + A)/A` for every ordinal `ξ`. -/
theorem pUlm_quotient_of_finite (p : ℕ) (A : AddSubgroup G) (hA : (A : Set G).Finite)
    (ξ : Ordinal.{u}) :
    pUlm (G ⧸ A) p ξ = (pUlm G p ξ).map (QuotientAddGroup.mk' A) := by
  induction ξ using WellFoundedLT.induction with
  | _ ξ ih =>
    refine le_antisymm ?_ (map_pUlm_le (QuotientAddGroup.mk' A) p ξ)
    intro z hz
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective z
    let S : Set.Iio ξ → Set G := fun β => {a | a ∈ A ∧ g - a ∈ pMul p (pUlm G p β.1)}
    have hSA : ∀ β, S β ⊆ (A : Set G) := fun β a ha => ha.1
    have hanti : Antitone S := by
      intro β β' h a ha
      exact ⟨ha.1, pMul_mono p (pUlm_anti G p (show β.1 ≤ β'.1 from h)) ha.2⟩
    have hne : ∀ β, (S β).Nonempty := by
      intro β
      have h1 := mem_pUlm.1 hz β.1 β.2
      rw [ih β.1 β.2] at h1
      obtain ⟨_, ⟨y', hy', rfl⟩, hy⟩ := mem_pMul.1 h1
      refine ⟨g - p • y', ?_, ?_⟩
      · have : (QuotientAddGroup.mk' A) (p • y') = (QuotientAddGroup.mk' A) g := by
          rw [map_nsmul, hy]; rfl
        have h2 := QuotientAddGroup.eq.1 this
        have : g - p • y' = -(p • y') + g := by abel
        rw [this]; exact h2
      · simp only [sub_sub_cancel]
        exact mem_pMul.2 ⟨y', hy', rfl⟩
    obtain ⟨a, haA, ha⟩ := exists_mem_forall_of_antitone_finite hA (zero_mem A) S hSA hanti hne
    refine AddSubgroup.mem_map.2 ⟨g - a, ?_, ?_⟩
    · rw [mem_pUlm]
      intro β hβ
      exact (ha ⟨β, hβ⟩).2
    · apply QuotientAddGroup.eq.2
      simpa using haA

/-- `lem:std` (b) for `ξ = ∞`: `p^∞ (G/A) = (p^∞ G + A)/A`. -/
theorem pInfty_quotient_of_finite (p : ℕ) (A : AddSubgroup G) (hA : (A : Set G).Finite) :
    pInfty (G ⧸ A) p = (pInfty G p).map (QuotientAddGroup.mk' A) := by
  refine le_antisymm ?_ ?_
  · intro z hz
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective z
    let S : Ordinal.{u} → Set G := fun ξ => {a | a ∈ A ∧ g - a ∈ pUlm G p ξ}
    have hSA : ∀ ξ, S ξ ⊆ (A : Set G) := fun ξ a ha => ha.1
    have hanti : Antitone S := fun ξ ξ' h a ha => ⟨ha.1, pUlm_anti G p h ha.2⟩
    have hne : ∀ ξ, (S ξ).Nonempty := by
      intro ξ
      have h1 := mem_pInfty.1 hz ξ
      rw [pUlm_quotient_of_finite p A hA ξ] at h1
      obtain ⟨g', hg', hg'g⟩ := AddSubgroup.mem_map.1 h1
      refine ⟨g - g', ?_, by simpa using hg'⟩
      have h2 := QuotientAddGroup.eq.1 hg'g
      have : g - g' = -g' + g := by abel
      rw [this]; exact h2
    obtain ⟨a, haA, ha⟩ := exists_mem_forall_of_antitone_finite hA (zero_mem A) S hSA hanti hne
    refine AddSubgroup.mem_map.2 ⟨g - a, mem_pInfty.2 fun ξ => (ha ξ).2, ?_⟩
    apply QuotientAddGroup.eq.2
    simpa using haA
  · intro z hz
    obtain ⟨g, hg, rfl⟩ := AddSubgroup.mem_map.1 hz
    rw [mem_pInfty] at hg ⊢
    intro ξ
    rw [pUlm_quotient_of_finite p A hA ξ]
    exact ⟨g, hg ξ, rfl⟩

/-- `lem:std` (b): a reduced `p`-group modulo a finite subgroup is a reduced `p`-group. -/
theorem isReduced_quotient_of_finite (p : ℕ) [Fact p.Prime] (hG : primary G p = ⊤)
    (hR : IsReduced G) (A : AddSubgroup G) (hA : (A : Set G).Finite) :
    primary (G ⧸ A) p = ⊤ ∧ IsReduced (G ⧸ A) := by
  have h1 : primary (G ⧸ A) p = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective z
    obtain ⟨k, hk⟩ := mem_primary.1 (hG ▸ AddSubgroup.mem_top g)
    refine mem_primary.2 ⟨k, ?_⟩
    have := congrArg (QuotientAddGroup.mk' A) hk
    simpa using this
  refine ⟨h1, ?_⟩
  rw [isReduced_iff_pInfty_eq_bot p h1, pInfty_quotient_of_finite p A hA,
    (isReduced_iff_pInfty_eq_bot p hG).1 hR, AddSubgroup.map_bot]

end FiniteQuotient

/-! ## (c) Finite socle -/

section Socle

/-- A divisible subgroup is a direct summand. -/
theorem IsDivisible.exists_isCompl {D : AddSubgroup G} (hD : IsDivisible D) :
    ∃ K : AddSubgroup G, IsCompl D K := by
  have hdiv : ∀ {n : ℕ}, n ≠ 0 → Function.Surjective (fun a : D => n • a) := by
    intro n hn a
    obtain ⟨y, hy, hya⟩ := hD a a.2 n hn
    exact ⟨⟨y, hy⟩, Subtype.ext (by simpa using hya)⟩
  let _ : DivisibleBy D ℕ := divisibleByOfSMulRightSurj D ℕ hdiv
  let _ : DivisibleBy D ℤ := AddGroup.divisibleByIntOfDivisibleByNat D
  obtain ⟨r, hr⟩ := (Module.Baer.of_divisible D).extension_property_addMonoidHom D.subtype
    Subtype.val_injective (AddMonoidHom.id D)
  have hr' : ∀ x : D, r (x : G) = x := fun x => DFunLike.congr_fun hr x
  refine ⟨r.ker, disjoint_iff.2 ?_, codisjoint_iff.2 ?_⟩
  · rw [AddSubgroup.eq_bot_iff_forall]
    intro x hx
    rw [AddSubgroup.mem_inf] at hx
    obtain ⟨hxD, hxK⟩ := hx
    have := hr' ⟨x, hxD⟩
    rw [AddMonoidHom.mem_ker.1 hxK] at this
    simpa using this.symm
  · rw [eq_top_iff]
    intro x _
    rw [AddSubgroup.mem_sup]
    refine ⟨(r x : G), (r x).2, x - r x, ?_, by simp⟩
    rw [AddMonoidHom.mem_ker, map_sub, hr' (r x), sub_self]

/-- With finite socle, the set of `p`-th roots of a given element is finite. -/
theorem finite_roots_of_finite_socle (p : ℕ) (hs : (torsionBy G p : Set G).Finite) (x : G) :
    {w : G | p • w = x}.Finite := by
  by_cases h : ∃ w0, p • w0 = x
  · obtain ⟨w0, hw0⟩ := h
    refine (hs.image (fun s => w0 + s)).subset ?_
    intro w hw
    refine ⟨w - w0, ?_, by simp⟩
    show w - w0 ∈ torsionBy G p
    rw [mem_torsionBy, smul_sub]
    have hw' : p • w = x := hw
    rw [hw', hw0, sub_self]
  · have : {w : G | p • w = x} = ∅ := Set.eq_empty_of_forall_notMem fun w hw => h ⟨w, hw⟩
    rw [this]; exact Set.finite_empty

/-- With finite socle, `p (p^ω G) = p^ω G`. -/
theorem pMul_pOmega_of_finite_socle (p : ℕ) (hs : (torsionBy G p : Set G).Finite) :
    pMul p (pOmega G p) = pOmega G p := by
  refine le_antisymm ?_ ?_
  · rw [← pUlm_omega0, ← pUlm_succ]
    exact pUlm_anti G p (Order.le_succ _)
  · intro x hx
    have hex : ∀ n : ℕ, ∃ z, z ∈ pPow G p n ∧ p • z = x := by
      intro n
      have := mem_pOmega.1 hx (n + 1)
      rw [pPow_succ, mem_pMul] at this
      obtain ⟨z, hz, hzx⟩ := this
      exact ⟨z, hz, hzx⟩
    choose f hf1 hf2 using hex
    have hfin := finite_roots_of_finite_socle p hs x
    let g : ℕ → {w : G | p • w = x} := fun n => ⟨f n, hf2 n⟩
    have : Finite {w : G | p • w = x} := hfin.to_subtype
    obtain ⟨z, hz⟩ := Finite.exists_infinite_fiber g
    have hinf : (g ⁻¹' {z}).Infinite := Set.infinite_coe_iff.1 hz
    have hzmem : (z : G) ∈ pOmega G p := by
      rw [mem_pOmega]
      intro N
      obtain ⟨n, hn, hNn⟩ := hinf.exists_gt N
      have hgn : g n = z := hn
      have : f n = (z : G) := congrArg Subtype.val hgn
      rw [← this]
      exact pPow_antitone G p hNn.le (hf1 n)
    exact mem_pMul.2 ⟨z, hzmem, z.2⟩

/-- `lem:std` (c): a reduced `p`-group whose socle `G[p]` is finite is finite. -/
theorem finite_of_isReduced_of_finite_socle (p : ℕ) [Fact p.Prime] (hG : primary G p = ⊤)
    (hR : IsReduced G) (hs : (torsionBy G p : Set G).Finite) : Finite G := by
  -- `p^ω G = 0`
  have hOmega : pOmega G p = ⊥ := by
    have hsucc : pUlm G p (Order.succ Ordinal.omega0.{u}) = pUlm G p Ordinal.omega0.{u} := by
      rw [pUlm_succ, pUlm_omega0, pMul_pOmega_of_finite_socle p hs]
    have := pInfty_eq_of_pUlm_succ_eq p hsucc
    rw [pUlm_omega0, (isReduced_iff_pInfty_eq_bot p hG).1 hR] at this
    exact this.symm
  -- `G[p] ∩ p^N G = 0` for some `N`
  have hN : ∃ N : ℕ, ∀ s ∈ torsionBy G p, s ∈ pPow G p N → s = 0 := by
    have hex : ∀ s : G, ∃ n : ℕ, s ≠ 0 → s ∉ pPow G p n := by
      intro s
      by_cases hs0 : s = 0
      · exact ⟨0, fun h => absurd hs0 h⟩
      · have : s ∉ pOmega G p := by rw [hOmega]; simpa using hs0
        rw [mem_pOmega] at this
        push Not at this
        obtain ⟨n, hn⟩ := this
        exact ⟨n, fun _ => hn⟩
    choose n hn using hex
    refine ⟨hs.toFinset.sup n, fun s hsm hsN => ?_⟩
    by_contra hs0
    have hle : n s ≤ hs.toFinset.sup n := Finset.le_sup (f := n) (hs.mem_toFinset.2 hsm)
    exact hn s hs0 (pPow_antitone G p hle hsN)
  obtain ⟨N, hN⟩ := hN
  -- `p^N G = 0`
  have hzero : ∀ k : ℕ, ∀ y ∈ pPow G p N, p ^ k • y = 0 → y = 0 := by
    intro k
    induction k with
    | zero => intro y _ hy; simpa using hy
    | succ k ih =>
      intro y hy hyk
      refine ih y hy ?_
      refine hN _ ?_ ?_
      · rw [mem_torsionBy, ← mul_smul, ← pow_succ']; exact hyk
      · obtain ⟨z, rfl⟩ := mem_pPow.1 hy
        exact mem_pPow.2 ⟨p ^ k • z, by rw [smul_smul, smul_smul, mul_comm]⟩
  have hGN : ∀ x : G, p ^ N • x = 0 := by
    intro x
    have hx : p ^ N • x ∈ pPow G p N := mem_pPow.2 ⟨x, rfl⟩
    obtain ⟨k, hk⟩ := mem_primary.1 (hG ▸ AddSubgroup.mem_top (p ^ N • x))
    exact hzero k _ hx hk
  -- finiteness of `G[p^k]`
  have hfin : ∀ k : ℕ, {x : G | p ^ k • x = 0}.Finite := by
    intro k
    induction k with
    | zero =>
      refine (Set.finite_singleton (0 : G)).subset ?_
      intro x hx
      simpa using (hx : (p ^ 0) • x = 0)
    | succ k ih =>
      refine (ih.biUnion fun y _ => finite_roots_of_finite_socle p hs y).subset ?_
      intro x hx
      refine Set.mem_iUnion₂.2 ⟨p • x, ?_, rfl⟩
      show p ^ k • p • x = 0
      rw [smul_smul, ← pow_succ]
      exact hx
  exact Set.finite_univ_iff.1 ((hfin N).subset fun x _ => hGN x)

/-- `lem:std` (c): a `p`-group with finite socle is the direct sum of its divisible part and a
finite subgroup. -/
theorem exists_isCompl_divisiblePart_finite (p : ℕ) [Fact p.Prime] (hG : primary G p = ⊤)
    (hs : (torsionBy G p : Set G).Finite) :
    ∃ F : AddSubgroup G, IsCompl (divisiblePart G) F ∧ Finite F := by
  obtain ⟨K, hK⟩ := IsDivisible.exists_isCompl (isDivisible_divisiblePart (G := G))
  refine ⟨K, hK, ?_⟩
  have hKp : primary K p = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨k, hk⟩ := mem_primary.1 (hG ▸ AddSubgroup.mem_top (x : G))
    exact mem_primary.2 ⟨k, Subtype.ext (by simpa using hk)⟩
  have hKs : (torsionBy K p : Set K).Finite := by
    refine (hs.preimage Subtype.val_injective.injOn).subset ?_
    intro x hx
    have hx' : p • x = 0 := mem_torsionBy.1 hx
    show (x : G) ∈ torsionBy G p
    rw [mem_torsionBy]
    simpa using congrArg Subtype.val hx'
  have hKr : IsReduced K := by
    rw [isReduced_iff]
    intro E hE
    have hE' : IsDivisible (E.map K.subtype) := by
      rintro _ ⟨x, hx, rfl⟩ n hn
      obtain ⟨y, hy, hyx⟩ := hE x hx n hn
      exact ⟨y, ⟨y, hy, rfl⟩, by simpa using congrArg Subtype.val hyx⟩
    have hle : E.map K.subtype ≤ divisiblePart G ⊓ K := by
      refine le_inf (le_divisiblePart hE') ?_
      rintro _ ⟨x, _, rfl⟩
      exact x.2
    rw [hK.1.eq_bot, le_bot_iff] at hle
    rw [eq_bot_iff]
    intro x hx
    have : K.subtype x ∈ E.map K.subtype := ⟨x, hx, rfl⟩
    rw [hle] at this
    exact (AddSubgroup.mem_bot.2 (Subtype.ext (AddSubgroup.mem_bot.1 this)))
  exact finite_of_isReduced_of_finite_socle p hKp hKr hKs

end Socle

end AbelianCC
