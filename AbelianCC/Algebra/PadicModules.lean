import AbelianCC.Algebra.StdFacts

/-!
# Heights in modules over the `p`-adic integers (paper, §3.2.2: `lem:Mheights` and `lem:nice`)

Imports only `StdFacts.lean`, hence `Defs.lean` and Mathlib.
Source: the paper, §3.2.2. Throughout `p` is a prime and
`O = ℤ_p` (Mathlib's `ℤ_[p]`); `M` is an `O`-module. Heights and the filtration `p^ξ M` are those of
the underlying abelian group (`pUlm M p ξ`, `pInfty M p` from `Defs.lean`), as in the paper
("heights `h = h_M` are defined as in Section 2.1").

Contents.
* The torsion of an `O`-module: the torsion subgroup of `M` (elements killed by a positive integer)
  is the `p`-primary component (`torsion_eq_primary_of_padic`) and is the `O`-torsion
  (`mem_torsion_iff_padic`). So the paper's `T(M)` is `torsion M`.
* `p^ξ M` and `p^∞ M` are `O`-submodules (`smul_mem_pUlm`, `smul_mem_pInfty`), and multiplication by
  a unit of `O` does not change heights (`isUnit_smul_mem_pUlm_iff`).
* `p^{α+ξ} G = p^ξ (p^α G)` for any abelian group (`pUlm_add`; the paper uses it freely, §2.1).
* `lem:Mheights` (a): `p^ξ M ∩ T = p^ξ T` is `pUlm_inf_torsion` of `StdFacts.lean` (proved there for
  any abelian group); its statements about dimensions are in `UlmInvariants.lean`. (b): finite
  quotients, is `pUlm_quotient_of_finite` and `pInfty_quotient_of_finite` of `StdFacts.lean` (group
  level). (c): if `p^β T` is divisible then `p^{β+ω} M = p^∞ M` (`pUlm_add_omega0_eq_pInfty`, proved
  for any abelian group), so all heights lie in `(β+ω) ∪ {∞}` (`pUlm_eq_pInfty_of_le`).
* `lem:nice` (maximal representatives): if `S ≤ M` is a finitely generated `O`-submodule, every
  coset `x + S` contains an element of maximal height (`exists_maxHeight_mem_coset`). Proof as in
  the paper: compactness of `O^m` (Mathlib: `PadicInt.compactSpace`); the sets
  `C_ξ = {c ∈ O^m : x + ∑ cᵢ sᵢ ∈ p^ξ M}` are empty or cosets of submodules of `O^m`, which are
  finitely generated (`O` is Noetherian), hence compact images of some `O^k`, hence closed.
-/

namespace AbelianCC

universe u

/-! ## Group-level facts -/

section Group

variable (G : Type u) [AddCommGroup G]

theorem mem_pUlm_pUlm_iff (p : ℕ) (α ξ : Ordinal.{u}) (z : pUlm G p α) :
    z ∈ pUlm (pUlm G p α) p ξ ↔ (z : G) ∈ pUlm G p (α + ξ) := by
  induction ξ using WellFoundedLT.induction generalizing z with
  | _ ξ ih =>
    constructor
    · intro hz
      rw [mem_pUlm]
      intro γ hγ
      rcases lt_or_ge γ α with hγα | hαγ
      · exact mem_pUlm.1 z.2 γ hγα
      · have hξ : ξ ≠ 0 := by
          rintro rfl
          rw [add_zero] at hγ
          exact absurd hγ (not_lt.2 hαγ)
        obtain ⟨d, hd, hγd⟩ := (Ordinal.lt_add_iff hξ).1 hγ
        obtain ⟨w, hw, hwz⟩ := mem_pMul.1 (mem_pUlm.1 hz d hd)
        refine mem_pMul.2 ⟨(w : G), pUlm_anti G p hγd ((ih d hd w).1 hw), ?_⟩
        rw [← hwz]
        rfl
    · intro hz
      rw [mem_pUlm]
      intro β hβ
      obtain ⟨y, hy, hyz⟩ := mem_pMul.1 (mem_pUlm.1 hz (α + β) (by gcongr))
      have hyα : y ∈ pUlm G p α := pUlm_anti G p (le_self_add) hy
      refine mem_pMul.2 ⟨⟨y, hyα⟩, (ih β hβ ⟨y, hyα⟩).2 hy, ?_⟩
      exact Subtype.ext hyz

/-- `p^{α+ξ} G = p^ξ (p^α G)`: the filtration of the subgroup `p^α G` (computed in the group
`p^α G`), mapped into `G`, is the tail of the filtration of `G`. -/
theorem pUlm_add (p : ℕ) (α ξ : Ordinal.{u}) :
    (pUlm (pUlm G p α) p ξ).map (pUlm G p α).subtype = pUlm G p (α + ξ) := by
  ext x
  rw [AddSubgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_pUlm_pUlm_iff G p α ξ y).1 hy
  · intro hx
    have hxα : x ∈ pUlm G p α := pUlm_anti G p (le_self_add) hx
    exact ⟨⟨x, hxα⟩, (mem_pUlm_pUlm_iff G p α ξ ⟨x, hxα⟩).2 hx, rfl⟩

/-- Core of `lem:Mheights` (c): if the torsion subgroup of `H` is divisible, then `p^ω H` is
`p`-divisible. -/
theorem exists_pOmega_root_of_isDivisible_torsion {H : Type u} [AddCommGroup H] (p : ℕ)
    [hp : Fact p.Prime] (hT : IsDivisible (torsion H)) {x : H} (hx : x ∈ pOmega H p) : ∃ y ∈
    pOmega H p, p • y = x := by
  obtain ⟨y₁, hy₁⟩ := mem_pPow.1 (mem_pOmega.1 hx 1)
  rw [pow_one] at hy₁
  refine ⟨y₁, ?_, hy₁⟩
  rw [mem_pOmega]
  intro n
  obtain ⟨z, hz⟩ := mem_pPow.1 (mem_pOmega.1 hx (n + 1))
  have hd0 : p • (y₁ - p ^ n • z) = 0 := by
    rw [smul_sub, hy₁, smul_smul, ← pow_succ', hz, sub_self]
  have hdt : y₁ - p ^ n • z ∈ torsion H :=
    mem_torsion.2 ⟨p, hp.out.pos, hd0⟩
  obtain ⟨w, -, hw⟩ := hT _ hdt (p ^ n) (pow_ne_zero n hp.out.ne_zero)
  have : y₁ = (y₁ - p ^ n • z) + p ^ n • z := by abel
  rw [this, ← hw, ← smul_add]
  exact mem_pPow.2 ⟨_, rfl⟩

theorem isDivisible_torsion_pUlm {β : Ordinal.{u}} (p : ℕ) [Fact p.Prime]
    (hβ : IsDivisible (pUlm (torsion G) p β)) : IsDivisible (torsion (pUlm G p β)) := by
  intro x hx n hn
  obtain ⟨m, hm, hmx⟩ := mem_torsion.1 hx
  have hxT : (x : G) ∈ torsion G := mem_torsion.2 ⟨m, hm, by
    have := congrArg (fun y : pUlm G p β => (y : G)) hmx
    simpa using this⟩
  have hxU : (⟨(x : G), hxT⟩ : torsion G) ∈ pUlm (torsion G) p β :=
    (mem_pUlm_torsion_iff p β ⟨(x : G), hxT⟩).2 x.2
  obtain ⟨t, ht, htn⟩ := hβ _ hxU n hn
  have htG : ((t : torsion G) : G) ∈ pUlm G p β := (mem_pUlm_torsion_iff p β t).1 ht
  refine ⟨⟨(t : G), htG⟩, ?_, ?_⟩
  · obtain ⟨k, hk, htk⟩ := mem_torsion.1 t.2
    exact mem_torsion.2 ⟨k, hk, Subtype.ext htk⟩
  · apply Subtype.ext
    have := congrArg (fun y : torsion G => (y : G)) htn
    simpa using this

/-- **`lem:Mheights` (c)** (for any abelian group): if `p^β T` is divisible, where `T` is the
torsion subgroup, then `p^{β+ω} G = p^∞ G`. -/
theorem pUlm_add_omega0_eq_pInfty (p : ℕ) [Fact p.Prime] {β : Ordinal.{u}}
    (hβ : IsDivisible (pUlm (torsion G) p β)) :
    pUlm G p (β + Ordinal.omega0) = pInfty G p := by
  have hsucc : pUlm G p (Order.succ (β + Ordinal.omega0)) = pUlm G p (β + Ordinal.omega0) := by
    refine le_antisymm (pUlm_anti G p (Order.le_succ _)) ?_
    intro x hx
    rw [pUlm_succ]
    have hxH : x ∈ pUlm G p β := pUlm_anti G p le_self_add hx
    have hx' : (⟨x, hxH⟩ : pUlm G p β) ∈ pOmega (pUlm G p β) p := by
      rw [← pUlm_omega0]
      exact (mem_pUlm_pUlm_iff G p β _ _).2 hx
    obtain ⟨y, hy, hyx⟩ := exists_pOmega_root_of_isDivisible_torsion p
        (isDivisible_torsion_pUlm G p hβ) hx'
    rw [← pUlm_omega0] at hy
    exact mem_pMul.2 ⟨(y : G), (mem_pUlm_pUlm_iff G p β _ y).1 hy, congrArg Subtype.val hyx⟩
  exact (pInfty_eq_of_pUlm_succ_eq p hsucc).symm

/-- `lem:Mheights` (c), second sentence: under the same hypothesis, `p^ξ G = p^∞ G` for every
`ξ ≥ β + ω`; so all heights lie in `(β + ω) ∪ {∞}`. -/
theorem pUlm_eq_pInfty_of_le (p : ℕ) [Fact p.Prime] {β ξ : Ordinal.{u}}
    (hβ : IsDivisible (pUlm (torsion G) p β)) (hξ : β + Ordinal.omega0 ≤ ξ) :
    pUlm G p ξ = pInfty G p := by
  refine le_antisymm ?_ (pInfty_le_pUlm G p ξ)
  rw [← pUlm_add_omega0_eq_pInfty G p hβ]
  exact pUlm_anti G p hξ

end Group

/-! ## Modules over `ℤ_p` -/

section Padic

variable {p : ℕ} [Fact p.Prime] {M : Type u} [AddCommGroup M] [Module ℤ_[p] M]

variable (p M) in
/-- In a `ℤ_p`-module the torsion subgroup is the `p`-primary component (integers prime to `p` are
units of `ℤ_p`). -/
theorem torsion_eq_primary_of_padic : torsion M = primary M p := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn, hnx⟩ := mem_torsion.1 hx
    obtain ⟨k, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p
        (Fact.out : p.Prime).ne_one
    have hu : IsUnit (m : ℤ_[p]) := by
      rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
      exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).2 hpm
    refine mem_primary.2 ⟨k, ?_⟩
    have h1 : (m : ℤ_[p]) • (p ^ k • x) = 0 := by
      rw [Nat.cast_smul_eq_nsmul, smul_smul, mul_comm, hnx]
    exact (hu.smul_eq_zero).1 h1
  · intro hx
    exact primary_le_torsion (Fact.out : p.Prime).pos hx

/-- In a `ℤ_p`-module the torsion subgroup (elements killed by a positive integer) is the
`ℤ_p`-torsion: the paper's `T(M)` is `torsion M`. -/
theorem mem_torsion_iff_padic {x : M} : x ∈ torsion M ↔ ∃ c : ℤ_[p], c ≠ 0 ∧ c • x = 0 := by
  constructor
  · intro hx
    obtain ⟨n, hn, hnx⟩ := mem_torsion.1 hx
    refine ⟨(n : ℤ_[p]), Nat.cast_ne_zero.2 hn.ne', ?_⟩
    rw [Nat.cast_smul_eq_nsmul, hnx]
  · rintro ⟨c, hc, hcx⟩
    rw [torsion_eq_primary_of_padic p M]
    refine mem_primary.2 ⟨c.valuation, ?_⟩
    have h1 : (PadicInt.unitCoeff hc : ℤ_[p]) • (p ^ c.valuation • x) = 0 := by
      rw [← Nat.cast_smul_eq_nsmul ℤ_[p], smul_smul, Nat.cast_pow, ← PadicInt.unitCoeff_spec hc,
          hcx]
    exact ((PadicInt.unitCoeff hc).isUnit.smul_eq_zero).1 h1

/-- `p^ξ M` is a `ℤ_p`-submodule. -/
theorem smul_mem_pUlm (c : ℤ_[p]) {ξ : Ordinal.{u}} {x : M} (hx : x ∈ pUlm M p ξ) :
    c • x ∈ pUlm M p ξ := by
  induction ξ using WellFoundedLT.induction generalizing x with
  | _ ξ ih =>
    rw [mem_pUlm] at hx ⊢
    intro β hβ
    obtain ⟨y, hy, rfl⟩ := mem_pMul.1 (hx β hβ)
    refine mem_pMul.2 ⟨c • y, ih β hβ hy, ?_⟩
    rw [smul_comm]

/-- `p^∞ M` is a `ℤ_p`-submodule. -/
theorem smul_mem_pInfty (c : ℤ_[p]) {x : M} (hx : x ∈ pInfty M p) : c • x ∈ pInfty M p := by
  rw [mem_pInfty] at hx ⊢
  exact fun ξ => smul_mem_pUlm c (hx ξ)

/-- Multiplication by a unit of `ℤ_p` does not change heights. -/
theorem isUnit_smul_mem_pUlm_iff {c : ℤ_[p]} (hc : IsUnit c) {ξ : Ordinal.{u}} {x : M} :
    c • x ∈ pUlm M p ξ ↔ x ∈ pUlm M p ξ := by
  refine ⟨fun h => ?_, smul_mem_pUlm c⟩
  obtain ⟨d, hd⟩ := hc.exists_left_inv
  have := smul_mem_pUlm d h
  rwa [smul_smul, hd, one_smul] at this

/-- **`lem:nice`** (maximal representatives). If `S ≤ M` is a finitely generated `ℤ_p`-submodule and
`x ∈ M`, the coset `x + S` contains an element `x + s` of maximal height: whenever `x + s' ∈ p^ξ M`
with `s' ∈ S`, also `x + s ∈ p^ξ M`. -/
theorem exists_maxHeight_mem_coset (S : Submodule ℤ_[p] M) (hS : S.FG) (x : M) :
    ∃ s ∈ S, ∀ s' ∈ S, ∀ ξ : Ordinal.{u}, x + s' ∈ pUlm M p ξ → x + s ∈ pUlm M p ξ := by
  obtain ⟨m, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hS
  let f : (Fin m → ℤ_[p]) →ₗ[ℤ_[p]] M := Fintype.linearCombination ℤ_[p] v
  have hf : LinearMap.range f = S := by
    rw [Fintype.range_linearCombination]; exact hv
  let C : Ordinal.{u} → Set (Fin m → ℤ_[p]) := fun ξ => {c | x + f c ∈ pUlm M p ξ}
  have hCmem : ∀ ξ c, c ∈ C ξ ↔ x + f c ∈ pUlm M p ξ := fun _ _ => Iff.rfl
  have hCanti : ∀ ξ η, ξ ≤ η → C η ⊆ C ξ := fun ξ η h c hc => pUlm_anti M p h hc
  have hCclosed : ∀ ξ, IsClosed (C ξ) := by
    intro ξ
    rcases (C ξ).eq_empty_or_nonempty with h | ⟨c₀, hc₀⟩
    · rw [h]; exact isClosed_empty
    · let N : Submodule ℤ_[p] M :=
        { carrier := pUlm M p ξ
          add_mem' := fun ha hb => add_mem ha hb
          zero_mem' := zero_mem _
          smul_mem' := fun c _ hx => smul_mem_pUlm c hx }
      let K : Submodule ℤ_[p] (Fin m → ℤ_[p]) := Submodule.comap f N
      obtain ⟨k, w, hw⟩ := Submodule.fg_iff_exists_fin_generating_family.1
        (IsNoetherian.noetherian K)
      let g : (Fin k → ℤ_[p]) →ₗ[ℤ_[p]] (Fin m → ℤ_[p]) := Fintype.linearCombination ℤ_[p] w
      have hgK : Set.range g = (K : Set _) := by
        have := Fintype.range_linearCombination (R := ℤ_[p]) (v := w)
        rw [hw] at this
        exact congrArg SetLike.coe this
      have hKclosed : IsClosed (K : Set (Fin m → ℤ_[p])) := by
        rw [← hgK]
        exact (isCompact_range g.continuous_on_pi).isClosed
      have : C ξ = (fun c => c - c₀) ⁻¹' (K : Set (Fin m → ℤ_[p])) := by
        ext c
        have hc₀' : x + f c₀ ∈ pUlm M p ξ := hc₀
        show x + f c ∈ pUlm M p ξ ↔ f (c - c₀) ∈ pUlm M p ξ
        rw [map_sub]
        constructor
        · intro h
          have := sub_mem h hc₀'
          rwa [add_sub_add_left_eq_sub] at this
        · intro h
          have := add_mem hc₀' h
          rwa [show x + f c₀ + (f c - f c₀) = x + f c by abel] at this
      rw [this]
      exact hKclosed.preimage (continuous_id.sub continuous_const)
  by_cases hex : ∃ ξ, C ξ = ∅
  · -- least `λ` with `C λ = ∅`
    classical
    let lam : Ordinal.{u} := sInf {ξ | C ξ = ∅}
    have hlam : C lam = ∅ := csInf_mem (s := {ξ | C ξ = ∅}) hex
    have hlt : ∀ ξ < lam, (C ξ).Nonempty := by
      intro ξ hξ
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      exact not_le.2 hξ (csInf_le' hne)
    have hlam0 : lam ≠ 0 := by
      intro h0
      have : (C 0).Nonempty := ⟨0, by simp [hCmem, pUlm_zero]⟩
      rw [← h0, hlam] at this
      exact Set.not_nonempty_empty this
    rcases Ordinal.zero_or_succ_or_isSuccLimit lam with h | ⟨μ, hμ⟩ | hlim
    · exact absurd h hlam0
    · have hμlt : μ < lam := by rw [← hμ]; exact Order.lt_succ μ
      obtain ⟨c, hc⟩ := hlt μ hμlt
      refine ⟨f c, hf ▸ LinearMap.mem_range_self f c, ?_⟩
      intro s' hs' ξ hξ
      rw [← hf] at hs'
      obtain ⟨c', rfl⟩ := hs'
      rcases le_or_gt ξ μ with hξμ | hμξ
      · exact pUlm_anti M p hξμ hc
      · exfalso
        have hlξ : lam ≤ ξ := by rw [← hμ]; exact Order.succ_le_of_lt hμξ
        have : c' ∈ C lam := pUlm_anti M p hlξ hξ
        rw [hlam] at this
        exact this
    · exfalso
      have hne : Nonempty {ξ : Ordinal.{u} // ξ < lam} := ⟨⟨0, hlam0.bot_lt⟩⟩
      obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (fun ξ : {ξ : Ordinal.{u} // ξ < lam} => C ξ.1)
        (fun a b => ⟨if a.1 ≤ b.1 then b else a, by
          split_ifs with h
          · exact hCanti _ _ h
          · exact subset_rfl, by
          split_ifs with h
          · exact subset_rfl
          · exact hCanti _ _ (not_le.1 h).le⟩)
        (fun ξ => hlt ξ.1 ξ.2)
        (fun ξ => (hCclosed ξ.1).isCompact)
        (fun ξ => hCclosed ξ.1)
      have : c ∈ C lam := by
        rw [hCmem, pUlm_of_isSuccLimit M p hlim]
        simp only [AddSubgroup.mem_iInf]
        intro β hβ
        exact Set.mem_iInter.1 hc ⟨β, hβ⟩
      rw [hlam] at this
      exact this
  · push Not at hex
    obtain ⟨α, hα⟩ := exists_pUlm_eq_pInfty M p
    obtain ⟨c, hc⟩ := hex α
    have hc' : x + f c ∈ pInfty M p := by rw [← hα]; exact hc
    refine ⟨f c, hf ▸ LinearMap.mem_range_self f c, ?_⟩
    intro s' _ ξ _
    exact pInfty_le_pUlm M p ξ hc'

end Padic

end AbelianCC
