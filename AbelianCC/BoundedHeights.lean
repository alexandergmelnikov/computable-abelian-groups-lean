import AbelianCC.BoundedLength

/-!
# Same heights give automorphisms: the algebraic core of `thm:bounded`

Source: the paper, §8, Theorem `thm:bounded`:

*Let `G` be a computable abelian group of finite rank such that for every prime `p` the reduced
primary part `T_p/D_p` is bounded (no uniform bound is assumed). Then `G` is relatively
`Δ⁰_3`-categorical.*

The paper proves it by a construction in four steps (the divisible part, the local invariant
`U = K/p^ℓ K`, gluing).
The formalisation takes another route: an effective back-and-forth (`Foundations/EffectiveBF.lean`)
along a relation that is decidable in `D(B)''` (`ThmBounded.lean`), with the algebra supplied by the
machinery of `thm:bounded-length` (`BoundedLength.lean`). This file is that algebra.

**The relation.** Two lists `l, l'` of elements of `G` have the same heights (`SameHeights l l'`) if
they have the same length, the same integer relations (`Σ kᵢ lᵢ = 0 ↔ Σ kᵢ l'ᵢ = 0`), and every
integer combination has the same finite heights in both: `Σ kᵢ lᵢ ∈ p^n G ↔ Σ kᵢ l'ᵢ ∈ p^n G` for
all `p, n` (`pPow`, all natural numbers `p`, not only primes). Integer combinations of lists are
`intComb`. The relation is reflexive (`sameHeights_refl`) and automorphisms preserve it
(`sameHeights_map`).

**The core (`exists_addEquiv_of_sameHeights`).** *Let `G` be a countable abelian group with a finite
rational basis `b̄`, and suppose that for every prime `p` some `p^n` maps `T_p` into `D_p`. If
`l b̄` and `l' b̄` have the same heights, then some automorphism of `G` maps `l` to `l'` and fixes
`b̄`.*

This is `thm:bounded-length` with the ordinal chosen per prime: `β_p = n_p` is finite, so
`β_p + ω = ω`, the subgroup `p^{n_p} T_p = D_p` is divisible, and only the levels `L^p_η(ā)` with
`η ≤ ω` matter. These are determined by the finite heights of integer combinations:
`ι(g) ∈ p^n M_p(G)` iff `g ∈ p^n G` (`scalarIota_mem_pPow_iff`), and every vector of
`ℤ_p`-coefficients is congruent to an integer vector modulo `p^n`.

## Proof hints

`sameHeights_map`: `φ (intComb k l) = intComb k (l.map φ)` (an additive map commutes with `zipWith`
and `sum`);
`φ x = 0 ↔ x = 0`; `x ∈ p^n G ↔ φ x ∈ p^n G` (use `φ` and `φ.symm`).

`scalarIota_mem_pPow_iff`: `⇐` from `map_nsmul`. `⇒`: let `H = pPow G p n`. `exists_quotientEquiv H`
(`Algebra/ScalarExt.lean`) gives `M_p(G/H) ≅ M_p(G)/span ι(H)` compatible with `ι`. If
`ι(g) = p^n • y`, then `y ∈ span ι(G) = ⊤` (`span_range_scalarIota`), so `p^n • y ∈ span ι(H)`,
hence `ι_{G/H}(g + H) = 0`; `G/H` is killed by `p^n`, so `ι_{G/H}` is injective
(`scalarExt_iota_bijective`) and `g ∈ H`.

`exists_addEquiv_of_sameHeights`: follow the proof of `exists_addEquiv_of_bfRel`
(`BoundedLength.lean`) with `b' = b`.
* Tuples: `(l ++ List.ofFn b).length = (l' ++ List.ofFn b).length` gives `l.length = l'.length`;
  write `l = ofFn a`, `l' = ofFn a'` (`BoundedLengthAux.exists_ofFn_eq`), `c = Fin.append a b`,
  `c' = Fin.append a' b`, and `List.ofFn c = l ++ List.ofFn b` (`List.ofFn_fin_append`). For
  `k : Fin (m + r) → ℤ`, `intComb (List.ofFn k) (List.ofFn c) = Σ i, k i • c i`.
* For each prime `p` (as `Fact p.Prime`): `relP p c = relP p c'` from
  `ker_linearCombination_scalarIota` (both are the `ℤ_p`-spans of the same integer relations).
  Levels: for `ξ ≤ ω` either `ξ = j` is finite or `ξ = ω`. At `ξ = j` (`pUlm_natCast`:
  `p^j M = pPow M p j`), for `v : Fin (m + r) → ℤ_[p]` choose integers `kᵢ` with `vᵢ - kᵢ ∈ p^j ℤ_p`
  (`PadicInt.appr`, `PadicInt.appr_spec`); then `Σ vᵢ ι(cᵢ) - ι(Σ kᵢ cᵢ) ∈ p^j M`, so
  `Σ vᵢ ι(cᵢ) ∈ p^j M ↔ Σ kᵢ cᵢ ∈ p^j G` by `scalarIota_mem_pPow_iff`, and the same `k` works for
  `c'`. At `ξ = ω` (`pUlm_omega0`, `mem_pOmega`) intersect the finite levels.
* `β = (n_p : Ordinal)` from `hbdd`: `pAlphaTorsion G p n_p = pPow G p n_p ⊓ primary G p` equals
  `Dp G p` (if `x ∈ T_p` and `x = p^n y`, then `p^{n+k} y = p^k x = 0`, so `y ∈ T_p` and `x ∈ D_p`
  by `hbdd`; conversely `D_p` is divisible and lies in `T_p`), so it is divisible
  (`isDivisible_divisiblePartIn`); and `(n_p : Ordinal) + ω = ω` (`Ordinal.nat_add_omega0` or
  similar), so the hypothesis `hlev` of `BoundedLengthAux.exists_scalarExt_equiv` is the statement
  about `ξ ≤ ω`.
* Then `exists_scalarExt_equiv` (with `b' = b`) for each prime, `exists_locEquiv`,
  `exists_unique_of_loc` and `eq_of_forall_loc`, exactly as in `exists_addEquiv_of_bfRel`.

Auxiliary lemmas are in the namespace `BoundedHeightsAux`.
-/

namespace AbelianCC

section SameHeights

variable {G : Type*} [AddCommGroup G]

/-- The integer combination `Σ kᵢ xᵢ` of the entries `xᵢ` of the list `l` with the coefficients `kᵢ`
of `k`; entries beyond the length of the shorter list are ignored. -/
def intComb (k : List ℤ) (l : List G) : G := (List.zipWith (fun c x => c • x) k l).sum

/-- `l` and `l'` have the same heights: the same length, the same integer relations, and for all
`p, n` an integer combination of the entries of `l` lies in `p^n G` iff the same combination of the
entries of `l'` does. -/
def SameHeights (l l' : List G) : Prop :=
  l.length = l'.length ∧ ∀ k : List ℤ, (intComb k l = 0 ↔ intComb k l' = 0) ∧
    ∀ p n : ℕ, (intComb k l ∈ pPow G p n ↔ intComb k l' ∈ pPow G p n)

theorem sameHeights_refl (l : List G) : SameHeights l l :=
  ⟨rfl, fun _ => ⟨Iff.rfl, fun _ _ => Iff.rfl⟩⟩

namespace BoundedHeightsAux

theorem map_intComb (φ : G ≃+ G) (k : List ℤ) (l : List G) :
    φ (intComb k l) = intComb k (l.map φ) := by
  induction k generalizing l with
  | nil => simp [intComb]
  | cons c k ih =>
    cases l with
    | nil => simp [intComb]
    | cons x l =>
      have := ih l
      simp only [intComb, List.zipWith_cons_cons, List.sum_cons, List.map_cons, map_add,
          map_zsmul] at this ⊢
      rw [this]

theorem mem_pPow_map (φ : G ≃+ G) (p n : ℕ) (x : G) : φ x ∈ pPow G p n ↔ x ∈ pPow G p n := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := mem_pPow.1 h
    refine mem_pPow.2 ⟨φ.symm y, ?_⟩
    apply φ.injective
    rw [map_nsmul, φ.apply_symm_apply, hy]
  · intro h
    obtain ⟨y, hy⟩ := mem_pPow.1 h
    exact mem_pPow.2 ⟨φ y, by rw [← map_nsmul, hy]⟩

end BoundedHeightsAux

/-- Automorphisms preserve heights: `l` and its image under an automorphism have the same
heights. -/
theorem sameHeights_map (φ : G ≃+ G) (l : List G) : SameHeights l (l.map φ) := by
  refine ⟨(List.length_map _).symm, fun k => ⟨?_, fun p n => ?_⟩⟩
  · rw [← BoundedHeightsAux.map_intComb, map_eq_zero_iff φ φ.injective]
  · rw [← BoundedHeightsAux.map_intComb, BoundedHeightsAux.mem_pPow_map]

end SameHeights

section Core

variable {G : Type} [AddCommGroup G]

/-- Finite heights in `M_p(G) = ℤ_p ⊗ G` of elements of `G`: `ι(g) ∈ p^n M_p(G)` iff `g ∈ p^n G`. -/
theorem scalarIota_mem_pPow_iff (p : ℕ) [Fact p.Prime] (n : ℕ) (g : G) :
    scalarIota p G g ∈ pPow (ScalarExt p G) p n ↔ g ∈ pPow G p n := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := mem_pPow.1 h
    set H : AddSubgroup G := pPow G p n with hH
    obtain ⟨e, he⟩ := exists_quotientEquiv p G H
    have hy' : y ∈ Submodule.span ℤ_[p] (Set.range (scalarIota p G)) := by
      rw [span_range_scalarIota]; trivial
    have hmem' : ∀ z ∈ Submodule.span ℤ_[p] (Set.range (scalarIota p G)),
        (p ^ n) • z ∈ Submodule.span ℤ_[p] (scalarIota p G '' (H : Set G)) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨g', rfl⟩ := hx
        rw [← map_nsmul]
        exact Submodule.subset_span ⟨_, mem_pPow.2 ⟨g', rfl⟩, rfl⟩
      | zero => simp
      | add x z _ _ hx hz => rw [smul_add]; exact add_mem hx hz
      | smul c x _ hx =>
        rw [smul_comm]
        exact Submodule.smul_mem _ c hx
    have hmem := hmem' y hy'
    have h0 : scalarIota p (G ⧸ H) (g : G ⧸ H) = 0 := by
      apply e.injective
      rw [he, map_zero, ← hy]
      exact (Submodule.Quotient.mk_eq_zero _).2 hmem
    have hbij := scalarExt_iota_bijective p (N := G ⧸ H) n (fun x => by
      obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
      rw [← QuotientAddGroup.mk_nsmul]
      exact (QuotientAddGroup.eq_zero_iff _).2 (mem_pPow.2 ⟨z, rfl⟩))
    have : (g : G ⧸ H) = 0 := hbij.1 (h0.trans (map_zero _).symm)
    exact (QuotientAddGroup.eq_zero_iff g).1 this
  · intro h
    obtain ⟨y, hy⟩ := mem_pPow.1 h
    exact mem_pPow.2 ⟨scalarIota p G y, by rw [← map_nsmul, hy]⟩

namespace BoundedHeightsAux

variable (p : ℕ) [Fact p.Prime]

theorem intComb_ofFn : ∀ {n : ℕ} (k : Fin n → ℤ) (c : Fin n → G),
    intComb (List.ofFn k) (List.ofFn c) = ∑ i, k i • c i
  | 0, k, c => by simp [intComb]
  | n + 1, k, c => by
    have ih := intComb_ofFn (fun i : Fin n => k i.succ) (fun i : Fin n => c i.succ)
    rw [List.ofFn_succ, List.ofFn_succ, Fin.sum_univ_succ, ← ih]
    simp [intComb]

/-- Same finite heights of the integer combinations gives the same level sets for `ξ ≤ ω`. -/
theorem mem_levelP_nat_iff {n : ℕ} (c : Fin n → G) (v : Fin n → ℤ_[p]) (j : ℕ) (k : Fin n → ℤ)
    (hk : ∀ i, v i - (k i : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ j}) :
    v ∈ levelP p c (j : Ordinal.{0}) ↔ ∑ i, k i • c i ∈ pPow G p j := by
  choose w hw using fun i => Ideal.mem_span_singleton'.1 (hk i)
  have hv : ∀ i, v i = (k i : ℤ_[p]) + w i * (p : ℤ_[p]) ^ j := fun i => by
    rw [hw i]; ring
  have heq : Fintype.linearCombination ℤ_[p] (fun i => scalarIota p G (c i)) v =
      scalarIota p G (∑ i, k i • c i) +
        (p ^ j) • ∑ i, w i • scalarIota p G (c i) := by
    rw [map_sum, Fintype.linearCombination_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [scalarExt_iota_zsmul, hv i, add_smul, mul_smul, ← Nat.cast_pow,
        Nat.cast_smul_eq_nsmul ℤ_[p], smul_comm]
  have hmemy : ((p ^ j) • ∑ i, w i • scalarIota p G (c i) : ScalarExt p G) ∈
      pPow (ScalarExt p G) p j :=
    mem_pPow.2 ⟨_, rfl⟩
  show Fintype.linearCombination ℤ_[p] (fun i => scalarIota p G (c i)) v ∈
      pUlm (ScalarExt p G) p (j : Ordinal.{0}) ↔ _
  rw [pUlm_natCast, heq, AddSubgroup.add_mem_cancel_right _ hmemy, scalarIota_mem_pPow_iff]

theorem levelP_eq_of_heights {n : ℕ} (c c' : Fin n → G)
    (H : ∀ (k : Fin n → ℤ) (j : ℕ), ∑ i, k i • c i ∈ pPow G p j ↔ ∑ i, k i • c' i ∈ pPow G p j) :
    ∀ ξ ≤ Ordinal.omega0.{0}, levelP p c ξ = levelP p c' ξ := by
  have hnat : ∀ j : ℕ, levelP p c (j : Ordinal.{0}) = levelP p c' (j : Ordinal.{0}) := by
    intro j
    ext v
    let k : Fin n → ℤ := fun i => (((v i).appr j : ℕ) : ℤ)
    have hk : ∀ i, v i - (k i : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ j} := fun i => by
      simpa [k] using PadicInt.appr_spec j (v i)
    rw [mem_levelP_nat_iff p c v j k hk, mem_levelP_nat_iff p c' v j k hk, H]
  intro ξ hξ
  rcases hξ.lt_or_eq with h | rfl
  · obtain ⟨j, rfl⟩ := Ordinal.lt_omega0.1 h
    exact hnat j
  · ext v
    simp only [levelP, Set.mem_ofPred_eq, pUlm_omega0, mem_pOmega]
    refine forall_congr' fun j => ?_
    have := Set.ext_iff.1 (hnat j) v
    simpa [levelP, pUlm_natCast] using this

theorem relP_eq_of_relations {n : ℕ} (c c' : Fin n → G)
    (H : ∀ k : Fin n → ℤ, ∑ i, k i • c i = 0 ↔ ∑ i, k i • c' i = 0) : relP p c = relP p c' := by
  unfold relP
  rw [ker_linearCombination_scalarIota, ker_linearCombination_scalarIota]
  congr 3
  ext k
  exact H k

/-- `p^n T_p` is divisible when `p^n T_p ⊆ D_p`. -/
theorem isDivisible_pAlphaTorsion (n : ℕ) (hn : ∀ x ∈ primary G p, p ^ n • x ∈ Dp G p) :
    IsDivisible (pAlphaTorsion G p (n : Ordinal.{0})) := by
  have heq : pAlphaTorsion G p (n : Ordinal.{0}) = Dp G p := by
    apply le_antisymm
    · rintro x ⟨hx1, hx2⟩
      rw [pUlm_natCast] at hx1
      obtain ⟨y, rfl⟩ := mem_pPow.1 hx1
      obtain ⟨k, hk⟩ := mem_primary.1 hx2
      apply hn
      refine mem_primary.2 ⟨n + k, ?_⟩
      rw [pow_add, mul_smul, smul_comm, hk]
    · intro x hx
      refine ⟨?_, divisiblePartIn_le _ hx⟩
      rw [pUlm_natCast]
      obtain ⟨y, hy, rfl⟩ := isDivisible_divisiblePartIn (primary G p) x hx (p ^ n)
        (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
      exact mem_pPow.2 ⟨y, rfl⟩
  rw [heq]
  exact isDivisible_divisiblePartIn _

end BoundedHeightsAux

namespace BoundedHeightsAux

theorem exists_addEquiv_ofFn [Countable G] {r : ℕ} {b : Fin r → G} (hb : IsRationalBasis b)
    (hbdd : ∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ x ∈ primary G p, p ^ n • x ∈ Dp G p) {m : ℕ}
    {a a' : Fin m → G}
    (h : SameHeights (List.ofFn a ++ List.ofFn b) (List.ofFn a' ++ List.ofFn b)) :
    ∃ φ : G ≃+ G, (∀ i, φ (a i) = a' i) ∧ ∀ i, φ (b i) = b i := by
  have hc : List.ofFn (Fin.append a b) = List.ofFn a ++ List.ofFn b := List.ofFn_fin_append a b
  have hc' : List.ofFn (Fin.append a' b) = List.ofFn a' ++ List.ofFn b := List.ofFn_fin_append a' b
  have hrelZ : ∀ k : Fin (m + r) → ℤ, ∑ i, k i • Fin.append a b i = 0 ↔ ∑ i,
      k i • Fin.append a' b i = 0 := by
    intro k
    have := (h.2 (List.ofFn k)).1
    rwa [← hc, ← hc', intComb_ofFn, intComb_ofFn] at this
  have hheight : ∀ (k : Fin (m + r) → ℤ) (p j : ℕ),
      ∑ i, k i • Fin.append a b i ∈ pPow G p j ↔ ∑ i, k i • Fin.append a' b i ∈ pPow G p j := by
    intro k p j
    have := (h.2 (List.ofFn k)).2 p j
    rwa [← hc, ← hc', intComb_ofFn, intComb_ofFn] at this
  have hex : ∀ (p : ℕ) [Fact p.Prime], ∃ Φ : ScalarExt p G ≃ₗ[ℤ_[p]] ScalarExt p G,
      ∀ j, Φ (scalarIota p G (Fin.append a b j)) = scalarIota p G (Fin.append a' b j) := by
    intro p _
    obtain ⟨n, hn⟩ := hbdd p (Fact.out : p.Prime)
    refine BoundedLengthAux.exists_scalarExt_equiv p hb hb (isDivisible_pAlphaTorsion p n hn)
      (Fin.append a b) (Fin.append a' b)
      (fun i => ⟨Fin.natAdd m i, by simp⟩) (fun i => ⟨Fin.natAdd m i, by simp⟩)
      (relP_eq_of_relations p _ _ hrelZ) ?_
    rw [Ordinal.natCast_add_omega0 n]
    exact levelP_eq_of_heights p _ _ (fun k j => hheight k p j)
  have hex2 : ∀ (p : ℕ) [Fact p.Prime], ∃ g : Loc p G ≃+ Loc p G,
      ∀ j, g (LocalizedModule.mk (Fin.append a b j) 1) = LocalizedModule.mk (Fin.append a' b j)
          1 := by
    intro p _
    obtain ⟨Φ, hΦ⟩ := hex p
    obtain ⟨g, hg⟩ := exists_locEquiv p hb hb Φ (fun i => by simpa using hΦ (Fin.natAdd m i))
    refine ⟨g, fun j => locEmb_injective p G ?_⟩
    rw [hg, locEmb_mk_one, locEmb_mk_one, hΦ]
  choose g hg using hex2
  obtain ⟨φ, hφb, hφloc, -⟩ :=
      exists_unique_of_loc hb hb g (fun p _ i => by simpa using hg p (Fin.natAdd m i))
  refine ⟨φ, fun i => ?_, hφb⟩
  apply eq_of_forall_loc
  intro p _
  rw [hφloc, ← Fin.append_left a b i, hg p, Fin.append_left]

end BoundedHeightsAux

/-- **The algebraic core of `thm:bounded`.** Let `G` be countable with a finite rational basis `b̄`,
and suppose that for every prime `p` some `p^n` maps `T_p` into `D_p` (`T_p/D_p` is bounded; `n`
depends on `p`). If the lists `l b̄` and `l' b̄` have the same heights, then some automorphism of
`G` maps `l` to `l'` and fixes `b̄`. -/
theorem exists_addEquiv_of_sameHeights [Countable G] {r : ℕ} {b : Fin r → G}
    (hb : IsRationalBasis b) (hbdd : ∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ x ∈ primary G p, p ^ n • x ∈
    Dp G p) {l l' : List G} (h : SameHeights (l ++ List.ofFn b) (l' ++ List.ofFn b)) :
    ∃ φ : G ≃+ G, l.map φ = l' ∧ ∀ i, φ (b i) = b i := by
  have hlen : l.length = l'.length := by
    have := h.1
    simp only [List.length_append, List.length_ofFn] at this
    omega
  obtain ⟨m, a, rfl⟩ : ∃ (m : ℕ) (a : Fin m → G), List.ofFn a = l :=
    ⟨l.length, BoundedLengthAux.exists_ofFn_eq l rfl⟩
  obtain ⟨a', rfl⟩ := BoundedLengthAux.exists_ofFn_eq l' (n := m) (by simpa using hlen.symm)
  obtain ⟨φ, hφa, hφb⟩ := BoundedHeightsAux.exists_addEquiv_ofFn hb hbdd h
  refine ⟨φ, ?_, hφb⟩
  rw [List.map_ofFn]
  congr 1
  funext i
  exact hφa i

end Core

end AbelianCC
