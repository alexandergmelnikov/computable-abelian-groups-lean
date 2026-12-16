import AbelianCC.Foundations.BackForth
import AbelianCC.Foundations.Notations
import AbelianCC.GroupStr
import AbelianCC.Algebra.ScalarExt
import AbelianCC.Algebra.ExtensionThm
import AbelianCC.Algebra.Pairs
import AbelianCC.Algebra.DiagAlgebra

/-!
# Bounded length gives automorphisms (`lem:types`, `thm:bounded-length`, `cor:bounded-length`)

Source: the paper, §3.2.3, the definitions of `Rel_p(ā)` and `L^p_ξ(ā)` before Lemma `lem:types`,
Lemma `lem:types`, Theorem `thm:bounded-length` and Corollary `cor:bounded-length`.

*`Rel_p(ā) = {c ∈ ℤ_p^m : Σ cᵢ aᵢ = 0}` and `L^p_ξ(ā) = {c ∈ ℤ_p^m : Σ cᵢ aᵢ ∈ p^ξ M_p}`, in
`M_p = M_p(G)`.*

*`lem:types`. Let `G, G'` be abelian groups, `ā ∈ G^m`, `ā' ∈ G'^m`, and suppose
`(G, ā) ∼_ξ (G', ā')`. Then for every prime `p`, `Rel_p(ā) = Rel_p(ā')` and `L^p_η(ā) = L^p_η(ā')`
for all `η ≤ ξ`.*

*`thm:bounded-length`. Let `G` be a countable abelian group of finite rank and `β` an ordinal such
that `p^β T_p(G)` is divisible for every prime `p`. If `ā, ā' ∈ G^m` and `ā ∼_{β+ω+1} ā'`, then some
automorphism of `G` maps `ā` to `ā'`.*

*`cor:bounded-length`. Let `G` be a computable abelian group of finite rank and `β` a computable
ordinal such that `p^β T_p(G) = D_p(G)` for every prime `p`. Then `G` is relatively
hyperarithmetically categorical: for every copy `B` there is an isomorphism `G → B` computable in
`D(B)^(δ)`, where `δ = 2·(β+ω+1)+2`.*

## Formalisation

* Groups are in `Type` (universe `0`), like the structures of `Foundations/`: `BFRel` takes its
  levels in `Ordinal.{0}`, and so do the heights `pUlm` of a group `G : Type`.
* `(G, ā) ∼_ξ (G', ā')` is `BFRel (groupStr G) (groupStr G') ξ (List.ofFn a) (List.ofFn a')`
  (`Foundations/BackForth.lean`; `GroupStr.lean`: the language of a group is the graph of its
  addition). In this relational language `∼_0` sees only the relations `x + y = z` and `x = y`
  between entries, not all integer relations (the paper's remark that the `∼_0`-class determines the
  integer relations is for the language with terms), while `∼_1` sees all integer relations (partial
  sums can be added to the tuple, and `0` is the `z` with `z + z = z`). So `lem:types` is stated
  with `∼_1` for `Rel_p` (`relP_eq_of_bfRel`) and with `∼_{1+ξ}` in place of `∼_ξ` for the `L^p_η`
  (`levelP_eq_of_bfRel`). For `ξ ≥ ω`, `1 + ξ = ξ` (`Ordinal.one_add_of_omega0_le`), so the levels
  used in `thm:bounded-length` and `cor:bounded-length` are exactly the paper's.
* `Rel_p(ā)` (`relP`) and `L^p_η(ā)` (`levelP`) live in `M_p(G) = ScalarExt p G`
  (`Algebra/ScalarExt.lean`), through `Fintype.linearCombination`; `ā` is a tuple `Fin m → G`.
* "`p^β T_p(G)` is divisible" is `IsDivisible (pAlphaTorsion G p β)`, where
  `pAlphaTorsion G p β = p^β G ∩ T_p(G)` is `p^β T_p(G)` (`pAlphaTorsion_eq_map`). In
  `cor:bounded-length` the hypothesis `p^β T_p(G) = D_p(G)` is literal
  (`pAlphaTorsion G p (ordO a) = Dp G p`), with `β = ordO a` for a notation `a ∈ O` ("`β` is a
  computable ordinal").
* `thm:bounded-length` has a core, `exists_addEquiv_of_bfRel`: a tuple `ā` followed by a rational
  basis `b̄`, and a tuple `ā'b̄'` with `ā b̄ ∼_{β+ω} ā' b̄'`, are related by an automorphism. The
  theorem itself, `exists_isAut_of_bfRel`, is stated for the structure `(G, c̄)` =
  `withConsts (groupStr G) cs` with any list `cs` of constants (`cs = []` for `G` itself, the
  convention of `GroupStr.lean`), in the form that `bfcat` and `isRelCatAt_of_bf` take as
  hypothesis; the paper's proof of `thm:main` applies the theorem to tuples `c̄ ā`, which is this
  statement. Finite rank is a rational basis `b : Fin r → G`.
* `cor:bounded-length` (`isRelCatAt_of_bounded`) is stated for `(G, c̄)` with any `cs` as well:
  relative `Δ⁰`-categoricity at a notation `c` with `ordO c = 2·(β+ω+1)+2` (`IsRelCatAt`,
  `Foundations/Structures.lean`: for every copy `e`, an isomorphism computable in `D(e)^(c)`).

## Proof hints

`relP_eq_of_bfRel`: reduce to level `1` (`BFRel.mono`; `1 = Order.succ 0`, `bfRel_succ_iff`,
`bfRel_zero_iff`). For an integer relation `Σ kᵢ aᵢ = 0`, extend `ā` by a list of partial sums of
the positive and of the negative part and by `0` (`0 + 0 = 0`), so that the relation is a statement
about `x + y = z` and `x = y` among entries; the matching extension of `ā'` (from `∼_1`) satisfies
the same atomic facts (`AtomEq`), hence the same relation; symmetric. Then
`ker_linearCombination_scalarIota` (flatness): `Rel_p` is the `ℤ_p`-span of the integer relations.

`levelP_eq_of_bfRel`: the paper's induction on the level, with the tuples universally quantified;
prove `∀ ξ m ā ā', ā ∼_{1+ξ} ā' → L^p_ξ(ā) = L^p_ξ(ā')` and get `η ≤ ξ` from `BFRel.mono`. `L^p_0`
is everything (`pUlm_zero`). Successor (`1 + (ξ+1) = (1+ξ)+1`): if
`Σ cᵢ ι(aᵢ) ∈ p^{ξ+1} M = p·p^ξ M` (`pUlm_add_one`), write it as `p • y` with `y ∈ p^ξ M`, and
`y = Σ wⱼ ι(dⱼ)` for a tuple `d̄` of `G` (`span_range_scalarIota`); then `w ∈ L^p_ξ(d̄)` and
`(c, −p w) ∈ Rel_p(ā d̄)`; choose `d̄'` with `ā d̄ ∼_{1+ξ} ā' d̄'` (`bfRel_succ_iff`), and use the
induction hypothesis for `ā d̄`, `ā' d̄'` together with `relP_eq_of_bfRel` (`1 ≤ 1 + ξ`); the levels
of `d̄` are those of `ā d̄` at vectors vanishing on the first `m` coordinates. Limit `ξ`:
`1 + ξ = ξ`, `pUlm_of_isSuccLimit`, and the induction hypothesis at every `η < ξ`. Tuples:
`List.ofFn (Fin.append a d) = List.ofFn a ++ List.ofFn d`.

`exists_addEquiv_of_bfRel` (the paper's proof). `b'` satisfies the integer relations of `b` (as in
`relP_eq_of_bfRel`), so it is independent; it is a rational basis because `G` has rank `r`
(`rank_eq_of_isRationalBasis`;
`b'` together with any `x` is dependent, by `LinearIndependent.cardinal_le_rank`). Fix `p`,
`M = ScalarExt p G`; let `S`, `S'` be the spans of `ι(ā b̄)`, `ι(ā' b̄')`. Equal `Rel_p` gives
`φ_p : S ≃ S'` with `Σ cᵢ xᵢ ↦ Σ cᵢ x'ᵢ` (`exists_equiv_of_ker_eq`, `Algebra/ExtensionThm.lean`).
Equal `L^p_η` for `η ≤ β+ω` (`levelP_eq_of_bfRel` with `ξ = β + ω`) makes `φ_p` height-preserving,
because `p^ζ M = p^{β+ω} M` for `ζ ≥ β+ω`: `p^β T(M)` is divisible (transport `hβ` along
`exists_primaryEquiv`, `T_p(G) ≅ T(M)` via `ι`) and `pUlm_eq_pInfty_of_le`
(`Algebra/PadicModules.lean`).
`M/S`, `M/S'` are torsion (`isTorsion_quotient`), `M` is countably generated
(`exists_countable_span_eq_top`), and `SameUlmInvariants p M M` is trivial;
`exists_extend_linearEquiv` (`thm:ext`) extends `φ_p` to `Φ : M ≃ M`.
`exists_locEquiv` (`lem:scalar` (d)) gives `g_p : G_(p) ≃ G_(p)` with
`locEmb (g_p y) = Φ (locEmb y)`, so `g_p(b_i/1) = b'_i/1` (`locEmb_mk_one`, `locEmb_injective`);
`exists_unique_of_loc` (`lem:locglob`) gives `φ : G ≃+ G` with `φ(b_i) = b'_i` compatible with all
`g_p`, and `eq_of_forall_loc` gives `φ(a_i) = a'_i`.

`exists_isAut_of_bfRel`: `β + ω + 1 = Order.succ (β + ω)`; by `bfRel_succ_iff`, extend `l` by
`cs ++ List.ofFn b`, getting `d` with `l ++ cs ++ b̄ ∼_{β+ω} l' ++ d` in
`withConsts (groupStr G) cs`. The unary relations of the constants (`mem_withConsts_odd`) force
`d = cs ++ b̄'` with `b̄'` of length `r`. `BFRel` for `withConsts S cs` implies `BFRel` for `S` on
the same lists (by induction on the level: `AtomEq` for the expansion implies `AtomEq` for the
reduct, `mem_withConsts_even`). Apply `exists_addEquiv_of_bfRel` with `ā = l ++ cs`; the
automorphism fixes `cs` (`isAut_withConsts_iff`, `isAut_groupStr_iff`).

`isRelCatAt_of_bounded`: `D_p` is divisible (`isDivisible_divisiblePartIn`); `G` is countable (a
copy `ℕ ≃ G` from `hG`); a notation for `β + ω + 1` is `2 ^ w` with `w` from
`exists_notation_add_omega` (`InO.succ`, `ordO_two_pow`);
then `isRelCatAt_of_bf` with `exists_isAut_of_bfRel`.
-/

namespace AbelianCC

open Foundations

universe u

section Types

variable (p : ℕ) [Fact p.Prime] {G : Type u} [AddCommGroup G] {m : ℕ}

/-- `Rel_p(ā)`: the coefficient vectors `c ∈ ℤ_p^m` with `Σ cᵢ ι(aᵢ) = 0` in `M_p(G)`. -/
noncomputable def relP (a : Fin m → G) : Submodule ℤ_[p] (Fin m → ℤ_[p]) :=
  LinearMap.ker (Fintype.linearCombination ℤ_[p] (fun i => scalarIota p G (a i)))

/-- `L^p_η(ā)`: the coefficient vectors `c ∈ ℤ_p^m` with `Σ cᵢ ι(aᵢ) ∈ p^η M_p(G)`. -/
def levelP (a : Fin m → G) (η : Ordinal.{u}) : Set (Fin m → ℤ_[p]) :=
  {c | Fintype.linearCombination ℤ_[p] (fun i => scalarIota p G (a i)) c ∈ pUlm (ScalarExt p G) p η}

end Types

namespace BoundedLengthAux

section AtomFacts

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

theorem exists_mem_groupStr_iff (L : List G) {i j k : ℕ} (hi : i < L.length) (hj : j < L.length)
    (hk : k < L.length) :
    (∃ xs ∈ groupStr G 0, [i, j, k].map (fun j => L[j]?) = xs.map some) ↔
      L.getD i 0 + L.getD j 0 = L.getD k 0 := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk]
  constructor
  · rintro ⟨xs, ⟨a, b, rfl⟩, h⟩
    simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
        List.getElem?_eq_getElem hk] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [h1, h2, h3]
  · intro h
    refine ⟨[L[i], L[j], L[i] + L[j]], ⟨_, _, rfl⟩, ?_⟩
    simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hk, h]

theorem atomEq_add_iff {L : List G} {L' : List G'} (h : AtomEq (groupStr G) (groupStr G') L L')
    {i j k : ℕ} (hi : i < L.length) (hj : j < L.length) (hk : k < L.length) :
    L.getD i 0 + L.getD j 0 = L.getD k 0 ↔ L'.getD i 0 + L'.getD j 0 = L'.getD k 0 := by
  have hl := h.1
  rw [← exists_mem_groupStr_iff L hi hj hk, ← exists_mem_groupStr_iff L' (hl ▸ hi) (hl ▸ hj)
      (hl ▸ hk)]
  exact h.2.2 0 [i, j, k]

theorem atomEq_eq_iff {L : List G} {L' : List G'} (h : AtomEq (groupStr G) (groupStr G') L L')
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) :
    L.getD i 0 = L.getD j 0 ↔ L'.getD i 0 = L'.getD j 0 := by
  have hl := h.1
  have := h.2.1 i j
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (hl ▸ hi),
    List.getElem?_eq_getElem (hl ▸ hj)] at this
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (hl ▸ hi),
    List.getD_eq_getElem _ _ (hl ▸ hj)]
  simpa using this

end AtomFacts

section Word

variable {H : Type} [AddCommGroup H]

/-- The value of the `j`-th entry of the base tuple `ā, -ā`. -/
def baseVal {m : ℕ} (u : Fin m → H) (j : ℕ) : H :=
  if h : j < m then u ⟨j, h⟩ else if h : j < 2 * m then -u ⟨j - m, by omega⟩ else 0

/-- The word of letters (positions in `ā, -ā`) spelling the relation `k`. -/
def relWord {m : ℕ} (k : Fin m → ℤ) : List ℕ :=
  (List.finRange m).flatMap fun i =>
    List.replicate (k i).natAbs (if 0 ≤ k i then i.val else m + i.val)

theorem relWord_lt {m : ℕ} (k : Fin m → ℤ) : ∀ j ∈ relWord k, j < 2 * m := by
  intro j hj
  simp only [relWord, List.mem_flatMap, List.mem_replicate] at hj
  obtain ⟨i, -, -, rfl⟩ := hj
  have := i.2
  split_ifs <;> omega

theorem sum_relWord {m : ℕ} (u : Fin m → H) (k : Fin m → ℤ) :
    ((relWord k).map (baseVal u)).sum = ∑ i, k i • u i := by
  rw [relWord, List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map, List.map_map,
      Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, List.map_replicate, List.sum_replicate]
  by_cases hk : 0 ≤ k i
  · have : baseVal u i = u i := by simp [baseVal, i.2]
    simp only [hk, ↓reduceIte, this]
    have e : ((k i).natAbs : ℤ) = k i := Int.natAbs_of_nonneg hk
    rw [← natCast_zsmul, e]
  · have : baseVal u (m + i) = -u i := by
      have h1 : ¬ (m + (i : ℕ) < m) := by omega
      have h2 : m + (i : ℕ) < 2 * m := by have := i.2; omega
      simp [baseVal, h1, h2]
    simp only [hk, ↓reduceIte, this]
    have e : -((k i).natAbs : ℤ) = k i := by omega
    rw [smul_neg, ← natCast_zsmul, ← neg_smul, e]

end Word

section Transfer

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- The extended tuple `ā, -ā, (partial sums of the word)`. -/
def extVal {m : ℕ} (u : Fin m → G) (k : Fin m → ℤ) (j : ℕ) : G :=
  if j < 2 * m then baseVal u j else (((relWord k).take (j - 2 * m)).map (baseVal u)).sum

theorem exists_int_rel_transfer {m : ℕ} {a : Fin m → G} {a' : Fin m → G'}
    (h : BFRel (groupStr G) (groupStr G') 1 (List.ofFn a) (List.ofFn a')) (k : Fin m → ℤ)
    (hk : ∑ i, k i • a i = 0) : ∑ i, k i • a' i = 0 := by
  obtain ⟨w, hw⟩ : ∃ w, relWord k = w := ⟨_, rfl⟩
  let c : List G := (List.range (m + w.length + 1)).map fun t => extVal a k (m + t)
  have h1 : BFRel (groupStr G) (groupStr G') (Order.succ 0) (List.ofFn a) (List.ofFn a') := by
    rwa [Order.succ_eq_add_one, zero_add]
  obtain ⟨d, hd⟩ := ((bfRel_succ_iff _ _ _ _ _).1 h1).2.1 c
  have hat := (bfRel_zero_iff _ _ _ _).1 hd
  set L := List.ofFn a ++ c with hLdef
  set L' := List.ofFn a' ++ d with hL'def
  have hLlen : L.length = 2 * m + w.length + 1 := by simp [L, c]; omega
  have hL : ∀ j, j < 2 * m + w.length + 1 → L.getD j 0 = extVal a k j := by
    intro j hj
    rw [List.getD_eq_getElem?_getD]
    by_cases hjm : j < m
    · rw [hLdef, List.getElem?_append_left (by simpa using hjm), List.getElem?_ofFn]
      simp [hjm, extVal, baseVal, show j < 2 * m by omega]
    · rw [hLdef, List.getElem?_append_right (by simpa using hjm)]
      simp only [c, List.length_ofFn, List.getElem?_map,
          List.getElem?_range (show j - m < m + w.length + 1 by omega)]
      simp only [Option.map_some, Option.getD_some]
      congr 1
      omega
  have hL'a : ∀ j (hj : j < m), L'.getD j 0 = a' ⟨j, hj⟩ := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, hL'def, List.getElem?_append_left (by simpa using hj),
        List.getElem?_ofFn]
    simp [hj]
  set y : ℕ → G' := fun j => L'.getD j 0 with hy
  have hlen' : L'.length = L.length := hat.1.symm
  have hN : ∀ j, j < 2 * m + w.length + 1 → j < L.length := fun j hj => by omega
  have hadd : ∀ x1 x2 x3, x1 < 2 * m + w.length + 1 → x2 < 2 * m + w.length + 1 → x3 < 2 * m +
      w.length + 1 →
      extVal a k x1 + extVal a k x2 = extVal a k x3 → y x1 + y x2 = y x3 := by
    intro x1 x2 x3 h1 h2 h3 h
    exact (atomEq_add_iff hat (hN x1 h1) (hN x2 h2) (hN x3 h3)).1
        (by rw [hL x1 h1, hL x2 h2, hL x3 h3]; exact h)
  have heq : ∀ x1 x2, x1 < 2 * m + w.length + 1 → x2 < 2 * m + w.length + 1 →
      extVal a k x1 = extVal a k x2 → y x1 = y x2 := by
    intro x1 x2 h1 h2 h
    exact (atomEq_eq_iff hat (hN x1 h1) (hN x2 h2)).1 (by rw [hL x1 h1, hL x2 h2]; exact h)
  have E0 : extVal a k (2 * m) = 0 := by simp [extVal]
  have Y0 : y (2 * m) = 0 := by
    have := hadd (2 * m) (2 * m) (2 * m) (by omega) (by omega) (by omega) (by rw [E0, add_zero])
    simpa using this
  have Y1 : ∀ j, j < 2 * m → y j = baseVal a' j := by
    intro j hj
    by_cases hjm : j < m
    · rw [hy]; simp only [hL'a j hjm, baseVal, hjm, dite_true]
    · obtain ⟨i, rfl⟩ : ∃ i, j = m + i := ⟨j - m, by omega⟩
      have him : i < m := by omega
      have E1 : extVal a k i + extVal a k (m + i) = extVal a k (2 * m) := by
        have h1 : ¬ (m + i < m) := by omega
        simp [extVal, baseVal, him, h1, show i < 2 * m by omega, hj, show m + i - m = i by omega]
      have := hadd i (m + i) (2 * m) (by omega) (by omega) (by omega) E1
      rw [Y0, hy] at this
      simp only [hL'a i him] at this
      have h1 : ¬ (m + i < m) := by omega
      simp only [baseVal, h1, hj, dite_true, dite_false, show m + i - m = i by omega]
      exact eq_neg_of_add_eq_zero_right this
  have hwlt : ∀ t (ht : t < w.length), w[t] < 2 * m := fun t ht =>
      relWord_lt k _ (hw ▸ List.getElem_mem ht)
  have Y2 : ∀ t, t ≤ w.length → y (2 * m + t) = ((w.take t).map (baseVal a')).sum := by
    intro t
    induction t with
    | zero => intro _; simpa using Y0
    | succ t ih =>
      intro ht
      have ht' : t < w.length := by omega
      have E2 : extVal a k (2 * m + t) + extVal a k w[t] = extVal a k (2 * m + (t + 1)) := by
        have h1 : ¬ (2 * m + t < 2 * m) := by omega
        have h2 : ¬ (2 * m + (t + 1) < 2 * m) := by omega
        simp only [extVal, hw, h1, h2, ite_false, hwlt t ht', ite_true, show 2 * m + t - 2 * m =
            t by omega,
          show 2 * m + (t + 1) - 2 * m = t + 1 by omega, List.take_succ_eq_append_getElem ht',
          List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, add_zero]
      have := hadd (2 * m + t) w[t] (2 * m + (t + 1)) (by omega) (by have := hwlt t ht'; omega)
          (by omega) E2
      rw [show y (2 * m + t) = _ from ih (by omega), Y1 _ (hwlt t ht')] at this
      rw [← this]
      rw [List.take_succ_eq_append_getElem ht']
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero]
  have hs := sum_relWord a k
  have hs' := sum_relWord a' k
  rw [hw] at hs hs'
  have E3 : extVal a k (2 * m + w.length) = extVal a k (2 * m) := by
    rw [E0]
    by_cases h0 : w.length = 0
    · simp only [extVal, h0, add_zero, lt_irrefl, ite_false]
      simp [hw]
    · have h1 : ¬ (2 * m + w.length < 2 * m) := by omega
      simp only [extVal, hw, h1, ite_false, show 2 * m + w.length - 2 * m = w.length by omega,
          List.take_length,
        hs, hk]
  have := heq _ _ (by omega) (by omega) E3
  rw [Y0, Y2 _ le_rfl, List.take_length] at this
  rw [← hs']
  exact this

end Transfer

end BoundedLengthAux

section BoundedLength

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- `lem:types`, the relation modules: `∼_γ` with `γ ≥ 1` gives `Rel_p(ā) = Rel_p(ā')` for every
prime `p` (in the relational language of `groupStr`, the integer relations are seen at level
`1`). -/
theorem relP_eq_of_bfRel (p : ℕ) [Fact p.Prime] {m : ℕ} {a : Fin m → G} {a' : Fin m → G'}
    {γ : Ordinal.{0}} (hγ : 1 ≤ γ)
    (h : BFRel (groupStr G) (groupStr G') γ (List.ofFn a) (List.ofFn a')) : relP p a =
    relP p a' := by
  have h1 : BFRel (groupStr G) (groupStr G') 1 (List.ofFn a) (List.ofFn a') := h.mono hγ
  have hset : {k : Fin m → ℤ | ∑ i, k i • a i = 0} = {k : Fin m → ℤ | ∑ i, k i • a' i = 0} :=
    Set.ext fun k => ⟨BoundedLengthAux.exists_int_rel_transfer h1 k,
        BoundedLengthAux.exists_int_rel_transfer h1.symm k⟩
  unfold relP
  rw [ker_linearCombination_scalarIota, ker_linearCombination_scalarIota, hset]

namespace BoundedLengthAux

section Level

variable (p : ℕ) [Fact p.Prime] {G : Type} [AddCommGroup G]

/-- Every element of `M_p(G)` is a finite combination of the `ι d_j`. -/
theorem exists_fin_repr (y : ScalarExt p G) :
    ∃ (n : ℕ) (w : Fin n → ℤ_[p]) (d : Fin n → G), y = ∑ j, w j • scalarIota p G (d j) := by
  induction y using TensorProduct.inductionOn with
  | tmul c g =>
    refine ⟨1, fun _ => c, fun _ => g, ?_⟩
    simp [scalarIota_apply, TensorProduct.smul_tmul']
  | add y z hy hz =>
    obtain ⟨n₁, w₁, d₁, rfl⟩ := hy
    obtain ⟨n₂, w₂, d₂, rfl⟩ := hz
    refine ⟨n₁ + n₂, Fin.append w₁ w₂, Fin.append d₁ d₂, ?_⟩
    rw [Fin.sum_univ_add]
    simp

/-- The linear combination along `Fin.append`. -/
theorem lc_append {m n : ℕ} (a : Fin m → G) (d : Fin n → G) (c : Fin m → ℤ_[p])
    (v : Fin n → ℤ_[p]) : Fintype.linearCombination ℤ_[p]
    (fun i => scalarIota p G (Fin.append a d i)) (Fin.append c v) =
      Fintype.linearCombination ℤ_[p] (fun i => scalarIota p G (a i)) c +
        Fintype.linearCombination ℤ_[p] (fun i => scalarIota p G (d i)) v := by
  simp only [Fintype.linearCombination_apply]
  rw [Fin.sum_univ_add]
  simp

theorem lc_neg_mul {n : ℕ} (d : Fin n → G) (w : Fin n → ℤ_[p]) :
    Fintype.linearCombination ℤ_[p] (fun i => scalarIota p G (d i))
    (fun j => -((p : ℤ_[p]) * w j)) =
      -(p • Fintype.linearCombination ℤ_[p] (fun i => scalarIota p G (d i)) w) := by
  simp [Fintype.linearCombination_apply, neg_smul, mul_smul, Finset.smul_sum,
      Nat.cast_smul_eq_nsmul]

theorem exists_ofFn_eq {n : ℕ} {B : Type} (d : List B) (h : d.length = n) :
    ∃ f : Fin n → B, List.ofFn f = d := by
  subst h
  exact ⟨d.get, List.ofFn_get d⟩

end Level

section LevelSub

variable (p : ℕ) [Fact p.Prime] {G G' : Type} [AddCommGroup G] [AddCommGroup G']

theorem levelP_subset (ξ : Ordinal.{0}) :
    ∀ {m : ℕ} (a : Fin m → G) (a' : Fin m → G'),
      BFRel (groupStr G) (groupStr G') (1 + ξ) (List.ofFn a) (List.ofFn a') → levelP p a ξ ⊆
      levelP p a' ξ := by
  induction ξ using WellFoundedLT.induction with
  | _ ξ ih =>
  intro m a a' h c hc
  simp only [levelP, Set.mem_ofPred_eq] at hc ⊢
  rcases Ordinal.zero_or_succ_or_isSuccLimit ξ with rfl | ⟨ζ, rfl⟩ | hlim
  · rw [pUlm_zero]; trivial
  · have h' : BFRel (groupStr G) (groupStr G') (Order.succ (1 + ζ)) (List.ofFn a)
      (List.ofFn a') := by
      rwa [Order.succ_eq_add_one, ← add_assoc, ← Order.succ_eq_add_one] at h
    rw [pUlm_succ] at hc ⊢
    obtain ⟨y, hy, hpy⟩ := mem_pMul.1 hc
    obtain ⟨n, w, d, rfl⟩ := exists_fin_repr p y
    obtain ⟨d', hd'⟩ := ((bfRel_succ_iff _ _ _ _ _).1 h').2.1 (List.ofFn d)
    have hlen := hd'.atomEq.1
    obtain ⟨dd, rfl⟩ := exists_ofFn_eq d' (by simpa using hlen.symm)
    rw [← List.ofFn_fin_append, ← List.ofFn_fin_append] at hd'
    have hrel := relP_eq_of_bfRel p (m := m + n) (a := Fin.append a d) (a' := Fin.append a' dd)
      (le_add_of_le_left (by simp)) hd'
    have hv1 : Fin.append c (fun j => -((p : ℤ_[p]) * w j)) ∈ relP p (Fin.append a d) := by
      rw [relP, LinearMap.mem_ker, lc_append, lc_neg_mul]
      simp only [Fintype.linearCombination_apply] at hpy ⊢
      rw [← hpy]
      simp
    have hv2 : Fintype.linearCombination ℤ_[p] (fun i => scalarIota p G (Fin.append a d i))
        (Fin.append (0 : Fin m → ℤ_[p]) w) ∈ pUlm (ScalarExt p G) p ζ := by
      rw [lc_append, map_zero, zero_add]
      simpa [Fintype.linearCombination_apply] using hy
    have hv2' := ih ζ (Order.lt_succ ζ) (Fin.append a d) (Fin.append a' dd) hd' hv2
    simp only [levelP, Set.mem_ofPred_eq, lc_append, map_zero, zero_add] at hv2'
    rw [hrel] at hv1
    rw [relP, LinearMap.mem_ker, lc_append, lc_neg_mul] at hv1
    refine mem_pMul.2 ⟨_, hv2', ?_⟩
    rw [eq_neg_of_add_eq_zero_left hv1, neg_neg]
  · rw [pUlm_of_isSuccLimit _ p hlim] at hc ⊢
    rw [AddSubgroup.mem_iInf] at hc ⊢
    intro β
    have hcβ := AddSubgroup.mem_iInf.1 (hc β)
    rw [AddSubgroup.mem_iInf]
    intro hβ
    exact ih β hβ a a' (h.mono (add_le_add_right hβ.le 1)) (hcβ hβ)

end LevelSub

end BoundedLengthAux

/-- `lem:types`, the height sets: `∼_{1+ξ}` gives `L^p_η(ā) = L^p_η(ā')` for every prime `p` and
every `η ≤ ξ`. -/
theorem levelP_eq_of_bfRel (p : ℕ) [Fact p.Prime] {m : ℕ} {a : Fin m → G} {a' : Fin m → G'}
    (ξ : Ordinal.{0}) (h : BFRel (groupStr G) (groupStr G') (1 + ξ) (List.ofFn a) (List.ofFn a'))
    {η : Ordinal.{0}} (hη : η ≤ ξ) : levelP p a η = levelP p a' η := by
  have h' : BFRel (groupStr G) (groupStr G') (1 + η) (List.ofFn a) (List.ofFn a') :=
    h.mono (add_le_add_right hη 1)
  exact Set.Subset.antisymm (BoundedLengthAux.levelP_subset p η a a' h')
    (BoundedLengthAux.levelP_subset p η a' a h'.symm)

namespace BoundedLengthAux

section Transport

theorem isDivisible_map {A B : Type} [AddCommGroup A] [AddCommGroup B] {H : AddSubgroup A}
    (f : A →+ B) (hH : IsDivisible H) : IsDivisible (H.map f) := by
  rintro _ ⟨x, hx, rfl⟩ n hn
  obtain ⟨y, hy, hyx⟩ := hH x hx n hn
  exact ⟨f y, ⟨y, hy, rfl⟩, by rw [← map_nsmul, hyx]⟩

theorem isDivisible_of_map_subtype {A : Type} [AddCommGroup A] {K : AddSubgroup A}
    {H : AddSubgroup K} (hH : IsDivisible (H.map K.subtype)) : IsDivisible H := by
  intro x hx n hn
  obtain ⟨_, ⟨y, hy, rfl⟩, hyx⟩ := hH (x : A) ⟨x, hx, rfl⟩ n hn
  exact ⟨y, hy, Subtype.ext (by simpa using hyx)⟩

theorem pUlm_map_equiv {A B : Type} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) (p : ℕ)
    (ξ : Ordinal.{0}) : (pUlm A p ξ).map e.toAddMonoidHom = pUlm B p ξ := by
  apply le_antisymm (map_pUlm_le e.toAddMonoidHom p ξ)
  intro y hy
  refine ⟨e.symm y, map_pUlm_le e.symm.toAddMonoidHom p ξ ⟨y, hy, rfl⟩, by simp⟩

theorem isDivisible_pUlm_torsion (p : ℕ) [Fact p.Prime] {G : Type} [AddCommGroup G]
    {β : Ordinal.{0}} (hβ : IsDivisible (pAlphaTorsion G p β)) :
    IsDivisible (pUlm (torsion (ScalarExt p G)) p β) := by
  obtain ⟨e, -⟩ := exists_primaryEquiv p G
  rw [← pUlm_map_equiv e p β]
  apply isDivisible_map
  apply isDivisible_of_map_subtype
  rw [← pAlphaTorsion_eq_map]
  exact hβ

end Transport

section Basis

variable {G : Type} [AddCommGroup G]

theorem isRationalBasis_of_linearIndependent {r : ℕ} {b b' : Fin r → G} (hb : IsRationalBasis b)
    (hli : LinearIndependent ℤ b') : IsRationalBasis b' := by
  refine ⟨hli, fun x => ?_⟩
  by_contra hcon
  push Not at hcon
  let v : Option (Fin r) → G := fun o => o.elim x b'
  have hv : LinearIndependent ℤ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_option] at hg
    simp only [v, Option.elim_none, Option.elim_some] at hg
    have h0 : g none = 0 := by
      by_contra hne
      refine hcon (g none).natAbs (by omega) ?_
      have hz : g none • x ∈ AddSubgroup.closure (Set.range b') := by
        have : g none • x = -∑ i, g (some i) • b' i := eq_neg_of_add_eq_zero_left hg
        rw [this]
        exact neg_mem
            (sum_mem fun i _ => zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i)) _)
      rw [← natCast_zsmul]
      rcases Int.natAbs_eq (g none) with h | h
      · rw [← h]; exact hz
      · have e : -(g none) = ((g none).natAbs : ℤ) := by omega
        rw [← e, neg_smul]
        exact neg_mem hz
    rw [h0, zero_smul, zero_add] at hg
    have := Fintype.linearIndependent_iff.1 hli (fun i => g (some i)) hg
    intro o
    cases o with
    | none => exact h0
    | some i => exact this i
  have h1 := hv.cardinal_le_rank
  rw [show Module.rank ℤ G = rank G from rfl, rank_eq_of_isRationalBasis hb] at h1
  simp at h1

end Basis

section PerPrime

variable (p : ℕ) [Fact p.Prime] {G : Type} [AddCommGroup G]

theorem exists_scalarExt_equiv [Countable G] {r : ℕ} {b b' : Fin r → G} (hb : IsRationalBasis b)
    (hb' : IsRationalBasis b') {β : Ordinal.{0}} (hβ : IsDivisible (pAlphaTorsion G p β)) {n : ℕ}
    (c c' : Fin n → G) (hbc : ∀ i, ∃ j, c j = b i) (hbc' : ∀ i, ∃ j, c' j = b' i)
    (hrel : relP p c = relP p c') (hlev : ∀ ξ ≤ β + Ordinal.omega0, levelP p c ξ = levelP p c' ξ) :
    ∃ Φ : ScalarExt p G ≃ₗ[ℤ_[p]] ScalarExt p G,
      ∀ j, Φ (scalarIota p G (c j)) = scalarIota p G (c' j) := by
  let f := Fintype.linearCombination ℤ_[p] (fun i => scalarIota p G (c i))
  let f' := Fintype.linearCombination ℤ_[p] (fun i => scalarIota p G (c' i))
  have hker : LinearMap.ker f = LinearMap.ker f' := hrel
  obtain ⟨e, he⟩ := exists_equiv_of_ker_eq f f' hker (LinearMap.range f) (LinearMap.range f') rfl
      rfl
  have hsingle : ∀ j, scalarIota p G (c j) = f (Pi.single j 1) := fun j => by simp [f]
  have hsingle' : ∀ j, scalarIota p G (c' j) = f' (Pi.single j 1) := fun j => by simp [f']
  have hSb : ∀ i, scalarIota p G (b i) ∈ LinearMap.range f := fun i => by
    obtain ⟨j, hj⟩ := hbc i
    exact ⟨Pi.single j 1, by rw [← hsingle, hj]⟩
  have hSb' : ∀ i, scalarIota p G (b' i) ∈ LinearMap.range f' := fun i => by
    obtain ⟨j, hj⟩ := hbc' i
    exact ⟨Pi.single j 1, by rw [← hsingle', hj]⟩
  have hFG : (LinearMap.range f).FG := by
    simp only [f, Fintype.range_linearCombination]
    exact Submodule.fg_span (Set.finite_range _)
  have hFG' : (LinearMap.range f').FG := by
    simp only [f', Fintype.range_linearCombination]
    exact Submodule.fg_span (Set.finite_range _)
  have hdiv := isDivisible_pUlm_torsion p hβ
  have hheight : IsHeightPreserving e := by
    intro s ξ
    obtain ⟨y, hy⟩ := s
    obtain ⟨x, rfl⟩ := hy
    have hex := he x ⟨x, rfl⟩
    have key : ∀ ξ ≤ β + Ordinal.omega0,
        (f x ∈ pUlm (ScalarExt p G) p ξ ↔ f' x ∈ pUlm (ScalarExt p G) p ξ) :=
      fun ξ hξ => Set.ext_iff.1 (hlev ξ hξ) x
    show f x ∈ pUlm _ p ξ ↔ ((e ⟨f x, ⟨x, rfl⟩⟩ : LinearMap.range f') : ScalarExt p G) ∈ pUlm _ p ξ
    rw [hex]
    rcases le_total ξ (β + Ordinal.omega0) with hξ | hξ
    · exact key ξ hξ
    · rw [pUlm_eq_pInfty_of_le _ p hdiv hξ,
        ← pUlm_eq_pInfty_of_le _ p hdiv (le_refl (β + Ordinal.omega0))]
      exact key _ le_rfl
  obtain ⟨Φ, hΦ⟩ := exists_extend_linearEquiv (p := p) (M := ScalarExt p G) (M' := ScalarExt p G)
    ⟨fun _ => rfl, rfl⟩ (exists_countable_span_eq_top p G) (exists_countable_span_eq_top p G) hFG
        hFG'
    (isTorsion_quotient p hb hSb) (isTorsion_quotient p hb' hSb') e hheight
  refine ⟨Φ, fun j => ?_⟩
  have h1 := hΦ ⟨f (Pi.single j 1), ⟨_, rfl⟩⟩
  rw [hsingle, hsingle']
  refine h1.trans ?_
  exact he (Pi.single j 1) ⟨_, rfl⟩

end PerPrime

end BoundedLengthAux

/-- `thm:bounded-length`, core: if `p^β T_p(G)` is divisible for every prime `p`, `b̄` is a rational
basis and `ā b̄ ∼_{β+ω} ā' b̄'`, then an automorphism of `G` maps `ā` to `ā'` (and `b̄` to
`b̄'`). -/
theorem exists_addEquiv_of_bfRel [Countable G] {r : ℕ} {b b' : Fin r → G} (hb : IsRationalBasis b)
    {β : Ordinal.{0}} (hβ : ∀ (p : ℕ) [Fact p.Prime], IsDivisible (pAlphaTorsion G p β)) {m : ℕ}
    {a a' : Fin m → G}
    (h : BFRel (groupStr G) (groupStr G) (β + Ordinal.omega0) (List.ofFn a ++ List.ofFn b)
      (List.ofFn a' ++ List.ofFn b')) :
    ∃ φ : G ≃+ G, (∀ i, φ (a i) = a' i) ∧ ∀ i, φ (b i) = b' i := by
  have hc : BFRel (groupStr G) (groupStr G) (β + Ordinal.omega0) (List.ofFn (Fin.append a b))
      (List.ofFn (Fin.append a' b')) := by
    rwa [List.ofFn_fin_append, List.ofFn_fin_append]
  have hω : (1 : Ordinal.{0}) ≤ β + Ordinal.omega0 :=
    (Order.one_le_iff_pos.2 Ordinal.omega0_pos).trans (CanonicallyOrderedAdd.le_add_self _ _)
  have h1 := hc.mono hω
  have hli' : LinearIndependent ℤ b' := by
    rw [Fintype.linearIndependent_iff]
    intro k hk
    have := BoundedLengthAux.exists_int_rel_transfer h1.symm (Fin.append (0 : Fin m → ℤ) k) (by
      rw [Fin.sum_univ_add]; simpa using hk)
    refine Fintype.linearIndependent_iff.1 hb.1 k ?_
    rw [Fin.sum_univ_add] at this
    simpa using this
  have hb' := BoundedLengthAux.isRationalBasis_of_linearIndependent hb hli'
  have hωeq : (1 : Ordinal.{0}) + (β + Ordinal.omega0) = β + Ordinal.omega0 :=
    Ordinal.one_add_of_omega0_le (CanonicallyOrderedAdd.le_add_self _ _)
  have hc1 : BFRel (groupStr G) (groupStr G) (1 + (β + Ordinal.omega0)) (List.ofFn (Fin.append a b))
      (List.ofFn (Fin.append a' b')) := by rwa [hωeq]
  have hex : ∀ (p : ℕ) [Fact p.Prime], ∃ Φ : ScalarExt p G ≃ₗ[ℤ_[p]] ScalarExt p G,
      ∀ j, Φ (scalarIota p G (Fin.append a b j)) = scalarIota p G (Fin.append a' b' j) := by
    intro p _
    exact BoundedLengthAux.exists_scalarExt_equiv p hb hb' (hβ p) (Fin.append a b)
        (Fin.append a' b')
      (fun i => ⟨Fin.natAdd m i, by simp⟩) (fun i => ⟨Fin.natAdd m i, by simp⟩)
      (relP_eq_of_bfRel p hω hc)
      (fun ξ hξ => levelP_eq_of_bfRel p (β + Ordinal.omega0) hc1 hξ)
  have hex2 : ∀ (p : ℕ) [Fact p.Prime], ∃ g : Loc p G ≃+ Loc p G,
      ∀ j, g (LocalizedModule.mk (Fin.append a b j) 1) = LocalizedModule.mk (Fin.append a' b' j)
          1 := by
    intro p _
    obtain ⟨Φ, hΦ⟩ := hex p
    obtain ⟨g, hg⟩ := exists_locEquiv p hb hb' Φ (fun i => by simpa using hΦ (Fin.natAdd m i))
    refine ⟨g, fun j => locEmb_injective p G ?_⟩
    rw [hg, locEmb_mk_one, locEmb_mk_one, hΦ]
  choose g hg using hex2
  obtain ⟨φ, hφb, hφloc, -⟩ :=
      exists_unique_of_loc hb hb' g (fun p _ i => by simpa using hg p (Fin.natAdd m i))
  refine ⟨φ, fun i => ?_, hφb⟩
  apply eq_of_forall_loc
  intro p _
  rw [hφloc, ← Fin.append_left a b i, hg p, Fin.append_left]

namespace BoundedLengthAux

section Reduct

variable {A B : Type}

theorem atomEq_of_withConsts {S : RelStr A} {T : RelStr B} {cs : List A} {ds : List B} {l : List A}
    {m : List B} (h : AtomEq (withConsts S cs) (withConsts T ds) l m) : AtomEq S T l m :=
  ⟨h.1, h.2.1, fun i js => by
    have := h.2.2 (2 * i) js
    simpa only [mem_withConsts_even] using this⟩

theorem bfRel_of_withConsts {S : RelStr A} {T : RelStr B} {cs : List A} {ds : List B}
    (γ : Ordinal.{0}) : ∀ (l : List A) (m : List B), BFRel (withConsts S cs) (withConsts T ds) γ l
    m → BFRel S T γ l m := by
  induction γ using WellFoundedLT.induction with
  | _ γ ih =>
    intro l m h
    rw [bfRel_iff] at h ⊢
    refine ⟨atomEq_of_withConsts h.1, fun δ hδ => ⟨fun c => ?_, fun d => ?_⟩⟩
    · obtain ⟨d, hd⟩ := (h.2 δ hδ).1 c
      exact ⟨d, ih δ hδ _ _ hd⟩
    · obtain ⟨c, hc⟩ := (h.2 δ hδ).2 d
      exact ⟨c, ih δ hδ _ _ hc⟩

/-- The unary relations of the constants force the images of the constants. -/
theorem exists_eq_append_of_atomEq {S : RelStr A} {cs : List A} {l l' c : List A} {d : List A}
    (h : AtomEq (withConsts S cs) (withConsts S cs) (l ++ (cs ++ c)) (l' ++ d))
    (hll : l.length = l'.length) : ∃ c', d = cs ++ c' ∧ c'.length = c.length := by
  have hlen := h.1
  simp only [List.length_append] at hlen
  have key : ∀ j, j < cs.length → d[j]? = cs[j]? := by
    intro j hj
    have h1 := h.2.2 (2 * j + 1) [l.length + j]
    have hx : cs[j]? = some cs[j] := List.getElem?_eq_getElem hj
    have hLget : (l ++ (cs ++ c))[l.length + j]? = cs[j]? := by
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          List.getElem?_append_left hj]
    have hRget : (l' ++ d)[l.length + j]? = d[j]? := by
      rw [List.getElem?_append_right (by omega), show l.length + j - l'.length = j by omega]
    have hL : ∃ xs ∈ withConsts S cs (2 * j + 1),
        [l.length + j].map (fun j => (l ++ (cs ++ c))[j]?) = xs.map some := by
      refine ⟨[cs[j]], (mem_withConsts_odd S cs j _).2 ⟨cs[j], hx, rfl⟩, ?_⟩
      simp [hLget, hx]
    obtain ⟨ys, hys, hys2⟩ := h1.1 hL
    obtain ⟨x, hx2, rfl⟩ := (mem_withConsts_odd S cs j _).1 hys
    simp only [List.map_cons, List.map_nil, hRget, List.cons.injEq, and_true] at hys2
    rw [hys2, hx2]
  refine ⟨d.drop cs.length, ?_, ?_⟩
  · have hdl : cs.length ≤ d.length := by omega
    have : d.take cs.length = cs := by
      apply List.ext_getElem?
      intro j
      by_cases hj : j < cs.length
      · rw [List.getElem?_take_of_lt hj, key j hj]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    conv_lhs => rw [← List.take_append_drop cs.length d, this]
  · simp; omega

end Reduct

end BoundedLengthAux

/-- `thm:bounded-length`, for `(G, c̄)` with any list of constants `cs` (`cs = []` for `G` itself):
if `G` is countable of finite rank and `p^β T_p(G)` is divisible for every prime `p`, then tuples
that are `∼_{β+ω+1}`-equivalent in `(G, c̄)` are automorphic over `c̄`. -/
theorem exists_isAut_of_bfRel [Countable G] {r : ℕ} {b : Fin r → G} (hb : IsRationalBasis b)
    {β : Ordinal.{0}} (hβ : ∀ (p : ℕ) [Fact p.Prime], IsDivisible (pAlphaTorsion G p β))
    (cs : List G) (l l' : List G)
    (h : BFRel (withConsts (groupStr G) cs) (withConsts (groupStr G) cs) (β + Ordinal.omega0 + 1) l
    l') : ∃ σ : G ≃ G, IsAut (withConsts (groupStr G) cs) σ ∧ l.map σ = l' := by
  have h' : BFRel (withConsts (groupStr G) cs) (withConsts (groupStr G) cs)
      (Order.succ (β + Ordinal.omega0)) l l' := by
    rwa [Order.succ_eq_add_one]
  obtain ⟨d, hd⟩ := ((bfRel_succ_iff _ _ _ _ _).1 h').2.1 (cs ++ List.ofFn b)
  have hll : l.length = l'.length := h.atomEq.1
  obtain ⟨c', rfl, hc'⟩ := BoundedLengthAux.exists_eq_append_of_atomEq hd.atomEq hll
  obtain ⟨b', rfl⟩ := BoundedLengthAux.exists_ofFn_eq c' (by simpa using hc')
  have hd' := BoundedLengthAux.bfRel_of_withConsts _ _ _ hd
  have hm : (l ++ cs).length = (l' ++ cs).length := by simp [hll]
  obtain ⟨a', ha'⟩ := BoundedLengthAux.exists_ofFn_eq (l' ++ cs) hm.symm
  have hd'' : BFRel (groupStr G) (groupStr G) (β + Ordinal.omega0)
      (List.ofFn (l ++ cs).get ++ List.ofFn b)
      (List.ofFn a' ++ List.ofFn b') := by
    rw [List.ofFn_get, ha', ← List.append_assoc, ← List.append_assoc] at *
    exact hd'
  obtain ⟨φ, hφa, hφb⟩ := exists_addEquiv_of_bfRel hb hβ hd''
  have hmap : (l ++ cs).map φ = l' ++ cs := by
    have e1 : (List.ofFn (l ++ cs).get).map φ = List.ofFn (fun i => φ ((l ++ cs).get i)) := by
      rw [List.map_ofFn]; rfl
    rw [List.ofFn_get] at e1
    rw [e1, ← ha']
    congr 1
    funext i
    exact hφa i
  rw [List.map_append] at hmap
  obtain ⟨h1, h2⟩ := List.append_inj hmap (by simp [hll])
  refine ⟨φ.toEquiv, ?_, h1⟩
  rw [isAut_withConsts_iff]
  refine ⟨(isAut_groupStr_iff _).2 φ.map_add, fun x hx => ?_⟩
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hx
  have := congrArg (fun L => L[j]?) h2
  simpa [hj] using this

/-- `cor:bounded-length`, for `(G, c̄)` with any list of constants `cs`: if `(G, c̄)` is computable,
`G` has finite rank and `p^β T_p(G) = D_p(G)` for every prime `p`, where `β = |a|` for a notation
`a ∈ O`, then `(G, c̄)` is relatively `Δ⁰`-categorical at a notation `c` with
`|c| = 2·(β+ω+1)+2`. -/
theorem isRelCatAt_of_bounded (cs : List G) (hG : IsComputableStr (withConsts (groupStr G) cs))
    {r : ℕ} {b : Fin r → G} (hb : IsRationalBasis b) {a : ℕ} (ha : InO a)
    (hβ : ∀ (p : ℕ) [Fact p.Prime], pAlphaTorsion G p (ordO a) = Dp G p) :
    ∃ c, InO c ∧ ordO c = 2 * (ordO a + Ordinal.omega0 + 1) + 2 ∧
    IsRelCatAt (withConsts (groupStr G) cs) c := by
  obtain ⟨w, hwO, -, hwo⟩ := exists_notation_add_omega ha
  obtain ⟨e, -⟩ := id hG
  have : Countable G := Countable.of_equiv ℕ e
  have hdiv : ∀ (p : ℕ) [Fact p.Prime], IsDivisible (pAlphaTorsion G p (ordO a)) := by
    intro p _
    rw [hβ p]
    exact isDivisible_divisiblePartIn _
  have hord : ordO (2 ^ w) = ordO a + Ordinal.omega0 + 1 := by rw [ordO_two_pow hwO, hwo]
  obtain ⟨c, hcO, hcord, hc⟩ := isRelCatAt_of_bf hG (InO.succ hwO)
    (fun l l' h => exists_isAut_of_bfRel hb hdiv cs l l' (by rwa [hord] at h))
  exact ⟨c, hcO, by rw [hcord, hord], hc⟩

end BoundedLength

end AbelianCC
