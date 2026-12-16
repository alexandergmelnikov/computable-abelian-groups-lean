import AbelianCC.Algebra.Coordinates

/-!
# The pair `(P, χ)` of a group with a rational basis; pullbacks; local to global (paper, §3.1)

Imports only `Coordinates.lean`, hence `Defs.lean` and Mathlib. Source: the paper, §3.1, Lemmas
`lem:pullback` (a), (b) and `lem:locglob`. Part (c) of `lem:pullback` (computability) is in
`DiagComp.lean`.

*Let `G` have finite rank `r`, and fix a rational basis `b̄` and `F = ⟨b̄⟩`. [The coordinate map
`q`, `Coordinates.lean`.] Let `P = G/F`, `χ : P → (ℚ/ℤ)^r`, `χ(g + F) = q(g) + ℤ^r`. `P` is a
torsion group; we call `(P, χ)` the pair of `(G, b̄)`. In general, a pair is a countable torsion
group `P` with a homomorphism `χ : P → (ℚ/ℤ)^r`, and an isomorphism of pairs is a group isomorphism
commuting with the characters. The pullback of a pair is the group
`{(x, v) ∈ P × ℚ^r : χ(x) = v + ℤ^r}` with the rational basis `((0, eᵢ))_{i ≤ r}`.*

*Lemma `lem:pullback`. (a) The map `g ↦ (g + F, q(g))` is an isomorphism of `G` onto the pullback of
its pair. It sends `bᵢ` to `(0, eᵢ)` and `T(G)` onto `ker χ × {0}`. In particular
`T_p(G) ≅ ker χ ∩ P_p`, where `P_p` is the `p`-component of `P`; every `z ∈ ker χ` has a unique
torsion lift `z̃ ∈ T(G)` with `z̃ + F = z`. (b) If `(P', χ')` is a pair with pullback `G'`, then
every isomorphism of pairs `f : (P, χ) → (P', χ')` lifts to the isomorphism `(x, v) ↦ (f(x), v)` of
the pullbacks, which respects the bases; and every isomorphism `G → G'` that respects the bases
arises in this way from a unique `f`.*

*Lemma `lem:locglob` (local to global). Let `(G, b̄)` and `(G', b̄')` be groups of rank `r` with
rational bases. Suppose that for every prime `p` there is an isomorphism `g_p : G_(p) → G'_(p)` of
the localizations `G_(p) = ℤ_(p) ⊗ G` with `g_p(b̄) = b̄'`. Then there is a unique isomorphism
`g : G → G'` with `g(x)/1 = g_p(x/1)` for all `x ∈ G` and all `p`; in particular `g(b̄) = b̄'`.*

Formalisation.
* `ℚ/ℤ` is `QZ = ℚ ⧸ ℤ·1`; `(ℚ/ℤ)^r = Fin r → QZ`; `modZ r : ℚ^r → (ℚ/ℤ)^r` reduces each coordinate.
* A pair is a group `P` with `χ : P →+ (Fin r → QZ)` (unbundled); "torsion" is the hypothesis
  `IsAddTorsion P` where it is needed. An isomorphism of pairs is `f : P ≃+ P'` with `χ' ∘ f = χ`.
* The pair of `(G, b̄)`: `P = G ⧸ basisSpan b` (`F = ⟨b̄⟩`) and `pairChar hb`, induced by
  `coordModZ hb = modZ ∘ q`.
* The pullback `pullback χ` is an additive subgroup of `P × ℚ^r`; its basis is `pullbackBasis χ`
  (`isRationalBasis_pullbackBasis`, for torsion `P`).
* (a) `exists_pullbackEquiv` (with the formula `g ↦ (g + F, q(g))`), `pullbackEquiv_basis`; `T(G)`
  onto `ker χ × {0}`:
  `mk_injOn_torsion` and `map_mk_torsion`; `T_p(G) ≅ ker χ ∩ P_p`: `map_mk_primary`; the torsion
  lift:
  `exists_torsionLift` (an isomorphism `ker χ ≃ T(G)` inverse to `g ↦ g + F`), `torsionLift`,
  `torsionLift_mk`.
* (b) For pullbacks of arbitrary pairs: `exists_pullbackLift` (the lift `(x, v) ↦ (f(x), v)`, which
  respects the bases, `pullbackLift_basis`) and `existsUnique_pairEquiv_of_pullback` (a
  basis-respecting isomorphism of pullbacks comes from a unique isomorphism of pairs); for groups
  with rational bases: `exists_equiv_of_pairEquiv` and `existsUnique_pairEquiv_of_equiv`.
* `lem:locglob`: `exists_unique_of_loc`, with `G_(p) = Loc p G` (`Coordinates.lean`, Mathlib's
  `LocalizedModule`) and `x/1 = LocalizedModule.mk x 1`; the family `g_p` is a function of the prime
  `p` (with its `Fact p.Prime` instance).
  Also `eq_of_forall_loc`: an element is determined by its images in all `G_(p)` (used in
  `thm:bounded-length` and `prop:selfsim`).

Proof hints: as in the paper. (a) Injective: `g ∈ F` and `q(g) = 0` give `g ∈ F ∩ T(G) = 0`; onto:
given `(x, v)` pick `g₀ ∈ x`, then `v − q(g₀) = m ∈ ℤ^r` and `g₀ + m·b̄` is a preimage.
`lem:locglob`: localization is exact, so `G_(p)/F_(p) = (G/F)_(p) = P_p`, and `g_p` (which preserves
coordinates, being basis-respecting) induces an isomorphism of pairs `P_p → P'_p` commuting with
`χ`; the direct sum over `p` (a torsion group is the direct sum of its primary components) is an
isomorphism of pairs `P → P'`; lift it by (b). Uniqueness: `G' → ∏_p G'_(p)` is injective
(`eq_of_forall_loc`).
-/

namespace AbelianCC

universe u

/-- `ℚ/ℤ`. -/
abbrev QZ : Type := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

/-- Reduction modulo `ℤ^r`: `ℚ^r → (ℚ/ℤ)^r`, coordinatewise. -/
def modZ (r : ℕ) : (Fin r → ℚ) →+ (Fin r → QZ) :=
  (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).compLeft (Fin r)

theorem modZ_apply (r : ℕ) (v : Fin r → ℚ) (i : Fin r) : modZ r v i = (v i : QZ) :=
  rfl

/-- `v + ℤ^r = 0` iff every coordinate of `v` is an integer. -/
theorem modZ_eq_zero_iff {r : ℕ} (v : Fin r → ℚ) : modZ r v = 0 ↔ ∀ i, ∃ n : ℤ, v i = n := by
  simp only [funext_iff, Pi.zero_apply, modZ_apply]
  refine forall_congr' fun i => ?_
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul, mul_one]
  exact ⟨fun ⟨n, hn⟩ => ⟨n, hn.symm⟩, fun ⟨n, hn⟩ => ⟨n, hn.symm⟩⟩

namespace PairsAux

/-- A vector with integer coordinates. -/
theorem exists_int_of_modZ_eq_zero {r : ℕ} {v : Fin r → ℚ} (h : modZ r v = 0) :
    ∃ m : Fin r → ℤ, v = fun i => (m i : ℚ) := by
  choose m hm using (modZ_eq_zero_iff v).1 h
  exact ⟨m, funext hm⟩

end PairsAux

section PairOfGroup

variable {G : Type u} [AddCommGroup G] {r : ℕ} {b : Fin r → G}

/-- `F = ⟨b̄⟩`. -/
abbrev basisSpan (b : Fin r → G) : AddSubgroup G := AddSubgroup.closure (Set.range b)

/-- `g ↦ q(g) + ℤ^r`. -/
noncomputable def coordModZ (hb : IsRationalBasis b) : G →+ (Fin r → QZ) :=
  (modZ r).comp (coord hb)

theorem basisSpan_le_ker_coordModZ (hb : IsRationalBasis b) : basisSpan b ≤ (coordModZ hb).ker := by
  rw [AddSubgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  show coordModZ hb (b i) = 0
  simp only [coordModZ, AddMonoidHom.comp_apply, coord_basis]
  rw [modZ_eq_zero_iff]
  intro j
  by_cases h : j = i
  · exact ⟨1, by simp [h]⟩
  · exact ⟨0, by simp [h]⟩

/-- The character `χ : P = G/F → (ℚ/ℤ)^r`, `χ(g + F) = q(g) + ℤ^r`, of the pair of `(G, b̄)`. -/
noncomputable def pairChar (hb : IsRationalBasis b) : (G ⧸ basisSpan b) →+ (Fin r → QZ) :=
  QuotientAddGroup.lift (basisSpan b) (coordModZ hb) (basisSpan_le_ker_coordModZ hb)

theorem pairChar_mk (hb : IsRationalBasis b) (g : G) :
    pairChar hb (g : G ⧸ basisSpan b) = modZ r (coord hb g) :=
  rfl

/-- `P = G/F` is a torsion group. -/
theorem isAddTorsion_quotient_basisSpan (hb : IsRationalBasis b) :
    IsAddTorsion (G ⧸ basisSpan b) := by
  intro x
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨n, hn, hg⟩ := hb.2 g
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  refine ⟨n, Nat.pos_of_ne_zero hn, ?_⟩
  rw [← QuotientAddGroup.mk_nsmul]
  exact (QuotientAddGroup.eq_zero_iff _).2 hg

end PairOfGroup

section Pullback

variable {P : Type u} [AddCommGroup P] {r : ℕ}

/-- The pullback `{(x, v) ∈ P × ℚ^r : χ(x) = v + ℤ^r}` of a pair `(P, χ)`. -/
def pullback (χ : P →+ (Fin r → QZ)) : AddSubgroup (P × (Fin r → ℚ)) :=
  (χ.comp (AddMonoidHom.fst P (Fin r → ℚ)) - (modZ r).comp (AddMonoidHom.snd P (Fin r → ℚ))).ker

theorem mem_pullback {χ : P →+ (Fin r → QZ)} {y : P × (Fin r → ℚ)} : y ∈ pullback χ ↔ χ y.1 =
    modZ r y.2 := by
  simp [pullback, sub_eq_zero]

theorem pullbackBasis_mem (χ : P →+ (Fin r → QZ)) (i : Fin r) :
    ((0 : P), (Pi.single i 1 : Fin r → ℚ)) ∈ pullback χ := by
  rw [mem_pullback]
  simp only [map_zero]
  symm
  rw [modZ_eq_zero_iff]
  intro j
  by_cases h : j = i
  · exact ⟨1, by simp [h]⟩
  · exact ⟨0, by simp [h]⟩

/-- The rational basis `((0, eᵢ))` of the pullback. -/
def pullbackBasis (χ : P →+ (Fin r → QZ)) (i : Fin r) : pullback χ :=
  ⟨((0 : P), (Pi.single i 1 : Fin r → ℚ)), pullbackBasis_mem χ i⟩

namespace PairsAux

/-- The underlying element of an integer combination of the basis of a pullback. -/
theorem coe_sum_pullbackBasis (χ : P →+ (Fin r → QZ)) (m : Fin r → ℤ) :
    ((∑ i, m i • pullbackBasis χ i : pullback χ) : P × (Fin r → ℚ)) = (0, fun i => (m i : ℚ)) := by
  rw [← AddSubgroup.subtype_apply, map_sum]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]; simp [pullbackBasis]
  · rw [Prod.snd_sum]
    funext j
    simp [pullbackBasis, Finset.sum_apply, Pi.single_apply]

end PairsAux

/-- For a torsion group `P`, `((0, eᵢ))` is a rational basis of the pullback. -/
theorem isRationalBasis_pullbackBasis (χ : P →+ (Fin r → QZ)) (hP : IsAddTorsion P) :
    IsRationalBasis (pullbackBasis χ) := by
  refine ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro n hn j
    have h0 := congrArg (fun y : pullback χ => (y : P × (Fin r → ℚ)).2 j) hn
    have h1 := congrArg (fun y : pullback χ => (y : P × (Fin r → ℚ))) hn
    rw [PairsAux.coe_sum_pullbackBasis] at h1
    have h2 := congrFun (congrArg Prod.snd h1) j
    simpa using h2
  · rintro ⟨⟨x, v⟩, hx⟩
    obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (hP x)
    rw [mem_pullback] at hx
    have h1 : modZ r (n • v) = 0 := by
      rw [map_nsmul, ← hx, ← map_nsmul, hnx, map_zero]
    obtain ⟨m, hm⟩ := PairsAux.exists_int_of_modZ_eq_zero h1
    refine ⟨n, hn.ne', ?_⟩
    have : n • (⟨(x, v), (mem_pullback).2 hx⟩ : pullback χ) = ∑ i, m i • pullbackBasis χ i := by
      apply Subtype.ext
      rw [PairsAux.coe_sum_pullbackBasis]
      refine Prod.ext hnx ?_
      exact hm
    rw [this]
    exact AddSubgroup.sum_mem _ fun i _ =>
        AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _

end Pullback

namespace PairsAux

variable {G : Type u} [AddCommGroup G] {r : ℕ} {b : Fin r → G}

/-- Integer combinations of the basis lie in `F`. -/
theorem sum_zsmul_mem (m : Fin r → ℤ) : (∑ i, m i • b i) ∈ basisSpan b :=
  AddSubgroup.sum_mem _ fun i _ =>
      AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _

/-- Every element of `F` is an integer combination of the basis. -/
theorem exists_of_mem_basisSpan {g : G} (hg : g ∈ basisSpan b) : ∃ m : Fin r → ℤ, g = ∑ i,
    m i • b i := by
  have : g ∈ Submodule.span ℤ (Set.range b) := by
    rw [← Submodule.mem_toAddSubgroup, Submodule.span_int_eq_addSubgroupClosure]; exact hg
  obtain ⟨m, hm⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 this
  exact ⟨m, hm.symm⟩

/-- The coordinates of an integer combination of the basis. -/
theorem coord_sum_zsmul (hb : IsRationalBasis b) (m : Fin r → ℤ) :
    coord hb (∑ i, m i • b i) = fun i => (m i : ℚ) := by
  rw [coord_spec hb one_ne_zero (m := m) (by simp)]
  funext i; simp

/-- `F ∩ T(G) = 0`. -/
theorem eq_zero_of_mem_basisSpan_of_mem_torsion (hb : IsRationalBasis b) {g : G}
    (hg : g ∈ basisSpan b) (ht : g ∈ torsion G) : g = 0 := by
  obtain ⟨m, rfl⟩ := exists_of_mem_basisSpan hg
  have h := (coord_eq_zero_iff hb _).2 ht
  rw [coord_sum_zsmul] at h
  have hm : ∀ i, m i = 0 := fun i => by have := congrFun h i; simpa using this
  simp [hm]

/-- If `q(g) ∈ ℤ^r` then `g` is torsion modulo `F`. -/
theorem exists_sub_mem_torsion (hb : IsRationalBasis b) {g : G} (h : modZ r (coord hb g) = 0) :
    ∃ f ∈ basisSpan b, g - f ∈ torsion G := by
  obtain ⟨m, hm⟩ := exists_int_of_modZ_eq_zero h
  refine ⟨∑ i, m i • b i, sum_zsmul_mem m, ?_⟩
  rw [← coord_eq_zero_iff hb, map_sub, coord_sum_zsmul, hm, sub_self]

end PairsAux

section PartA

variable {G : Type u} [AddCommGroup G] {r : ℕ} {b : Fin r → G}

/-- (a) `g ↦ (g + F, q(g))` is an isomorphism of `G` onto the pullback of its pair. -/
theorem exists_pullbackEquiv (hb : IsRationalBasis b) :
    ∃ e : G ≃+ pullback (pairChar hb),
      ∀ g : G, (e g : (G ⧸ basisSpan b) × (Fin r → ℚ)) = ((g : G ⧸ basisSpan b), coord hb g) := by
  let ψ : G →+ pullback (pairChar hb) :=
    ((QuotientAddGroup.mk' (basisSpan b)).prod (coord hb)).codRestrict (pullback (pairChar hb))
      (fun g => by rw [mem_pullback]; rfl)
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    have h0 := congrArg Subtype.val hg
    have h1 : (QuotientAddGroup.mk g : G ⧸ basisSpan b) = 0 := congrArg Prod.fst h0
    have h2 : coord hb g = 0 := congrArg Prod.snd h0
    exact PairsAux.eq_zero_of_mem_basisSpan_of_mem_torsion hb
        ((QuotientAddGroup.eq_zero_iff _).1 h1)
      ((coord_eq_zero_iff hb g).1 h2)
  have hsurj : Function.Surjective ψ := by
    rintro ⟨⟨x, v⟩, hy⟩
    obtain ⟨g₀, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [mem_pullback] at hy
    have hy' : modZ r (v - coord hb g₀) = 0 := by
      rw [map_sub, ← hy, sub_eq_zero]; rfl
    obtain ⟨m, hm⟩ := PairsAux.exists_int_of_modZ_eq_zero hy'
    refine ⟨g₀ + ∑ i, m i • b i, Subtype.ext (Prod.ext ?_ ?_)⟩
    · simp only [ψ, AddMonoidHom.codRestrict_apply, AddMonoidHom.prod_apply,
        QuotientAddGroup.mk'_apply]
      rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).2 (PairsAux.sum_zsmul_mem m),
          add_zero]
    · show coord hb (g₀ + ∑ i, m i • b i) = v
      rw [map_add, PairsAux.coord_sum_zsmul, ← hm]; abel
  exact ⟨AddEquiv.ofBijective ψ ⟨hinj, hsurj⟩, fun g => rfl⟩

/-- (a) The isomorphism sends `bᵢ` to `(0, eᵢ)`. -/
theorem pullbackEquiv_basis (hb : IsRationalBasis b) (e : G ≃+ pullback (pairChar hb))
    (he : ∀ g : G, (e g : (G ⧸ basisSpan b) × (Fin r → ℚ)) = ((g : G ⧸ basisSpan b), coord hb g))
    (i : Fin r) : e (b i) = pullbackBasis (pairChar hb) i := by
  apply Subtype.ext
  rw [he]
  refine Prod.ext ?_ ?_
  · exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (Set.mem_range_self i))
  · exact coord_basis hb i

/-- (a) `T(G)` maps injectively to `P` ... -/
theorem mk_injOn_torsion (hb : IsRationalBasis b) :
    Set.InjOn (QuotientAddGroup.mk' (basisSpan b)) (torsion G : Set G) := by
  intro g hg h hh hgh
  have : g - h ∈ basisSpan b := (QuotientAddGroup.eq_iff_sub_mem).1 hgh
  exact sub_eq_zero.1 (PairsAux.eq_zero_of_mem_basisSpan_of_mem_torsion hb this
    (sub_mem hg hh))

/-- (a) ... onto `ker χ`. -/
theorem map_mk_torsion (hb : IsRationalBasis b) :
    (torsion G).map (QuotientAddGroup.mk' (basisSpan b)) = (pairChar hb).ker := by
  ext z
  rw [AddSubgroup.mem_map, AddMonoidHom.mem_ker]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [QuotientAddGroup.mk'_apply, pairChar_mk, (coord_eq_zero_iff hb t).2 ht, map_zero]
  · intro h
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [pairChar_mk] at h
    obtain ⟨f, hf, hft⟩ := PairsAux.exists_sub_mem_torsion hb h
    refine ⟨g - f, hft, ?_⟩
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk_sub, (QuotientAddGroup.eq_zero_iff _).2 hf,
        sub_zero]

/-- (a) In particular `T_p(G) ≅ ker χ ∩ P_p` (by `g ↦ g + F`). -/
theorem map_mk_primary (hb : IsRationalBasis b) (p : ℕ) [Fact p.Prime] :
    (primary G p).map (QuotientAddGroup.mk' (basisSpan b)) =
      (pairChar hb).ker ⊓ primary (G ⧸ basisSpan b) p := by
  ext z
  rw [AddSubgroup.mem_map, AddSubgroup.mem_inf]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨k, hk⟩ := mem_primary.1 ht
    refine ⟨?_, mem_primary.2 ⟨k, ?_⟩⟩
    · have : QuotientAddGroup.mk' (basisSpan b) t ∈
        (torsion G).map (QuotientAddGroup.mk' (basisSpan b)) :=
        ⟨t, primary_le_torsion (Fact.out : p.Prime).pos ht, rfl⟩
      rwa [map_mk_torsion hb] at this
    · rw [QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_nsmul, hk]; rfl
  · rintro ⟨hz, hzp⟩
    rw [← map_mk_torsion hb] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    obtain ⟨k, hk⟩ := mem_primary.1 hzp
    refine ⟨t, mem_primary.2 ⟨k, ?_⟩, rfl⟩
    rw [QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_nsmul] at hk
    have h1 : p ^ k • t ∈ basisSpan b := (QuotientAddGroup.eq_zero_iff _).1 hk
    exact PairsAux.eq_zero_of_mem_basisSpan_of_mem_torsion hb h1 (nsmul_mem ht _)

/-- (a) The torsion lift: an isomorphism `ker χ ≃ T(G)` with `z̃ + F = z`. -/
theorem exists_torsionLift (hb : IsRationalBasis b) :
    ∃ e : (pairChar hb).ker ≃+ torsion G, ∀ z, ((e z : G) : G ⧸ basisSpan b) = z := by
  let ψ : torsion G →+ (pairChar hb).ker :=
    (((QuotientAddGroup.mk' (basisSpan b)).comp (torsion G).subtype)).codRestrict (pairChar hb).ker
      (fun t => by
        rw [← map_mk_torsion hb]
        exact ⟨t, t.2, rfl⟩)
  have hinj : Function.Injective ψ := by
    intro t t' h
    apply Subtype.ext
    exact mk_injOn_torsion hb t.2 t'.2 (congrArg Subtype.val h)
  have hsurj : Function.Surjective ψ := by
    rintro ⟨z, hz⟩
    rw [← map_mk_torsion hb] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    exact ⟨⟨t, ht⟩, rfl⟩
  refine ⟨(AddEquiv.ofBijective ψ ⟨hinj, hsurj⟩).symm, fun z => ?_⟩
  have := congrArg Subtype.val ((AddEquiv.ofBijective ψ ⟨hinj, hsurj⟩).apply_symm_apply z)
  exact this

/-- The torsion lift `z ↦ z̃` (`exists_torsionLift`). -/
noncomputable def torsionLift (hb : IsRationalBasis b) : (pairChar hb).ker ≃+ torsion G :=
  (exists_torsionLift hb).choose

theorem torsionLift_mk (hb : IsRationalBasis b) (z : (pairChar hb).ker) :
    ((torsionLift hb z : G) : G ⧸ basisSpan b) = z :=
  (exists_torsionLift hb).choose_spec z

/-- (a) The torsion lift is unique. -/
theorem torsionLift_unique (hb : IsRationalBasis b) (z : (pairChar hb).ker) {t : G}
    (ht : t ∈ torsion G) (htz : (t : G ⧸ basisSpan b) = z) : t = torsionLift hb z :=
  mk_injOn_torsion hb ht (torsionLift hb z).2 (htz.trans (torsionLift_mk hb z).symm)

end PartA

namespace PairsAux

section PB

variable {P P' : Type u} [AddCommGroup P] [AddCommGroup P'] {r : ℕ}
  {χ : P →+ (Fin r → QZ)} {χ' : P' →+ (Fin r → QZ)}

/-- The map `(x, v) ↦ (f x, v)` of pullbacks. -/
def pullbackMap (f : P →+ P') (hf : ∀ x, χ' (f x) = χ x) : pullback χ →+ pullback χ' :=
  (((f.comp (AddMonoidHom.fst P (Fin r → ℚ))).prod (AddMonoidHom.snd P (Fin r → ℚ))).comp
    (pullback χ).subtype).codRestrict (pullback χ') (fun y => by
      rw [mem_pullback]
      have := mem_pullback.1 y.2
      simpa [hf] using this)

theorem pullbackMap_apply (f : P →+ P') (hf : ∀ x, χ' (f x) = χ x) (y : pullback χ) :
    ((pullbackMap f hf y : pullback χ') : P' × (Fin r → ℚ)) =
      (f (y : P × (Fin r → ℚ)).1, (y : P × (Fin r → ℚ)).2) :=
  rfl

/-- Every `x` lies under a point of the pullback. -/
theorem exists_pullback_over (χ : P →+ (Fin r → QZ)) (x : P) :
    ∃ y : pullback χ, (y : P × (Fin r → ℚ)).1 = x := by
  choose v hv using fun i => QuotientAddGroup.mk_surjective (χ x i)
  exact ⟨⟨(x, v), by rw [mem_pullback]; funext i; exact (hv i).symm⟩, rfl⟩

/-- `n • y` is an integer combination of the basis, `n` killing the first coordinate. -/
theorem exists_nsmul_eq_sum (hP : IsAddTorsion P) (y : pullback χ) :
    ∃ (n : ℕ) (m : Fin r → ℤ), 0 < n ∧ n • y = ∑ i, m i • pullbackBasis χ i ∧
      n • (y : P × (Fin r → ℚ)).2 = fun i => (m i : ℚ) := by
  obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (hP (y : P × (Fin r → ℚ)).1)
  have hy := mem_pullback.1 y.2
  have h1 : modZ r (n • (y : P × (Fin r → ℚ)).2) = 0 := by
    rw [map_nsmul, ← hy, ← map_nsmul, hnx, map_zero]
  obtain ⟨m, hm⟩ := exists_int_of_modZ_eq_zero h1
  refine ⟨n, m, hn, ?_, hm⟩
  apply Subtype.ext
  rw [coe_sum_pullbackBasis]
  exact Prod.ext hnx hm

variable (Φ : pullback χ ≃+ pullback χ')
  (hΦ : ∀ i, Φ (pullbackBasis χ i) = pullbackBasis χ' i)
include hΦ

theorem first_eq_zero_of_first_eq_zero (y : pullback χ) (hy : (y : P × (Fin r → ℚ)).1 = 0) :
    ((Φ y : pullback χ') : P' × (Fin r → ℚ)).1 = 0 := by
  have h := mem_pullback.1 y.2
  rw [hy, map_zero] at h
  obtain ⟨n, hn⟩ := exists_int_of_modZ_eq_zero h.symm
  have : y = ∑ i, n i • pullbackBasis χ i := by
    apply Subtype.ext
    rw [coe_sum_pullbackBasis]
    exact Prod.ext hy hn
  rw [this, map_sum]
  simp only [map_zsmul, hΦ]
  rw [coe_sum_pullbackBasis]

theorem second_eq (hP : IsAddTorsion P) (y : pullback χ) :
    ((Φ y : pullback χ') : P' × (Fin r → ℚ)).2 = (y : P × (Fin r → ℚ)).2 := by
  obtain ⟨n, m, hn, h1, h2⟩ := exists_nsmul_eq_sum hP y
  have h3 : n • Φ y = ∑ i, m i • pullbackBasis χ' i := by
    rw [← map_nsmul, h1, map_sum]
    simp only [map_zsmul, hΦ]
  have h4 := congrArg (fun z : pullback χ' => (z : P' × (Fin r → ℚ)).2) h3
  simp only [coe_sum_pullbackBasis] at h4
  funext i
  have h5 := congrFun h4 i
  have h6 := congrFun h2 i
  have : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  refine mul_left_cancel₀ this ?_
  have h7 : ((n • Φ y : pullback χ') : P' × (Fin r → ℚ)).2 i = (n : ℚ) *
      (Φ y : P' × (Fin r → ℚ)).2 i := by
    simp [nsmul_eq_mul]
  rw [← h7, h5, ← h6]
  simp [nsmul_eq_mul]

/-- `Φ` induces a homomorphism `f : P → P'` on first coordinates. -/
theorem exists_first_hom :
    ∃ f : P →+ P', ∀ y : pullback χ,
      ((Φ y : pullback χ') : P' × (Fin r → ℚ)).1 = f (y : P × (Fin r → ℚ)).1 := by
  choose lift hlift using exists_pullback_over χ
  have key : ∀ y : pullback χ,
      ((Φ y : pullback χ') : P' × (Fin r → ℚ)).1 =
        ((Φ (lift (y : P × (Fin r → ℚ)).1) : pullback χ') : P' × (Fin r → ℚ)).1 := by
    intro y
    have h0 : ((y - lift (y : P × (Fin r → ℚ)).1 : pullback χ) : P × (Fin r → ℚ)).1 = 0 := by
      rw [AddSubgroup.coe_sub, Prod.fst_sub, hlift, sub_self]
    have := first_eq_zero_of_first_eq_zero Φ hΦ _ h0
    rw [map_sub, AddSubgroup.coe_sub, Prod.fst_sub, sub_eq_zero] at this
    exact this
  refine ⟨AddMonoidHom.mk' (fun x => ((Φ (lift x) : pullback χ') : P' × (Fin r → ℚ)).1) ?_, fun y =>
      ?_⟩
  · intro x x'
    have := key (lift x + lift x')
    have h : ((lift x + lift x' : pullback χ) : P × (Fin r → ℚ)).1 = x + x' := by
      rw [AddSubgroup.coe_add, Prod.fst_add, hlift, hlift]
    rw [h, map_add, AddSubgroup.coe_add, Prod.fst_add] at this
    exact this.symm
  · exact key y

end PB

end PairsAux

section PartB

variable {P P' : Type u} [AddCommGroup P] [AddCommGroup P'] {r : ℕ}
  {χ : P →+ (Fin r → QZ)} {χ' : P' →+ (Fin r → QZ)}

/-- (b) An isomorphism of pairs lifts to the isomorphism `(x, v) ↦ (f(x), v)` of the pullbacks. -/
theorem exists_pullbackLift (f : P ≃+ P') (hf : ∀ x, χ' (f x) = χ x) :
    ∃ Φ : pullback χ ≃+ pullback χ',
      ∀ y : pullback χ, (Φ y : P' × (Fin r → ℚ)) =
      (f (y : P × (Fin r → ℚ)).1, (y : P × (Fin r → ℚ)).2) := by
  have hf' : ∀ x, χ (f.symm x) = χ' x := fun x => by rw [← hf (f.symm x), f.apply_symm_apply]
  refine ⟨AddMonoidHom.toAddEquiv (PairsAux.pullbackMap f.toAddMonoidHom hf)
    (PairsAux.pullbackMap f.symm.toAddMonoidHom hf') ?_ ?_, fun y => rfl⟩
  · ext y <;> simp [PairsAux.pullbackMap_apply]
  · ext y <;> simp [PairsAux.pullbackMap_apply]

/-- (b) The lift respects the bases. -/
theorem pullbackLift_basis (f : P ≃+ P') (Φ : pullback χ ≃+ pullback χ')
    (hΦ : ∀ y : pullback χ, (Φ y : P' × (Fin r → ℚ)) =
    (f (y : P × (Fin r → ℚ)).1, (y : P × (Fin r → ℚ)).2)) (i : Fin r) : Φ (pullbackBasis χ i) =
    pullbackBasis χ' i := by
  apply Subtype.ext
  rw [hΦ]
  exact Prod.ext (map_zero f) rfl

/-- (b) Every isomorphism of the pullbacks (of torsion pairs) that respects the bases arises from a
unique isomorphism of pairs. -/
theorem existsUnique_pairEquiv_of_pullback (hP : IsAddTorsion P) (Φ : pullback χ ≃+ pullback χ')
    (hΦ : ∀ i, Φ (pullbackBasis χ i) = pullbackBasis χ' i) :
    ∃! f : P ≃+ P', (∀ x, χ' (f x) = χ x) ∧
      ∀ y : pullback χ, (Φ y : P' × (Fin r → ℚ)) =
      (f (y : P × (Fin r → ℚ)).1, (y : P × (Fin r → ℚ)).2) := by
  have hΦ' : ∀ i, Φ.symm (pullbackBasis χ' i) = pullbackBasis χ i := fun i =>
    Φ.symm_apply_eq.2 (hΦ i).symm
  obtain ⟨f, hf⟩ := PairsAux.exists_first_hom Φ hΦ
  obtain ⟨g, hg⟩ := PairsAux.exists_first_hom Φ.symm hΦ'
  have hfg : ∀ x', f (g x') = x' := by
    intro x'
    obtain ⟨y', hy'⟩ := PairsAux.exists_pullback_over χ' x'
    have h1 := hf (Φ.symm y')
    rw [Φ.apply_symm_apply, hy', hg y', hy'] at h1
    exact h1.symm
  have hgf : ∀ x, g (f x) = x := by
    intro x
    obtain ⟨y, hy⟩ := PairsAux.exists_pullback_over χ x
    have h1 := hg (Φ y)
    rw [Φ.symm_apply_apply, hy, hf y, hy] at h1
    exact h1.symm
  let e : P ≃+ P' :=
    { toFun := f, invFun := g, left_inv := hgf, right_inv := hfg, map_add' := f.map_add }
  have hsnd := PairsAux.second_eq Φ hΦ hP
  have hmain : ∀ y : pullback χ,
      (Φ y : P' × (Fin r → ℚ)) = (e (y : P × (Fin r → ℚ)).1, (y : P × (Fin r → ℚ)).2) :=
    fun y => Prod.ext (hf y) (hsnd y)
  refine ⟨e, ⟨fun x => ?_, hmain⟩, fun e₂ ⟨_, h₂⟩ => ?_⟩
  · obtain ⟨y, hy⟩ := PairsAux.exists_pullback_over χ x
    have h1 := mem_pullback.1 (Φ y).2
    rw [hmain y, hy] at h1
    rw [← hy]
    simpa [hy, ← mem_pullback.1 y.2] using h1
  · ext x
    obtain ⟨y, hy⟩ := PairsAux.exists_pullback_over χ x
    have h1 := congrArg Prod.fst (h₂ y)
    rw [hmain y, hy] at h1
    exact h1.symm

end PartB

section PartBGroups

variable {G G' : Type u} [AddCommGroup G] [AddCommGroup G'] {r : ℕ} {b : Fin r → G}
    {b' : Fin r → G'}

namespace PairsAux

/-- A basis-respecting homomorphism preserves coordinates. -/
theorem coord_map (hb : IsRationalBasis b) (hb' : IsRationalBasis b') (φ : G →+ G')
    (hφ : ∀ i, φ (b i) = b' i) (g : G) : coord hb' (φ g) = coord hb g := by
  obtain ⟨n, m, hn, h⟩ := exists_coord hb g
  rw [coord_spec hb hn h, coord_spec hb' hn (m := m)]
  rw [← map_nsmul, h, map_sum]
  simp only [map_zsmul, hφ]

/-- An ideal of `ℤ` that contains, for every prime `p`, an integer prime to `p`, is the unit
ideal. -/
theorem one_mem_of_forall_prime (S : Ideal ℤ) (h : ∀ (p : ℕ) [Fact p.Prime], ∃ n ∈ S, ¬ (p : ℤ) ∣
    n) : (1 : ℤ) ∈ S := by
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal S).principal
  have hS : ∀ n, n ∈ S ↔ d ∣ n := fun n => by
    rw [hd, Submodule.mem_span_singleton]
    exact ⟨fun ⟨a, ha⟩ => ⟨a, by rw [← ha, smul_eq_mul, mul_comm]⟩, fun ⟨a, ha⟩ =>
        ⟨a, by rw [smul_eq_mul, mul_comm, ha]⟩⟩
  by_cases hd1 : d.natAbs = 1
  · rw [hS]
    exact Int.natAbs_dvd.1 (by rw [hd1]; simp)
  · exfalso
    have : Fact d.natAbs.minFac.Prime := ⟨Nat.minFac_prime hd1⟩
    obtain ⟨n, hn, hnp⟩ := h d.natAbs.minFac
    apply hnp
    exact (Int.natCast_dvd.2 (Nat.minFac_dvd _)).trans ((hS n).1 hn)

end PairsAux

/-- (b) for groups: an isomorphism of the pairs of `(G, b̄)` and `(G', b̄')` lifts to an isomorphism
`G → G'` that respects the bases and induces it. -/
theorem exists_equiv_of_pairEquiv (hb : IsRationalBasis b) (hb' : IsRationalBasis b')
    (f : (G ⧸ basisSpan b) ≃+ (G' ⧸ basisSpan b')) (hf : ∀ x, pairChar hb' (f x) = pairChar hb x) :
    ∃ φ : G ≃+ G', (∀ i, φ (b i) = b' i) ∧ ∀ g : G, ((φ g : G') : G' ⧸ basisSpan b') =
    f (g : G ⧸ basisSpan b) := by
  obtain ⟨e, he⟩ := exists_pullbackEquiv hb
  obtain ⟨e', he'⟩ := exists_pullbackEquiv hb'
  obtain ⟨Φ, hΦ⟩ := exists_pullbackLift f hf
  refine ⟨e.trans (Φ.trans e'.symm), fun i => ?_, fun g => ?_⟩
  · simp only [AddEquiv.trans_apply]
    rw [pullbackEquiv_basis hb e he i, pullbackLift_basis f Φ hΦ i]
    exact e'.symm_apply_eq.2 (pullbackEquiv_basis hb' e' he' i).symm
  · have h1 := congrArg Prod.fst (he' ((e.trans (Φ.trans e'.symm)) g))
    simp only [AddEquiv.trans_apply, AddEquiv.apply_symm_apply] at h1
    simp only [AddEquiv.trans_apply]
    rw [← h1, hΦ, he]

/-- (b) for groups: every isomorphism `G → G'` that respects the bases induces a unique isomorphism
of pairs. -/
theorem existsUnique_pairEquiv_of_equiv (hb : IsRationalBasis b) (hb' : IsRationalBasis b')
    (φ : G ≃+ G') (hφ : ∀ i, φ (b i) = b' i) :
    ∃! f : (G ⧸ basisSpan b) ≃+ (G' ⧸ basisSpan b'), (∀ x, pairChar hb' (f x) = pairChar hb x) ∧
      ∀ g : G, f (g : G ⧸ basisSpan b) = ((φ g : G') : G' ⧸ basisSpan b') := by
  obtain ⟨e, he⟩ := exists_pullbackEquiv hb
  obtain ⟨e', he'⟩ := exists_pullbackEquiv hb'
  let Φ : pullback (pairChar hb) ≃+ pullback (pairChar hb') := e.symm.trans (φ.trans e')
  have hΦb : ∀ i, Φ (pullbackBasis (pairChar hb) i) = pullbackBasis (pairChar hb') i := by
    intro i
    simp only [Φ, AddEquiv.trans_apply]
    rw [e.symm_apply_eq.2 (pullbackEquiv_basis hb e he i).symm, hφ]
    exact pullbackEquiv_basis hb' e' he' i
  have hΦ : ∀ f : (G ⧸ basisSpan b) ≃+ (G' ⧸ basisSpan b'),
      (∀ y : pullback (pairChar hb), (Φ y : (G' ⧸ basisSpan b') × (Fin r → ℚ)) =
        (f (y : (G ⧸ basisSpan b) × (Fin r → ℚ)).1, (y : (G ⧸ basisSpan b) × (Fin r → ℚ)).2)) ↔
      ∀ g : G, f (g : G ⧸ basisSpan b) = ((φ g : G') : G' ⧸ basisSpan b') := by
    intro f
    have hΦe : ∀ g, (Φ (e g) : (G' ⧸ basisSpan b') × (Fin r → ℚ)) =
        (((φ g : G') : G' ⧸ basisSpan b'), coord hb g) := by
      intro g
      simp only [Φ, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
      rw [he', show coord hb' (φ g) =
          coord hb g from PairsAux.coord_map hb hb' φ.toAddMonoidHom hφ g]
    constructor
    · intro h g
      have := h (e g)
      rw [hΦe, he] at this
      exact (congrArg Prod.fst this).symm
    · intro h y
      obtain ⟨g, rfl⟩ := e.surjective y
      rw [hΦe, he, h]
  obtain ⟨f, ⟨h1, h2⟩, huniq⟩ := existsUnique_pairEquiv_of_pullback
    (isAddTorsion_quotient_basisSpan hb) Φ hΦb
  exact ⟨f, ⟨h1, (hΦ f).1 h2⟩, fun f₂ ⟨h1₂, h2₂⟩ => huniq f₂ ⟨h1₂, (hΦ f₂).2 h2₂⟩⟩

/-- An element is determined by its images `x/1` in all localizations `G_(p)`. -/
theorem eq_of_forall_loc {x y : G}
    (h : ∀ (p : ℕ) [Fact p.Prime], (LocalizedModule.mk x 1 : Loc p G) = LocalizedModule.mk y 1) :
    x = y := by
  let S : Ideal ℤ := LinearMap.ker (LinearMap.toSpanSingleton ℤ G (x - y))
  have hS : ∀ n : ℤ, n ∈ S ↔ n • (x - y) = 0 := fun n => by simp [S]
  have h1 : (1 : ℤ) ∈ S := by
    refine PairsAux.one_mem_of_forall_prime S fun p _ => ?_
    obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.1 (h p)
    refine ⟨u, (hS _).2 ?_, mem_primeToP.1 u.2⟩
    simp only [Submonoid.smul_def, one_smul] at hu
    rw [smul_sub, hu, sub_self]
  rw [hS, one_smul, sub_eq_zero] at h1
  exact h1

namespace PairsAux

section Loc

variable {G G' : Type u} [AddCommGroup G] [AddCommGroup G'] (p : ℕ) [Fact p.Prime]

theorem mk_one_add (x y : G) :
    (LocalizedModule.mk (x + y) 1 : Loc p G) = LocalizedModule.mk x 1 + LocalizedModule.mk y 1 := by
  exact map_add (LocalizedModule.mkLinearMap (primeToP p) G) x y

theorem mk_one_zsmul (n : ℤ) (x : G) :
    (LocalizedModule.mk (n • x) 1 : Loc p G) = n • (LocalizedModule.mk x 1 : Loc p G) := by
  exact map_zsmul (LocalizedModule.mkLinearMap (primeToP p) G) n x

theorem zsmul_mk (n : ℤ) (x : G) (s : primeToP p) :
    n • (LocalizedModule.mk x s : Loc p G) = LocalizedModule.mk (n • x) s := by
  have h1 := LocalizedModule.smul'_mk (S := primeToP p) n x s
  have h2 := OreLocalization.zsmul_eq_zsmul (R := ℤ) (S := primeToP p) (X := G) n
      (LocalizedModule.mk x s)
  exact h2.symm.trans h1

theorem mk_one_sum {ι : Type*} (t : Finset ι) (c : ι → ℤ) (v : ι → G) :
    (LocalizedModule.mk (∑ i ∈ t, c i • v i) 1 : Loc p G) = ∑ i ∈ t, c i •
    (LocalizedModule.mk (v i) 1 : Loc p G) :=
  (map_sum (LocalizedModule.mkLinearMap (primeToP p) G) _ _).trans
    (Finset.sum_congr rfl fun _ _ => map_zsmul (LocalizedModule.mkLinearMap (primeToP p) G) _ _)

theorem pow_mem_primeToP {ℓ p : ℕ} [Fact ℓ.Prime] [Fact p.Prime] (hne : ℓ ≠ p) (e : ℕ) :
    ((p : ℤ) ^ e) ∈ primeToP ℓ := by
  rw [mem_primeToP]
  intro h
  have h1 : ℓ ∣ p ^ e := by exact_mod_cast h
  exact hne ((Nat.prime_dvd_prime_iff_eq (Fact.out : ℓ.Prime) (Fact.out : p.Prime)).1
    ((Fact.out : ℓ.Prime).dvd_of_dvd_pow h1))

/-- Multiplication by `p ^ e` is injective on `G_(ℓ)` for `ℓ ≠ p`. -/
theorem eq_zero_of_pow_zsmul_eq_zero {ℓ p : ℕ} [Fact ℓ.Prime] [Fact p.Prime] (hne : ℓ ≠ p) (e : ℕ)
    (t : Loc ℓ G') (ht : ((p : ℤ) ^ e) • t = 0) : t = 0 := by
  induction t using LocalizedModule.induction_on with
  | h a s =>
    rw [zsmul_mk, ← LocalizedModule.zero_mk s, LocalizedModule.mk_eq] at ht
    obtain ⟨u, hu⟩ := ht
    rw [← LocalizedModule.zero_mk s, LocalizedModule.mk_eq]
    refine ⟨u * ⟨_, pow_mem_primeToP hne e⟩, ?_⟩
    simp only [Submonoid.smul_def, smul_zero, Submonoid.coe_mul] at hu ⊢
    rw [mul_smul, smul_comm ((p : ℤ) ^ e) (s : ℤ) a]
    exact hu

end Loc

/-- Local solvability: for each prime `p` some integer `n` prime to `p` has a global solution `y` of
`y/1 = g_ℓ(n x/1)` for all `ℓ`. -/
theorem local_solvable (hb : IsRationalBasis b)
    (g : ∀ (p : ℕ) [Fact p.Prime], Loc p G ≃+ Loc p G')
    (hg : ∀ (p : ℕ) [Fact p.Prime] (i : Fin r),
      g p (LocalizedModule.mk (b i) 1) = LocalizedModule.mk (b' i) 1)
    (x : G) (p : ℕ) [hp : Fact p.Prime] :
    ∃ n : ℤ, ¬ (p : ℤ) ∣ n ∧ ∃ y : G', ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      (LocalizedModule.mk y 1 : Loc ℓ G') = g ℓ (LocalizedModule.mk (n • x) 1) := by
  obtain ⟨n₀, hn₀, hx⟩ := hb.2 x
  obtain ⟨c, hc⟩ := exists_of_mem_basisSpan hx
  have hy₀ : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      g ℓ (LocalizedModule.mk ((n₀ : ℤ) • x) 1) = LocalizedModule.mk (∑ i, c i • b' i) 1 := by
    intro ℓ _
    rw [natCast_zsmul, hc, mk_one_sum, map_sum, mk_one_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, hg]
  set y₀ : G' := ∑ i, c i • b' i with hy₀def
  obtain ⟨e, m, hpm, hn₀eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn₀ p hp.out.ne_one
  refine ⟨(m : ℤ), fun h => hpm (by exact_mod_cast h), ?_⟩
  obtain ⟨z, s, hzs⟩ : ∃ (z : G') (s : primeToP p), g p (LocalizedModule.mk ((m : ℤ) • x) 1) =
      LocalizedModule.mk z s :=
    LocalizedModule.induction_on (β := fun t => ∃ (z : G') (s : primeToP p),
        t = LocalizedModule.mk z s)
      (fun z s => ⟨z, s, rfl⟩) _
  -- `p ^ e` times the solution is `y₀`
  have hpe : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ((p : ℤ) ^ e) • g ℓ (LocalizedModule.mk ((m : ℤ) • x) 1) =
      LocalizedModule.mk y₀ 1 := by
    intro ℓ _
    rw [← map_zsmul, ← mk_one_zsmul, smul_smul, ← hy₀ ℓ]
    congr 3
    rw [hn₀eq]; push_cast; rfl
  have h1 := hpe p
  rw [hzs, zsmul_mk, LocalizedModule.mk_eq] at h1
  obtain ⟨u, hu⟩ := h1
  simp only [Submonoid.smul_def, one_smul] at hu
  have hσ : (u : ℤ) * (s : ℤ) ∈ primeToP p := mul_mem u.2 s.2
  have hw : ((p : ℤ) ^ e) • ((u : ℤ) • z) = ((u : ℤ) * (s : ℤ)) • y₀ := by
    rw [smul_comm, hu, smul_smul]
  have hcop : IsCoprime ((p : ℤ) ^ e) ((u : ℤ) * (s : ℤ)) :=
    ((Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp.out).irreducible).2
      (mem_primeToP.1 hσ)).pow_left
  obtain ⟨β, α, hαβ⟩ := hcop
  refine ⟨α • ((u : ℤ) • z) + β • y₀, fun ℓ _ => ?_⟩
  have hy1 : ((u : ℤ) * (s : ℤ)) • (α • ((u : ℤ) • z) + β • y₀) = (u : ℤ) • z := by
    linear_combination (norm := module) hαβ • ((u : ℤ) • z) - β • hw
  have hy2 : ((p : ℤ) ^ e) • (α • ((u : ℤ) • z) + β • y₀) = y₀ := by
    linear_combination (norm := module) α • hw + hαβ • y₀
  have hmain : (LocalizedModule.mk (α • ((u : ℤ) • z) + β • y₀) 1 : Loc p G') =
      g p (LocalizedModule.mk ((m : ℤ) • x) 1) := by
    rw [hzs, LocalizedModule.mk_eq]
    refine ⟨u, ?_⟩
    simp only [Submonoid.smul_def, one_smul]
    rw [smul_smul]
    exact hy1
  rcases eq_or_ne ℓ p with rfl | hne
  · exact hmain
  · apply sub_eq_zero.1
    refine eq_zero_of_pow_zsmul_eq_zero hne e _ ?_
    rw [zsmul_sub, hpe ℓ, ← mk_one_zsmul, hy2, sub_self]

/-- The ideal of integers `n` such that `n x` has a global solution of the local problem. -/
def locIdeal (g : ∀ (p : ℕ) [Fact p.Prime], Loc p G ≃+ Loc p G') (x : G) : Ideal ℤ where
  carrier := {n | ∃ y : G', ∀ (p : ℕ) [Fact p.Prime],
    (LocalizedModule.mk y 1 : Loc p G') = g p (LocalizedModule.mk (n • x) 1)}
  add_mem' := by
    rintro n n' ⟨y, hy⟩ ⟨y', hy'⟩
    refine ⟨y + y', fun p _ => ?_⟩
    rw [mk_one_add, hy p, hy' p, add_zsmul, mk_one_add, map_add]
  zero_mem' := ⟨0, fun p _ => by simp⟩
  smul_mem' := by
    rintro c n ⟨y, hy⟩
    refine ⟨c • y, fun p _ => ?_⟩
    rw [mk_one_zsmul, hy p, ← map_zsmul, ← mk_one_zsmul, smul_eq_mul, mul_smul]

/-- Global solvability of `y/1 = g_p(x/1)` for all `p`. -/
theorem exists_global (hb : IsRationalBasis b)
    (g : ∀ (p : ℕ) [Fact p.Prime], Loc p G ≃+ Loc p G')
    (hg : ∀ (p : ℕ) [Fact p.Prime] (i : Fin r),
      g p (LocalizedModule.mk (b i) 1) = LocalizedModule.mk (b' i) 1) (x : G) :
    ∃ y : G', ∀ (p : ℕ) [Fact p.Prime],
      (LocalizedModule.mk y 1 : Loc p G') = g p (LocalizedModule.mk x 1) := by
  have h1 : (1 : ℤ) ∈ locIdeal g x := by
    refine one_mem_of_forall_prime _ fun p _ => ?_
    obtain ⟨n, hn, hy⟩ := local_solvable hb g hg x p
    exact ⟨n, hy, hn⟩
  obtain ⟨y, hy⟩ := h1
  exact ⟨y, fun p _ => by simpa using hy p⟩

end PairsAux

/-- **Lemma `lem:locglob`** (local to global). If for every prime `p` an isomorphism
`g_p : G_(p) → G'_(p)` maps `b̄/1` to `b̄'/1`, then there is a unique isomorphism `g : G → G'` with
`g(x)/1 = g_p(x/1)` for all `x` and all `p`; it maps `b̄` to `b̄'`. -/
theorem exists_unique_of_loc (hb : IsRationalBasis b) (hb' : IsRationalBasis b')
    (g : ∀ (p : ℕ) [Fact p.Prime], Loc p G ≃+ Loc p G')
    (hg : ∀ (p : ℕ) [Fact p.Prime] (i : Fin r),
      g p (LocalizedModule.mk (b i) 1) = LocalizedModule.mk (b' i) 1) :
    ∃ φ : G ≃+ G', (∀ i, φ (b i) = b' i) ∧
      (∀ (p : ℕ) [Fact p.Prime] (x : G), (LocalizedModule.mk (φ x) 1 : Loc p G') =
      g p (LocalizedModule.mk x 1)) ∧ ∀ ψ : G ≃+ G',
        (∀ (p : ℕ) [Fact p.Prime] (x : G), (LocalizedModule.mk (ψ x) 1 : Loc p G') =
        g p (LocalizedModule.mk x 1)) →
          ψ = φ := by
  choose φ₀ hφ₀ using PairsAux.exists_global hb g hg
  choose ψ₀ hψ₀ using PairsAux.exists_global hb' (fun p _ => (g p).symm)
    (fun p _ i => (g p).symm_apply_eq.2 (hg p i).symm)
  have hadd : ∀ x x', φ₀ (x + x') = φ₀ x + φ₀ x' := fun x x' =>
    eq_of_forall_loc fun p _ => by
      rw [hφ₀, PairsAux.mk_one_add p (φ₀ x) (φ₀ x'), hφ₀, hφ₀, PairsAux.mk_one_add p x x', map_add]
  have hleft : ∀ x, ψ₀ (φ₀ x) = x := fun x =>
    eq_of_forall_loc fun p _ => by rw [hψ₀, hφ₀, AddEquiv.symm_apply_apply]
  have hright : ∀ y, φ₀ (ψ₀ y) = y := fun y =>
    eq_of_forall_loc fun p _ => by rw [hφ₀, hψ₀, AddEquiv.apply_symm_apply]
  let φ : G ≃+ G' :=
    { toFun := φ₀, invFun := ψ₀, left_inv := hleft, right_inv := hright, map_add' := hadd }
  refine ⟨φ, fun i => eq_of_forall_loc fun p _ => (hφ₀ _ p).trans (hg p i), fun p _ x => hφ₀ x p,
    fun ψ hψ => AddEquiv.ext fun x => eq_of_forall_loc fun p _ => (hψ p x).trans (hφ₀ x p).symm⟩

end PartBGroups

end AbelianCC
