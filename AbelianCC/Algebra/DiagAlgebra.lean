import AbelianCC.Algebra.StdFacts

/-!
# The algebra of the diagonalization (paper, §4: Lemmas `lem:pull`, `lem:witness`, `lem:cert`,
`lem:swap`)

The algebraic part of the diagonalization; imports only `StdFacts.lean`, hence `Defs.lean` and
Mathlib. Source: the paper, §4.1–§4.3. Computability (the maps are computable, `W_i` is c.e., `λ`
is computable) is in `CompGroups.lean` and `DiagComp.lean`; the priority construction and Theorem
`thm:selfquot` are in `DiagSetup.lean` to `SelfQuot.lean`.

Notation: `p` is a prime, `α` an ordinal, and `U = p^α T_p(G)`. By `lem:std` (a)
(`pUlm_inf_primary`), `p^α T_p(G)`, the `α`-th Ulm subgroup of `T_p(G)`, is the subgroup
`p^α G ∩ T_p(G)` of `G`; this is `pAlphaTorsion G p α` (`pAlphaTorsion_eq_map` records the
identification). `pU` is `pMul p U`; for `a ∈ U`, "`a ∉ pU`" is the paper's "`a` has height exactly
`α`" (`U ∖ pU` is the set of elements of `T_p` of height exactly `α`).

**Lemma `lem:pull`.** *Let `g : G_i → G_j` be a composition of maps `q_{i₀}, q_{i₁}, …` [surjective
homomorphisms with kernel `⟨a_i⟩ ⊆ U_i`]. Then `g` is a computable surjection with finite kernel,
`ker g ⊆ U_i`, and `g⁻¹(U_j) = U_i`.*
Formalisation: `comap_pAlphaTorsion` (one map: a surjection with finite kernel inside `U` pulls `U'`
back to `U`; proof via `lem:std` (b), `pUlm_quotient_of_finite`) and `pull_comp` (such maps are
closed under composition).

**Lemma `lem:witness`.** *For every `i < d`, `W_i` is a c.e. subgroup of `U_i = p^α T_p(G_i)` and
its socle `W_i[p]` is infinite.* Here `H = ⋃_{m ≥ 1} ker f^m` for the map `f` once around a cycle
(`iterKer f`), and `W_i = g_i⁻¹(H)`.
Formalisation (the algebra; "c.e." is in `DiagComp.lean`): `iterKer_le` (`H ⊆ U`),
`infinite_socle_iterKer` (`H[p]` is infinite;
the proof uses `lem:std` (c), `exists_isCompl_divisiblePart_finite`), and `comap_iterKer_le`,
`infinite_socle_comap_iterKer` for `W = g⁻¹(H)`.

**Lemma `lem:cert`.** *Fix a vertex `c` on a cycle, `C = G_c`, `f = f_c`, `U = U_c`, `H = H_c`,
`L = ker f`. So `L` is a finite subgroup of `U`, `f⁻¹(U) = U`, and `a_C ∈ L ∖ pU`. For
`z ∈ T_p(C)[p]` define `λ(z) = py + (L ∩ pU)` where `f(y) = z`. (a) `λ` is a well defined computable
homomorphism, and `λ(z) = 0` for all `z ∈ U[p]`. Thus `λ(z) ≠ 0` certifies that `z ∉ p^α T_p(C)`.
(b) For every `h < ω` and every finite set `E ⊆ C` there is `t ∈ T_p(C)[p] ∖ E` with `λ(t) ≠ 0` and
`t ∈ p^h T_p(C)`.* Formalisation: `λ = certMap` on `C[p] = torsionBy C p` (which is `T_p(C)[p]`),
with values in `L/(L ∩ pU)` (`L ⧸ (pU).addSubgroupOf L`); defined by choice from `exists_certMap`,
which pins it down by `λ(z) = py + (L ∩ pU)` for every `y` with `f(y) = z` (`certMap_spec`). (a):
`certMap_eq_zero_of_mem`, `not_mem_of_certMap_ne_zero`; (b): `exists_certMap_ne_zero` (with
`t ∈ p^h C`, which for `t ∈ C[p]` is `t ∈ p^h T_p(C)`).

**Lemma `lem:swap`.** *Let `S ≤ D ≤ P` be finite subgroups and `z ∈ (K ∩ D) ∖ S` with `pz = 0`. Let
`ψ : D/S → ℚ/ℤ` be a homomorphism with `ψ(z + S) = 1/p + ℤ`, and let `p^M` be the order of the image
of its `p`-primary part `ψ_p` (so `M ≥ 1`). Let `t ∈ K` with `pt = 0`, `t ∈ p^{M−1}K` and `t ∉ D`.
Then there is an injective homomorphism `g : D → P` with `χ ∘ g = χ` which is the identity on `S`
and has `g(z) = z + t`.* (`K = ker χ ∩ P_p`.)
Formalisation, as the proof goes: the `p`-primary part `ψ_p`, scaled, is a homomorphism
`ψ : D → ℤ/p^M` vanishing on `S` with `ψ(z) = p^{M−1}` (`exists_swapChar`; this is where the
injectivity of `ℚ/ℤ` is used, e.g. Mathlib's `CharacterModule`); with `u ∈ K`, `p^M u = 0` and
`t = p^{M−1} u ∉ D`, the map `g = id + δ`, `δ(x) = ψ(x)·u`, is injective, preserves `χ` (as
`u ∈ ker χ`), fixes `S` and sends `z` to `z + t` (`exists_swap`). The statement holds for any
homomorphism `χ : P →+ V`.
-/

namespace AbelianCC

universe u

section Defs

variable (G : Type u) [AddCommGroup G]

/-- `U = p^α T_p(G)`, as the subgroup `p^α G ∩ T_p(G)` of `G`. -/
noncomputable def pAlphaTorsion (p : ℕ) (α : Ordinal.{u}) : AddSubgroup G :=
  pUlm G p α ⊓ primary G p

/-- `pAlphaTorsion G p α` is the `α`-th Ulm subgroup of `T_p(G)` (`lem:std` (a)). -/
theorem pAlphaTorsion_eq_map (p : ℕ) [Fact p.Prime] (α : Ordinal.{u}) :
    pAlphaTorsion G p α = (pUlm (primary G p) p α).map (primary G p).subtype :=
  pUlm_inf_primary (G := G) p α

end Defs

namespace DiagAux

variable {G G' : Type u} [AddCommGroup G] [AddCommGroup G'] {p : ℕ}

/-- Finite fibres: the preimage of a finite set under a homomorphism with finite kernel is
finite. -/
theorem finite_preimage (q : G →+ G') (hfin : (q.ker : Set G).Finite) {T : Set G'} (hT : T.Finite) :
    (q ⁻¹' T).Finite := by
  refine Set.Finite.preimage' hT fun b _ => ?_
  by_cases h : ∃ x₀, q x₀ = b
  · obtain ⟨x₀, hx₀⟩ := h
    refine (hfin.image (fun k => x₀ + k)).subset ?_
    intro x hx
    refine ⟨x - x₀, ?_, add_sub_cancel x₀ x⟩
    show q (x - x₀) = 0
    rw [map_sub]
    have : q x = b := hx
    rw [this, hx₀, sub_self]
  · convert Set.finite_empty
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    exact fun hx => h ⟨x, hx⟩

/-- If `q` is onto with finite kernel and `q x ∈ p^α G'`, then `q x = q y` for some `y ∈ p^α G`. -/
theorem exists_pUlm_of_map (q : G →+ G') (hq : Function.Surjective q)
    (hfin : (q.ker : Set G).Finite) {α : Ordinal.{u}} {x : G} (hx : q x ∈ pUlm G' p α) : ∃ y ∈
    pUlm G p α, q y = q x := by
  let e := QuotientAddGroup.quotientKerEquivOfSurjective q hq
  have h1 : e.symm (q x) ∈ pUlm (G ⧸ q.ker) p α :=
    map_pUlm_le e.symm.toAddMonoidHom p α ⟨q x, hx, rfl⟩
  have h2 : e.symm (q x) = QuotientAddGroup.mk x := by
    rw [AddEquiv.symm_apply_eq]; rfl
  rw [h2, pUlm_quotient_of_finite p q.ker hfin] at h1
  obtain ⟨y, hy, hyx⟩ := h1
  refine ⟨y, hy, ?_⟩
  have := QuotientAddGroup.eq.1 hyx
  rw [AddMonoidHom.mem_ker, map_add, map_neg, neg_add_eq_zero] at this
  exact this

end DiagAux

section Pull

variable {G G' G'' : Type u} [AddCommGroup G] [AddCommGroup G'] [AddCommGroup G''] {p : ℕ}
    [Fact p.Prime]
  {α : Ordinal.{u}}

/-- `lem:pull`, one map: a surjection with finite kernel contained in `U = p^α T_p(G)` pulls
`U' = p^α T_p(G')` back to `U`. -/
theorem comap_pAlphaTorsion (q : G →+ G') (hq : Function.Surjective q)
    (hfin : (q.ker : Set G).Finite) (hle : q.ker ≤ pAlphaTorsion G p α) :
    (pAlphaTorsion G' p α).comap q = pAlphaTorsion G p α := by
  ext x
  simp only [pAlphaTorsion, AddSubgroup.mem_comap, AddSubgroup.mem_inf]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨y, hy, hyx⟩ := DiagAux.exists_pUlm_of_map q hq hfin h1
    have hxy : x - y ∈ q.ker := by rw [AddMonoidHom.mem_ker, map_sub, hyx, sub_self]
    have hxy' := hle hxy
    refine ⟨?_, ?_⟩
    · have : x = (x - y) + y := by abel
      rw [this]
      exact add_mem hxy'.1 hy
    · obtain ⟨k, hk⟩ := mem_primary.1 h2
      have hker : p ^ k • x ∈ q.ker := by rw [AddMonoidHom.mem_ker, map_nsmul]; exact hk
      obtain ⟨j, hj⟩ := mem_primary.1 (hle hker).2
      exact mem_primary.2
          ⟨j + k, by rw [pow_add, mul_smul, smul_smul]; rw [← smul_smul]; simpa [smul_smul,
          ← pow_add, add_comm] using hj⟩
  · rintro ⟨h1, h2⟩
    refine ⟨map_pUlm_le q p α ⟨x, h1, rfl⟩, ?_⟩
    obtain ⟨k, hk⟩ := mem_primary.1 h2
    exact mem_primary.2 ⟨k, by rw [← map_nsmul, hk, map_zero]⟩

/-- `lem:pull`, compositions: surjections with finite kernel inside `U` are closed under composition
(given the preimage property of the first map). -/
theorem pull_comp (q₁ : G →+ G') (q₂ : G' →+ G'') (h₁ : Function.Surjective q₁)
    (h₂ : Function.Surjective q₂) (hfin₁ : (q₁.ker : Set G).Finite)
    (hfin₂ : (q₂.ker : Set G').Finite) (hle₁ : q₁.ker ≤ pAlphaTorsion G p α)
    (hle₂ : q₂.ker ≤ pAlphaTorsion G' p α) : Function.Surjective (q₂.comp q₁) ∧
    ((q₂.comp q₁).ker : Set G).Finite ∧
      (q₂.comp q₁).ker ≤ pAlphaTorsion G p α := by
  have hker : ((q₂.comp q₁).ker : Set G) = q₁ ⁻¹' (q₂.ker : Set G') := by
    ext x; simp
  refine ⟨h₂.comp h₁, ?_, ?_⟩
  · rw [hker]
    exact DiagAux.finite_preimage q₁ hfin₁ hfin₂
  · intro x hx
    have hx' : q₁ x ∈ q₂.ker := by
      have : x ∈ ((q₂.comp q₁).ker : Set G) := hx
      rw [hker] at this
      exact this
    rw [← comap_pAlphaTorsion q₁ h₁ hfin₁ hle₁]
    exact hle₂ hx'

end Pull

section Witness

variable {C G : Type u} [AddCommGroup C] [AddCommGroup G] {p : ℕ} [Fact p.Prime] {α : Ordinal.{u}}

/-- `H = ⋃_m ker f^m`, the elements killed by some iterate of `f`. -/
def iterKer (f : C →+ C) : AddSubgroup C where
  carrier := {x | ∃ m : ℕ, f^[m] x = 0}
  zero_mem' := ⟨0, rfl⟩
  add_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [iterate_map_add, add_comm m n, Function.iterate_add_apply, hm, iterate_map_zero, zero_add,
        add_comm n m,
      Function.iterate_add_apply, hn, iterate_map_zero]
  neg_mem' := by
    rintro x ⟨m, hm⟩
    exact ⟨m, by rw [iterate_map_neg, hm, neg_zero]⟩

theorem mem_iterKer {f : C →+ C} {x : C} : x ∈ iterKer f ↔ ∃ m : ℕ, f^[m] x = 0 :=
  Iff.rfl

namespace DiagAux

theorem map_mem_iterKer {f : C →+ C} {x : C} (hx : x ∈ iterKer f) : f x ∈ iterKer f := by
  obtain ⟨m, hm⟩ := hx
  refine ⟨m, ?_⟩
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hm, map_zero]

theorem exists_mem_iterKer_of_surjective {f : C →+ C} (hf : Function.Surjective f) {x : C}
    (hx : x ∈ iterKer f) : ∃ y ∈ iterKer f, f y = x := by
  obtain ⟨y, rfl⟩ := hf x
  obtain ⟨m, hm⟩ := hx
  exact ⟨y, ⟨m + 1, by rwa [Function.iterate_succ_apply]⟩, rfl⟩

theorem mem_iterKer_of_mem_ker {f : C →+ C} {x : C} (hx : x ∈ f.ker) : x ∈ iterKer f :=
  ⟨1, by simpa using hx⟩

end DiagAux

/-- `lem:witness`: `H ⊆ U` when `f` is a surjection with finite kernel inside `U`. -/
theorem iterKer_le (f : C →+ C) (hf : Function.Surjective f) (hfin : (f.ker : Set C).Finite)
    (hle : f.ker ≤ pAlphaTorsion C p α) : iterKer f ≤ pAlphaTorsion C p α := by
  have hpre := comap_pAlphaTorsion f hf hfin hle
  have key : ∀ (m : ℕ) (x : C), f^[m] x ∈ pAlphaTorsion C p α → x ∈ pAlphaTorsion C p α := by
    intro m
    induction m with
    | zero => exact fun x hx => hx
    | succ m ih =>
      intro x hx
      have : f x ∈ pAlphaTorsion C p α := ih _ (by rwa [Function.iterate_succ_apply] at hx)
      rw [← hpre]; exact this
  rintro x ⟨m, hm⟩
  exact key m x (by rw [hm]; exact zero_mem _)

/-- `lem:witness`: the socle `H[p]` is infinite, when `ker f` contains an element `a ∈ U ∖ pU` (of
height exactly `α`). -/
theorem infinite_socle_iterKer (f : C →+ C) (hf : Function.Surjective f)
    (hfin : (f.ker : Set C).Finite) (hle : f.ker ≤ pAlphaTorsion C p α) {a : C} (ha : a ∈ f.ker)
    (haU : a ∉ pMul p (pAlphaTorsion C p α)) :
    ((iterKer f ⊓ torsionBy C p : AddSubgroup C) : Set C).Infinite := by
  intro hfinite
  have hHU := iterKer_le f hf hfin hle
  have hHp : iterKer f ≤ primary C p := fun x hx => (hHU hx).2
  let fH : iterKer f →+ iterKer f :=
    (f.comp (iterKer f).subtype).codRestrict (iterKer f) (fun x => DiagAux.map_mem_iterKer x.2)
  have hfH : Function.Surjective fH := by
    intro x
    obtain ⟨y, hy, hyx⟩ := DiagAux.exists_mem_iterKer_of_surjective hf x.2
    exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
  have hprim : primary (iterKer f) p = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨k, hk⟩ := mem_primary.1 (hHp x.2)
    exact mem_primary.2 ⟨k, Subtype.ext (by simpa using hk)⟩
  have hsoc : (torsionBy (iterKer f) p : Set (iterKer f)).Finite := by
    refine (hfinite.preimage Subtype.val_injective.injOn).subset ?_
    intro x hx
    have hx' : p • x = 0 := mem_torsionBy.1 hx
    refine AddSubgroup.mem_inf.2 ⟨x.2, ?_⟩
    rw [mem_torsionBy]
    simpa using congrArg Subtype.val hx'
  obtain ⟨F, hF, hFfin⟩ := exists_isCompl_divisiblePart_finite p hprim hsoc
  set D := divisiblePart (iterKer f) with hD
  have hDdiv : IsDivisible D := isDivisible_divisiblePart
  have hDD : D ≤ D.comap fH := by
    intro x hx
    have hdiv : IsDivisible (D.map fH) := by
      rintro _ ⟨d, hd, rfl⟩ n hn
      obtain ⟨e, he, hen⟩ := hDdiv d hd n hn
      exact ⟨fH e, ⟨e, he, rfl⟩, by rw [← map_nsmul, hen]⟩
    exact le_divisiblePart hdiv ⟨x, hx, rfl⟩
  let fbar : (iterKer f) ⧸ D →+ (iterKer f) ⧸ D := QuotientAddGroup.map D D fH hDD
  have hfin' : Finite ((iterKer f) ⧸ D) := by
    refine @Finite.of_surjective _ _ hFfin
        (fun x : F => (QuotientAddGroup.mk (x : iterKer f) : (iterKer f) ⧸ D)) ?_
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    have hx : x ∈ D ⊔ F := by rw [hF.sup_eq_top]; trivial
    obtain ⟨d, hd, e, he, hde⟩ := AddSubgroup.mem_sup.1 hx
    refine ⟨⟨e, he⟩, ?_⟩
    apply QuotientAddGroup.eq.2
    have : -e + x = d := by rw [← hde]; abel
    rw [this]; exact hd
  have hfbar : Function.Surjective fbar := by
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    obtain ⟨y, rfl⟩ := hfH x
    exact ⟨QuotientAddGroup.mk y, rfl⟩
  have hinj : Function.Injective fbar := Finite.injective_iff_surjective.2 hfbar
  let aH : iterKer f := ⟨a, DiagAux.mem_iterKer_of_mem_ker ha⟩
  have haD : aH ∈ D := by
    have h1 : fbar (QuotientAddGroup.mk aH) = fbar 0 := by
      rw [map_zero]
      show (QuotientAddGroup.mk (fH aH) : (iterKer f) ⧸ D) = 0
      have : fH aH = 0 := Subtype.ext (by simpa [fH] using (AddMonoidHom.mem_ker.1 ha))
      rw [this]; rfl
    have h2 := hinj h1
    exact (QuotientAddGroup.eq_zero_iff _).1 h2
  obtain ⟨d, hd, hda⟩ := hDdiv aH haD p (Fact.out : p.Prime).ne_zero
  apply haU
  refine mem_pMul.2 ⟨(d : C), hHU d.2, ?_⟩
  simpa [aH] using congrArg Subtype.val hda

/-- `lem:witness` for `W = g⁻¹(H)`: inside `U_G`. -/
theorem comap_iterKer_le (f : C →+ C) (hf : Function.Surjective f) (hfin : (f.ker : Set C).Finite)
    (hle : f.ker ≤ pAlphaTorsion C p α) (g : G →+ C) (hg : Function.Surjective g)
    (hgfin : (g.ker : Set G).Finite) (hgle : g.ker ≤ pAlphaTorsion G p α) : (iterKer f).comap g ≤
    pAlphaTorsion G p α := by
  intro x hx
  have h1 : g x ∈ pAlphaTorsion C p α := iterKer_le f hf hfin hle hx
  rw [← comap_pAlphaTorsion g hg hgfin hgle]
  exact h1

/-- `lem:witness` for `W = g⁻¹(H)`: its socle `W[p]` is infinite. -/
theorem infinite_socle_comap_iterKer (f : C →+ C) (hf : Function.Surjective f)
    (hfin : (f.ker : Set C).Finite) (hle : f.ker ≤ pAlphaTorsion C p α) {a : C} (ha : a ∈ f.ker)
    (haU : a ∉ pMul p (pAlphaTorsion C p α)) (g : G →+ C) (hg : Function.Surjective g)
    (hgfin : (g.ker : Set G).Finite) :
    (((iterKer f).comap g ⊓ torsionBy G p : AddSubgroup G) : Set G).Infinite := by
  intro hS
  have hinf := infinite_socle_iterKer f hf hfin hle ha haU
  set Y : AddSubgroup G := (iterKer f ⊓ torsionBy C p).comap g with hY
  let q : Y →+ G := (nsmulAddMonoidHom p).comp Y.subtype
  have hqker : (q.ker : Set Y).Finite := by
    refine (hS.preimage Subtype.val_injective.injOn).subset ?_
    intro y hy
    have hy' : p • (y : G) = 0 := by simpa [q] using (AddMonoidHom.mem_ker.1 hy)
    refine AddSubgroup.mem_inf.2 ⟨?_, mem_torsionBy.2 hy'⟩
    exact (AddSubgroup.mem_inf.1 y.2).1
  have hpre := DiagAux.finite_preimage q hqker hgfin
  have hunivY : (q ⁻¹' (g.ker : Set G)) = Set.univ := by
    ext y
    simp only [Set.mem_preimage, SetLike.mem_coe, AddMonoidHom.mem_ker, Set.mem_univ, iff_true]
    have : p • g y = 0 := mem_torsionBy.1 (AddSubgroup.mem_inf.1 y.2).2
    simpa [q, map_nsmul] using this
  rw [hunivY] at hpre
  have hYfin : Finite Y := Set.finite_univ_iff.1 hpre
  have himg : ((iterKer f ⊓ torsionBy C p : AddSubgroup C) : Set C) ⊆
      g '' (Set.range (Y.subtype)) := by
    intro c hc
    obtain ⟨x, rfl⟩ := hg c
    exact ⟨x, ⟨⟨x, hc⟩, rfl⟩, rfl⟩
  exact hinf ((Set.finite_range Y.subtype).image g |>.subset himg)

end Witness

section Cert

variable {C : Type u} [AddCommGroup C] {p : ℕ} [Fact p.Prime] {α : Ordinal.{u}} {f : C →+ C}

/-- `lem:cert` (a), well-definedness: a homomorphism `λ : C[p] → L/(L ∩ pU)` with
`λ(z) = py + (L ∩ pU)` for every `y` with `f(y) = z` (`L = ker f ⊆ U`). -/
theorem exists_certMap (hf : Function.Surjective f) (hLU : f.ker ≤ pAlphaTorsion C p α) :
    ∃ cert : torsionBy C p →+ (f.ker ⧸ (pMul p (pAlphaTorsion C p α)).addSubgroupOf f.ker),
      ∀ (z : torsionBy C p) (y : C) (hy : f y = z) (hpy : p • y ∈ f.ker),
        cert z = QuotientAddGroup.mk (⟨p • y, hpy⟩ : f.ker) := by
  classical
  set B : AddSubgroup C := (torsionBy C p).comap f with hB
  have hBmem : ∀ y : B, p • (y : C) ∈ f.ker := by
    intro y
    have : p • f y = 0 := mem_torsionBy.1 y.2
    rw [AddMonoidHom.mem_ker, map_nsmul]; exact this
  let φ : B →+ (f.ker ⧸ (pMul p (pAlphaTorsion C p α)).addSubgroupOf f.ker) :=
    (QuotientAddGroup.mk' _).comp
      (((nsmulAddMonoidHom (α := C) p).comp B.subtype).codRestrict f.ker hBmem)
  have hφ : ∀ y : B, φ y = QuotientAddGroup.mk (⟨p • (y : C), hBmem y⟩ : f.ker) := fun y => rfl
  let ψ : B →+ torsionBy C p := (f.comp B.subtype).codRestrict (torsionBy C p) (fun y => y.2)
  have hψ : Function.Surjective ψ := by
    intro z
    obtain ⟨y, hy⟩ := hf (z : C)
    exact ⟨⟨y, by rw [hB, AddSubgroup.mem_comap, hy]; exact z.2⟩, Subtype.ext hy⟩
  have hwd : ∀ y y' : B, ψ y = ψ y' → φ y = φ y' := by
    intro y y' h
    have h1 : f (y - y' : B) = 0 := by
      have hψapp : ∀ y : B, ((ψ y : torsionBy C p) : C) = f y := fun y => rfl
      have := congrArg Subtype.val h
      rw [hψapp, hψapp] at this
      rw [AddSubgroup.coe_sub, map_sub, this, sub_self]
    have h2 : φ (y - y') = 0 := by
      rw [hφ]
      refine (QuotientAddGroup.eq_zero_iff _).2 ?_
      rw [AddSubgroup.mem_addSubgroupOf]
      refine mem_pMul.2 ⟨((y - y' : B) : C), hLU h1, rfl⟩
    rw [map_sub, sub_eq_zero] at h2
    exact h2
  let cert : torsionBy C p →+ (f.ker ⧸ (pMul p (pAlphaTorsion C p α)).addSubgroupOf f.ker) :=
    AddMonoidHom.mk' (fun z => φ (Function.surjInv hψ z)) (by
      intro z z'
      rw [← map_add]
      apply hwd
      rw [map_add, Function.surjInv_eq hψ, Function.surjInv_eq hψ, Function.surjInv_eq hψ])
  refine ⟨cert, fun z y hy hpy => ?_⟩
  have hyB : y ∈ B := by rw [hB, AddSubgroup.mem_comap, hy]; exact z.2
  have : cert z = φ ⟨y, hyB⟩ := by
    show φ (Function.surjInv hψ z) = _
    apply hwd
    rw [Function.surjInv_eq hψ]
    exact Subtype.ext hy.symm
  rw [this]; rfl

/-- The certificate `λ` of `lem:cert` (`exists_certMap`). -/
noncomputable def certMap (hf : Function.Surjective f) (hLU : f.ker ≤ pAlphaTorsion C p α) :
    torsionBy C p →+ (f.ker ⧸ (pMul p (pAlphaTorsion C p α)).addSubgroupOf f.ker) :=
  (exists_certMap hf hLU).choose

theorem certMap_spec (hf : Function.Surjective f) (hLU : f.ker ≤ pAlphaTorsion C p α)
    (z : torsionBy C p) (y : C) (hy : f y = z) (hpy : p • y ∈ f.ker) : certMap hf hLU z =
    QuotientAddGroup.mk (⟨p • y, hpy⟩ : f.ker) :=
  (exists_certMap hf hLU).choose_spec z y hy hpy

/-- `lem:cert` (a): `λ` vanishes on `U[p]` (given `f⁻¹(U) = U`). -/
theorem certMap_eq_zero_of_mem (hf : Function.Surjective f) (hLU : f.ker ≤ pAlphaTorsion C p α)
    (hpre : (pAlphaTorsion C p α).comap f = pAlphaTorsion C p α) (z : torsionBy C p)
    (hz : (z : C) ∈ pAlphaTorsion C p α) : certMap hf hLU z = 0 := by
  obtain ⟨y, hy⟩ := hf (z : C)
  have hyU : y ∈ pAlphaTorsion C p α := by
    rw [← hpre]; show f y ∈ pAlphaTorsion C p α; rw [hy]; exact hz
  have hpy : p • y ∈ f.ker := by
    have : p • (z : C) = 0 := mem_torsionBy.1 z.2
    rw [AddMonoidHom.mem_ker, map_nsmul, hy]; exact this
  rw [certMap_spec hf hLU z y hy hpy]
  refine (QuotientAddGroup.eq_zero_iff _).2 ?_
  rw [AddSubgroup.mem_addSubgroupOf]
  exact mem_pMul.2 ⟨y, hyU, rfl⟩

/-- `lem:cert` (a): `λ(z) ≠ 0` certifies `z ∉ p^α T_p(C)`. -/
theorem not_mem_of_certMap_ne_zero (hf : Function.Surjective f) (hLU : f.ker ≤ pAlphaTorsion C p α)
    (hpre : (pAlphaTorsion C p α).comap f = pAlphaTorsion C p α) (z : torsionBy C p)
    (hz : certMap hf hLU z ≠ 0) : (z : C) ∉ pAlphaTorsion C p α :=
  fun h => hz (certMap_eq_zero_of_mem hf hLU hpre z h)

/-- `lem:cert` (b): for every `h` and finite `E` there is `t ∈ C[p] ∖ E` with `λ(t) ≠ 0` and
`t ∈ p^h C`. Hypotheses:
`α ≥ ω`, `ker f` finite, inside `U`, `f⁻¹(U) = U`, `a ∈ ker f ∖ pU`, and `H[p]` infinite with
`H ⊆ U` (`lem:witness`). -/
theorem exists_certMap_ne_zero (hα : Ordinal.omega0 ≤ α) (hf : Function.Surjective f)
    (hLU : f.ker ≤ pAlphaTorsion C p α) (hpre : (pAlphaTorsion C p α).comap f = pAlphaTorsion C p α)
    {a : C} (ha : a ∈ f.ker) (haU : a ∉ pMul p (pAlphaTorsion C p α))
    (hH : ((iterKer f ⊓ torsionBy C p : AddSubgroup C) : Set C).Infinite)
    (hHU : iterKer f ≤ pAlphaTorsion C p α) (h : ℕ) (E : Finset C) :
    ∃ t : torsionBy C p, (t : C) ∉ E ∧ certMap hf hLU t ≠ 0 ∧ (t : C) ∈ pPow C p h := by
  classical
  have hUle : ∀ n : ℕ, pAlphaTorsion C p α ≤ pPow C p n := by
    intro n x hx
    have hle : ((n : ℕ) : Ordinal.{u}) ≤ α := ((Ordinal.natCast_lt_omega0 n).le).trans hα
    rw [← pUlm_natCast]
    exact pUlm_anti C p hle hx.1
  obtain ⟨w, hw⟩ := mem_pPow.1 (hUle (h + 1) (hLU ha))
  set y₀ : C := p ^ h • w with hy₀
  have hpy₀ : p • y₀ = a := by rw [hy₀, smul_smul, ← pow_succ']; exact hw
  have hpy₀L : p • y₀ ∈ f.ker := by rw [hpy₀]; exact ha
  have ht₀tors : p • f y₀ = 0 := by
    rw [← map_nsmul, hpy₀]; exact ha
  let t₀ : torsionBy C p := ⟨f y₀, mem_torsionBy.2 ht₀tors⟩
  have hct₀ : certMap hf hLU t₀ ≠ 0 := by
    rw [certMap_spec hf hLU t₀ y₀ rfl hpy₀L]
    intro h0
    have := (QuotientAddGroup.eq_zero_iff _).1 h0
    rw [AddSubgroup.mem_addSubgroupOf] at this
    apply haU
    simpa [hpy₀] using this
  have ht₀pow : (t₀ : C) ∈ pPow C p h := mem_pPow.2 ⟨f w, by
    show p ^ h • f w = f (p ^ h • w)
    rw [map_nsmul]⟩
  obtain ⟨η, hη, hηE⟩ := hH.exists_notMem_finset (E.image (fun e => e - (t₀ : C)))
  have hη' := AddSubgroup.mem_inf.1 hη
  have hηU : η ∈ pAlphaTorsion C p α := hHU hη'.1
  let ηt : torsionBy C p := ⟨η, hη'.2⟩
  refine ⟨t₀ + ηt, ?_, ?_, ?_⟩
  · intro hmem
    apply hηE
    rw [Finset.mem_image]
    exact ⟨_, hmem, by simp [ηt]⟩
  · rw [map_add, certMap_eq_zero_of_mem hf hLU hpre ηt hηU, add_zero]
    exact hct₀
  · exact add_mem ht₀pow (hUle h hηU)

end Cert

namespace DiagAux

theorem exists_zmodToCircle (n : ℕ) (hn : n ≠ 0) :
    ∃ ι : ZMod n →+ AddCircle (1 : ℚ), Function.Injective ι ∧
      ∀ t : ℤ, ι (t : ZMod n) = (((t : ℚ) / n : ℚ) : AddCircle (1 : ℚ)) := by
  let f : ℤ →+ AddCircle (1 : ℚ) :=
    AddMonoidHom.mk' (fun t : ℤ => (((t : ℚ) / n : ℚ) : AddCircle (1 : ℚ))) (by
      intro a b
      rw [← QuotientAddGroup.mk_add]
      push_cast
      rw [add_div])
  have hf : f n = 0 := by
    show (((n : ℤ) : ℚ) / n : ℚ) = (0 : AddCircle (1 : ℚ))
    have : (((n : ℤ) : ℚ) / n : ℚ) = 1 := by
      push_cast; exact div_self (by exact_mod_cast hn)
    rw [this]
    exact AddCircle.coe_period 1
  refine ⟨ZMod.lift n ⟨f, hf⟩, ?_, fun t => ZMod.lift_coe n ⟨f, hf⟩ t⟩
  rw [injective_iff_map_eq_zero]
  intro k hk
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective k
  rw [ZMod.lift_coe] at hk
  have hk' : (((t : ℚ) / n : ℚ) : AddCircle (1 : ℚ)) = 0 := hk
  rw [AddCircle.coe_eq_zero_iff] at hk'
  obtain ⟨s, hs⟩ := hk'
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨s, ?_⟩
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have : (t : ℚ) = s * n := by
    field_simp at hs
    simpa [mul_comm] using hs.symm
  exact_mod_cast (by rw [this]; ring : (t : ℚ) = n * s)

theorem exists_int_of_nsmul_eq_zero (n : ℕ) (hn : n ≠ 0) (y : AddCircle (1 : ℚ)) (hy : n • y = 0) :
    ∃ t : ℤ, y = (((t : ℚ) / n : ℚ) : AddCircle (1 : ℚ)) := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective y
  have : (((n • q : ℚ)) : AddCircle (1 : ℚ)) = 0 := by
    rw [← hy]; rfl
  rw [AddCircle.coe_eq_zero_iff] at this
  obtain ⟨t, ht⟩ := this
  refine ⟨t, ?_⟩
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have : q = t / n := by
    rw [eq_div_iff hn']
    simpa [mul_comm] using ht.symm
  rw [this]

theorem exists_int_of_nsmul_eq_zero_ne (p : ℕ) [Fact p.Prime] (y : AddCircle (1 : ℚ))
    (hy : p • y = 0) (hy0 : y ≠ 0) : ∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ y =
    (((t : ℚ) / p : ℚ) : AddCircle (1 : ℚ)) := by
  obtain ⟨t, ht⟩ := exists_int_of_nsmul_eq_zero p (Fact.out : p.Prime).ne_zero y hy
  refine ⟨t, ?_, ht⟩
  rintro ⟨s, rfl⟩
  apply hy0
  rw [ht]
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : (((p * s : ℤ) : ℚ) / p) = (s : ℚ) := by push_cast; field_simp
  rw [this]
  exact (AddCircle.coe_eq_zero_iff _).2 ⟨s, by simp⟩


theorem circle_eq_of_eq_add_int (a b : ℚ) (s : ℤ) (h : a = b + s) :
    (a : AddCircle (1 : ℚ)) = (b : AddCircle (1 : ℚ)) := by
  rw [h, QuotientAddGroup.mk_add]
  have : ((s : ℚ) : AddCircle (1 : ℚ)) = 0 := (AddCircle.coe_eq_zero_iff _).2 ⟨s, by simp⟩
  rw [this, add_zero]

end DiagAux

section Swap

variable {P V : Type u} [AddCommGroup P] [AddCommGroup V] {p : ℕ} [Fact p.Prime]

/-- `lem:swap`, the character: for finite `S ≤ D` and `z ∈ D ∖ S` with `pz ∈ S`, there are `M ≥ 1`
and a homomorphism `ψ : D → ℤ/p^M` vanishing on `S` with `ψ(z) = p^{M−1}` (the `p`-primary part of a
character `D/S → ℚ/ℤ` with `ψ(z + S) = 1/p`). -/
theorem exists_swapChar {S D : AddSubgroup P} (hSD : S ≤ D) (hD : (D : Set P).Finite) {z : P}
    (hzD : z ∈ D) (hzS : z ∉ S) (hpz : p • z ∈ S) :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ ψ : D →+ ZMod (p ^ M), (∀ x : D, (x : P) ∈ S → ψ x = 0) ∧
      ψ ⟨z, hzD⟩ = ((p ^ (M - 1) : ℕ) : ZMod (p ^ M)) := by
  classical
  have hp : p.Prime := Fact.out
  have : Finite D := hD.to_subtype
  let S' : AddSubgroup D := S.addSubgroupOf D
  let π : D →+ D ⧸ S' := QuotientAddGroup.mk' S'
  have hπ : ∀ x : D, π x = 0 ↔ (x : P) ∈ S := fun x => by
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  set w : D ⧸ S' := π ⟨z, hzD⟩ with hw
  have hw0 : w ≠ 0 := fun h => hzS ((hπ ⟨z, hzD⟩).1 h)
  have hpw : p • w = 0 := by
    rw [hw, ← map_nsmul, hπ]; exact hpz
  have hord : addOrderOf w = p := addOrderOf_eq_prime hpw hw0
  have hcard : p ∣ Nat.card (D ⧸ S') := hord ▸ addOrderOf_dvd_natCard w
  obtain ⟨M, m, hpm, hMm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.card_pos (α := D ⧸ S')).ne' p
      hp.ne_one
  have hM : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; simp at hMm; rw [hMm] at hcard; exact absurd hcard hpm
    · exact h
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hw0
  obtain ⟨n, hn, hcn⟩ := DiagAux.exists_int_of_nsmul_eq_zero_ne p (c w)
    (by rw [← map_nsmul, hpw, map_zero]) hc
  have hpint : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hcop : IsCoprime ((m : ℤ) * n) (p : ℤ) := by
    refine IsCoprime.mul_left ?_ ?_
    · exact (hpint.coprime_iff_not_dvd.2 (by exact_mod_cast hpm)).symm
    · exact (hpint.coprime_iff_not_dvd.2 hn).symm
  obtain ⟨k, s, hks⟩ := hcop
  let θ : D ⧸ S' →+ AddCircle (1 : ℚ) := AddMonoidHom.mk' (fun a => (k * m : ℤ) • c a) (by
    intro a b; rw [map_add, smul_add])
  have hθtors : ∀ a, (p ^ M) • θ a = 0 := by
    intro a
    have h1 : (p ^ M * m) • c a = 0 := by
      rw [← map_nsmul, ← hMm, card_nsmul_eq_zero', map_zero]
    show (p ^ M) • (k * m : ℤ) • c a = 0
    rw [← natCast_zsmul, ← mul_smul]
    have : ((p ^ M : ℕ) : ℤ) * (k * m) = k * ((p ^ M * m : ℕ) : ℤ) := by push_cast; ring
    rw [this, mul_smul, natCast_zsmul, h1, smul_zero]
  have hpM : p ^ M ≠ 0 := pow_ne_zero _ hp.ne_zero
  obtain ⟨ι, hι, hιt⟩ := DiagAux.exists_zmodToCircle (p ^ M) hpM
  have hrange : ∀ a, θ a ∈ ι.range := by
    intro a
    obtain ⟨t, ht⟩ := DiagAux.exists_int_of_nsmul_eq_zero (p ^ M) hpM (θ a) (hθtors a)
    exact ⟨(t : ZMod (p ^ M)), by rw [hιt, ht]⟩
  let e := AddMonoidHom.ofInjective hι
  let ψA : D ⧸ S' →+ ZMod (p ^ M) := e.symm.toAddMonoidHom.comp (θ.codRestrict ι.range hrange)
  have hψA : ∀ a, ι (ψA a) = θ a := fun a =>
      congrArg Subtype.val (e.apply_symm_apply ⟨θ a, hrange a⟩)
  refine ⟨M, hM, ψA.comp π, ?_, ?_⟩
  · intro x hx
    apply hι
    show ι (ψA (π x)) = ι 0
    rw [hψA, map_zero, (hπ x).2 hx, map_zero]
  · apply hι
    show ι (ψA w) = _
    rw [hψA]
    have hpM1 : ((p ^ (M - 1) : ℕ) : ZMod (p ^ M)) = (((p ^ (M - 1) : ℕ) : ℤ) : ZMod (p ^ M)) := by
      rw [Int.cast_natCast]
    rw [hpM1, hιt]
    show (k * m : ℤ) • c w = _
    rw [hcn]
    have h1 : ((k * m : ℤ) • (((n : ℚ) / p : ℚ) : AddCircle (1 : ℚ))) =
        ((((k * m : ℤ) • ((n : ℚ) / p) : ℚ)) : AddCircle (1 : ℚ)) :=
      (QuotientAddGroup.mk_zsmul _ _ _).symm
    rw [h1]
    refine DiagAux.circle_eq_of_eq_add_int _ _ (-s) ?_
    have hks' : (k : ℚ) * ((m : ℚ) * n) + s * p = 1 := by exact_mod_cast hks
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [zsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    rw [pow_succ]
    field_simp
    linear_combination hks'

/-- **Lemma `lem:swap`.** Let `S ≤ D ≤ P`, `ψ : D → ℤ/p^M` vanishing on `S`, and `u ∈ ker χ` with
`p^M u = 0` and `p^{M−1} u ∉ D`. Then `g = id + ψ(·)·u : D → P` is an injective homomorphism with
`χ ∘ g = χ`, the identity on `S`;
so `g(z) = z + p^{M−1} u` when `ψ(z) = p^{M−1}`. -/
theorem exists_swap (χ : P →+ V) {S D : AddSubgroup P} (hSD : S ≤ D) {M : ℕ} (ψ : D →+ ZMod (p ^ M))
    (hψS : ∀ x : D, (x : P) ∈ S → ψ x = 0) {u : P} (hu : χ u = 0) (hpu : p ^ M • u = 0)
    (ht : p ^ (M - 1) • u ∉ D) :
    ∃ g : D →+ P, Function.Injective g ∧ (∀ x : D, χ (g x) = χ x) ∧
    (∀ x : D, (x : P) ∈ S → g x = x) ∧
      ∀ x : D, g x = (x : P) + (ψ x).val • u := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ M) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hmod : ∀ n : ℕ, (n % p ^ M) • u = n • u := by
    intro n
    conv_rhs => rw [← Nat.mod_add_div n (p ^ M)]
    rw [add_smul, mul_comm, mul_smul, hpu, smul_zero, add_zero]
  let g : D →+ P := AddMonoidHom.mk' (fun x : D => (x : P) + (ψ x).val • u) (by
    intro x y
    rw [map_add, ZMod.val_add, hmod, add_smul, AddSubgroup.coe_add]
    abel)
  have hg : ∀ x : D, g x = (x : P) + (ψ x).val • u := fun x => rfl
  refine ⟨g, ?_, ?_, ?_, hg⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    rw [hg] at hx
    by_contra hx0
    set k := (ψ x).val with hk
    have hk0 : k ≠ 0 := by
      intro h0
      rw [h0, zero_smul, add_zero] at hx
      exact hx0 (Subtype.ext hx)
    have hklt : k < p ^ M := ZMod.val_lt _
    obtain ⟨j, k', hk', hkjk⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0 p hp.ne_one
    have hjM : j < M := by
      have : p ^ j ≤ k := by rw [hkjk]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero
          (by rintro rfl; simp at hkjk; exact hk0 hkjk))
      exact (Nat.pow_lt_pow_iff_right hp.one_lt).1 (lt_of_le_of_lt this hklt)
    have hDk : k • u ∈ D := by
      have : k • u = -(x : P) := eq_neg_of_add_eq_zero_right hx
      rw [this]; exact neg_mem x.2
    have hpint : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hcop : IsCoprime ((p : ℤ) ^ M) (k' : ℤ) :=
      (hpint.coprime_iff_not_dvd.2 (by exact_mod_cast hk')).pow_left
    obtain ⟨a, b, hab⟩ := hcop
    have e1 : (b * k' : ℤ) • u = u := by
      have : b * k' = 1 - a * ((p ^ M : ℕ) : ℤ) := by push_cast; linarith
      rw [this, sub_smul, one_smul, mul_smul, natCast_zsmul, hpu, smul_zero, sub_zero]
    have e2 : p ^ j • u ∈ D := by
      have : p ^ j • u = b • ((p ^ j * k' : ℕ) • u) := by
        conv_lhs => rw [← e1]
        have : ((p ^ j : ℕ) : ℤ) * (b * k') = b * ((p ^ j * k' : ℕ) : ℤ) := by push_cast; ring
        rw [← natCast_zsmul, ← mul_smul, this, mul_smul, natCast_zsmul]
      rw [this, ← hkjk]
      exact zsmul_mem hDk b
    apply ht
    have : p ^ (M - 1) • u = p ^ (M - 1 - j) • (p ^ j • u) := by
      rw [smul_smul, ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [this]
    exact nsmul_mem e2 _
  · intro x
    rw [hg, map_add, map_nsmul, hu, smul_zero, add_zero]
  · intro x hx
    rw [hg, hψS x hx, ZMod.val_zero, zero_smul, add_zero]

end Swap

end AbelianCC
