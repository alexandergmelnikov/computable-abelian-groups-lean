import AbelianCC.Algebra.UlmInvariants

/-!
# The extension theorem for modules over the `p`-adic integers (paper, §3.2.2: `lem:onepoint`,
`thm:ext`)

Imports `UlmInvariants.lean`, hence `PadicModules.lean`, `StdFacts.lean`, `Defs.lean` and Mathlib.
Source: the paper, §3.2.2, Lemma `lem:onepoint` (one-point extension) and Theorem `thm:ext`
(extension theorem, Kaplansky–Mackey style).

Throughout `p` is a prime, `O = ℤ_p` (`ℤ_[p]`), and `M`, `M'` are `O`-modules. Heights are those of
the underlying groups (`pUlm`). A *height-preserving* isomorphism `φ : S → S'` between submodules
satisfies `s ∈ p^ξ M ↔ φ s ∈ p^ξ M'` for every `s ∈ S` and every ordinal `ξ` (`IsHeightPreserving`);
this says `h_{M'}(φ s) = h_M(s)`, including height `∞`. `SameUlmInvariants p M M'` says that the
torsion submodules `T(M)` and `T(M')` have the same Ulm invariants `u_ξ` for all ordinals `ξ` and
the same `u_∞` (`UlmInvariants.lean`).

Results.
* `exists_extend_onePoint` (`lem:onepoint`): with equal Ulm invariants, a height-preserving
  isomorphism between finitely generated submodules extends over `S + Ox` whenever `x ∉ S` and
  `px ∈ S`. Proof as in the paper: by `lem:nice` (`exists_maxHeight_mem_coset`) choose `x₀ ∈ x + S`
  of maximal height `ξ`; find `y` with `py = φ(px₀)`, `h(y) = ξ`, `h(y + s') ≤ ξ` for `s' ∈ S'` and
  `y ∉ S'`, in three cases (`ξ = ∞`, using `u_∞`; `ξ < ∞` with a gap, using
  `f_ξ(M,S) = f_ξ(M',S') ≥ 1` from `lem:ugf`, `fInv_eq_of_heightPreserving`; `ξ < ∞` without a gap);
  then `s + j x₀ ↦ φ(s) + j y` is the extension.
* `exists_extend_linearEquiv` (`thm:ext`): for countably generated `M`, `M'` with equal Ulm
  invariants and finitely generated `S ≤ M`, `S' ≤ M'` with `M/S`, `M'/S'` torsion, every
  height-preserving isomorphism `S → S'` extends to an isomorphism `M → M'`. Proof: back-and-forth
  over countable generating sets, adjoining `p^{n-1} m, …, m` one at a time by `lem:onepoint` (and
  symmetrically with `φ⁻¹`); the union of the chain is the isomorphism.
-/

namespace AbelianCC

universe u

section Defs

variable {p : ℕ} [Fact p.Prime] {M M' : Type u} [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup M']
  [Module ℤ_[p] M']

/-- `φ : S → S'` preserves heights: `s ∈ p^ξ M ↔ φ s ∈ p^ξ M'` for all `s ∈ S` and all ordinals
`ξ`. -/
def IsHeightPreserving {S : Submodule ℤ_[p] M} {S' : Submodule ℤ_[p] M'} (φ : S ≃ₗ[ℤ_[p]] S') :
    Prop :=
  ∀ (s : S) (ξ : Ordinal.{u}), (s : M) ∈ pUlm M p ξ ↔ (φ s : M') ∈ pUlm M' p ξ

variable (p M M') in
/-- `T(M)` and `T(M')` have the same Ulm invariants: `u_ξ` for every ordinal `ξ`, and `u_∞`. -/
def SameUlmInvariants : Prop :=
  (∀ ξ : Ordinal.{u}, ulmInv (torsion M) p ξ = ulmInv (torsion M') p ξ) ∧
    ulmInvInfty (torsion M) p = ulmInvInfty (torsion M') p

end Defs

/-! ### Helper lemmas -/

section Helpers

variable {p : ℕ} [Fact p.Prime]

/-- A non-multiple of `p` in `ℤ_p` is a unit. -/
theorem isUnit_of_not_dvd_p {j : ℤ_[p]} (h : ¬ (p : ℤ_[p]) ∣ j) : IsUnit j := by
  by_contra hj
  apply h
  rw [← PadicInt.norm_lt_one_iff_dvd]
  have h1 : ‖j‖ ≠ 1 := fun h1 => hj (PadicInt.isUnit_iff.2 h1)
  exact lt_of_le_of_ne (PadicInt.norm_le_one j) h1

/-- If `x ∉ T` and `j • x ∈ T` then `p ∣ j`. -/
theorem dvd_p_of_smul_mem {N : Type u} [AddCommGroup N] [Module ℤ_[p] N] {T : Submodule ℤ_[p] N}
    {x : N} (hx : x ∉ T) {j : ℤ_[p]} (h : j • x ∈ T) : (p : ℤ_[p]) ∣ j := by
  by_contra hj
  have hu := isUnit_of_not_dvd_p hj
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  apply hx
  have := T.smul_mem v h
  rwa [smul_smul, mul_comm, hv, one_smul] at this

omit [Fact p.Prime] in
/-- An element not of height `∞` has an exact height `ξ`. -/
theorem exists_exact_height {N : Type u} [AddCommGroup N] {x : N} (hx : x ∉ pInfty N p) :
    ∃ ξ : Ordinal.{u}, x ∈ pUlm N p ξ ∧ x ∉ pUlm N p (ξ + 1) := by
  rw [mem_pInfty] at hx
  push Not at hx
  have hex : {α : Ordinal.{u} | x ∉ pUlm N p α}.Nonempty := hx
  let lam : Ordinal.{u} := sInf {α : Ordinal.{u} | x ∉ pUlm N p α}
  have hlam : x ∉ pUlm N p lam := csInf_mem hex
  have hlt : ∀ β < lam, x ∈ pUlm N p β := by
    intro β hβ
    by_contra h
    exact not_le.2 hβ (csInf_le' h)
  rcases Ordinal.zero_or_succ_or_isSuccLimit lam with h | ⟨μ, hμ⟩ | hlim
  · exfalso
    apply hlam
    rw [h, pUlm_zero]
    exact AddSubgroup.mem_top x
  · refine ⟨μ, hlt μ (by rw [← hμ]; exact Order.lt_succ μ), ?_⟩
    rw [← Order.succ_eq_add_one, hμ]
    exact hlam
  · exfalso
    apply hlam
    rw [pUlm_of_isSuccLimit N p hlim]
    simp only [AddSubgroup.mem_iInf]
    exact hlt

theorem fpDim_ne_zero_of_not_mem {G : Type u} [AddCommGroup G] {H K : AddSubgroup G}
    (hK : pMul p H ≤ K) {x : G} (hxH : x ∈ H) (hxK : x ∉ K) : fpDim p H K ≠ 0 := by
  have hnt : Nontrivial (FpQuot p H K) := by
    refine ⟨⟨QuotientAddGroup.mk ⟨x, hxH⟩, 0, ?_⟩⟩
    intro h
    rw [QuotientAddGroup.eq_zero_iff, mem_sup_pMul_iff p H K hK] at h
    exact hxK h
  exact (rank_pos (R := ZMod p) (M := FpQuot p H K)).ne'

theorem exists_not_mem_of_fpDim_ne_zero {G : Type u} [AddCommGroup G] {H K : AddSubgroup G}
    (hK : pMul p H ≤ K) (h : fpDim p H K ≠ 0) : ∃ x ∈ H, x ∉ K := by
  by_contra hcon
  push Not at hcon
  apply h
  have hs : Subsingleton (FpQuot p H K) := by
    refine subsingleton_of_forall_eq 0 (fun a => ?_)
    induction a using QuotientAddGroup.induction_on with
    | H x =>
      rw [QuotientAddGroup.eq_zero_iff, mem_sup_pMul_iff p H K hK]
      exact hcon x x.2
  exact rank_subsingleton' (ZMod p) (FpQuot p H K)

/-- `fpDim p H ⊥` depends only on `H` up to a bijective homomorphism, for `H` killed by `p`. -/
theorem fpDim_bot_congr {G G' : Type u} [AddCommGroup G] [AddCommGroup G'] {H : AddSubgroup G}
    {H' : AddSubgroup G'} (hH : H ≤ torsionBy G p) (hH' : H' ≤ torsionBy G' p) (μ : H →+ H')
    (hμ : Function.Bijective μ) : fpDim p H ⊥ = fpDim p H' ⊥ := by
  let _ : Module (ZMod p) H' :=
      AddCommGroup.zmodModule (fun x => Subtype.ext (mem_torsionBy.1 (hH' x.2)))
  have h1 : fpDim p H ⊥ = Module.rank (ZMod p) H' :=
    fpDim_eq_rank_of_hom p H ⊥ (pMul_le_of_le_torsionBy hH _) μ hμ.2 (fun x => by
      rw [AddSubgroup.mem_bot]
      constructor
      · intro h
        have : x = 0 := hμ.1 (by rw [h, map_zero])
        simp [this]
      · intro h
        have : x = 0 := Subtype.ext h
        rw [this, map_zero])
  have h2 : fpDim p H' ⊥ = Module.rank (ZMod p) H' :=
    fpDim_eq_rank_of_hom p H' ⊥ (pMul_le_of_le_torsionBy hH' _) (AddMonoidHom.id _)
        Function.surjective_id
      (fun x => by
        rw [AddSubgroup.mem_bot]
        constructor
        · intro h
          exact congrArg Subtype.val h
        · intro h
          exact Subtype.ext h)
  rw [h1, h2]

/-- A finitely generated `ℤ_p`-submodule has finite `𝔽_p`-dimension `fpDim`. -/
theorem fpDim_lt_aleph0_of_fg {M : Type u} [AddCommGroup M] [Module ℤ_[p] M] (H : Submodule ℤ_[p] M)
    (hH : H.FG) (K : AddSubgroup M) : fpDim p H.toAddSubgroup K < Cardinal.aleph0 := by
  obtain ⟨k, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hH
  have hvS : ∀ i, v i ∈ H.toAddSubgroup := fun i => by
    have : v i ∈ H := hv ▸ Submodule.subset_span ⟨i, rfl⟩
    exact this
  have hgen : ∀ x : H.toAddSubgroup, ∃ n : Fin k → ℕ, ∃ t : H.toAddSubgroup,
      x = ∑ i, n i • (⟨v i, hvS i⟩ : H.toAddSubgroup) + p • t := by
    intro x
    have hx : (x : M) ∈ Submodule.span ℤ_[p] (Set.range v) := by rw [hv]; exact x.2
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[p]).1 hx
    have hcd : ∀ i, ∃ n : ℕ, ∃ d : ℤ_[p], c i = n + p * d := by
      intro i
      obtain ⟨n, -, hn⟩ := PadicInt.exists_mem_range (c i)
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hn
      obtain ⟨d, hd⟩ := hn
      exact ⟨n, d, by linear_combination hd⟩
    choose n d hnd using hcd
    have ht : ∑ i, d i • v i ∈ H := Submodule.sum_mem _ fun i _ => H.smul_mem _ (by exact hvS i)
    refine ⟨n, ⟨∑ i, d i • v i, ht⟩, Subtype.ext ?_⟩
    simp only [AddSubgroup.coe_add, AddSubmonoidClass.coe_finsetSum, AddSubgroup.coe_nsmul]
    rw [← hc, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hnd i, add_smul, mul_smul]
    simp only [Nat.cast_smul_eq_nsmul]
  let N : AddSubgroup H.toAddSubgroup :=
    K.addSubgroupOf H.toAddSubgroup ⊔ pMul p (⊤ : AddSubgroup H.toAddSubgroup)
  let q : Fin k → FpQuot p H.toAddSubgroup K := fun i => QuotientAddGroup.mk ⟨v i, hvS i⟩
  have hfin : Module.Finite (ZMod p) (FpQuot p H.toAddSubgroup K) := by
    refine Module.finite_def.2 ?_
    have htop : Submodule.span (ZMod p) (Set.range q) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      induction y using QuotientAddGroup.induction_on with
      | H x =>
        obtain ⟨n, t, rfl⟩ := hgen x
        have hpt : (QuotientAddGroup.mk (p • t) : FpQuot p H.toAddSubgroup K) = 0 :=
          (QuotientAddGroup.eq_zero_iff _).2
            (AddSubgroup.mem_sup_right (mem_pMul.2 ⟨t, AddSubgroup.mem_top t, rfl⟩))
        have : (QuotientAddGroup.mk (∑ i, n i • (⟨v i, hvS i⟩ : H.toAddSubgroup) + p • t) :
            FpQuot p H.toAddSubgroup K) = ∑ i, n i • q i := by
          rw [QuotientAddGroup.mk_add, hpt, add_zero]
          have := map_sum (QuotientAddGroup.mk' N) (fun i => n i • (⟨v i, hvS i⟩ : H.toAddSubgroup))
            Finset.univ
          simp only [QuotientAddGroup.mk'_apply, map_nsmul] at this
          exact this
        rw [this]
        exact Submodule.sum_mem _ fun i _ =>
            nsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _
    rw [← htop]
    exact Submodule.fg_span (Set.finite_range q)
  exact Module.rank_lt_aleph0 (ZMod p) _

/-- A linear map with equal kernels induces an isomorphism of the ranges. -/
theorem exists_equiv_of_ker_eq {R A B B' : Type*} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup B'] [Module R B'] (f : A →ₗ[R] B) (f' : A →ₗ[R] B')
    (hker : LinearMap.ker f = LinearMap.ker f') (P : Submodule R B) (P' : Submodule R B')
    (hP : LinearMap.range f = P) (hP' : LinearMap.range f' = P') :
    ∃ e : P ≃ₗ[R] P', ∀ (a : A) (h : f a ∈ P), ((e ⟨f a, h⟩ : P') : B') = f' a := by
  subst hP hP'
  refine ⟨(f.quotKerEquivRange).symm.trans
      ((Submodule.quotEquivOfEq _ _ hker).trans f'.quotKerEquivRange),
    fun a h => ?_⟩
  have h1 : (⟨f a, h⟩ : LinearMap.range f) = f.quotKerEquivRange (Submodule.Quotient.mk a) := by
    apply Subtype.ext
    simp
  rw [h1]
  simp

end Helpers

section OnePointAux

variable {p : ℕ} [Fact p.Prime] {M M' : Type u} [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup M']
  [Module ℤ_[p] M'] {S : Submodule ℤ_[p] M} {S' : Submodule ℤ_[p] M'}

omit [Fact p.Prime] in
theorem add_mem_pUlm_iff_of_mem {N : Type u} [AddCommGroup N] {a : N} {ζ : Ordinal.{u}}
    (h : a ∈ pUlm N p ζ) (b : N) : a + b ∈ pUlm N p ζ ↔ b ∈ pUlm N p ζ :=
  ⟨fun h' => by simpa using sub_mem h' h, fun h' => add_mem h h'⟩

/-- `y` is a good partner for `x₀`: `p y = φ (p x₀)`, adding `x₀` to `s` and `y` to `φ s` have the
same heights, and `y ∉ S'`. (This packages the conditions (eq:y) of the paper.) -/
def Good (φ : S ≃ₗ[ℤ_[p]] S') (x₀ : M) (y : M') : Prop :=
  ∃ hp : p • x₀ ∈ S, ((φ ⟨p • x₀, hp⟩ : S') : M') = p • y ∧
    (∀ (s : S) (ζ : Ordinal.{u}), x₀ + (s : M) ∈ pUlm M p ζ ↔ y + (φ s : M') ∈ pUlm M' p ζ) ∧ y ∉ S'

theorem good_aux_level (φ : S ≃ₗ[ℤ_[p]] S') (hφ : IsHeightPreserving φ) {x₀ : M} {y : M'}
    {ξ : Ordinal.{u}} (hx : x₀ ∈ pUlm M p ξ) (hx' : ∀ s ∈ S, x₀ + s ∉ pUlm M p (ξ + 1))
    (hy : y ∈ pUlm M' p ξ) (hy' : ∀ s ∈ S', y + s ∉ pUlm M' p (ξ + 1)) (s : S) (ζ : Ordinal.{u}) :
    x₀ + (s : M) ∈ pUlm M p ζ ↔ y + (φ s : M') ∈ pUlm M' p ζ := by
  rcases le_or_gt ζ ξ with h | h
  · rw [add_mem_pUlm_iff_of_mem (pUlm_anti M p h hx), add_mem_pUlm_iff_of_mem (pUlm_anti M' p h hy)]
    exact hφ s ζ
  · have hle : ξ + 1 ≤ ζ := Order.add_one_le_of_lt h
    constructor
    · intro h1
      exact absurd (pUlm_anti M p hle h1) (hx' s s.2)
    · intro h1
      exact absurd (pUlm_anti M' p hle h1) (hy' _ (φ s).2)

theorem good_aux_infty (φ : S ≃ₗ[ℤ_[p]] S') (hφ : IsHeightPreserving φ) {x₀ : M} {y : M'}
    (hx : x₀ ∈ pInfty M p) (hy : y ∈ pInfty M' p) (s : S) (ζ : Ordinal.{u}) :
    x₀ + (s : M) ∈ pUlm M p ζ ↔ y + (φ s : M') ∈ pUlm M' p ζ := by
  rw [add_mem_pUlm_iff_of_mem (pInfty_le_pUlm M p ζ hx),
      add_mem_pUlm_iff_of_mem (pInfty_le_pUlm M' p ζ hy)]
  exact hφ s ζ

/-- Case `ξ < ∞` with a gap. -/
theorem exists_good_gap (hU : SameUlmInvariants p M M') (hS : S.FG) (hS' : S'.FG)
    (φ : S ≃ₗ[ℤ_[p]] S') (hφ : IsHeightPreserving φ) {x₁ : M} {ξ : Ordinal.{u}}
    (hx1 : x₁ ∈ pUlm M p ξ) (hlev : ∀ s ∈ S, x₁ + s ∉ pUlm M p (ξ + 1)) (hpS : p • x₁ ∈ S)
    (hgap : p • x₁ ∈ pUlm M p (ξ + 2)) : ∃ y, Good φ x₁ y := by
  rw [pUlm_two] at hgap
  obtain ⟨w, hw, hpw⟩ := mem_pMul.1 hgap
  have hwξ : w ∈ pUlm M p ξ := pUlm_anti M p le_self_add hw
  have ht1 : x₁ - w ∈ socleAt M p ξ :=
    mem_socleAt.2 ⟨sub_mem hx1 hwξ, by rw [nsmul_sub, hpw, sub_self]⟩
  have ht2 : x₁ - w ∉ relW S.toAddSubgroup p ξ := by
    intro h
    obtain ⟨⟨s, hs, z, hz, hsz⟩, -⟩ := mem_relW.1 h
    apply hlev (-s) (S.neg_mem hs)
    have : x₁ + -s = z + w := by
      have : x₁ = s + z + w := by rw [hsz]; abel
      rw [this]; abel
    rw [this]
    exact add_mem hz hw
  have hf : fInv S.toAddSubgroup p ξ ≠ 0 :=
    fpDim_ne_zero_of_not_mem (pMul_socleAt_le p ξ _) ht1 ht2
  have hf' : fInv S'.toAddSubgroup p ξ ≠ 0 := by
    rw [← fInv_eq_of_heightPreserving S S' hS hS' φ hφ ξ (hU.1 ξ)]
    exact hf
  obtain ⟨t', ht'1, ht'2⟩ := exists_not_mem_of_fpDim_ne_zero (pMul_socleAt_le p ξ _) hf'
  have hz2 : ((φ ⟨p • x₁, hpS⟩ : S') : M') ∈ pUlm M' p (ξ + 2) :=
    (hφ ⟨p • x₁, hpS⟩ (ξ + 2)).1 (by rw [pUlm_two]; exact mem_pMul.2 ⟨w, hw, hpw⟩)
  rw [pUlm_two] at hz2
  obtain ⟨y₀, hy₀, hpy₀⟩ := mem_pMul.1 hz2
  have hy₀ξ : y₀ ∈ pUlm M' p ξ := pUlm_anti M' p le_self_add hy₀
  obtain ⟨ht'a, ht'b⟩ := mem_socleAt.1 ht'1
  have hyξ : y₀ + t' ∈ pUlm M' p ξ := add_mem hy₀ξ ht'a
  have hy' : ∀ s ∈ S', y₀ + t' + s ∉ pUlm M' p (ξ + 1) := by
    intro s hs h
    apply ht'2
    refine mem_relW.2 ⟨⟨-s, S'.neg_mem hs, y₀ + t' + s - y₀, sub_mem h hy₀, ?_⟩, ht'1⟩
    abel
  have hnot : y₀ + t' ∉ S' := by
    intro h
    apply hy' (-(y₀ + t')) (S'.neg_mem h)
    rw [add_neg_cancel]
    exact zero_mem _
  refine ⟨y₀ + t', hpS, ?_, ?_, hnot⟩
  · rw [nsmul_add, hpy₀, ht'b, add_zero]
  · exact good_aux_level φ hφ hx1 hlev hyξ hy'

end OnePointAux

section OnePointAux2

variable {p : ℕ} [Fact p.Prime] {M M' : Type u} [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup M']
  [Module ℤ_[p] M'] {S : Submodule ℤ_[p] M} {S' : Submodule ℤ_[p] M'}

/-- Case `ξ < ∞` without a gap. -/
theorem exists_good_nogap (φ : S ≃ₗ[ℤ_[p]] S') (hφ : IsHeightPreserving φ) {x₀ : M}
    {ξ : Ordinal.{u}} (hx0 : x₀ ∈ pUlm M p ξ) (hlev : ∀ s ∈ S, x₀ + s ∉ pUlm M p (ξ + 1))
    (hpS : p • x₀ ∈ S) (hng : ∀ s ∈ S, x₀ + s ∈ pUlm M p ξ → p • (x₀ + s) ∉ pUlm M p (ξ + 2)) :
    ∃ y, Good φ x₀ y := by
  have hz1 : ((φ ⟨p • x₀, hpS⟩ : S') : M') ∈ pUlm M' p (ξ + 1) := by
    refine (hφ ⟨p • x₀, hpS⟩ (ξ + 1)).1 ?_
    rw [pUlm_add_one]
    exact mem_pMul.2 ⟨x₀, hx0, rfl⟩
  have hz2 : ((φ ⟨p • x₀, hpS⟩ : S') : M') ∉ pUlm M' p (ξ + 2) := by
    intro h
    have := (hφ ⟨p • x₀, hpS⟩ (ξ + 2)).2 h
    have h0 := hng 0 S.zero_mem (by simpa using hx0)
    apply h0
    simpa using this
  rw [pUlm_add_one] at hz1
  obtain ⟨y, hyξ, hpy⟩ := mem_pMul.1 hz1
  have hy1 : y ∉ pUlm M' p (ξ + 1) := by
    intro h
    apply hz2
    rw [← hpy, pUlm_two]
    exact mem_pMul.2 ⟨y, h, rfl⟩
  have hy' : ∀ s' ∈ S', y + s' ∉ pUlm M' p (ξ + 1) := by
    intro s' hs' h
    let s : S := φ.symm ⟨s', hs'⟩
    have hs : φ s = ⟨s', hs'⟩ := φ.apply_symm_apply _
    have hs'ξ : s' ∈ pUlm M' p ξ := by
      have h1 : y + s' ∈ pUlm M' p ξ := pUlm_anti M' p le_self_add h
      have := sub_mem h1 hyξ
      rwa [add_sub_cancel_left] at this
    have hsξ : (s : M) ∈ pUlm M p ξ := (hφ s ξ).2 (by rw [hs]; exact hs'ξ)
    apply hng s s.2 (add_mem hx0 hsξ)
    let u : S := ⟨p • x₀, hpS⟩ + p • s
    have hu : (u : M) = p • (x₀ + (s : M)) := by
      simp [u]
    have hφu : (φ u : M') = p • (y + s') := by
      have h1 : (φ u : M') = ((φ ⟨p • x₀, hpS⟩ : S') : M') + p • ((φ s : S') : M') := by
        simp [u]
      rw [h1, ← hpy, hs, nsmul_add]
    rw [← hu]
    refine (hφ u (ξ + 2)).2 ?_
    rw [hφu, pUlm_two]
    exact mem_pMul.2 ⟨y + s', h, rfl⟩
  have hnot : y ∉ S' := by
    intro h
    apply hy' (-y) (S'.neg_mem h)
    rw [add_neg_cancel]
    exact zero_mem _
  exact ⟨y, hpS, hpy.symm, good_aux_level φ hφ hx0 hlev hyξ hy', hnot⟩

end OnePointAux2

section OnePointAux3

variable {p : ℕ} [Fact p.Prime] {M M' : Type u} [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup M']
  [Module ℤ_[p] M'] {S : Submodule ℤ_[p] M} {S' : Submodule ℤ_[p] M'}

/-- Case `ξ = ∞`. -/
theorem exists_good_infty (hU : SameUlmInvariants p M M') (hS : S.FG) (φ : S ≃ₗ[ℤ_[p]] S')
    (hφ : IsHeightPreserving φ) {x₀ : M} (hx₀S : x₀ ∉ S) (hpS : p • x₀ ∈ S) (hx : x₀ ∈ pInfty M p) :
    ∃ y, Good φ x₀ y := by
  have hzI : ((φ ⟨p • x₀, hpS⟩ : S') : M') ∈ pInfty M' p := by
    rw [mem_pInfty]
    intro ζ
    refine (hφ ⟨p • x₀, hpS⟩ ζ).1 ?_
    exact pInfty_le_pUlm M p ζ (AddSubgroup.nsmul_mem _ hx p)
  have hzm : ((φ ⟨p • x₀, hpS⟩ : S') : M') ∈ pMul p (pInfty M' p) := by
    rw [pMul_pInfty]; exact hzI
  obtain ⟨y₀, hy₀I, hpy₀⟩ := mem_pMul.1 hzm
  by_cases hex : ∃ y, y ∈ pInfty M' p ∧ p • y = ((φ ⟨p • x₀, hpS⟩ : S') : M') ∧ y ∉ S'
  · obtain ⟨y, hyI, hpy, hyS⟩ := hex
    exact ⟨y, hpS, hpy.symm, good_aux_infty φ hφ hx hyI, hyS⟩
  · exfalso
    push Not at hex
    have hy₀S : y₀ ∈ S' := hex y₀ hy₀I hpy₀
    have hV'S' : ∀ v : M', v ∈ pInfty M' p → p • v = 0 → v ∈ S' := by
      intro v hvI hvt
      have h1 : y₀ + v ∈ S' :=
          hex (y₀ + v) (add_mem hy₀I hvI) (by rw [nsmul_add, hpy₀, hvt, add_zero])
      have := sub_mem h1 hy₀S
      rwa [add_sub_cancel_left] at this
    let s₀ : S := φ.symm ⟨y₀, hy₀S⟩
    have hs₀ : φ s₀ = ⟨y₀, hy₀S⟩ := φ.apply_symm_apply _
    have hs₀I : (s₀ : M) ∈ pInfty M p := by
      rw [mem_pInfty]
      intro ζ
      refine (hφ s₀ ζ).2 ?_
      rw [hs₀]
      exact pInfty_le_pUlm M' p ζ hy₀I
    have hps₀ : p • (s₀ : M) = p • x₀ := by
      have h1 : p • s₀ = (⟨p • x₀, hpS⟩ : S) := by
        apply φ.injective
        apply Subtype.ext
        rw [map_nsmul, hs₀]
        simpa using hpy₀
      exact congrArg Subtype.val h1
    -- the element `x₀ - s₀` of `V_∞ \ S`
    have hvV : x₀ - (s₀ : M) ∈ pInfty M p ⊓ torsionBy M p := by
      rw [AddSubgroup.mem_inf, mem_torsionBy]
      exact ⟨sub_mem hx hs₀I, by rw [nsmul_sub, hps₀, sub_self]⟩
    have hvS : x₀ - (s₀ : M) ∉ S := by
      intro h
      apply hx₀S
      have := add_mem h s₀.2
      rwa [sub_add_cancel] at this
    -- the submodule `S ∩ V_∞`
    let Wsub : Submodule ℤ_[p] M :=
      { carrier := {m | m ∈ S ∧ m ∈ pInfty M p ∧ p • m = 0}
        add_mem' := fun ha hb =>
            ⟨add_mem ha.1 hb.1, add_mem ha.2.1 hb.2.1, by rw [nsmul_add, ha.2.2, hb.2.2, add_zero]⟩
        zero_mem' := ⟨zero_mem _, zero_mem _, nsmul_zero _⟩
        smul_mem' := fun c m hm => ⟨S.smul_mem c hm.1, smul_mem_pInfty c hm.2.1, by
          rw [smul_comm, hm.2.2, smul_zero]⟩ }
    have hWmem : ∀ m : M, m ∈ Wsub.toAddSubgroup ↔ m ∈ S ∧ m ∈ pInfty M p ∧ p • m = 0 := fun m =>
        Iff.rfl
    have hWV : Wsub.toAddSubgroup ≤ pInfty M p ⊓ torsionBy M p := by
      intro m hm
      rw [hWmem] at hm
      rw [AddSubgroup.mem_inf, mem_torsionBy]
      exact hm.2
    have hVt : pInfty M p ⊓ torsionBy M p ≤ torsionBy M p := inf_le_right
    have hVt' : pInfty M' p ⊓ torsionBy M' p ≤ torsionBy M' p := inf_le_right
    have eqM : fpDim p (pInfty M p ⊓ torsionBy M p) ⊥ =
        fpDim p (pInfty M p ⊓ torsionBy M p) Wsub.toAddSubgroup + fpDim p Wsub.toAddSubgroup ⊥ :=
      fpDim_add p bot_le hWV (pMul_le_of_le_torsionBy hVt _)
    have ha : fpDim p (pInfty M p ⊓ torsionBy M p) Wsub.toAddSubgroup ≠ 0 :=
      fpDim_ne_zero_of_not_mem (pMul_le_of_le_torsionBy hVt _) hvV (fun h => hvS ((hWmem _).1 h).1)
    have hn : fpDim p Wsub.toAddSubgroup ⊥ < Cardinal.aleph0 :=
      fpDim_lt_aleph0_of_fg Wsub (hS.of_le (fun m hm => hm.1)) ⊥
    -- `S ∩ V_∞ ≅ V'_∞` via `φ`
    have hmapmem : ∀ w : Wsub.toAddSubgroup,
        ((φ ⟨(w : M), ((hWmem _).1 w.2).1⟩ : S') : M') ∈ pInfty M' p ⊓ torsionBy M' p := by
      intro w
      obtain ⟨hw1, hw2, hw3⟩ := (hWmem _).1 w.2
      rw [AddSubgroup.mem_inf, mem_torsionBy]
      refine ⟨?_, ?_⟩
      · rw [mem_pInfty]
        intro ζ
        exact (hφ ⟨(w : M), hw1⟩ ζ).1 (pInfty_le_pUlm M p ζ hw2)
      · have : p • (⟨(w : M), hw1⟩ : S) = 0 := Subtype.ext hw3
        have h3 : p • (φ ⟨(w : M), hw1⟩) = 0 := by rw [← map_nsmul, this, map_zero]
        simpa using congrArg Subtype.val h3
    let μ : Wsub.toAddSubgroup →+ ↥(pInfty M' p ⊓ torsionBy M' p) :=
      { toFun := fun w => ⟨_, hmapmem w⟩
        map_zero' := by
          apply Subtype.ext
          simp
        map_add' := by
          intro a b
          apply Subtype.ext
          have := map_add φ ⟨(a : M), ((hWmem _).1 a.2).1⟩ ⟨(b : M), ((hWmem _).1 b.2).1⟩
          exact congrArg (fun t : S' => (t : M')) this }
    have hμ : Function.Bijective μ := by
      constructor
      · intro a b hab
        have hab' := congrArg Subtype.val hab
        have h1 : φ ⟨(a : M), ((hWmem _).1 a.2).1⟩ = φ ⟨(b : M), ((hWmem _).1 b.2).1⟩ :=
          Subtype.ext hab'
        have h2 := φ.injective h1
        have h3 := congrArg Subtype.val h2
        exact Subtype.ext h3
      · intro v
        obtain ⟨hv1, hv2⟩ := AddSubgroup.mem_inf.1 v.2
        have hvt := mem_torsionBy.1 hv2
        have hvS' := hV'S' _ hv1 hvt
        let s : S := φ.symm ⟨(v : M'), hvS'⟩
        have hs : φ s = ⟨(v : M'), hvS'⟩ := φ.apply_symm_apply _
        have hsI : (s : M) ∈ pInfty M p := by
          rw [mem_pInfty]
          intro ζ
          refine (hφ s ζ).2 ?_
          rw [hs]
          exact pInfty_le_pUlm M' p ζ hv1
        have hst : p • (s : M) = 0 := by
          have : p • s = 0 := by
            apply φ.injective
            rw [map_nsmul, hs, map_zero]
            apply Subtype.ext
            simpa using hvt
          simpa using congrArg Subtype.val this
        refine ⟨⟨(s : M), (hWmem _).2 ⟨s.2, hsI, hst⟩⟩, ?_⟩
        apply Subtype.ext
        have h3 := congrArg Subtype.val hs
        exact h3
    have hcong : fpDim p Wsub.toAddSubgroup ⊥ = fpDim p (pInfty M' p ⊓ torsionBy M' p) ⊥ :=
      fpDim_bot_congr (hWV.trans hVt) hVt' μ hμ
    have hu : fpDim p (pInfty M p ⊓ torsionBy M p) ⊥ = fpDim p (pInfty M' p ⊓ torsionBy M' p)
        ⊥ := by
      have h1 := hU.2
      rw [ulmInvInfty_torsion, ulmInvInfty_torsion] at h1
      exact h1
    rw [eqM, ← hcong] at hu
    apply ha
    have : fpDim p (pInfty M p ⊓ torsionBy M p) Wsub.toAddSubgroup + fpDim p Wsub.toAddSubgroup ⊥ =
        0 + fpDim p Wsub.toAddSubgroup ⊥ := by rw [hu, zero_add]
    exact (Cardinal.add_right_inj_of_lt_aleph0 hn).1 this

end OnePointAux3

section OnePointAux4

variable {p : ℕ} [Fact p.Prime] {M M' : Type u} [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup M']
  [Module ℤ_[p] M'] {S : Submodule ℤ_[p] M} {S' : Submodule ℤ_[p] M'}

/-- Choice of the representative `x₀ ∈ x + S` of maximal height and of the partner `y`. -/
theorem exists_good (hU : SameUlmInvariants p M M') (hS : S.FG) (hS' : S'.FG) (φ : S ≃ₗ[ℤ_[p]] S')
    (hφ : IsHeightPreserving φ) {x : M} (hx : x ∉ S) (hpx : p • x ∈ S) :
    ∃ (x₀ : M) (y : M'), x₀ - x ∈ S ∧ Good φ x₀ y := by
  obtain ⟨s₀, hs₀, hmax⟩ := exists_maxHeight_mem_coset S hS x
  have hx₀x : x + s₀ - x ∈ S := by simpa using hs₀
  have hmax₀ : ∀ s ∈ S, ∀ ζ : Ordinal.{u}, x + s₀ + s ∈ pUlm M p ζ → x + s₀ ∈ pUlm M p ζ := by
    intro s hs ζ h
    exact hmax (s₀ + s) (add_mem hs₀ hs) ζ (by rwa [← add_assoc])
  have hpx₀ : p • (x + s₀) ∈ S := by
    rw [nsmul_add]
    exact add_mem hpx (nsmul_mem hs₀ p)
  have hx₀S : x + s₀ ∉ S := by
    intro h
    apply hx
    have := sub_mem h hs₀
    rwa [add_sub_cancel_right] at this
  by_cases hinf : x + s₀ ∈ pInfty M p
  · obtain ⟨y, hy⟩ := exists_good_infty hU hS φ hφ hx₀S hpx₀ hinf
    exact ⟨x + s₀, y, hx₀x, hy⟩
  · obtain ⟨ξ, hξ1, hξ2⟩ := exists_exact_height hinf
    have hlev : ∀ s ∈ S, x + s₀ + s ∉ pUlm M p (ξ + 1) := fun s hs h => hξ2 (hmax₀ s hs _ h)
    by_cases hgap : ∃ s ∈ S, x + s₀ + s ∈ pUlm M p ξ ∧ p • (x + s₀ + s) ∈ pUlm M p (ξ + 2)
    · obtain ⟨s₁, hs₁, h1, h2⟩ := hgap
      have hlev₁ : ∀ s ∈ S, x + s₀ + s₁ + s ∉ pUlm M p (ξ + 1) := by
        intro s hs h
        apply hlev (s₁ + s) (add_mem hs₁ hs)
        rwa [← add_assoc]
      have hpS₁ : p • (x + s₀ + s₁) ∈ S := by
        rw [nsmul_add]
        exact add_mem hpx₀ (nsmul_mem hs₁ p)
      obtain ⟨y, hy⟩ := exists_good_gap hU hS hS' φ hφ h1 hlev₁ hpS₁ h2
      refine ⟨x + s₀ + s₁, y, ?_, hy⟩
      have := add_mem hs₀ hs₁
      simpa [add_assoc] using this
    · push Not at hgap
      obtain ⟨y, hy⟩ := exists_good_nogap φ hφ hξ1 hlev hpx₀ hgap
      exact ⟨x + s₀, y, hx₀x, hy⟩

/-- The extension from a good pair `(x₀, y)`. -/
theorem exists_extend_of_good (φ : S ≃ₗ[ℤ_[p]] S') (hφ : IsHeightPreserving φ) {x₀ : M} {y : M'}
    (hx₀ : x₀ ∉ S) (hg : Good φ x₀ y) :
    ∃ φ' : ↥(S ⊔ ℤ_[p] ∙ x₀) ≃ₗ[ℤ_[p]] ↥(S' ⊔ ℤ_[p] ∙ y), IsHeightPreserving φ' ∧
      ∀ s : S, (φ' (Submodule.inclusion le_sup_left s) : M') = φ s := by
  obtain ⟨hp, hpy, hK, hyS'⟩ := hg
  let f : (S × ℤ_[p]) →ₗ[ℤ_[p]] M := S.subtype.coprod (LinearMap.toSpanSingleton ℤ_[p] M x₀)
  let f' : (S × ℤ_[p]) →ₗ[ℤ_[p]] M' :=
    (S'.subtype ∘ₗ φ.toLinearMap).coprod (LinearMap.toSpanSingleton ℤ_[p] M' y)
  have hf : ∀ a : S × ℤ_[p], f a = (a.1 : M) + a.2 • x₀ := fun a => rfl
  have hf' : ∀ a : S × ℤ_[p], f' a = (φ a.1 : M') + a.2 • y := fun a => rfl
  -- `y ∉ S'`, `p y ∈ S'`: the multiples of `x₀`, `y` in `S`, `S'` are exactly the multiples of `p`
  have hdiv : ∀ (s : S) (k : ℤ_[p]), ∃ s2 : S, (s2 : M) = (s : M) + ((p : ℤ_[p]) * k) • x₀ ∧
      (φ s2 : M') = (φ s : M') + ((p : ℤ_[p]) * k) • y := by
    intro s k
    refine ⟨s + k • ⟨p • x₀, hp⟩, ?_, ?_⟩
    · simp only [Submodule.coe_add, Submodule.coe_smul, mul_comm (p : ℤ_[p]) k, mul_smul,
        Nat.cast_smul_eq_nsmul]
    · rw [map_add, map_smul]
      simp only [Submodule.coe_add, Submodule.coe_smul, mul_comm (p : ℤ_[p]) k, mul_smul,
        Nat.cast_smul_eq_nsmul]
      rw [hpy]
  have hker : LinearMap.ker f = LinearMap.ker f' := by
    ext ⟨s, j⟩
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hf, hf']
    simp only
    by_cases hj : (p : ℤ_[p]) ∣ j
    · obtain ⟨k, rfl⟩ := hj
      obtain ⟨s2, h1, h2⟩ := hdiv s k
      rw [← h1, ← h2]
      constructor
      · intro h
        have : s2 = 0 := Subtype.ext h
        rw [this]; simp
      · intro h
        have : φ s2 = 0 := Subtype.ext h
        have := φ.injective (this.trans (map_zero φ).symm)
        rw [this]; simp
    · constructor
      · intro h
        exfalso
        apply hj
        refine dvd_p_of_smul_mem hx₀ (T := S) (j := j) ?_
        have : j • x₀ = -(s : M) := eq_neg_of_add_eq_zero_right h
        rw [this]
        exact S.neg_mem s.2
      · intro h
        exfalso
        apply hj
        refine dvd_p_of_smul_mem hyS' (T := S') (j := j) ?_
        have : j • y = -(φ s : M') := eq_neg_of_add_eq_zero_right h
        rw [this]
        exact S'.neg_mem (φ s).2
  have hrange : LinearMap.range f = S ⊔ ℤ_[p] ∙ x₀ := by
    rw [LinearMap.range_coprod, Submodule.range_subtype, LinearMap.range_toSpanSingleton]
  have hrange' : LinearMap.range f' = S' ⊔ ℤ_[p] ∙ y := by
    rw [LinearMap.range_coprod, LinearMap.range_toSpanSingleton, LinearMap.range_comp]
    congr 1
    ext m'
    simp
  have Hh : ∀ (s : S) (j : ℤ_[p]) (ζ : Ordinal.{u}),
      (s : M) + j • x₀ ∈ pUlm M p ζ ↔ (φ s : M') + j • y ∈ pUlm M' p ζ := by
    intro s j ζ
    by_cases hj : (p : ℤ_[p]) ∣ j
    · obtain ⟨k, rfl⟩ := hj
      obtain ⟨s2, h1, h2⟩ := hdiv s k
      rw [← h1, ← h2]
      exact hφ s2 ζ
    · have hu := isUnit_of_not_dvd_p hj
      obtain ⟨v, hv⟩ := hu.exists_right_inv
      have e1 : (s : M) + j • x₀ = j • (x₀ + ((v • s : S) : M)) := by
        rw [smul_add, Submodule.coe_smul, smul_smul, hv, one_smul, add_comm]
      have e2 : (φ s : M') + j • y = j • (y + ((φ (v • s) : S') : M')) := by
        rw [smul_add, map_smul, Submodule.coe_smul, smul_smul, hv, one_smul, add_comm]
      rw [e1, e2, isUnit_smul_mem_pUlm_iff hu, isUnit_smul_mem_pUlm_iff hu]
      exact hK (v • s) ζ
  obtain ⟨e, he⟩ := exists_equiv_of_ker_eq f f' hker (S ⊔ ℤ_[p] ∙ x₀) (S' ⊔ ℤ_[p] ∙ y) hrange
      hrange'
  refine ⟨e, ?_, ?_⟩
  · intro d ζ
    have hd : (d : M) ∈ LinearMap.range f := by rw [hrange]; exact d.2
    obtain ⟨a, ha⟩ := hd
    have hd' : d = ⟨f a, by rw [ha]; exact d.2⟩ := Subtype.ext ha.symm
    rw [hd', he a _]
    show f a ∈ pUlm M p ζ ↔ f' a ∈ pUlm M' p ζ
    rw [hf, hf']
    exact Hh a.1 a.2 ζ
  · intro s
    have hmem : f (s, 0) ∈ S ⊔ ℤ_[p] ∙ x₀ := by rw [← hrange]; exact LinearMap.mem_range_self f _
    have h1 : Submodule.inclusion le_sup_left s = ⟨f (s, 0), hmem⟩ := Subtype.ext (by simp [hf])
    rw [h1, he (s, 0) hmem, hf']
    simp

end OnePointAux4

section PartialIsoDefs

/-- A finitely generated height-preserving partial isomorphism `dom ≃ cod` between submodules of `M`
and `M'` with torsion quotients `M/dom`, `M'/cod` (elementwise: a power of `p` moves each element
into the submodule). -/
structure PartialIso (p : ℕ) [Fact p.Prime] (M M' : Type u) [AddCommGroup M] [Module ℤ_[p] M]
    [AddCommGroup M'] [Module ℤ_[p] M'] where
  dom : Submodule ℤ_[p] M
  cod : Submodule ℤ_[p] M'
  fgDom : dom.FG
  fgCod : cod.FG
  e : dom ≃ₗ[ℤ_[p]] cod
  hp : IsHeightPreserving e
  tDom : ∀ m : M, ∃ k : ℕ, (p : ℤ_[p]) ^ k • m ∈ dom
  tCod : ∀ m : M', ∃ k : ℕ, (p : ℤ_[p]) ^ k • m ∈ cod

namespace PartialIso

variable {p : ℕ} [Fact p.Prime] {M M' : Type u} [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup M']
  [Module ℤ_[p] M']

/-- `m ↦ m'` under the partial isomorphism `P`. -/
def Rel (P : PartialIso p M M') (m : M) (m' : M') : Prop :=
  ∃ h : m ∈ P.dom, ((P.e ⟨m, h⟩ : P.cod) : M') = m'

/-- `P ≤ Q`: `Q` extends `P` (inclusion of graphs). -/
def Le (P Q : PartialIso p M M') : Prop := ∀ (m : M) (m' : M'), P.Rel m m' → Q.Rel m m'

theorem Le.refl (P : PartialIso p M M') : P.Le P := fun _ _ h => h

theorem Le.trans {P Q R : PartialIso p M M'} (h1 : P.Le Q) (h2 : Q.Le R) : P.Le R :=
  fun m m' h => h2 m m' (h1 m m' h)

theorem rel_dom {P : PartialIso p M M'} {m : M} {m' : M'} (h : P.Rel m m') : m ∈ P.dom := h.1

theorem rel_cod {P : PartialIso p M M'} {m : M} {m' : M'} (h : P.Rel m m') : m' ∈ P.cod := by
  obtain ⟨h1, rfl⟩ := h
  exact (P.e ⟨m, h1⟩).2

theorem dom_mono {P Q : PartialIso p M M'} (h : P.Le Q) {m : M} (hm : m ∈ P.dom) : m ∈ Q.dom :=
  (h m _ ⟨hm, rfl⟩).1

theorem cod_mono {P Q : PartialIso p M M'} (h : P.Le Q) {m' : M'} (hm : m' ∈ P.cod) : m' ∈
    Q.cod := by
  obtain ⟨m, hm'⟩ := P.e.surjective ⟨m', hm⟩
  have := h m.1 m' ⟨m.2, by rw [hm']⟩
  exact rel_cod this

theorem rel_unique {P : PartialIso p M M'} {m : M} {a b : M'} (h1 : P.Rel m a) (h2 : P.Rel m b) :
    a = b := by
  obtain ⟨_, rfl⟩ := h1
  obtain ⟨_, rfl⟩ := h2
  rfl

theorem rel_add {P : PartialIso p M M'} {m₁ m₂ : M} {a b : M'} (h1 : P.Rel m₁ a) (h2 : P.Rel m₂ b) :
    P.Rel (m₁ + m₂) (a + b) := by
  obtain ⟨h1, rfl⟩ := h1
  obtain ⟨h2, rfl⟩ := h2
  refine ⟨add_mem h1 h2, ?_⟩
  have := P.e.map_add ⟨m₁, h1⟩ ⟨m₂, h2⟩
  exact congrArg Subtype.val this

theorem rel_smul {P : PartialIso p M M'} {m : M} {a : M'} (c : ℤ_[p]) (h1 : P.Rel m a) :
    P.Rel (c • m) (c • a) := by
  obtain ⟨h1, rfl⟩ := h1
  refine ⟨P.dom.smul_mem c h1, ?_⟩
  have := P.e.map_smul c ⟨m, h1⟩
  exact congrArg Subtype.val this

theorem rel_inj {P : PartialIso p M M'} {m₁ m₂ : M} {a : M'} (h1 : P.Rel m₁ a) (h2 : P.Rel m₂ a) :
    m₁ = m₂ := by
  obtain ⟨h1, h1'⟩ := h1
  obtain ⟨h2, h2'⟩ := h2
  have : P.e ⟨m₁, h1⟩ = P.e ⟨m₂, h2⟩ := Subtype.ext (h1'.trans h2'.symm)
  have h3 := congrArg Subtype.val (P.e.injective this)
  exact h3

theorem exists_rel_of_mem_dom {P : PartialIso p M M'} {m : M} (hm : m ∈ P.dom) : ∃ m', P.Rel m m' :=
  ⟨_, hm, rfl⟩

theorem exists_rel_of_mem_cod {P : PartialIso p M M'} {m' : M'} (hm : m' ∈ P.cod) : ∃ m,
    P.Rel m m' :=
  ⟨((P.e.symm ⟨m', hm⟩ : P.dom) : M), (P.e.symm ⟨m', hm⟩).2, by simp⟩

/-- The inverse partial isomorphism. -/
noncomputable def symm (P : PartialIso p M M') : PartialIso p M' M where
  dom := P.cod
  cod := P.dom
  fgDom := P.fgCod
  fgCod := P.fgDom
  e := P.e.symm
  hp := fun s ξ => by
    have := P.hp (P.e.symm s) ξ
    rw [P.e.apply_symm_apply] at this
    exact this.symm
  tDom := P.tCod
  tCod := P.tDom

theorem rel_symm_iff (P : PartialIso p M M') (m : M) (m' : M') : P.symm.Rel m' m ↔ P.Rel m m' := by
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨(P.e.symm ⟨m', h⟩).2, ?_⟩
    show ((P.e (P.e.symm ⟨m', h⟩) : P.cod) : M') = m'
    rw [P.e.apply_symm_apply]
  · rintro ⟨h, rfl⟩
    refine ⟨(P.e ⟨m, h⟩).2, ?_⟩
    show ((P.e.symm (P.e ⟨m, h⟩) : P.dom) : M) = m
    rw [P.e.symm_apply_apply]

end PartialIso

end PartialIsoDefs

section Extension

variable {p : ℕ} [Fact p.Prime] {M M' : Type u} [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup M']
  [Module ℤ_[p] M']

/-- **`lem:onepoint`** (one-point extension). Let `T(M)`, `T(M')` have the same Ulm invariants, let
`φ : S → S'` be a height-preserving isomorphism between finitely generated submodules, and let
`x ∈ M \ S` with `p x ∈ S`. Then `φ` extends to a height-preserving isomorphism `S + O x → S' + O y`
for some `y ∈ M'`. -/
theorem exists_extend_onePoint (hU : SameUlmInvariants p M M')
    {S : Submodule ℤ_[p] M} {S' : Submodule ℤ_[p] M'} (hS : S.FG) (hS' : S'.FG)
    (φ : S ≃ₗ[ℤ_[p]] S') (hφ : IsHeightPreserving φ)
    {x : M} (hx : x ∉ S) (hpx : (p : ℤ_[p]) • x ∈ S) :
    ∃ (y : M') (φ' : ↥(S ⊔ ℤ_[p] ∙ x) ≃ₗ[ℤ_[p]] ↥(S' ⊔ ℤ_[p] ∙ y)), IsHeightPreserving φ' ∧
      ∀ s : S, (φ' (Submodule.inclusion le_sup_left s) : M') = φ s := by
  have hpx' : p • x ∈ S := by
    have := hpx
    rwa [Nat.cast_smul_eq_nsmul] at this
  obtain ⟨x₀, y, hx₀x, hg⟩ := exists_good hU hS hS' φ hφ hx hpx'
  have hx₀ : x₀ ∉ S := by
    intro h
    apply hx
    have := sub_mem h hx₀x
    rwa [sub_sub_cancel] at this
  obtain ⟨φ', hφ', hext⟩ := exists_extend_of_good φ hφ hx₀ hg
  have hD : S ⊔ ℤ_[p] ∙ x = S ⊔ ℤ_[p] ∙ x₀ := by
    apply le_antisymm
    · refine sup_le le_sup_left ?_
      rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.mem_sup.2
          ⟨-(x₀ - x), S.neg_mem hx₀x, x₀, Submodule.mem_span_singleton_self x₀, by abel⟩
    · refine sup_le le_sup_left ?_
      rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.mem_sup.2 ⟨x₀ - x, hx₀x, x, Submodule.mem_span_singleton_self x, by abel⟩
  refine ⟨y, (LinearEquiv.ofEq _ _ hD).trans φ', ?_, ?_⟩
  · intro d ζ
    exact hφ' ((LinearEquiv.ofEq _ _ hD) d) ζ
  · intro s
    exact hext s

omit [Fact p.Prime] [Module ℤ_[p] M] [Module ℤ_[p] M'] in
theorem SameUlmInvariants.symm (hU : SameUlmInvariants p M M') : SameUlmInvariants p M' M :=
  ⟨fun ξ => (hU.1 ξ).symm, hU.2.symm⟩

theorem exists_pow_smul_mem_of_isTorsion {N : Type u} [AddCommGroup N] [Module ℤ_[p] N]
    {T : Submodule ℤ_[p] N} (h : Module.IsTorsion ℤ_[p] (N ⧸ T)) (m : N) :
    ∃ k : ℕ, (p : ℤ_[p]) ^ k • m ∈ T := by
  obtain ⟨a, ha⟩ := @h (Submodule.Quotient.mk m)
  have ha0 : (a : ℤ_[p]) ≠ 0 := nonZeroDivisors.coe_ne_zero a
  have hmem : (a : ℤ_[p]) • m ∈ T := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
    exact ha
  refine ⟨(a : ℤ_[p]).valuation, ?_⟩
  have h1 := PadicInt.unitCoeff_spec ha0
  obtain ⟨v, hv⟩ := (PadicInt.unitCoeff ha0).isUnit.exists_left_inv
  have := T.smul_mem v hmem
  rw [smul_smul] at this
  have h2 : v * (a : ℤ_[p]) = (p : ℤ_[p]) ^ (a : ℤ_[p]).valuation := by
    conv_lhs => rw [h1]
    rw [← mul_assoc, hv, one_mul]
  rwa [h2] at this

theorem exists_mem_of_monotone {N : Type u} [AddCommGroup N] [Module ℤ_[p] N]
    (D : ℕ → Submodule ℤ_[p] N) (hD : Monotone D) (g : ℕ → N) (hg : ∀ n, g n ∈ D (n + 1))
    (hspan : Submodule.span ℤ_[p] (Set.range g) = ⊤) (m : N) : ∃ n, m ∈ D n := by
  have : m ∈ ⨆ n, D n := by
    have hle : Submodule.span ℤ_[p] (Set.range g) ≤ ⨆ n, D n :=
      Submodule.span_le.2 (by
        rintro _ ⟨n, rfl⟩
        exact Submodule.mem_iSup_of_mem (n + 1) (hg n))
    rw [hspan] at hle
    exact hle trivial
  exact (Submodule.mem_iSup_of_directed D hD.directed_le).1 this

namespace PartialIso

theorem extend_one (hU : SameUlmInvariants p M M') (P : PartialIso p M M') {x : M}
    (hpx : p • x ∈ P.dom) : ∃ Q : PartialIso p M M', P.Le Q ∧ x ∈ Q.dom := by
  by_cases hx : x ∈ P.dom
  · exact ⟨P, Le.refl P, hx⟩
  · have hpx' : (p : ℤ_[p]) • x ∈ P.dom := by rwa [Nat.cast_smul_eq_nsmul]
    obtain ⟨y, φ', hφ', hext⟩ := exists_extend_onePoint hU P.fgDom P.fgCod P.e P.hp hx hpx'
    refine ⟨⟨P.dom ⊔ ℤ_[p] ∙ x, P.cod ⊔ ℤ_[p] ∙ y, P.fgDom.sup (Submodule.fg_span_singleton x),
      P.fgCod.sup (Submodule.fg_span_singleton y), φ', hφ', ?_, ?_⟩, ?_, ?_⟩
    · intro m
      obtain ⟨k, hk⟩ := P.tDom m
      exact ⟨k, Submodule.mem_sup_left hk⟩
    · intro m
      obtain ⟨k, hk⟩ := P.tCod m
      exact ⟨k, Submodule.mem_sup_left hk⟩
    · rintro m m' ⟨h, hm⟩
      refine ⟨Submodule.mem_sup_left h, ?_⟩
      rw [← hm]
      exact hext ⟨m, h⟩
    · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)

theorem extend_forth (hU : SameUlmInvariants p M M') :
    ∀ (k : ℕ) (P : PartialIso p M M') (m : M), (p : ℤ_[p]) ^ k • m ∈ P.dom →
      ∃ Q : PartialIso p M M', P.Le Q ∧ m ∈ Q.dom := by
  intro k
  induction k with
  | zero =>
    intro P m h
    exact ⟨P, Le.refl P, by simpa using h⟩
  | succ k ih =>
    intro P m h
    have hpx : p • ((p : ℤ_[p]) ^ k • m) ∈ P.dom := by
      have : p • ((p : ℤ_[p]) ^ k • m) = (p : ℤ_[p]) ^ (k + 1) • m := by
        rw [← Nat.cast_smul_eq_nsmul ℤ_[p], smul_smul, pow_succ']
      rwa [this]
    obtain ⟨Q₁, h1, h1'⟩ := extend_one hU P hpx
    obtain ⟨Q₂, h2, h2'⟩ := ih Q₁ m h1'
    exact ⟨Q₂, Le.trans h1 h2, h2'⟩

theorem exists_forth (hU : SameUlmInvariants p M M') (P : PartialIso p M M') (m : M) :
    ∃ Q : PartialIso p M M', P.Le Q ∧ m ∈ Q.dom := by
  obtain ⟨k, hk⟩ := P.tDom m
  exact extend_forth hU k P m hk

theorem exists_back (hU : SameUlmInvariants p M M') (P : PartialIso p M M') (m' : M') :
    ∃ Q : PartialIso p M M', P.Le Q ∧ m' ∈ Q.cod := by
  obtain ⟨Q', h, hm⟩ := exists_forth hU.symm P.symm m'
  refine ⟨Q'.symm, fun m a hma => ?_, hm⟩
  exact (rel_symm_iff Q' a m).2 (h a m ((rel_symm_iff P m a).2 hma))

end PartialIso

/-- **`thm:ext`** (extension theorem). Let `M`, `M'` be countably generated `ℤ_p`-modules such that
`T(M)`, `T(M')` have the same Ulm invariants, and let `S ≤ M`, `S' ≤ M'` be finitely generated
submodules with `M/S` and `M'/S'` torsion. Then every height-preserving isomorphism `φ : S → S'`
extends to an isomorphism `M → M'`. -/
theorem exists_extend_linearEquiv (hU : SameUlmInvariants p M M')
    (hM : ∃ s : Set M, s.Countable ∧ Submodule.span ℤ_[p] s = ⊤)
    (hM' : ∃ s : Set M', s.Countable ∧ Submodule.span ℤ_[p] s = ⊤)
    {S : Submodule ℤ_[p] M} {S' : Submodule ℤ_[p] M'} (hS : S.FG) (hS' : S'.FG)
    (htS : Module.IsTorsion ℤ_[p] (M ⧸ S)) (htS' : Module.IsTorsion ℤ_[p] (M' ⧸ S'))
    (φ : S ≃ₗ[ℤ_[p]] S') (hφ : IsHeightPreserving φ) :
    ∃ Φ : M ≃ₗ[ℤ_[p]] M', ∀ s : S, Φ s = φ s := by
  obtain ⟨s, hs, hsp⟩ := hM
  obtain ⟨s', hs', hsp'⟩ := hM'
  obtain ⟨g, hg⟩ := (hs.insert 0).exists_eq_range (Set.insert_nonempty 0 s)
  obtain ⟨g', hg'⟩ := (hs'.insert 0).exists_eq_range (Set.insert_nonempty 0 s')
  have hgspan : Submodule.span ℤ_[p] (Set.range g) = ⊤ := by
    rw [← hg, Submodule.span_insert_zero, hsp]
  have hgspan' : Submodule.span ℤ_[p] (Set.range g') = ⊤ := by
    rw [← hg', Submodule.span_insert_zero, hsp']
  let P0 : PartialIso p M M' :=
    ⟨S, S', hS, hS', φ, hφ, exists_pow_smul_mem_of_isTorsion htS,
        exists_pow_smul_mem_of_isTorsion htS'⟩
  have step : ∀ (n : ℕ) (P : PartialIso p M M'),
      ∃ Q : PartialIso p M M', P.Le Q ∧ g n ∈ Q.dom ∧ g' n ∈ Q.cod := by
    intro n P
    obtain ⟨Q₁, h1, h1'⟩ := PartialIso.exists_forth hU P (g n)
    obtain ⟨Q₂, h2, h2'⟩ := PartialIso.exists_back hU Q₁ (g' n)
    exact ⟨Q₂, PartialIso.Le.trans h1 h2, PartialIso.dom_mono h2 h1', h2'⟩
  choose F hF using step
  let P : ℕ → PartialIso p M M' := fun n => Nat.rec P0 (fun k Pk => F k Pk) n
  have hPs : ∀ n, P (n + 1) = F n (P n) := fun n => rfl
  have hle : ∀ n, (P n).Le (P (n + 1)) := fun n => by
    rw [hPs]
    exact (hF n (P n)).1
  have hmono : ∀ n k, n ≤ k → (P n).Le (P k) := by
    intro n k hnk
    induction hnk with
    | refl => exact PartialIso.Le.refl _
    | step _ ih => exact PartialIso.Le.trans ih (hle _)
  have hdomm : Monotone fun n => (P n).dom := fun n k h => fun m hm =>
      PartialIso.dom_mono (hmono n k h) hm
  have hcodm : Monotone fun n => (P n).cod := fun n k h => fun m hm =>
      PartialIso.cod_mono (hmono n k h) hm
  have hgdom : ∀ n, g n ∈ (P (n + 1)).dom := fun n => by
    rw [hPs]
    exact (hF n (P n)).2.1
  have hgcod : ∀ n, g' n ∈ (P (n + 1)).cod := fun n => by
    rw [hPs]
    exact (hF n (P n)).2.2
  have hdom : ∀ m : M, ∃ n, m ∈ (P n).dom :=
    exists_mem_of_monotone (fun n => (P n).dom) hdomm g hgdom hgspan
  have hcod : ∀ m : M', ∃ n, m ∈ (P n).cod :=
    exists_mem_of_monotone (fun n => (P n).cod) hcodm g' hgcod hgspan'
  -- the union of the graphs
  let R : M → M' → Prop := fun m a => ∃ n, (P n).Rel m a
  have hfunc : ∀ {m : M} {a b : M'}, R m a → R m b → a = b := by
    rintro m a b ⟨n, h1⟩ ⟨k, h2⟩
    exact PartialIso.rel_unique (hmono n (max n k) (le_max_left _ _) m a h1)
      (hmono k (max n k) (le_max_right _ _) m b h2)
  have hadd : ∀ {m₁ m₂ : M} {a b : M'}, R m₁ a → R m₂ b → R (m₁ + m₂) (a + b) := by
    rintro m₁ m₂ a b ⟨n, h1⟩ ⟨k, h2⟩
    exact ⟨max n k, PartialIso.rel_add (hmono n (max n k) (le_max_left _ _) m₁ a h1)
      (hmono k (max n k) (le_max_right _ _) m₂ b h2)⟩
  have hsmul : ∀ {m : M} {a : M'} (c : ℤ_[p]), R m a → R (c • m) (c • a) := by
    rintro m a c ⟨n, h1⟩
    exact ⟨n, PartialIso.rel_smul c h1⟩
  have hinj : ∀ {m₁ m₂ : M} {a : M'}, R m₁ a → R m₂ a → m₁ = m₂ := by
    rintro m₁ m₂ a ⟨n, h1⟩ ⟨k, h2⟩
    exact PartialIso.rel_inj (hmono n (max n k) (le_max_left _ _) m₁ a h1)
      (hmono k (max n k) (le_max_right _ _) m₂ a h2)
  have htotal : ∀ m : M, ∃ a, R m a := by
    intro m
    obtain ⟨n, hn⟩ := hdom m
    obtain ⟨a, ha⟩ := PartialIso.exists_rel_of_mem_dom hn
    exact ⟨a, n, ha⟩
  have hsurj : ∀ a : M', ∃ m, R m a := by
    intro a
    obtain ⟨n, hn⟩ := hcod a
    obtain ⟨m, hm⟩ := PartialIso.exists_rel_of_mem_cod hn
    exact ⟨m, n, hm⟩
  choose Φf hΦf using htotal
  let Φ : M →ₗ[ℤ_[p]] M' :=
    { toFun := Φf
      map_add' := fun m₁ m₂ => hfunc (hΦf (m₁ + m₂)) (hadd (hΦf m₁) (hΦf m₂))
      map_smul' := fun c m => hfunc (hΦf (c • m)) (hsmul c (hΦf m)) }
  have hbij : Function.Bijective Φ := by
    constructor
    · intro m₁ m₂ h
      have h2 : R m₂ (Φf m₁) := by
        have := hΦf m₂
        have h' : Φf m₂ = Φf m₁ := h.symm
        rwa [h'] at this
      exact hinj (hΦf m₁) h2
    · intro a
      obtain ⟨m, hm⟩ := hsurj a
      exact ⟨m, hfunc (hΦf m) hm⟩
  refine ⟨LinearEquiv.ofBijective Φ hbij, fun s => ?_⟩
  have h0 : R (s : M) (φ s : M') := ⟨0, s.2, rfl⟩
  exact hfunc (hΦf s) h0

end Extension

end AbelianCC
