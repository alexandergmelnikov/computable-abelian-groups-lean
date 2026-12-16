import AbelianCC.DiagVerify
import AbelianCC.DiagIngr
import AbelianCC.TheoremAB

/-!
# Theorem `thm:selfquot`, with `rem:constSQ`

Source: the paper, §4:

*Theorem `thm:selfquot`. Let `G` be a computable abelian group of finite rank. Suppose that for some
prime `p` there is `a ∈ T_p(G)` of height exactly `α`, for some ordinal `α ≥ ω`, such that
`G/⟨a⟩ ≅ G`. Then `G` has infinite computable dimension. ... Proof of Theorem `thm:selfquot`. By
Lemmas `lem:conv` and `lem:met`, `B` is a computable copy of `G` that is not computably isomorphic
to any of `G_0, …, G_{d-1}`. So no finite list of computable copies is complete.*

*Remark `rem:constSQ`. ... Let `c̄` be a finite tuple of `G` and suppose that there is an
isomorphism `G/⟨a⟩ → G` sending `c̄ + ⟨a⟩` to `c̄`. Then the structure `(G, c̄)` has infinite
computable dimension. ... `(B, Φ(c̄_c))` is a computable copy of `(G, c̄)` such that there is not
even a computable group isomorphism from any `G_i` onto `B`.*

Formalisation.
* `isSem_of_isIngr`: the ingredients given by `DiagIngr.exists_ingr` satisfy the hypotheses `IsSem`
  of the verification (`DiagSearch.lean`); the swap is `DiagCert.exists_swap_certP`, which needs
  `ω ≤ α`.
* `exists_diagonal_copy`: the diagonalization. For a complete list `L` of the computable copies of
  `(G, c̄)` there is a computable copy `e` of the group `G` (the copy `B` of the paper: the limit
  pair of `lem:conv`, `DiagFrame.exists_isComputablePair_of_frame` with `DiagVerify.frame_conv`,
  `frame_surj`; its pullback copy `IsIngr.pullback`; and the isomorphism `G ≅ B` of
  `Pairs.exists_pullbackEquiv`) such that for no `e' ∈ L` and no automorphism `σ` of the group `G`
  the map `n ↦ e⁻¹(σ(e' n))` is computable. Such a computable map is `φ_e` for a code `e`, and
  `DiagVerify.met` applies to the requirement `R_⟨i,e⟩`: it gives a witness `w` of `G_i`, in
  `p^α T_p(G)`, whose image `σ(w)` has `λ(σ(w)) ≠ 0`, so `σ(w) ∉ p^α T_p(G)`
  (`DiagCert.not_mem_pAlphaTorsion_of_certMap_ne_zero`), while automorphisms preserve `p^α T_p(G)`
  (`DiagAlgebra.comap_pAlphaTorsion`).
* `selfQuotStatement`: the `Prop` `SelfQuotStatement` of `Statements.lean`, i.e. `thm:selfquot` with
  `rem:constSQ`. The hypothesis that the isomorphism `G/⟨a⟩ ≅ G` fixes `c̄` is not used: every copy
  in the formalisation is a coding of the same group `G`, so the cycle maps of `DiagSetup.lean` need
  not respect the constants.
-/

namespace AbelianCC

namespace SelfQuot

open Foundations DiagCons

variable {G : Type} [AddCommGroup G] {r : ℕ} {b : Fin r → G} {p : ℕ} [Fact p.Prime]
    {α : Ordinal.{0}}

/-- The ingredients of `DiagIngr.exists_ingr` satisfy the hypotheses `IsSem` of the verification of
the construction, for the pair `(P, χ)` of `(G, b̄)`. -/
theorem isSem_of_isIngr (hα : Ordinal.omega0 ≤ α) {L : List (ℕ ≃ G)} (hb : IsRationalBasis b)
    {f : G →+ G} (hf : Function.Surjective f) (hfin : (f.ker : Set G).Finite)
    (hLU : f.ker ≤ pAlphaTorsion G p α) {a : G} (ha : a ∈ f.ker)
    (haU : a ∉ pMul p (pAlphaTorsion G p α)) {eP : ℕ ≃ G ⧸ basisSpan b} {I : Ingr}
    (hI : IsIngr I L hb hf hLU eP) : IsSem (pairChar hb) eP p I := by
  have hkp : ∀ n, I.kp n = true ↔ pairChar hb (eP n) = 0 ∧ p • eP n = 0 := by
    intro n
    rw [hI.kp, Kp, AddSubgroup.mem_inf, AddMonoidHom.mem_ker, mem_torsionBy]
  refine ⟨hI.add, hI.nsmul, hI.zero, hI.chiEq, hkp, ?_⟩
  intro S D hSD hD z hzD hzk hzS
  have hzK : z ∈ Kp hb p := by
    have := hI.kp (eP.symm z)
    rw [Equiv.apply_symm_apply] at this
    exact this.1 hzk
  obtain ⟨g, hginj, hgχ, hgS, hgz, hgc⟩ := exists_swap_certP hα hb hf hfin hLU ha haU hSD hD hzD hzK
      hzS
  refine ⟨g, hginj, hgχ, hgS, ?_, ?_⟩
  · exact (hI.kp _).2 (by simpa using hgz)
  · have := hI.cz ⟨_, hgz⟩
    dsimp only at this
    cases h : I.cz (eP.symm (g ⟨z, hzD⟩))
    · rfl
    · exact absurd (this.1 h) hgc

namespace SelfQuotAux

/-- The image under an automorphism `σ` of a `p`-torsion element, modulo `⟨b̄⟩`, is in `K[p]`. -/
theorem kp_of_sigma (hb : IsRationalBasis b) (σ : G ≃+ G) {x : G} (hx : x ∈ torsionBy G p) :
    ((σ x : G) : G ⧸ basisSpan b) ∈ Kp hb p := by
  have hp : p • σ x = 0 := by rw [← map_nsmul, mem_torsionBy.1 hx, map_zero]
  have ht : σ x ∈ torsion G := mem_torsion.2 ⟨p, (Fact.out : p.Prime).pos, hp⟩
  refine AddSubgroup.mem_inf.2 ⟨AddMonoidHom.mem_ker.2 ?_, mem_torsionBy.2 ?_⟩
  · rw [pairChar_mk, (coord_eq_zero_iff hb _).2 ht, map_zero]
  · have := map_nsmul (QuotientAddGroup.mk' (basisSpan b)) p (σ x)
    simp only [QuotientAddGroup.mk'_apply] at this
    rw [← this, hp]
    rfl

/-- If the code `c` represents `σ x` for an automorphism `σ` and `x ∈ U[p]`, then the certificate
`λ` of `c` vanishes. -/
theorem cz_of_sigma (hb : IsRationalBasis b) {f : G →+ G} (hf : Function.Surjective f)
    (hfin : (f.ker : Set G).Finite) (hLU : f.ker ≤ pAlphaTorsion G p α) {L : List (ℕ ≃ G)}
    {eP : ℕ ≃ G ⧸ basisSpan b} {I : Ingr} (hI : IsIngr I L hb hf hLU eP) (σ : G ≃+ G) {x : G}
    (hx : x ∈ pAlphaTorsion G p α ⊓ torsionBy G p) {c : ℕ}
    (hc : eP c = ((σ x : G) : G ⧸ basisSpan b)) : I.cz c = true := by
  have hz : eP c ∈ Kp hb p := hc ▸ kp_of_sigma hb σ (AddSubgroup.mem_inf.1 hx).2
  have h1 := hI.cz ⟨eP c, hz⟩
  simp only [Equiv.symm_apply_apply] at h1
  rw [h1]
  by_contra hne
  have hne' : certMap hf hLU (torsionLiftP hb p ⟨eP c, hz⟩) ≠ 0 := hne
  apply not_mem_pAlphaTorsion_of_certMap_ne_zero hf hfin hLU _ hne'
  have hxp : x ∈ pAlphaTorsion G p α := (AddSubgroup.mem_inf.1 hx).1
  have hxt : σ x ∈ torsion G := by
    have hp : p • σ x = 0 := by
        rw [← map_nsmul, mem_torsionBy.1 (AddSubgroup.mem_inf.1 hx).2, map_zero]
    exact mem_torsion.2 ⟨p, (Fact.out : p.Prime).pos, hp⟩
  have heq : ((torsionLiftP hb p ⟨eP c, hz⟩ : torsionBy G p) : G) = σ x := by
    refine mk_injOn_torsion hb ?_ hxt ?_
    · exact mem_torsion.2
        ⟨p, (Fact.out : p.Prime).pos, mem_torsionBy.1 (torsionLiftP hb p ⟨eP c, hz⟩).2⟩
    · show (((torsionLiftP hb p ⟨eP c, hz⟩ : torsionBy G p) : G) : G ⧸ basisSpan b) =
        ((σ x : G) : G ⧸ basisSpan b)
      rw [torsionLiftP_mk]
      exact hc
  rw [heq]
  have hker : (σ.toAddMonoidHom.ker : Set G).Finite := by
    refine (Set.finite_singleton (0 : G)).subset fun y hy => ?_
    exact σ.injective (by simpa using hy)
  have hcomap := comap_pAlphaTorsion (p := p) (α := α) σ.toAddMonoidHom σ.surjective hker (by
    intro y hy
    have : y = 0 := σ.injective (by simpa using hy)
    rw [this]; exact zero_mem _)
  have : x ∈ (pAlphaTorsion G p α).comap σ.toAddMonoidHom := by rw [hcomap]; exact hxp
  exact this

end SelfQuotAux

/-- **The diagonalization** (§4): for a complete list `L` of the computable copies of `(G, c̄)`,
with `a ∈ p^α T_p(G)` of height exactly `α ≥ ω` and `G/⟨a⟩ ≅ G`, there is a computable copy `e` of
`G` such that for no `e' ∈ L` and no automorphism `σ` of the group `G` the map `n ↦ e⁻¹(σ(e' n))`
(an isomorphism from the copy `e'` onto the copy `e`) is computable. -/
theorem exists_diagonal_copy {cs : List G} {L : List (ℕ ≃ G)}
    (hL : ∀ e ∈ L, Foundations.IsComputableCopy (withConsts (groupStr G) cs) e)
    (hcomp : ∀ e : ℕ ≃ G, Foundations.IsComputableCopy (withConsts (groupStr G) cs) e →
      ∃ e' ∈ L, CompIso (withConsts (groupStr G) cs) e' e)
    (hne : L ≠ []) (hα : Ordinal.omega0 ≤ α) {a : G} (ha : a ∈ pAlphaTorsion G p α)
    (haU : a ∉ pMul p (pAlphaTorsion G p α)) (φ : (G ⧸ AddSubgroup.zmultiples a) ≃+ G)
    (hb : IsRationalBasis b) : ∃ e : ℕ ≃ G, AbelianCC.IsComputableCopy e ∧
      ∀ e' ∈ L, ∀ σ : G ≃+ G, ¬ Computable fun n => e.symm (σ (e' n)) := by
  classical
  obtain ⟨f, hf, hLU, eP, I, hfin, haf, hP, hI, hadd, hnsm, hchi, hkp, hcz, hwit, henF, henS⟩ :=
    exists_ingr hL hcomp hne ha haU φ hb
  have hS := isSem_of_isIngr hα hb hf hfin hLU haf haU hI
  have hcI := I.computable_stage hadd hnsm hchi hkp hcz hwit henF henS
  have hFc : Computable I.frame := Computable.fst.comp hcI
  have hfr := I.isFrame_stage hS.add hS.nsmul hS.zero hS.chiEq
  obtain ⟨eQ, hQ, hlim⟩ := exists_isComputablePair_of_frame hP hFc hfr (Ingr.frame_conv I hS)
      (Ingr.frame_surj I hS)
  obtain ⟨eB, hBc, hB⟩ := hI.pullback hQ
  obtain ⟨eGB, hGB⟩ := exists_pullbackEquiv hb
  refine ⟨eB.trans eGB.symm.toEquiv, isComputableCopy_trans hBc eGB.symm, ?_⟩
  intro e' he' σ hΨ
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 he'
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hΨ.partrec)
  have hcode : Nat.Partrec.Code.ofNatCode (Encodable.encode c) = c := Denumerable.ofNat_encode c
  let x : ℕ → G := fun n => L.get i (I.wit i n)
  let ψ : ℕ → ℕ := fun n => (eB.trans eGB.symm.toEquiv).symm (σ (x n))
  have hx : ∀ n, x n ∈ pAlphaTorsion G p α ⊓ torsionBy G p := fun n => (hI.wit i n).1
  have hxt : ∀ n, σ (x n) ∈ torsion G := by
    intro n
    have hp : p • σ (x n) = 0 := by
      rw [← map_nsmul, mem_torsionBy.1 (AddSubgroup.mem_inf.1 (hx n)).2, map_zero]
    exact mem_torsion.2 ⟨p, (Fact.out : p.Prime).pos, hp⟩
  have hxind : ∀ m n, m < n → x m ≠ x n := by
    intro m n hmn h
    refine (hI.wit i n).2 ?_
    have h' : L.get i (I.wit i n) = L.get i (I.wit i m) := h.symm
    rw [h']
    exact AddSubgroup.subset_closure ⟨m, hmn, rfl⟩
  have hψB : ∀ n, eB (ψ n) = eGB (σ (x n)) := by
    intro n
    show eB (eB.symm (eGB (σ (x n)))) = _
    exact eB.apply_symm_apply _
  have hfirst : ∀ n, eQ (I.enFst (ψ n)) = ((σ (x n) : G) : G ⧸ basisSpan b) := by
    intro n
    have h1 := (hB (ψ n)).1
    rw [hψB, hGB] at h1
    exact h1.symm
  have hsnd : ∀ n, I.enSndZero (ψ n) = true := by
    intro n
    refine ((hB (ψ n)).2.1 ?_).2
    rw [hψB, hGB]
    exact (coord_eq_zero_iff hb _).2 (hxt n)
  have hinj : Function.Injective fun n => I.enFst (ψ n) := by
    have key : ∀ m n, I.enFst (ψ m) = I.enFst (ψ n) → m ≤ n := by
      intro m n hmn
      by_contra hlt
      have h1 : eQ (I.enFst (ψ m)) = eQ (I.enFst (ψ n)) := by rw [hmn]
      rw [hfirst, hfirst] at h1
      have h2 := mk_injOn_torsion hb (hxt m) (hxt n) h1
      exact hxind n m (by omega) (σ.injective h2).symm
    intro m n h
    exact le_antisymm (key m n h) (key n m h.symm)
  have hkp' : ∀ n, ∃ s₀, ∀ s, s₀ ≤ s →
      I.enFst (ψ n) < (I.frame s).length ∧ I.kp ((I.frame s).getD (I.enFst (ψ n)) 0) = true := by
    intro n
    obtain ⟨s₀, hs⟩ := hlim (I.enFst (ψ n))
    refine ⟨s₀, fun s hs' => ⟨(hs s hs').1, ?_⟩⟩
    rw [hI.kp, ← (hs s hs').2, hfirst]
    exact SelfQuotAux.kp_of_sigma hb σ (AddSubgroup.mem_inf.1 (hx n)).2
  obtain ⟨n, s₀, hn⟩ := Ingr.met I hS (k := Nat.pair i (Encodable.encode c)) (by simp [hI.d_eq])
      (ψ := ψ)
    (fun n => by
      simp only [Nat.unpair_pair, hcode, hc]
      exact Part.mem_some_iff.2 rfl)
    hsnd hinj hkp'
  obtain ⟨s₁, hs₁⟩ := hlim (I.enFst (ψ n))
  have hs := hs₁ (max s₀ s₁) (le_max_right _ _)
  have hcz' := (hn (max s₀ s₁) (le_max_left _ _)).2
  have := SelfQuotAux.cz_of_sigma hb hf hfin hLU hI σ (hx n)
      (c := (I.frame (max s₀ s₁)).getD (I.enFst (ψ n)) 0)
    (by rw [← hs.2, hfirst])
  rw [hcz'] at this
  exact Bool.false_ne_true this

end SelfQuot

/-- **Theorem `thm:selfquot`**, with `rem:constSQ`: the `Prop` `SelfQuotStatement` of
`Statements.lean` holds. -/
theorem selfQuotStatement : SelfQuotStatement := by
  intro G _ cs hcs hrank p _ α hα a ha haU φ _ hfd
  obtain ⟨_, n, L, hLn, hL, hcomp⟩ := hfd
  obtain ⟨_, b, hb⟩ := exists_rationalBasis hrank
  have hne : L ≠ [] := by
    obtain ⟨e0, he0⟩ := hcs
    obtain ⟨e', he'L, -⟩ := hcomp e0 he0
    exact List.ne_nil_of_mem he'L
  obtain ⟨e, hec, hnot⟩ := SelfQuot.exists_diagonal_copy hL hcomp hne hα ha haU φ hb
  obtain ⟨e', he', σ, hσ, hΨ⟩ := hcomp e ((isComputableCopy_withConsts_groupStr_iff cs e).2 hec)
  have hadd := (isAut_groupStr_iff σ).1 ((Foundations.isAut_withConsts_iff _ cs σ).1 hσ).1
  exact hnot e' he' { toEquiv := σ, map_add' := hadd } hΨ

end AbelianCC
