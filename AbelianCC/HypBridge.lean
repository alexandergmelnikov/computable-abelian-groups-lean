import AbelianCC.HypCat
import AbelianCC.GroupStr
import AbelianCC.Foundations.CopyInvariance

/-!
# The two notions of relative `Δ⁰_α`-categoricity for groups agree at every level

For an abelian group `G` with a list of named constants
`cs`, there are two formalisations of "`(G, cs)` is relatively `Δ⁰_α`-categorical", for a notation
`a` of `α`:
* `AbelianCC.IsRelCatAt G cs a` (`HypCat.lean`): copies are enumerations `e : ℕ ≃ G`
  with the graph of addition `diagram e` as oracle, and the constants may sit at the images of `cs`
  under any automorphism `τ`;
* `Foundations.IsRelCatAt (withConsts (groupStr G) cs) a` (`Foundations/Structures.lean` and
  `GroupStr.lean`): `(G, cs)` as a relational structure, with its atomic diagram as
  oracle.
`GroupStr.lean` proved that they agree at level `a = 1`. Here they agree at every `a ∈ O`
(`isRelCatAt_iff_foundations`), using the degree invariance of jumps along notations (`hjump_congr`)
and the Turing equivalence of the two oracles (`diag_withConsts_groupStr_equiv`, `diagram_equiv`).
Consequently the two notions of "relatively hyperarithmetically categorical" agree
(`isRelHypCat_withConsts_iff`), and in `AbelianCC.IsRelCatAt` the computable copy `e₀` may be any
computable copy (`IsRelCatAt.forall_computableCopy`).
-/

namespace AbelianCC

open Foundations KPComplete

variable {G : Type*} [AddCommGroup G]

/-- Computability in the jump of the diagram along `a` does not depend on which of the two diagrams
is used. -/
theorem computableIn_hjump_diag_iff (cs : List G) (e : ℕ ≃ G) {a : ℕ} (ha : InO a) (f : ℕ → ℕ) :
    ComputableIn {chi (hjump (diag (withConsts (groupStr G) cs) e) a)} f ↔
      ComputableIn {chi (hjump (diagram e) a)} f := by
  have hequiv : TuringEquivalent (chi (diag (withConsts (groupStr G) cs) e)) (chi (diagram e)) :=
    ⟨(diag_withConsts_groupStr_equiv cs e).1.trans (diagram_equiv e).1,
      (diagram_equiv e).2.trans (diag_withConsts_groupStr_equiv cs e).2⟩
  have h := hjump_congr hequiv ha
  exact ⟨computableIn_of_turingReducible' h.1, computableIn_of_turingReducible' h.2⟩

/-- Moving a copy by an automorphism of `G` does not change its diagram. -/
theorem diagram_trans (e : ℕ ≃ G) (τ : G ≃+ G) : diagram (e.trans τ.toEquiv) = diagram e := by
  unfold diagram
  rw [addTable_trans]

/-- Transfer of an isomorphism between the two notions of copy: a copy `(e, τ)` of
`AbelianCC.IsRelCatAt` is the `Foundations` copy `e.trans τ⁻¹`. -/
theorem transfer_iso (cs : List G) {a : ℕ} (ha : InO a) (e₀ e : ℕ ≃ G) (τ : G ≃+ G) (σ : G ≃ G)
    (hσ : IsAut (withConsts (groupStr G) cs) σ)
    (hc : ComputableIn {chi (hjump (diag (withConsts (groupStr G) cs) (e.trans τ.symm.toEquiv)) a)}
      (fun n => (e.trans τ.symm.toEquiv).symm (σ (e₀ n)))) :
    ∃ σ' : G ≃+ G, (∀ g ∈ cs, σ' g = τ g) ∧
      ComputableIn {chi (hjump (diagram e) a)} (fun n => e.symm (σ' (e₀ n))) := by
  rw [isAut_withConsts_iff, isAut_groupStr_iff] at hσ
  refine ⟨(AddEquiv.mk' σ hσ.1).trans τ, fun g hg => by show τ (σ g) = τ g; rw [hσ.2 g hg], ?_⟩
  rw [computableIn_hjump_diag_iff cs _ ha, diagram_trans] at hc
  convert hc using 2 with n
  simp
  rfl

/-- The two formalisations of relative `Δ⁰_a`-categoricity of `(G, cs)` agree at every notation
`a ∈ O`. -/
theorem isRelCatAt_iff_foundations (cs : List G) {a : ℕ} (ha : InO a) :
    Foundations.IsRelCatAt (withConsts (groupStr G) cs) a ↔ IsRelCatAt G cs a := by
  constructor
  · rintro ⟨e₀, he₀, h⟩
    refine ⟨e₀, (isComputableCopy_withConsts_groupStr_iff cs e₀).1 he₀, fun e τ => ?_⟩
    obtain ⟨σ, hσ, hc⟩ := h (e.trans τ.symm.toEquiv)
    exact transfer_iso cs ha e₀ e τ σ hσ hc
  · rintro ⟨e₀, he₀, h⟩
    refine ⟨e₀, (isComputableCopy_withConsts_groupStr_iff cs e₀).2 he₀, fun e => ?_⟩
    obtain ⟨σ, hσ, hc⟩ := h e (AddEquiv.refl G)
    refine ⟨σ.toEquiv, ?_, (computableIn_hjump_diag_iff cs e ha _).2 hc⟩
    rw [isAut_withConsts_iff, isAut_groupStr_iff]
    exact ⟨fun a b => map_add σ a b, fun x hx => by simpa using hσ x hx⟩

/-- The two formalisations of relative hyperarithmetical categoricity of `(G, cs)` agree. -/
theorem isRelHypCat_withConsts_iff (cs : List G) :
    Foundations.IsRelHypCat (withConsts (groupStr G) cs) ↔ IsRelHypCatOver G cs :=
  exists_congr fun _ => and_congr_right fun ha => isRelCatAt_iff_foundations cs ha

/-- In `AbelianCC.IsRelCatAt` the computable copy may be chosen freely: if `(G, cs)` is relatively
`Δ⁰_a`-categorical (`a ∈ O`), then from every computable copy `e₀` every copy `(e, τ)` is reached by
an isomorphism computable in `D(e)^(a)` that sends the constants `cs` to `τ(cs)`. -/
theorem IsRelCatAt.forall_computableCopy {cs : List G} {a : ℕ} (h : IsRelCatAt G cs a) (ha : InO a)
    (e₀ : ℕ ≃ G) (he₀ : IsComputableCopy e₀) (e : ℕ ≃ G) (τ : G ≃+ G) :
    ∃ σ : G ≃+ G, (∀ g ∈ cs, σ g = τ g) ∧
      ComputableIn {chi (hjump (diagram e) a)} (fun n => e.symm (σ (e₀ n))) := by
  obtain ⟨σ, hσ, hc⟩ := Foundations.IsRelCatAt.forall_computableCopy
    ((isRelCatAt_iff_foundations cs ha).2 h) ha e₀
    ((isComputableCopy_withConsts_groupStr_iff cs e₀).2 he₀) (e.trans τ.symm.toEquiv)
  exact transfer_iso cs ha e₀ e τ σ hσ hc

end AbelianCC
