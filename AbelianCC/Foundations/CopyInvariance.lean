import AbelianCC.Foundations.Structures
import AbelianCC.Foundations.ETR

/-!
# Relative categoricity does not depend on the computable copy

General foundations. Imports only `Structures.lean` and `ETR.lean`.

`IsRelCatAt S a` (`Structures.lean`) asks for *some* computable copy `e₀` from which every copy `e`
is reached by an isomorphism computable in `D(e)^(a)`. Here: then *every* computable copy has this
property, at every notation `a ∈ O`. This is the usual definition ("`𝒜` is relatively
`Δ⁰_α`-categorical" for the given computable structure `𝒜`), and it shows that the existential form
is not weaker. Proof: two computable copies `e₀, e₀'` are isomorphic by a map computable in
`D(e₀')^(a) ≤_T ∅^(a) ≤_T D(e)^(a)` (`hjump_mono`), and a bijection computable in an oracle has an
inverse computable in it.
-/

namespace Foundations

open KPComplete CETheory

universe u

variable {A : Type u}

/-- Relative version of `computable_inverse`: the inverse of a bijection of `ℕ` computable in an
oracle is computable in it (unbounded search). -/
theorem totIn_inverse {O : Set PF} {f g : ℕ → ℕ} (hf : TotIn O f) (hfg : ∀ m, f (g m) = m)
    (hgf : ∀ n, g (f n) = n) : TotIn O g := by
  have hd : Computable (fun p : ℕ => if (Nat.unpair p).1 = (Nat.unpair p).2 then 0 else 1) :=
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.snd.comp Primrec.unpair)) (Primrec.const 0) (Primrec.const 1)).to_comp
  have h1 : TotIn O (fun z => Nat.unpair z |>.1) :=
    computable_totIn (Primrec.fst.comp Primrec.unpair).to_comp
  have h2 : TotIn O (fun z => (Nat.unpair z).2) :=
    computable_totIn (Primrec.snd.comp Primrec.unpair).to_comp
  have hh : TotIn O (fun z => if f (Nat.unpair z).2 = (Nat.unpair z).1 then 0 else 1) := by
    have := totIn_comp (computable_totIn hd) (totIn_pair h1 (totIn_comp hf h2))
    refine Nat.RecursiveIn.of_eq this fun z => ?_
    simp only [Nat.unpair_pair]
    by_cases h : f (Nat.unpair z).2 = (Nat.unpair z).1
    · simp [h]
    · simp [h, Ne.symm h]
  have := Nat.RecursiveIn.rfind hh
  refine Nat.RecursiveIn.of_eq this fun a => ?_
  refine Part.eq_some_iff.mpr (Nat.mem_rfind.mpr ⟨?_, fun {k} hk => ?_⟩)
  · simp [hfg]
  · have : f k ≠ a := fun h => by
      have := hgf k; rw [h] at this; omega
    simp [Nat.unpair_pair, this]

/-- If `(A, S)` is relatively `Δ⁰_a`-categorical (`a ∈ O`), then every computable copy `e₀` is
mapped onto every copy `e` by an isomorphism computable in `D(e)^(a)`. -/
theorem IsRelCatAt.forall_computableCopy {S : RelStr A} {a : ℕ} (h : IsRelCatAt S a) (ha : InO a)
    (e₀ : ℕ ≃ A) (he₀ : IsComputableCopy S e₀) (e : ℕ ≃ A) :
    ∃ σ : A ≃ A, IsAut S σ ∧ ComputableIn {chi (hjump (diag S e) a)}
    (fun n => e.symm (σ (e₀ n))) := by
  obtain ⟨e₁, he₁, hall⟩ := h
  obtain ⟨σ₁, hσ₁, hc₁⟩ := hall e₀
  obtain ⟨σ₂, hσ₂, hc₂⟩ := hall e
  have hT : TuringReducible (chi (diag S e₀)) (chi (diag S e)) := by
    apply turing_of_totIn
    exact computable_totIn ((Primrec.dom_bool (fun b : Bool => bitNat b)).to_comp.comp he₀)
  have hc₁' : ComputableIn {chi (hjump (diag S e) a)} (fun n => e₀.symm (σ₁ (e₁ n))) :=
    computableIn_of_turingReducible' (hjump_mono hT ha) hc₁
  have hinv : TotIn {chi (hjump (diag S e) a)} (fun n => e₁.symm (σ₁.symm (e₀ n))) :=
    totIn_inverse (RecursiveIn.iff_nat.mp hc₁') (by simp) (by simp)
  refine ⟨σ₁.symm.trans σ₂, IsRelIso.trans (IsRelIso.symm hσ₁) hσ₂, ?_⟩
  have := totIn_comp (RecursiveIn.iff_nat.mp hc₂) hinv
  refine RecursiveIn.iff_nat.mpr (Nat.RecursiveIn.of_eq this fun n => ?_)
  simp

end Foundations
