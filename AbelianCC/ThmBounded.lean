import AbelianCC.BoundedHeights
import AbelianCC.Foundations.EffectiveBF
import AbelianCC.Foundations.ConstsNil
import AbelianCC.TheoremAB

/-!
# `thm:bounded`: finite rank and bounded reduced primary parts give relative `Δ⁰_3`-categoricity

Source: the paper, §8, Theorem `thm:bounded`:

*Let `G` be a computable abelian group of finite rank such that for every prime `p` the reduced
primary part `T_p/D_p` is bounded (no uniform bound is assumed). Then `G` is relatively
`Δ⁰_3`-categorical.*

Formalised as `thmBounded`: `IsComputableStr (groupStr G)`, `rank G < ℵ₀`, and, for every prime `p`,
some `p^n` maps `T_p` into `D_p` (that is, `T_p/D_p` is bounded; `n` depends on `p`) imply
`IsRelCatAt (groupStr G) (natNotation 2)`:
for every copy `e` of `G`, some isomorphism from a fixed computable copy onto `e` is computable in
`D(e)''` (`hjump X (natNotation 2) = X''` by `hjump_natNotation`; the convention is explained in the
docstring of `Main.lean`).

The proof is not the paper's (which splits off the divisible part, computes local invariants modulo
`p^ℓ` and glues them); it is an effective back-and-forth:
* `HtRel e₀ e b` relates a list `L` of codes in a computable copy `e₀` to a list `M` of codes in the
  copy `e` when the tuples `e₀(L) b̄` and `e(M) b̄` satisfy `SameHeights` (`BoundedHeights.lean`):
  the same integer relations and the same finite `p`-heights, for a fixed rational basis `b̄`;
* `decIn_htRel`: this relation is decidable in `D(e)''`. Codes of integer combinations are
  computable in `D(e)` (`ci_codeIntComb`), so "`= 0`" is decidable in `D(e)`; "`∈ p^n G`" is
  `Σ⁰_1(D(e))`; each clause is therefore decidable in `D(e)'`, and the universal quantifier over the
  coefficients and over `p, n` costs one more jump;
* `exists_addEquiv_of_sameHeights` (`BoundedHeights.lean`, from `thm:bounded-length`) gives the
  forth and back steps, and `exists_isAut_computableIn_of_bf` (`Foundations/EffectiveBF.lean`) the
  isomorphism computable in `D(e)''`.
-/

namespace AbelianCC

open Foundations CETheory KPComplete

section SameHeights

variable {G : Type*} [AddCommGroup G]

/-- `SameHeights` is symmetric (used for the back step). -/
theorem sameHeights_symm {l l' : List G} (h : SameHeights l l') : SameHeights l' l :=
  ⟨h.1.symm, fun k => ⟨((h.2 k).1).symm, fun p n => ((h.2 k).2 p n).symm⟩⟩

end SameHeights

namespace ThmBoundedAux

theorem encode_int_ofNat (n : ℕ) : Encodable.encode (n : ℤ) = 2 * n := by
  rfl

theorem encode_int_negSucc (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := by
  rfl

/-- `z ↦ z.toNat` is primitive recursive on `ℤ`. -/
theorem primrec_toNat : Primrec (fun z : ℤ => z.toNat) := by
  have : Primrec (fun n : ℕ => if n % 2 = 0 then n / 2 else 0) :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
        (Primrec.const 0))
      (Primrec.nat_div.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)
  refine (this.comp Primrec.encode).of_eq fun z => ?_
  cases z with
  | ofNat n => simp only [Int.ofNat_eq_natCast, encode_int_ofNat]; simp
  | negSucc n => simp only [encode_int_negSucc]; simp [Int.negSucc_eq]; omega

/-- `z ↦ (-z).toNat` is primitive recursive on `ℤ`. -/
theorem primrec_toNat_neg : Primrec (fun z : ℤ => (-z).toNat) := by
  have : Primrec (fun n : ℕ => if n % 2 = 1 then n / 2 + 1 else 0) :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
        (Primrec.const 1))
      (Primrec.nat_add.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)) (Primrec.const 1))
          (Primrec.const 0)
  refine (this.comp Primrec.encode).of_eq fun z => ?_
  cases z with
  | ofNat n => simp only [Int.ofNat_eq_natCast, encode_int_ofNat]; simp
  | negSucc n => simp only [encode_int_negSucc]; simp [Int.negSucc_eq]; omega

/-- `0 ≤ z` is decidable primitive recursively. -/
theorem primrecPred_nonneg : PrimrecPred (fun z : ℤ => 0 ≤ z) := by
  have : PrimrecPred (fun n : ℕ => n % 2 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)
  refine (this.comp Primrec.encode).of_eq fun z => ?_
  cases z with
  | ofNat n => simp only [Int.ofNat_eq_natCast, encode_int_ofNat]; simp
  | negSucc n => simp only [encode_int_negSucc]; simp [Int.negSucc_eq]; omega


theorem ci_congr {α β : Type*} [Primcodable α] [Primcodable β] {O : Set PF} {f g : α → β}
    (h : ∀ a, f a = g a) (hf : ComputableIn O f) : ComputableIn O g :=
  (funext h : f = g) ▸ hf

section Oracle

variable {G : Type} [AddCommGroup G] (e : ℕ ≃ G)

/-- Addition of codes is computable in the atomic diagram. -/
theorem ci_add : ComputableIn {chi (diag (groupStr G) e)}
    (fun p : ℕ × ℕ => addTable e p.1 p.2) := by
  have hred : TuringReducible (addOracle e) (chi (diag (groupStr G) e)) :=
    (turingReducible_addOracle_diag e []).trans
        (ConstsNilAux.turingEquivalent_diag (groupStr G) e).1
  exact computableIn_of_turingReducible' hred (computableIn₂_addTable e)

/-- `n • g` on codes. -/
theorem ci_nsmul : ComputableIn {chi (diag (groupStr G) e)}
    (fun p : ℕ × ℕ => e.symm (p.2 • e p.1)) := by
  have hh : ComputableIn {chi (diag (groupStr G) e)} (fun t : ℕ × ℕ × ℕ => addTable e t.2.2 t.1) :=
    ArithmeticalAux.ci_comp (f := fun p : ℕ × ℕ => addTable e p.1 p.2) (g := fun t : ℕ × ℕ × ℕ =>
        (t.2.2, t.1))
      (ci_add e) (ArithmeticalAux.ci_pair
        (ArithmeticalAux.ci_comp (f := fun t : ℕ × ℕ => t.2) (g := fun t : ℕ × ℕ × ℕ => t.2)
          ComputableIn.snd ComputableIn.snd) ComputableIn.fst)
  have := ArithmeticalAux.ci_natRec (g := fun _ : ℕ => e.symm 0) (ComputableIn.const _) hh
  refine ci_congr (fun p => ?_) this
  obtain ⟨c, n⟩ := p
  simp only
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [ih]
    apply e.injective
    simp [addTable_spec, succ_nsmul]

/-- Negation of codes (unbounded search for the inverse). -/
theorem ci_neg : ComputableIn {chi (diag (groupStr G) e)} (fun c : ℕ => e.symm (-e c)) := by
  set O : Set PF := {chi (diag (groupStr G) e)} with hO
  have h1 : ComputableIn O (fun u : ℕ => addTable e (Nat.unpair u).1 (Nat.unpair u).2) :=
    ArithmeticalAux.ci_comp (f := fun p : ℕ × ℕ => addTable e p.1 p.2)
        (g := fun u : ℕ => Nat.unpair u)
      (ci_add e) Computable.unpair.computableIn
  have h2 : Primrec (fun n : ℕ => if n = e.symm 0 then 0 else 1) :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const _)) (Primrec.const 0) (Primrec.const 1)
  have h3 : ComputableIn O (fun u : ℕ => if addTable e (Nat.unpair u).1 (Nat.unpair u).2 =
      e.symm 0 then 0 else 1) :=
    ArithmeticalAux.ci_comp (f := fun n : ℕ => if n = e.symm 0 then 0 else 1)
      (g := fun u : ℕ => addTable e (Nat.unpair u).1 (Nat.unpair u).2) h2.computableIn h1
  have hq : TotIn O (fun u => if (fun w t => decide (addTable e w t = e.symm 0)) (Nat.unpair u).1
      (Nat.unpair u).2
      then 0 else 1) := by
    refine RecursiveIn.iff_nat.mp (ci_congr (fun u => ?_) h3)
    simp
  obtain ⟨tf, htf, hspec⟩ := BFAux.totIn_search (q := fun w t => decide (addTable e w t = e.symm 0))
      hq
    (fun w => ⟨e.symm (-e w), by simp [addTable]⟩)
  refine ci_congr (fun c => ?_) (RecursiveIn.iff_nat.mpr htf)
  have := hspec c
  simp only [decide_eq_true_eq] at this
  have h4 := congrArg e this
  rw [addTable_spec] at h4
  simp only [Equiv.apply_symm_apply] at h4
  exact (Equiv.eq_symm_apply e).2 (eq_neg_of_add_eq_zero_right h4)

/-- `z • g` on codes. -/
theorem ci_zsmul : ComputableIn {chi (diag (groupStr G) e)}
    (fun p : ℤ × ℕ => e.symm (p.1 • e p.2)) := by
  set O : Set PF := {chi (diag (groupStr G) e)} with hO
  have hn1 : ComputableIn O (fun p : ℤ × ℕ => (p.2, p.1.toNat)) :=
    ArithmeticalAux.ci_pair (Primrec.snd.computableIn)
        ((primrec_toNat.comp Primrec.fst).computableIn)
  have hn2 : ComputableIn O (fun p : ℤ × ℕ => (p.2, (-p.1).toNat)) :=
    ArithmeticalAux.ci_pair (Primrec.snd.computableIn)
        ((primrec_toNat_neg.comp Primrec.fst).computableIn)
  have hA := ArithmeticalAux.ci_comp (ci_nsmul e) hn1
  have hB := ArithmeticalAux.ci_comp (ci_neg e) (ArithmeticalAux.ci_comp (ci_nsmul e) hn2)
  have hC := ArithmeticalAux.ci_comp (f := fun p : ℕ × ℕ => addTable e p.1 p.2) (ci_add e)
    (ArithmeticalAux.ci_pair hA hB)
  refine ci_congr (fun p => ?_) hC
  obtain ⟨z, c⟩ := p
  simp only
  apply e.injective
  simp only [addTable_spec, Equiv.apply_symm_apply]
  have hz : z = (z.toNat : ℤ) + -((-z).toNat : ℤ) := by omega
  conv_rhs => rw [hz]
  rw [add_smul, neg_smul, natCast_zsmul, natCast_zsmul]

/-- One step of the summation: add the code of `k₀ • e c₀` to the accumulator and drop the heads. -/
def icStep (s : ℕ × List ℤ × List ℕ) : ℕ × List ℤ × List ℕ :=
  (addTable e s.1 (e.symm (s.2.1.headI • e s.2.2.headI)), s.2.1.tail, s.2.2.tail)

theorem icStep_iterate : ∀ (ks : List ℤ) (cs : List ℕ) (acc : ℕ),
    ((icStep e)^[min ks.length cs.length] (acc, ks, cs)).1 = e.symm (e acc + intComb ks (cs.map e))
  | [], cs, acc => by simp [intComb]
  | k :: ks, [], acc => by simp [intComb]
  | k :: ks, c :: cs, acc => by
    have : min (k :: ks).length (c :: cs).length = min ks.length cs.length + 1 := by simp
    rw [this, Function.iterate_succ_apply]
    have h := icStep_iterate ks cs (addTable e acc (e.symm (k • e c)))
    simp only [icStep, List.headI_cons, List.tail_cons]
    rw [h]
    congr 1
    simp [intComb, addTable_spec, add_assoc]

theorem ci_icStep : ComputableIn {chi (diag (groupStr G) e)} (icStep e) := by
  have hs1 : ComputableIn {chi (diag (groupStr G) e)} (fun s : ℕ × List ℤ × List ℕ => s.1) :=
      ComputableIn.fst
  have hks : Computable (fun s : ℕ × List ℤ × List ℕ => s.2.1) := Computable.fst.comp Computable.snd
  have hcs : Computable (fun s : ℕ × List ℤ × List ℕ => s.2.2) := Computable.snd.comp Computable.snd
  have hz : ComputableIn {chi (diag (groupStr G) e)}
      (fun s : ℕ × List ℤ × List ℕ => e.symm (s.2.1.headI • e s.2.2.headI)) :=
    ArithmeticalAux.ci_comp (f := fun p : ℤ × ℕ => e.symm (p.1 • e p.2))
      (g := fun s : ℕ × List ℤ × List ℕ => (s.2.1.headI, s.2.2.headI)) (ci_zsmul e)
      (Computable.pair (Primrec.list_headI.to_comp.comp hks)
          (Primrec.list_headI.to_comp.comp hcs)).computableIn
  have hadd := ArithmeticalAux.ci_comp (f := fun p : ℕ × ℕ => addTable e p.1 p.2)
    (g := fun s : ℕ × List ℤ × List ℕ => (s.1, e.symm (s.2.1.headI • e s.2.2.headI))) (ci_add e)
    (ArithmeticalAux.ci_pair hs1 hz)
  exact ArithmeticalAux.ci_pair hadd (Computable.pair (Primrec.list_tail.to_comp.comp hks)
    (Primrec.list_tail.to_comp.comp hcs)).computableIn

end Oracle

/-- The code of an integer combination is computable in the diagram. -/
theorem ci_codeIntComb' {G : Type} [AddCommGroup G] (e : ℕ ≃ G) :
    ComputableIn {chi (diag (groupStr G) e)}
      (fun x : List ℤ × List ℕ => e.symm (intComb x.1 (x.2.map e))) := by
  set O : Set PF := {chi (diag (groupStr G) e)} with hO
  have hg : ComputableIn O (fun x : List ℤ × List ℕ => (e.symm 0, x.1, x.2)) :=
    ArithmeticalAux.ci_pair (ComputableIn.const _) ComputableIn.id
  have hh : ComputableIn O (fun t : (List ℤ × List ℕ) × ℕ × ℕ × List ℤ × List ℕ =>
      icStep e t.2.2) :=
    ArithmeticalAux.ci_comp (f := icStep e) (g := fun t : (List ℤ × List ℕ) × ℕ × ℕ × List ℤ ×
        List ℕ => t.2.2)
      (ci_icStep e) (ArithmeticalAux.ci_comp ComputableIn.snd ComputableIn.snd)
  have hrec := ArithmeticalAux.ci_natRec hg hh
  have hmin : Computable (fun x : List ℤ × List ℕ => (x, min x.1.length x.2.length)) :=
    Computable.pair Computable.id
        (Primrec.nat_min.to_comp.comp (Computable.list_length.comp Computable.fst)
      (Computable.list_length.comp Computable.snd))
  have := ArithmeticalAux.ci_comp (f := fun s : ℕ × List ℤ × List ℕ => s.1) ComputableIn.fst
    (ArithmeticalAux.ci_comp hrec hmin.computableIn)
  refine ci_congr (fun x => ?_) this
  obtain ⟨ks, cs⟩ := x
  have key : ∀ n : ℕ, (Nat.rec (motive := fun _ => ℕ × List ℤ × List ℕ) (e.symm 0, ks, cs)
      (fun y IH => icStep e IH) n) = (icStep e)^[n] (e.symm 0, ks, cs) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ← ih]
  simp only
  rw [key, icStep_iterate]
  simp


end ThmBoundedAux

variable {G : Type} [AddCommGroup G]

/-- The code, in the copy `e`, of the integer combination `∑ᵢ kᵢ • e(cᵢ)` of the elements with codes
`cᵢ` (`intComb`;
it ignores the surplus entries of the longer list) is computable in the atomic diagram of `e`, as a
function of the list `k` of coefficients and the list `c` of codes. -/
theorem ci_codeIntComb (e : ℕ ≃ G) :
    ComputableIn {chi (diag (groupStr G) e)}
      (fun x : List ℤ × List ℕ => e.symm (intComb x.1 (x.2.map e))) :=
  ThmBoundedAux.ci_codeIntComb' e

/-- The relation of the back-and-forth for `thm:bounded`, on pairs `(L, M)` of lists of codes: the
tuples `e₀(L) b̄` and `e(M) b̄` have the same integer relations and the same finite `p`-heights
(`SameHeights`). Here `e₀(L)` is the list of the elements with codes `L` in the copy `e₀`, and `b̄`
is a fixed tuple (a rational basis in `thmBounded`). -/
def HtRel (e₀ e : ℕ ≃ G) {r : ℕ} (b : Fin r → G) (x : List ℕ × List ℕ) : Prop :=
  SameHeights (x.1.map e₀ ++ List.ofFn b) (x.2.map e ++ List.ofFn b)

namespace ThmBoundedAux

theorem primrec₂_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem decIn_eq {α : Type*} [Primcodable α] {Y : ℕ → Bool} {f g : α → ℕ}
    (hf : ComputableIn {chi Y} f) (hg : ComputableIn {chi Y} g) : DecIn Y (fun a => f a = g a) :=
  ⟨fun a => decide (f a = g a), ArithmeticalAux.ci_comp
    (f := fun p : ℕ × ℕ => decide (p.1 = p.2))
        (Primrec₂.computableIn₂ (Primrec.eq.decide : Primrec₂ (fun a b : ℕ => decide (a = b))))
    (ArithmeticalAux.ci_pair hf hg), fun a => by simp⟩

theorem decIn_iff {α : Type*} [Primcodable α] {Y : ℕ → Bool} {P Q : α → Prop}
    (hP : DecIn Y P) (hQ : DecIn Y Q) : DecIn Y (fun a => P a ↔ Q a) :=
  ((hP.imp hQ).and (hQ.imp hP)).of_iff fun a => by simp [iff_def]

theorem ci_of_computableCopy {G : Type} {S : RelStr G} {e₀ : ℕ ≃ G}
    (he₀ : Foundations.IsComputableCopy S e₀) {Y : ℕ → Bool} {α β : Type*} [Primcodable α]
    [Primcodable β] {f : α → β} (hf : ComputableIn {chi (diag S e₀)} f) : ComputableIn {chi Y} f :=
  RecursiveIn.subst hf fun g hg => by
    have hg' : g = chi (diag S e₀) := hg
    subst hg'
    have hb : Computable (fun b : Bool => bitNat b) :=
        (Primrec.dom_bool (fun b : Bool => bitNat b)).to_comp
    exact Partrec.recursiveIn (hb.comp he₀).partrec

theorem decIn_comb_clauses {G : Type} [AddCommGroup G] (e : ℕ ≃ G) {Y : ℕ → Bool} {α : Type*}
    [Primcodable α] {ks : α → List ℤ} {cs : α → List ℕ} {ps ns : α → ℕ}
    (hks : Computable ks) (hcs : Computable cs) (hps : Computable ps) (hns : Computable ns)
    (hc : ComputableIn {chi Y} (fun x : List ℤ × List ℕ => e.symm (intComb x.1 (x.2.map e))))
    (hn : ComputableIn {chi Y} (fun p : ℕ × ℕ => e.symm (p.2 • e p.1))) :
    DecIn Y (fun a => intComb (ks a) ((cs a).map e) = 0) ∧
      DecIn (jump Y) (fun a => intComb (ks a) ((cs a).map e) ∈ pPow G (ps a) (ns a)) := by
  have hF : ComputableIn {chi Y} (fun a => e.symm (intComb (ks a) ((cs a).map e))) :=
    ArithmeticalAux.ci_comp (f := fun x : List ℤ × List ℕ => e.symm (intComb x.1 (x.2.map e)))
      (g := fun a => (ks a, cs a)) hc (Computable.pair hks hcs).computableIn
  refine ⟨?_, ?_⟩
  · refine (decIn_eq hF (ComputableIn.const (e.symm 0))).of_iff fun a => ?_
    rw [e.symm.injective.eq_iff]
  · have hP : DecIn Y (fun z : α × ℕ => e.symm ((ps z.1 ^ ns z.1) • e z.2) =
      e.symm (intComb (ks z.1) ((cs z.1).map e))) := by
      refine decIn_eq ?_
          (ArithmeticalAux.ci_comp (f := fun a : α => e.symm (intComb (ks a) ((cs a).map e)))
        (g := fun z : α × ℕ => z.1) hF Computable.fst.computableIn)
      refine ArithmeticalAux.ci_comp (f := fun p : ℕ × ℕ => e.symm (p.2 • e p.1))
        (g := fun z : α × ℕ => (z.2, ps z.1 ^ ns z.1)) hn ?_
      exact (Computable.pair Computable.snd
        (primrec₂_pow.to_comp.comp (hps.comp Computable.fst)
            (hns.comp Computable.fst))).computableIn
    refine (DecIn.exists_jump (P := fun (a : α) (y : ℕ) => e.symm ((ps a ^ ns a) • e y) =
        e.symm (intComb (ks a) ((cs a).map e))) hP).of_iff fun a => ?_
    rw [mem_pPow]
    simp only [e.symm.injective.eq_iff]
    exact ⟨fun ⟨y, hy⟩ => ⟨e y, hy⟩, fun ⟨y, hy⟩ =>
        ⟨e.symm y, by rw [Equiv.apply_symm_apply]; exact hy⟩⟩

theorem decIn_htRel' {G : Type} [AddCommGroup G] {e₀ : ℕ ≃ G}
    (he₀ : Foundations.IsComputableCopy (groupStr G) e₀) (e : ℕ ≃ G) {r : ℕ} (b : Fin r → G) :
    DecIn (jump^[2] (diag (groupStr G) e)) (HtRel e₀ e b) := by
  set X := diag (groupStr G) e with hX
  set cb₀ : List ℕ := List.ofFn (fun i => e₀.symm (b i)) with hcb₀
  set cb : List ℕ := List.ofFn (fun i => e.symm (b i)) with hcb
  have hl0 : ∀ L : List ℕ, (L ++ cb₀).map e₀ = L.map e₀ ++ List.ofFn b := by
    intro L; simp [hcb₀, List.map_ofFn]; funext i; simp
  have hl : ∀ L : List ℕ, (L ++ cb).map e = L.map e ++ List.ofFn b := by
    intro L; simp [hcb, List.map_ofFn]; funext i; simp
  have hks : Computable (fun a : (List ℕ × List ℕ) × (List ℤ × ℕ × ℕ) => a.2.1) :=
    Computable.fst.comp Computable.snd
  have hps : Computable (fun a : (List ℕ × List ℕ) × (List ℤ × ℕ × ℕ) => a.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hns : Computable (fun a : (List ℕ × List ℕ) × (List ℤ × ℕ × ℕ) => a.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hcs₀ : Computable (fun a : (List ℕ × List ℕ) × (List ℤ × ℕ × ℕ) => a.1.1 ++ cb₀) :=
    (Primrec.list_append.comp (Primrec.fst.comp Primrec.fst) (Primrec.const cb₀)).to_comp
  have hcs : Computable (fun a : (List ℕ × List ℕ) × (List ℤ × ℕ × ℕ) => a.1.2 ++ cb) :=
    (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) (Primrec.const cb)).to_comp
  obtain ⟨Z₀, M₀⟩ := decIn_comb_clauses e₀ (Y := X) hks hcs₀ hps hns
    (ci_of_computableCopy he₀ (ci_codeIntComb' e₀)) (ci_of_computableCopy he₀ (ci_nsmul e₀))
  obtain ⟨Z, M⟩ := decIn_comb_clauses e (Y := X) hks hcs hps hns (ci_codeIntComb' e) (ci_nsmul e)
  have hclause := (decIn_iff Z₀.to_jump Z.to_jump).and (decIn_iff M₀ M)
  have hall := DecIn.forall_jump (P := fun (x : List ℕ × List ℕ) (y : List ℤ × ℕ × ℕ) =>
      (intComb y.1 ((x.1 ++ cb₀).map e₀) = 0 ↔ intComb y.1 ((x.2 ++ cb).map e) = 0) ∧
      (intComb y.1 ((x.1 ++ cb₀).map e₀) ∈ pPow G y.2.1 y.2.2 ↔
        intComb y.1 ((x.2 ++ cb).map e) ∈ pPow G y.2.1 y.2.2)) hclause
  have hlen : DecIn (jump (jump X)) (fun x : List ℕ × List ℕ => x.1.length = x.2.length) :=
    DecIn.of_computablePred (PrimrecPred.computablePred
      (Primrec.eq.comp (Primrec.list_length.comp Primrec.fst)
          (Primrec.list_length.comp Primrec.snd)))
  refine (hlen.and hall).of_iff fun x => ?_
  simp only [HtRel, SameHeights, hl0, hl, List.length_append, List.length_ofFn, List.length_map]
  constructor
  · rintro ⟨hlen, hk⟩
    exact ⟨by omega, fun k => ⟨(hk (k, 0, 0)).1, fun p n => (hk (k, p, n)).2⟩⟩
  · rintro ⟨hlen, hk⟩
    exact ⟨by omega, fun y => ⟨(hk y.1).1, (hk y.1).2 y.2.1 y.2.2⟩⟩

end ThmBoundedAux

/-- **The complexity of `HtRel`**: for a computable copy `e₀` and any copy `e`, the relation
`HtRel e₀ e b` is decidable in `D(e)''`, the double jump of the atomic diagram of `e`. On codes,
"`= 0`" is decidable in `D(e)` (by `ci_codeIntComb`; the diagram of `e₀` is computable), "`∈ p^n G`"
is `Σ⁰_1(D(e))`, so each clause is decidable in `D(e)'`, and the universal quantifier over the
coefficients and over `p, n` makes the relation decidable in `D(e)''`. -/
theorem decIn_htRel {e₀ : ℕ ≃ G} (he₀ : Foundations.IsComputableCopy (groupStr G) e₀) (e : ℕ ≃ G)
    {r : ℕ} (b : Fin r → G) : DecIn (jump^[2] (diag (groupStr G) e)) (HtRel e₀ e b) :=
  ThmBoundedAux.decIn_htRel' he₀ e b

/-- **`thm:bounded`**: a computable abelian group `G` of finite rank such that, for every prime `p`,
the reduced primary part `T_p/D_p` is bounded (some `p^n` maps `T_p` into `D_p`; `n` depends on `p`)
is relatively `Δ⁰_3`-categorical:
`IsRelCatAt (groupStr G) (natNotation 2)`, i.e. for every copy `e` of `G`, some isomorphism from a
fixed computable copy onto `e` is computable in `D(e)''`. -/
theorem thmBounded (hG : IsComputableStr (groupStr G)) (hrank : rank G < Cardinal.aleph0)
    (hbdd : ∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ x ∈ primary G p, p ^ n • x ∈ Dp G p) :
    IsRelCatAt (groupStr G) (natNotation 2) := by
  obtain ⟨e₀, he₀⟩ := hG
  have : Countable G := ⟨⟨e₀.symm, e₀.symm.injective⟩⟩
  obtain ⟨r, b, hb⟩ := exists_rationalBasis hrank
  refine ⟨e₀, he₀, fun e => ?_⟩
  rw [hjump_natNotation]
  have hI := decIn_htRel he₀ e b
  have hforth : ∀ L M : List ℕ, HtRel e₀ e b (L, M) → ∀ j, ∃ y,
      HtRel e₀ e b (L ++ [j], M ++ [y]) := by
    intro L M hLM j
    obtain ⟨φ, hφ, hφb⟩ := exists_addEquiv_of_sameHeights hb hbdd (l := L.map e₀) (l' := M.map e)
        hLM
    refine ⟨e.symm (φ (e₀ j)), ?_⟩
    have h1 := sameHeights_map φ ((L ++ [j]).map e₀ ++ List.ofFn b)
    have hb' : (List.ofFn b).map φ = List.ofFn b := by
      rw [List.map_ofFn]; congr 1; funext i; exact hφb i
    have h2 : ((L ++ [j]).map e₀ ++ List.ofFn b).map φ = (M ++ [e.symm (φ (e₀ j))]).map e ++
        List.ofFn b := by
      simp only [List.map_append, List.map_cons, List.map_nil, hb', hφ]
      simp
    rw [h2] at h1
    exact h1
  have hback : ∀ L M : List ℕ, HtRel e₀ e b (L, M) → ∀ j, ∃ x,
      HtRel e₀ e b (L ++ [x], M ++ [j]) := by
    intro L M hLM j
    obtain ⟨φ, hφ, hφb⟩ := exists_addEquiv_of_sameHeights hb hbdd (l := L.map e₀) (l' := M.map e)
        hLM
    refine ⟨e₀.symm (φ.symm (e j)), ?_⟩
    have hb' : (List.ofFn b).map φ.symm = List.ofFn b := by
      rw [List.map_ofFn]; congr 1; funext i; exact (AddEquiv.symm_apply_eq φ).2 (hφb i).symm
    have h1 := sameHeights_map φ.symm ((M ++ [j]).map e ++ List.ofFn b)
    have hφ' : (M.map e).map φ.symm = L.map e₀ := by
      rw [← hφ]
      simp [List.map_map, Function.comp_def]
    have h2 : ((M ++ [j]).map e ++ List.ofFn b).map φ.symm =
        (L ++ [e₀.symm (φ.symm (e j))]).map e₀ ++ List.ofFn b := by
      simp only [List.map_append, List.map_cons, List.map_nil, hb', hφ']
      simp
    rw [h2] at h1
    exact sameHeights_symm h1
  have hat : ∀ L M : List ℕ, HtRel e₀ e b (L, M) → AtomEq (groupStr G) (groupStr G) (L.map e₀)
      (M.map e) := by
    intro L M hLM
    obtain ⟨φ, hφ, hφb⟩ := exists_addEquiv_of_sameHeights hb hbdd (l := L.map e₀) (l' := M.map e)
        hLM
    have hiso : IsAut (groupStr G) φ.toEquiv := (isAut_groupStr_iff _).2 (fun a b => map_add φ a b)
    have := atomEq_map_of_isRelIso hiso (L.map e₀)
    rw [show (L.map e₀).map φ.toEquiv = M.map e from hφ] at this
    exact this
  obtain ⟨σ, hσ, hc⟩ := exists_isAut_computableIn_of_bf (groupStr G) e₀ e
      (jump^[2] (diag (groupStr G) e))
    (fun L M => HtRel e₀ e b (L, M)) hI (sameHeights_refl _) hforth hback hat
  exact ⟨σ, hσ, hc⟩

end AbelianCC
