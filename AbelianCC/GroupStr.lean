import AbelianCC.Foundations.Structures
import AbelianCC.RelCompCat

/-!
# Abelian groups as structures: the bridge between `CompStructure.lean` and
`Foundations/Structures.lean`

An abelian group `G` is the relational structure
`groupStr G` whose only symbol (number `0`) is the graph `{[a, b, a + b]}` of addition; named
constants `cs` are added with `Foundations.withConsts`. Every structure in the language of groups
(`+`, `0`, `-`) with domain `ℕ` is computable from the graph of `+` and conversely, so this is the
paper's notion of a computable group and of its copies.

* The automorphisms of `groupStr G` are the additive automorphisms (`isAut_groupStr_iff`).
* A copy `e : ℕ ≃ G` is computable in the sense of `Foundations` iff its addition table is
  computable, the notion of `CompStructure.lean` (`isComputableCopy_groupStr_iff`), also with
  constants (`isComputableCopy_withConsts_groupStr_iff`).
* Relative computable categoricity in the sense of `Foundations` (level `1`) is the notion
  `IsRelCompCatOver` of `CompStructure.lean`, with and without constants
  (`isRelCatAt_one_iff_isRelCompCatOver`).
* Computable categoricity and finite computable dimension of `(G, cs)` (`IsCompCatOver`,
  `HasFiniteCompDimOver`), the notions of Theorems A and B, and: relatively computably categorical
  groups are computably categorical; in particular `W` (with and without the constant `b`) and
  `G_ω` (with and without `b, a`) are computably categorical.

The relative `Δ⁰_α`-categoricity of `HypCat.lean` (oracle `hjump (diagram e) a`) and that of
`Foundations` (oracle `hjump (diag S e) a`) use Turing equivalent oracles; that they agree at every
level needs the degree invariance of `hjump` (`Foundations/ETR.lean`), used in `HypBridge.lean`.
-/

namespace AbelianCC

open Foundations KPComplete

variable {G : Type*} [AddCommGroup G]

variable (G) in
/-- An abelian group as a relational structure: symbol `0` is the graph of addition, the other
symbols are empty. -/
def groupStr : RelStr G := fun i => if i = 0 then {l | ∃ a b : G, l = [a, b, a + b]} else ∅

/-- The automorphisms of `groupStr G` are the additive automorphisms. -/
theorem isAut_groupStr_iff (σ : G ≃ G) :
    IsAut (groupStr G) σ ↔ ∀ a b : G, σ (a + b) = σ a + σ b := by
  constructor
  · intro h a b
    have := (h 0 [a, b, a + b]).1 (by simp [groupStr])
    simp only [groupStr, ite_true, List.map_cons, List.map_nil] at this
    obtain ⟨x, y, hxy⟩ := this
    simp only [List.cons.injEq, and_true] at hxy
    obtain ⟨h1, h2, h3⟩ := hxy
    rw [h3, h1, h2]
  · intro hσ i l
    by_cases hi : i = 0
    · subst hi
      simp only [groupStr, ite_true, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨a, b, rfl⟩
        exact ⟨σ a, σ b, by simp [hσ]⟩
      · rintro ⟨a, b, hab⟩
        match l, hab with
        | [x, y, z], hab =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hab
          obtain ⟨h1, h2, h3⟩ := hab
          have : σ z = σ (x + y) := by rw [hσ, h1, h2, h3]
          exact ⟨x, y, by simp [σ.injective this]⟩
        | [], hab => simp at hab
        | [_], hab => simp at hab
        | [_, _], hab => simp at hab
        | _ :: _ :: _ :: _ :: _, hab => simp at hab
    · simp [groupStr, hi]

section Diagram

/-- The list decoded from a code `k = ⟨i, ⌜l⌝⟩` (empty for a non-code). -/
def codeList (k : ℕ) : List ℕ := (Encodable.decode (α := List ℕ) k.unpair.2).getD []

/-- The truth value of the atomic formula `R_i(l)` in the copy of `(G, cs)`, given the value `a` of
`l₀ ⊕ l₁`, where `cs'` is the list of the positions of the constants. -/
def psi (cs' : List ℕ) (i : ℕ) (l : List ℕ) (a : ℕ) : Bool :=
  decide (i = 0 ∧ l.length = 3 ∧ a = l.getD 2 0) ||
    decide (i % 2 = 1 ∧ l.length = 1 ∧ cs'[i / 2]? = some (l.getD 0 0))

theorem primrec_codeList : Primrec codeList :=
  Primrec.option_getD.comp (Primrec.decode.comp (Primrec.snd.comp Primrec.unpair))
      (Primrec.const [])

theorem primrec_psi (cs' : List ℕ) :
    Primrec (fun p : ℕ × List ℕ × ℕ => psi cs' p.1 p.2.1 p.2.2) := by
  have hi : Primrec (fun p : ℕ × List ℕ × ℕ => p.1) := Primrec.fst
  have hl : Primrec (fun p : ℕ × List ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
  have ha : Primrec (fun p : ℕ × List ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
  have hlen : Primrec (fun p : ℕ × List ℕ × ℕ => p.2.1.length) := Primrec.list_length.comp hl
  have h1 : PrimrecPred (fun p : ℕ × List ℕ × ℕ => p.1 = 0 ∧ p.2.1.length = 3 ∧
      p.2.2 = p.2.1.getD 2 0) :=
    (Primrec.eq.comp hi (Primrec.const 0)).and
      ((Primrec.eq.comp hlen (Primrec.const 3)).and
        (Primrec.eq.comp ha ((Primrec.list_getD 0).comp hl (Primrec.const 2))))
  have h2 : PrimrecPred (fun p : ℕ × List ℕ × ℕ => p.1 % 2 = 1 ∧ p.2.1.length = 1 ∧
      cs'[p.1 / 2]? = some (p.2.1.getD 0 0)) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp hi (Primrec.const 2)) (Primrec.const 1)).and
      ((Primrec.eq.comp hlen (Primrec.const 1)).and
        (Primrec.eq.comp
            ((Primrec.list_getElem?₁ cs').comp (Primrec.nat_div.comp hi (Primrec.const 2)))
          (Primrec.option_some.comp ((Primrec.list_getD 0).comp hl (Primrec.const 0)))))
  exact Primrec.or.comp h1.decide h2.decide

theorem map_mem_groupStr_zero (e : ℕ ≃ G) (l : List ℕ) :
    l.map e ∈ groupStr G 0 ↔ l.length = 3 ∧ addTable e (l.getD 0 0) (l.getD 1 0) = l.getD 2 0 := by
  match l with
  | [m, n, k] =>
    simp only [groupStr, ite_true, Set.mem_ofPred_eq, List.map_cons, List.map_nil, List.length_cons,
      List.length_nil, List.getD_cons_zero, List.getD_cons_succ]
    rw [true_and, ← e.injective.eq_iff, addTable_spec]
    simp [eq_comm]
  | [] => simp [groupStr]
  | [_] => simp [groupStr]
  | [_, _] => simp [groupStr]
  | _ :: _ :: _ :: _ :: _ => simp [groupStr]

theorem map_mem_withConsts_odd (e : ℕ ≃ G) (cs : List G) (j : ℕ) (l : List ℕ) :
    l.map e ∈ withConsts (groupStr G) cs (2 * j + 1) ↔
      l.length = 1 ∧ (cs.map e.symm)[j]? = some (l.getD 0 0) := by
  rw [mem_withConsts_odd]
  match l with
  | [m] =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, List.length_cons,
      List.length_nil, List.getD_cons_zero, true_and, List.getElem?_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp [hx]
    · intro h
      cases hc : cs[j]? with
      | none => simp [hc] at h
      | some x =>
        simp only [hc, Option.map_some, Option.some.injEq] at h
        exact ⟨x, rfl, by rw [← h]; simp⟩
  | [] => simp
  | [_, _] => simp
  | _ :: _ :: _ :: _ => simp

open Classical in
theorem decide_map_mem_withConsts (e : ℕ ≃ G) (cs : List G) (i : ℕ) (l : List ℕ) :
    decide (l.map e ∈ withConsts (groupStr G) cs i) =
      psi (cs.map e.symm) i l (addTable e (l.getD 0 0) (l.getD 1 0)) := by
  rw [Bool.eq_iff_iff, psi]
  simp only [decide_eq_true_eq, Bool.or_eq_true]
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · rw [mem_withConsts_even]
    by_cases hk : k = 0
    · subst hk
      simp [map_mem_groupStr_zero]
    · have h1 : 2 * k ≠ 0 := by omega
      have h2 : 2 * k % 2 ≠ 1 := by omega
      simp [groupStr, hk, h1, h2]
  · rw [map_mem_withConsts_odd]
    have h1 : 2 * k + 1 ≠ 0 := by omega
    have h2 : (2 * k + 1) % 2 = 1 := by omega
    have h3 : (2 * k + 1) / 2 = k := by omega
    simp [h1, h2, h3]

open Classical in
theorem diag_eq (e : ℕ ≃ G) (cs : List G) (k : ℕ) :
    diag (withConsts (groupStr G) cs) e k =
      psi (cs.map e.symm) k.unpair.1 (codeList k)
        (addTable e ((codeList k).getD 0 0) ((codeList k).getD 1 0)) := by
  unfold diag codeList
  cases hd : Encodable.decode (α := List ℕ) k.unpair.2 with
  | none => simp [psi]
  | some l =>
    simp only [Option.elim_some, Option.getD_some]
    exact decide_map_mem_withConsts e cs k.unpair.1 l

/-- The first two entries of the list coded by `k` and the value of their sum. -/
theorem primrec_codeList_getD (n : ℕ) : Primrec (fun k => (codeList k).getD n 0) :=
  (Primrec.list_getD 0).comp primrec_codeList (Primrec.const n)

theorem computable_diag_of_addTable (e : ℕ ≃ G) (cs : List G) (h : Computable₂ (addTable e)) :
    Computable (diag (withConsts (groupStr G) cs) e) := by
  have hm := (primrec_codeList_getD 0).to_comp
  have hn := (primrec_codeList_getD 1).to_comp
  have ha : Computable (fun k => addTable e ((codeList k).getD 0 0) ((codeList k).getD 1 0)) :=
    h.comp hm hn
  have hp := (primrec_psi (cs.map e.symm)).to_comp.comp
    (Computable.pair (Computable.fst.comp Computable.unpair)
      (Computable.pair primrec_codeList.to_comp ha))
  exact hp.of_eq fun k => (diag_eq e cs k).symm

theorem totIn_congr {O : Set PF} {f g : ℕ → ℕ} (h : ∀ n, f n = g n) (hf : TotIn O f) :
    TotIn O g := by
  have : f = g := funext h
  exact this ▸ hf

theorem turingReducible_diag_addOracle (e : ℕ ≃ G) (cs : List G) :
    TuringReducible (chi (diag (withConsts (groupStr G) cs) e)) (addOracle e) := by
  refine RecursiveIn.iff_nat.mpr ?_
  set O : Set PF := {addOracle e} with hO
  have hA : TotIn O (fun x => addTable e x.unpair.1 x.unpair.2) :=
    Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
  have hq : Computable (fun k => Nat.pair ((codeList k).getD 0 0) ((codeList k).getD 1 0)) :=
    Primrec₂.natPair.to_comp.comp (primrec_codeList_getD 0).to_comp
      (primrec_codeList_getD 1).to_comp
  have hAq : TotIn O (fun k => addTable e ((codeList k).getD 0 0) ((codeList k).getD 1 0)) :=
    totIn_congr (fun k => by simp [Nat.unpair_pair])
      (totIn_comp hA (computable_totIn (O := O) hq))
  have hpair : TotIn O (fun k => Nat.pair k
      (addTable e ((codeList k).getD 0 0) ((codeList k).getD 1 0))) :=
    totIn_pair (computable_totIn Computable.id) hAq
  have hΘ : Computable (fun x : ℕ => bitNat (psi (cs.map e.symm) x.unpair.1.unpair.1
      (codeList x.unpair.1) x.unpair.2)) := by
    have hb : Computable (fun b : Bool => bitNat b) :=
      (Primrec.dom_bool (fun b : Bool => bitNat b)).to_comp
    have u1 : Computable (fun x : ℕ => x.unpair.1) := Computable.fst.comp Computable.unpair
    have u2 : Computable (fun x : ℕ => x.unpair.2) := Computable.snd.comp Computable.unpair
    have u11 : Computable (fun x : ℕ => x.unpair.1.unpair.1) :=
      Computable.fst.comp (Computable.unpair.comp u1)
    have hcl : Computable (fun x : ℕ => codeList x.unpair.1) := primrec_codeList.to_comp.comp u1
    have hψ : Computable (fun x : ℕ => psi (cs.map e.symm) x.unpair.1.unpair.1
        (codeList x.unpair.1) x.unpair.2) :=
      Computable.comp (f := fun p : ℕ × List ℕ × ℕ => psi (cs.map e.symm) p.1 p.2.1 p.2.2)
        (g := fun x : ℕ => (x.unpair.1.unpair.1, codeList x.unpair.1, x.unpair.2))
        (primrec_psi (cs.map e.symm)).to_comp (Computable.pair u11 (Computable.pair hcl u2))
    exact hb.comp hψ
  have := totIn_comp (computable_totIn (O := O) hΘ) hpair
  refine totIn_congr (fun k => ?_) this
  simp only [Nat.unpair_pair, diag_eq]

theorem turingReducible_addOracle_diag (e : ℕ ≃ G) (cs : List G) :
    TuringReducible (addOracle e) (chi (diag (withConsts (groupStr G) cs) e)) := by
  set D := diag (withConsts (groupStr G) cs) e with hD
  refine RecursiveIn.iff_nat.mpr ?_
  set O : Set PF := {chi D} with hO
  have hc : Computable (fun x : ℕ => Nat.pair 0 (Encodable.encode
      [x.unpair.1.unpair.1, x.unpair.1.unpair.2, x.unpair.2])) := by
    refine Primrec.to_comp ?_
    refine Primrec₂.natPair.comp (Primrec.const 0) (Primrec.encode.comp ?_)
    have h1 : Primrec (fun x : ℕ => x.unpair.1.unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
    have h2 : Primrec (fun x : ℕ => x.unpair.1.unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
    have h3 : Primrec (fun x : ℕ => x.unpair.2) := Primrec.snd.comp Primrec.unpair
    exact Primrec.list_cons.comp h1 (Primrec.list_cons.comp h2
      (Primrec.list_cons.comp h3 (Primrec.const [])))
  have hdz : ∀ m n k : ℕ, D (Nat.pair 0 (Encodable.encode [m, n, k])) =
      decide (addTable e m n = k) := by
    intro m n k
    simp [hD, diag_eq, codeList, psi, Nat.unpair_pair]
  have hDo : TotIn O (fun y => bitNat (D y)) := Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
  have h1 := totIn_comp hDo (computable_totIn (O := O) hc)
  have hflip : Computable (fun b : ℕ => 1 - b) :=
    (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id).to_comp
  have hg : Nat.RecursiveIn O (fun x => Part.some
      (1 - bitNat (D (Nat.pair 0 (Encodable.encode
        [x.unpair.1.unpair.1, x.unpair.1.unpair.2, x.unpair.2]))))) :=
    totIn_comp (computable_totIn (O := O) hflip) h1
  have hr := Nat.RecursiveIn.rfind hg
  refine hr.of_eq fun a => ?_
  simp only [addOracle]
  refine Part.eq_some_iff.mpr ?_
  refine Nat.mem_rfind.mpr ⟨?_, ?_⟩
  · simp only [Nat.unpair_pair, hdz]
    simp [bitNat]
  · intro m hm
    simp only [Nat.unpair_pair, hdz]
    have : ¬ addTable e (Nat.unpair a).1 (Nat.unpair a).2 = m := by omega
    simp [bitNat, this]

theorem isComputableCopy_withConsts_aux (cs : List G) (e : ℕ ≃ G) :
    Foundations.IsComputableCopy (withConsts (groupStr G) cs) e ↔ AbelianCC.IsComputableCopy e := by
  constructor
  · intro h
    have hchi : Partrec (chi (diag (withConsts (groupStr G) cs) e)) := by
      have hb : Computable (fun b : Bool => bitNat b) :=
        (Primrec.dom_bool (fun b : Bool => bitNat b)).to_comp
      exact (hb.comp h).partrec
    have hA : Partrec (addOracle e) :=
      RecursiveIn.partrec_of_oracle (O := {chi (diag (withConsts (groupStr G) cs) e)})
        (fun g hg => by
          have : g = chi (diag (withConsts (groupStr G) cs) e) := hg
          rw [this]; exact hchi)
        (turingReducible_addOracle_diag e cs)
    have := hA.comp (Primrec₂.natPair.to_comp : Computable₂ Nat.pair)
    refine Partrec.of_eq this fun p => ?_
    simp [addOracle, Nat.unpair_pair]
  · exact computable_diag_of_addTable e cs

end Diagram

/-- The `Foundations` notion of computable copy is the `CompStructure` one. -/
theorem isComputableCopy_groupStr_iff (e : ℕ ≃ G) :
    Foundations.IsComputableCopy (groupStr G) e ↔ AbelianCC.IsComputableCopy e := by
  rw [← isComputableCopy_withConsts_aux ([] : List G) e]
  have hrel : ∀ k, diag (withConsts (groupStr G) []) e k =
      (decide (k.unpair.1 % 2 = 0) &&
        diag (groupStr G) e (Nat.pair (k.unpair.1 / 2) k.unpair.2)) := by
    intro k
    unfold diag
    cases hd : Encodable.decode (α := List ℕ) k.unpair.2 with
    | none => simp only [Nat.unpair_pair, hd, Option.elim_none, Bool.and_false]
    | some l =>
      simp only [Option.elim_some, Nat.unpair_pair, hd]
      rcases Nat.even_or_odd' k.unpair.1 with ⟨j, hj | hj⟩
      · have hj2 : k.unpair.1 / 2 = j := by omega
        have hj3 : k.unpair.1 % 2 = 0 := by omega
        rw [hj, mem_withConsts_even] at *
        simp [hj2, hj3, hj]
      · have hj3 : k.unpair.1 % 2 ≠ 0 := by omega
        rw [hj, mem_withConsts_odd]
        simp [hj3, hj]
  have hrel' : ∀ k, diag (groupStr G) e k =
      diag (withConsts (groupStr G) []) e (Nat.pair (2 * k.unpair.1) k.unpair.2) := by
    intro k
    unfold diag
    simp only [Nat.unpair_pair]
    cases hd : Encodable.decode (α := List ℕ) k.unpair.2 with
    | none => simp only [hd, Option.elim_none]
    | some l =>
      simp only [Option.elim_some]
      rw [decide_eq_decide]
      simp only [Nat.unpair_pair]
      rw [mem_withConsts_even]
  constructor
  · intro h
    have h1 : Computable (fun k : ℕ => decide (k.unpair.1 % 2 = 0)) :=
      (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 2))
        (Primrec.const 0)).decide.to_comp
    have h2 : Computable (fun k : ℕ => Nat.pair (k.unpair.1 / 2) k.unpair.2) :=
      (Primrec₂.natPair.comp (Primrec.nat_div.comp (Primrec.fst.comp Primrec.unpair)
        (Primrec.const 2)) (Primrec.snd.comp Primrec.unpair)).to_comp
    have := (Primrec.and.to_comp : Computable₂ (· && ·)).comp h1 (h.comp h2)
    exact this.of_eq fun k => (hrel k).symm
  · intro h
    have h2 : Computable (fun k : ℕ => Nat.pair (2 * k.unpair.1) k.unpair.2) :=
      (Primrec₂.natPair.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.fst.comp Primrec.unpair)) (Primrec.snd.comp Primrec.unpair)).to_comp
    exact (h.comp h2).of_eq fun k => (hrel' k).symm

/-- The same with finitely many named constants. -/
theorem isComputableCopy_withConsts_groupStr_iff (cs : List G) (e : ℕ ≃ G) :
    Foundations.IsComputableCopy (withConsts (groupStr G) cs) e ↔ AbelianCC.IsComputableCopy e :=
  isComputableCopy_withConsts_aux cs e

/-- The diagram of the copy `e` of `(G, cs)` and the addition table of `e` compute each other. -/
theorem diag_withConsts_groupStr_equiv (cs : List G) (e : ℕ ≃ G) :
    TuringReducible (chi (diag (withConsts (groupStr G) cs) e)) (addOracle e) ∧
      TuringReducible (addOracle e) (chi (diag (withConsts (groupStr G) cs) e)) :=
  ⟨turingReducible_diag_addOracle e cs, turingReducible_addOracle_diag e cs⟩

/-- Relative computable categoricity of `(G, cs)` in the sense of `Foundations` is
`IsRelCompCatOver G cs`. -/
theorem isRelCatAt_one_iff_isRelCompCatOver (cs : List G) :
    Foundations.IsRelCatAt (withConsts (groupStr G) cs) 1 ↔ IsRelCompCatOver G cs := by
  have h1 : ∀ e : ℕ ≃ G, ∀ f : ℕ → ℕ,
      (ComputableIn {chi (hjump (diag (withConsts (groupStr G) cs) e) 1)} f ↔
        ComputableIn {addOracle e} f) := fun e f => by
    rw [hjump_one]
    exact ⟨computableIn_of_turingReducible' (diag_withConsts_groupStr_equiv cs e).1,
      computableIn_of_turingReducible' (diag_withConsts_groupStr_equiv cs e).2⟩
  constructor
  · rintro ⟨e₀, he₀, h⟩
    refine isRelCompCatOver_of_forall_copy e₀
      ((isComputableCopy_withConsts_groupStr_iff cs e₀).1 he₀) fun e => ?_
    obtain ⟨σ, hσ, hc⟩ := h e
    rw [isAut_withConsts_iff, isAut_groupStr_iff] at hσ
    refine ⟨AddEquiv.mk' σ hσ.1, hσ.2, ?_⟩
    exact (h1 e _).1 hc
  · rintro ⟨e₀, he₀, h⟩
    refine ⟨e₀, (isComputableCopy_withConsts_groupStr_iff cs e₀).2 he₀, fun e => ?_⟩
    obtain ⟨σ, hσ, hc⟩ := h e (AddEquiv.refl G)
    refine ⟨σ.toEquiv, ?_, (h1 e _).2 hc⟩
    rw [isAut_withConsts_iff, isAut_groupStr_iff]
    exact ⟨fun a b => map_add σ a b, fun x hx => by simpa using hσ x hx⟩

variable (G) in
/-- `(G, cs)` is computably categorical. -/
abbrev IsCompCatOver (cs : List G) : Prop := IsCompCat (withConsts (groupStr G) cs)

variable (G) in
/-- `(G, cs)` is a computable structure of finite computable dimension. -/
abbrev HasFiniteCompDimOver (cs : List G) : Prop := HasFiniteCompDim (withConsts (groupStr G) cs)

/-- Relatively computably categorical groups (with constants) are computably categorical. -/
theorem IsRelCompCatOver.isCompCatOver {cs : List G} (h : IsRelCompCatOver G cs) :
    IsCompCatOver G cs :=
  ((isRelCatAt_one_iff_isRelCompCatOver cs).2 h).isCompCat

/-- `W` is computably categorical, with the constant `b` and without. -/
theorem GroupW.isCompCatOver (p : ℕ) [Fact p.Prime] :
    IsCompCatOver (GroupW.W p) [GroupW.b p] ∧ IsCompCatOver (GroupW.W p) [] :=
  ⟨(GroupW.isRelCompCatOver p).isCompCatOver, (GroupW.isRelCompCat p).isCompCatOver⟩

/-- `G_ω` is computably categorical, with the constants `b, a` and without. -/
theorem GroupGOmega.isCompCatOver (p : ℕ) [Fact p.Prime] :
    IsCompCatOver (GroupGOmega.Gω p) [GroupGOmega.b p, GroupGOmega.a p] ∧
      IsCompCatOver (GroupGOmega.Gω p) [] :=
  ⟨(GroupGOmega.isRelCompCatOver p).isCompCatOver, (GroupGOmega.isRelCompCat p).isCompCatOver⟩

end AbelianCC
