import RecTheBasics.Part3_MinimalPair

/-! # Part IV. Basic c.e. theory and the Turing jump -/

namespace CETheory

open Nat.Partrec Nat.Partrec.Code KPComplete

theorem primrec_ofNatCode : Primrec Code.ofNatCode := by
  simpa only [Code.ofNatCode_eq] using (Primrec.ofNat Code)

theorem oracle_totIn (Y : ℕ → Bool) : TotIn {chi Y} (fun n => bitNat (Y n)) := by
  change Nat.RecursiveIn {chi Y} (chi Y)
  exact Nat.RecursiveIn.oracle _ rfl

theorem turing_of_totIn {X C : ℕ → Bool}
    (h : TotIn {chi C} (fun n => bitNat (X n))) :
    TuringReducible (chi X) (chi C) :=
  RecursiveIn.iff_nat.mpr h

theorem totIn_of_turing {X C : ℕ → Bool}
    (h : TuringReducible (chi X) (chi C)) :
    TotIn {chi C} (fun n => bitNat (X n)) :=
  RecursiveIn.iff_nat.mp h

theorem turing_of_map {X Y : ℕ → Bool} {k : ℕ → ℕ} (hk : Computable k)
    (post : Bool → Bool) (h : ∀ n, X n = post (Y (k n))) :
    TuringReducible (chi X) (chi Y) := by
  apply turing_of_totIn
  have h1 : TotIn {chi Y} (fun n => bitNat (Y (k n))) :=
    totIn_comp (oracle_totIn Y) (computable_totIn hk)
  have hpost : Computable (fun v : ℕ => bitNat (post (decide (v = 1)))) :=
    ((Primrec.dom_bool (fun b => bitNat (post b))).comp
      (Primrec.eq.comp Primrec.id (Primrec.const 1)).decide).to_comp
  have h2 : TotIn {chi Y}
      (fun n => bitNat (post (decide (bitNat (Y (k n)) = 1)))) :=
    totIn_comp (computable_totIn hpost) h1
  apply Nat.RecursiveIn.of_eq h2
  intro n
  change Part.some (bitNat (post (decide (bitNat (Y (k n)) = 1)))) =
    Part.some (bitNat (X n))
  rw [h n]
  cases Y (k n) <;> rfl

theorem oeval_comp_const (Q : PF) (p : Code) (n m : ℕ) :
    oeval Q (Code.comp p (Code.const n)) m = oeval Q p n := by
  change (oeval Q (Code.const n) m).bind (oeval Q p) = _
  rw [oeval_const, Part.bind_some]

theorem oeval_comp (Q : PF) (p r : Code) (m : ℕ) :
    oeval Q (Code.comp p r) m = (oeval Q r m).bind (oeval Q p) := rfl

/-- The standard family of c.e. sets is uniformly c.e. -/
theorem W_uniform : REPred (fun p : ℕ × ℕ => p.2 ∈ Friedberg.W p.1) := by
  have hpart : Partrec (fun p : ℕ × ℕ => (Code.ofNatCode p.1).eval p.2) :=
    Code.eval_part.comp (primrec_ofNatCode.to_comp.comp Computable.fst) Computable.snd
  exact (Partrec.dom_re hpart).of_eq (fun p => Iff.rfl)

/-- Every c.e. predicate has a standard index, and every such index is c.e. -/
theorem re_iff_exists_W (p : ℕ → Prop) :
    REPred p ↔ ∃ e, ∀ x, x ∈ Friedberg.W e ↔ p x := by
  constructor
  · exact Friedberg.REPred_exists_W
  · rintro ⟨e, he⟩
    exact (Friedberg.W_REPred e).of_eq he

/-- A predicate is c.e. exactly when it is a partial recursive domain. -/
theorem re_iff_dom (p : ℕ → Prop) :
    REPred p ↔ ∃ f : ℕ →. ℕ, Partrec f ∧ ∀ x, p x ↔ (f x).Dom := by
  constructor
  · intro hp
    refine ⟨fun x => (Part.assert (p x) fun _ => Part.some ()).map (fun _ => 0),
      Partrec.map hp (Computable.const 0).to₂, ?_⟩
    intro x
    simp [Part.assert]
  · rintro ⟨f, hf, h⟩
    exact (Partrec.dom_re hf).of_eq (fun x => (h x).symm)

/-- A predicate is c.e. exactly when it has a computable existential witness test. -/
theorem re_iff_sigma1 (p : ℕ → Prop) :
    REPred p ↔ ∃ q : ℕ → ℕ → Bool, Computable₂ q ∧ ∀ x, p x ↔ ∃ s, q x s = true := by
  constructor
  · intro hp
    obtain ⟨e, he⟩ := Friedberg.REPred_exists_W hp
    let c := Code.ofNatCode e
    let q : ℕ → ℕ → Bool := fun x s => (Code.evaln s c x).isSome
    have hq : Computable₂ q :=
      (Primrec.option_isSome.comp (Code.primrec_evaln.comp
        ((Primrec.snd.pair (Primrec.const c)).pair Primrec.fst))).to_comp.to₂
    refine ⟨q, hq, fun x => ?_⟩
    constructor
    · intro hx
      obtain ⟨s, hs⟩ := (Friedberg.mem_W_iff e x).mp ((he x).mpr hx)
      exact ⟨s, (Finset.mem_filter.mp hs).2⟩
    · rintro ⟨s, hs⟩
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hs
      apply (he x).mp
      change (c.eval x).Dom
      exact Part.dom_iff_mem.mpr ⟨y, Code.evaln_sound hy⟩
  · rintro ⟨q, hq, h⟩
    let g : ℕ → Part ℕ := fun x => Nat.rfind (fun s => (q x s : Part Bool))
    have hg : Partrec g := Partrec.rfind hq.partrec₂
    apply (Partrec.dom_re hg).of_eq
    intro x
    let t : ℕ →. Bool := fun s => (q x s : Part Bool)
    change (Nat.rfind t).Dom ↔ p x
    rw [Nat.rfind_dom' (p := t)]
    constructor
    · rintro ⟨s, hs, _⟩
      exact (h x).mpr ⟨s, by simpa [t] using hs⟩
    · intro hx
      obtain ⟨s, hs⟩ := (h x).mp hx
      exact ⟨s, by simpa [t] using hs, fun _ => by simp [t]⟩

/-- A c.e. predicate is empty or the range of a total computable function. -/
theorem re_iff_empty_or_range (p : ℕ → Prop) :
    REPred p ↔ (∀ x, ¬ p x) ∨ ∃ g : ℕ → ℕ, Computable g ∧ ∀ x, p x ↔ ∃ n, g n = x := by
  classical
  constructor
  · intro hp
    by_cases hne : ∃ a, p a
    · obtain ⟨a, ha⟩ := hne
      obtain ⟨q, hq, hspec⟩ := (re_iff_sigma1 p).mp hp
      let g : ℕ → ℕ := fun n =>
        if q (Nat.unpair n).1 (Nat.unpair n).2 then (Nat.unpair n).1 else a
      have htest : Computable (fun n : ℕ => q (Nat.unpair n).1 (Nat.unpair n).2) :=
        hq.comp (Primrec.fst.comp Primrec.unpair).to_comp
          (Primrec.snd.comp Primrec.unpair).to_comp
      have hg : Computable g := by
        refine (Computable.cond htest (Primrec.fst.comp Primrec.unpair).to_comp
          (Computable.const a)).of_eq ?_
        intro n
        dsimp [g]
        cases q (Nat.unpair n).1 (Nat.unpair n).2 <;> rfl
      refine Or.inr ⟨g, hg, fun x => ?_⟩
      constructor
      · intro hx
        obtain ⟨s, hs⟩ := (hspec x).mp hx
        exact ⟨Nat.pair x s, by simp [g, hs]⟩
      · rintro ⟨n, hn⟩
        by_cases ht : q (Nat.unpair n).1 (Nat.unpair n).2 = true
        · have hp' := (hspec (Nat.unpair n).1).mpr ⟨(Nat.unpair n).2, ht⟩
          have hx : (Nat.unpair n).1 = x := by simpa [g, ht] using hn
          exact hx ▸ hp'
        · have hn' : a = x := by simpa [g, ht] using hn
          simpa [← hn'] using ha
    · exact Or.inl (fun x hx => hne ⟨x, hx⟩)
  · intro hr
    apply (re_iff_sigma1 p).mpr
    rcases hr with hempty | ⟨g, hg, hspec⟩
    · refine ⟨fun _ _ => false, (Computable.const false).to₂, fun x => ?_⟩
      simp [hempty x]
    · let q : ℕ → ℕ → Bool := fun x n => decide (g n = x)
      have hq : Computable₂ q := by
        have heq : Computable (fun z : ℕ × ℕ => decide (z.1 = z.2)) :=
          (Primrec.eq.comp Primrec.fst Primrec.snd).decide.to_comp
        exact (heq.comp ((hg.comp Computable.snd).pair Computable.fst)).to₂
      exact ⟨q, hq, fun x => by simpa [q] using hspec x⟩

/-- A predicate is c.e. exactly when it is a partial recursive range. -/
theorem re_iff_range_partrec (p : ℕ → Prop) :
    REPred p ↔ ∃ f : ℕ →. ℕ, Partrec f ∧ ∀ x, p x ↔ ∃ n, x ∈ f n := by
  constructor
  · intro hp
    rcases (re_iff_empty_or_range p).mp hp with hempty | ⟨g, hg, hspec⟩
    · refine ⟨fun _ => Part.none, Partrec.none, fun x => ?_⟩
      simp [hempty x]
    · refine ⟨fun n => Part.some (g n), hg.partrec, fun x => ?_⟩
      simpa [Part.mem_some_iff, eq_comm] using hspec x
  · rintro ⟨f, hf, hspec⟩
    obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf)
    apply (re_iff_sigma1 p).mpr
    let q : ℕ → ℕ → Bool := fun x m =>
      decide (Code.evaln (Nat.unpair m).2 c (Nat.unpair m).1 = some x)
    have hq : Computable₂ q := by
      have hu : Primrec (fun t : ℕ × ℕ => Nat.unpair t.2) :=
        Primrec.unpair.comp Primrec.snd
      have hv : Primrec (fun t : ℕ × ℕ =>
          Code.evaln (Nat.unpair t.2).2 c (Nat.unpair t.2).1) :=
        Code.primrec_evaln.comp
          (((Primrec.snd.comp hu).pair (Primrec.const c)).pair (Primrec.fst.comp hu))
      exact ((Primrec.eq.comp hv (Primrec.option_some.comp Primrec.fst)).decide.to_comp).to₂
    refine ⟨q, hq, fun x => ?_⟩
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := (hspec x).mp hx
      rw [← hc] at hn
      obtain ⟨s, hs⟩ := Code.evaln_complete.mp hn
      exact ⟨Nat.pair n s, by simpa [q, Option.mem_def] using hs⟩
    · rintro ⟨m, hm⟩
      apply (hspec x).mpr
      refine ⟨(Nat.unpair m).1, ?_⟩
      rw [← hc]
      apply Code.evaln_sound (k := (Nat.unpair m).2)
      simpa [q, Option.mem_def] using hm

def padCode (c : Code) : ℕ → Code
  | 0 => c
  | k + 1 => Code.comp Code.id (padCode c k)

def pad (e k : ℕ) : ℕ := Encodable.encode (padCode (Code.ofNatCode e) k)

theorem eval_comp_id (c : Code) : (Code.comp Code.id c).eval = c.eval := by
  funext n
  change (c.eval n).bind Code.id.eval = _
  rw [show Code.id.eval = fun n => Part.some n from funext Code.eval_id]
  exact Part.bind_some_right _

theorem eval_padCode (c : Code) (k : ℕ) : (padCode c k).eval = c.eval := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [padCode]
    rw [eval_comp_id, ih]

/-- Every padded index computes the same partial function as the original index. -/
theorem eval_pad (e k : ℕ) : (Code.ofNatCode (pad e k)).eval = (Code.ofNatCode e).eval := by
  rw [pad, code_roundtrip, eval_padCode]

theorem encode_lt_comp_id (c : Code) :
    Encodable.encode c < Encodable.encode (Code.comp Code.id c) :=
  (Code.encode_lt_comp Code.id c).2

/-- Padding produces a strictly increasing sequence of indices. -/
theorem pad_strictMono (e : ℕ) : StrictMono (pad e) :=
  strictMono_nat_of_lt_succ (fun k => by
    simp only [pad, padCode]
    exact encode_lt_comp_id _)

/-- Every partial recursive function has infinitely many indices. -/
theorem infinite_indices (e : ℕ) :
    Set.Infinite {e' : ℕ | (Code.ofNatCode e').eval = (Code.ofNatCode e).eval} :=
  Set.infinite_of_injective_forall_mem (pad_strictMono e).injective (fun k => eval_pad e k)

/-- The diagonal halting set is computably enumerable. -/
theorem K_re : REPred KPComplete.ordinaryK := by
  have hpart : Partrec (fun n => (Code.ofNatCode n).eval n) :=
    Code.eval_part.comp primrec_ofNatCode.to_comp Computable.id
  exact (Partrec.dom_re hpart).of_eq (fun _ => Iff.rfl)

theorem haltIndex_injective (c : Code) : Function.Injective (haltIndex c) := by
  intro a b h
  change Encodable.encode (Code.comp c (Code.const a)) =
    Encodable.encode (Code.comp c (Code.const b)) at h
  have hcode := Encodable.encode_injective h
  exact Code.const_inj (Code.comp.inj hcode).2

/-- Every c.e. predicate one-one reduces to the diagonal halting set. -/
theorem K_complete (p : ℕ → Prop) (hp : REPred p) :
    OneOneReducible p KPComplete.ordinaryK := by
  obtain ⟨e, he⟩ := Friedberg.REPred_exists_W hp
  refine ⟨haltIndex (Code.ofNatCode e), (primrec_haltIndex _).to_comp,
    haltIndex_injective _, fun x => ?_⟩
  rw [haltIndex_spec, ← he x]
  rfl

theorem K_complete_m (p : ℕ → Prop) (hp : REPred p) :
    ManyOneReducible p KPComplete.ordinaryK :=
  (K_complete p hp).to_many_one

/-- The diagonal halting set is not decidable. -/
theorem K_not_computable : ¬ ComputablePred KPComplete.ordinaryK := by
  intro hK
  apply ComputablePred.halting_problem 0
  apply ComputablePred.computable_of_manyOneReducible _ hK
  refine ⟨fun c : Code => haltIndex c 0, ?_, fun c => (haltIndex_spec c 0).symm⟩
  exact (Primrec.encode.comp
    (Code.primrec₂_comp.comp Primrec.id (Primrec.const (Code.const 0)))).to_comp

def K0 (z : ℕ) : Prop := ((Code.ofNatCode (Nat.unpair z).1).eval (Nat.unpair z).2).Dom

theorem K0_re : REPred K0 := by
  have hpart : Partrec (fun z : ℕ =>
      (Code.ofNatCode (Nat.unpair z).1).eval (Nat.unpair z).2) :=
    Code.eval_part.comp (primrec_ofNatCode.to_comp.comp
      (Primrec.fst.comp Primrec.unpair).to_comp) (Primrec.snd.comp Primrec.unpair).to_comp
  exact (Partrec.dom_re hpart).of_eq (fun _ => Iff.rfl)

/-- The diagonal halting set one-one reduces to the full halting set. -/
theorem K_le1_K0 : OneOneReducible KPComplete.ordinaryK K0 := by
  refine ⟨fun n => Nat.pair n n, (Primrec₂.natPair.comp Primrec.id Primrec.id).to_comp,
    ?_, fun n => ?_⟩
  · intro a b h
    have h' := congrArg (fun z => (Nat.unpair z).1) h
    simpa using h'
  · simp [K0, KPComplete.ordinaryK]

/-- The full halting set one-one reduces to the diagonal halting set. -/
theorem K0_le1_K : OneOneReducible K0 KPComplete.ordinaryK :=
  K_complete K0 K0_re

/-- Every c.e. Boolean set is Turing reducible to the halting set. -/
theorem re_le_K {X : ℕ → Bool} (hX : REPred (fun n => X n = true)) :
    TuringReducible (chi X) ordinaryKPF := by
  obtain ⟨f, hf, _, hspec⟩ := K_complete _ hX
  change TuringReducible (chi X) (chi ordinaryKOracle)
  apply turing_of_map hf id
  intro n
  apply Bool.eq_iff_iff.mpr
  simpa [ordinaryKOracle_spec] using hspec n

def join (A B : ℕ → Bool) (n : ℕ) : Bool :=
  if n % 2 = 0 then A (n / 2) else B (n / 2)

/-- The left operand is Turing reducible to the join. -/
theorem join_left (A B : ℕ → Bool) : TuringReducible (chi A) (chi (join A B)) := by
  have hk : Computable (fun n : ℕ => 2 * n) :=
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).to_comp
  apply turing_of_map hk id
  intro n
  simp [join]

/-- The right operand is Turing reducible to the join. -/
theorem join_right (A B : ℕ → Bool) : TuringReducible (chi B) (chi (join A B)) := by
  have hk : Computable (fun n : ℕ => 2 * n + 1) :=
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)).to_comp
  apply turing_of_map hk id
  intro n
  have hd : (2 * n + 1) / 2 = n := by omega
  simp [join, hd]

/-- The join is below every common Turing upper bound of its operands. -/
theorem join_le {A B C : ℕ → Bool} (hA : TuringReducible (chi A) (chi C))
    (hB : TuringReducible (chi B) (chi C)) : TuringReducible (chi (join A B)) (chi C) := by
  apply turing_of_totIn
  have hd : Computable (fun n : ℕ => n / 2) :=
    (Primrec.nat_div.comp Primrec.id (Primrec.const 2)).to_comp
  have ha : TotIn {chi C} (fun n => bitNat (A (n / 2))) :=
    totIn_comp (totIn_of_turing hA) (computable_totIn hd)
  have hb : TotIn {chi C} (fun n => bitNat (B (n / 2))) :=
    totIn_comp (totIn_of_turing hB) (computable_totIn hd)
  have hp : TotIn {chi C} (fun n => Nat.pair n
      (Nat.pair (bitNat (A (n / 2))) (bitNat (B (n / 2))))) :=
    totIn_pair (computable_totIn Primrec.id.to_comp) (totIn_pair ha hb)
  let sel : ℕ → ℕ := fun w => if (Nat.unpair w).1 % 2 = 0
    then (Nat.unpair (Nat.unpair w).2).1 else (Nat.unpair (Nat.unpair w).2).2
  have hw : Primrec (fun w : ℕ => Nat.unpair w) := Primrec.unpair
  have ht : Primrec (fun w : ℕ => decide ((Nat.unpair w).1 % 2 = 0)) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp hw) (Primrec.const 2))
      (Primrec.const 0)).decide
  have hv : Primrec (fun w : ℕ => Nat.unpair (Nat.unpair w).2) :=
    Primrec.unpair.comp (Primrec.snd.comp hw)
  have hsel : Computable sel := by
    simpa only [sel, Bool.cond_decide] using
      (Primrec.cond ht (Primrec.fst.comp hv) (Primrec.snd.comp hv)).to_comp
  have hout : TotIn {chi C} (fun n => sel (Nat.pair n
      (Nat.pair (bitNat (A (n / 2))) (bitNat (B (n / 2)))))) :=
    totIn_comp (computable_totIn hsel) hp
  apply Nat.RecursiveIn.of_eq hout
  intro n
  change Part.some (sel (Nat.pair n
      (Nat.pair (bitNat (A (n / 2))) (bitNat (B (n / 2)))))) =
    Part.some (bitNat (join A B n))
  by_cases h : n % 2 = 0 <;> simp [sel, join, h]

noncomputable def jump (X : ℕ → Bool) (n : ℕ) : Bool := by
  classical
  exact decide ((oeval (chi X) (Code.ofNatCode n) n).Dom)

theorem jump_spec (X : ℕ → Bool) (n : ℕ) :
    jump X n = true ↔ (oeval (chi X) (Code.ofNatCode n) n).Dom := by
  classical
  simp [jump]

def lift : Code → Code
  | .zero => .zero
  | .succ => .succ
  | .left => .left
  | .right => .right
  | .pair f g => .pair (lift f) (lift g)
  | .comp f g => .comp (lift f) (lift g)
  | .prec f g => .prec (lift f) (lift g)
  | .rfind' f => .rfind' (Code.comp Code.id (lift f))

theorem oeval_lift (Q : PF) (c : Code) : oeval Q (lift c) = c.eval := by
  induction c with
  | zero => rfl
  | succ => rfl
  | left => rfl
  | right => rfl
  | pair c d hc hd =>
    funext x
    simp only [lift, oeval, Code.eval, hc, hd]
    exact pair_part _ _
  | comp c d hc hd =>
    funext x
    simp only [lift, oeval, Code.eval, hc, hd]
    rfl
  | prec c d hc hd =>
    funext x
    simp only [lift, oeval, Code.eval, hc, hd]
    rfl
  | rfind' c hc =>
    funext z
    change (if (Code.comp Code.id (lift c)).encodeCode = 0 then Q
      else shifted (oeval Q (Code.comp Code.id (lift c)))) z = (Code.rfind' c).eval z
    rw [ite_eq_right (mu_not_query (lift c)), oeval_comp_id, hc]
    cases hz : Nat.unpair z with
    | mk a m => simp [shifted, Code.eval, hz, Nat.add_comm]

theorem plug_encode_ne {r c : Code} (hr : r.encodeCode ≠ 0) (hc : c.encodeCode ≠ 0) :
    (plug r c).encodeCode ≠ 0 := by
  cases c with
  | zero => exact (hc rfl).elim
  | succ => simp [plug, Code.encodeCode]
  | left => simp [plug, Code.encodeCode]
  | right => simp [plug, Code.encodeCode]
  | pair f g => simp [plug, Code.encodeCode]
  | comp f g => simp [plug, Code.encodeCode]
  | prec f g => simp [plug, Code.encodeCode]
  | rfind' f =>
    by_cases h : f.encodeCode = 0
    · simpa [plug, h] using hr
    · simp [plug, h, Code.encodeCode]

theorem oeval_plug (R : PF) {r : Code} (hr : r.encodeCode ≠ 0) (c : Code) :
    oeval R (plug r c) = oeval (oeval R r) c := by
  induction c with
  | zero => rfl
  | succ => rfl
  | left => rfl
  | right => rfl
  | pair c d hc hd =>
    funext x
    simp only [plug, oeval, hc, hd]
  | comp c d hc hd =>
    funext x
    simp only [plug, oeval, hc, hd]
  | prec c d hc hd =>
    funext x
    simp only [plug, oeval, hc, hd]
  | rfind' c hc =>
    by_cases h : c.encodeCode = 0
    · simp [plug, oeval, h]
    · simp only [plug, oeval, h, ite_false, plug_encode_ne hr h, hc]

def loopO (v : ℕ) : Option ℕ := if v = 0 then some 0 else none

theorem loopO_computable : Computable loopO := by
  have ht : Primrec (fun v : ℕ => decide (v = 0)) :=
    (Primrec.eq.comp Primrec.id (Primrec.const 0)).decide
  apply Computable.of_eq
    (Primrec.cond ht (Primrec.const (some 0)) (Primrec.const none)).to_comp
  intro v
  simp [loopO]

theorem loop_partrec : Nat.Partrec (fun v => (loopO v : Part ℕ)) :=
  Partrec.nat_iff.mp (Computable.ofOption loopO_computable)

/-- The Turing jump is not reducible to its original oracle. -/
theorem jump_not_le (X : ℕ → Bool) : ¬ TuringReducible (chi (jump X)) (chi X) := by
  intro h
  have hJ : Nat.RecursiveIn {chi X} (chi (jump X)) := RecursiveIn.iff_nat.mp h
  have hd : Nat.RecursiveIn {chi X}
      (fun n => (chi (jump X) n).bind (fun v => (loopO v : Part ℕ))) :=
    Nat.RecursiveIn.comp (Nat.Partrec.recursiveIn loop_partrec) hJ
  obtain ⟨c, hc⟩ := coverage (chi X) hd
  have key := jump_spec X (Encodable.encode c)
  rw [code_roundtrip, hc] at key
  cases hj : jump X (Encodable.encode c) <;> simp [hj, chi, bitNat, loopO] at key

/-- Every oracle is Turing reducible to its jump. -/
theorem le_jump (X : ℕ → Bool) : TuringReducible (chi X) (chi (jump X)) := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp loop_partrec
  let k : ℕ → ℕ := fun x => Encodable.encode
    (Code.comp (lift c) (Code.comp query (Code.const x)))
  have hk : Computable k :=
    (Primrec.encode.comp (Code.primrec₂_comp.comp (Primrec.const (lift c))
      (Code.primrec₂_comp.comp (Primrec.const query) Code.primrec_const))).to_comp
  apply turing_of_map hk Bool.not
  intro x
  have hspec : jump X (k x) = true ↔ X x = false := by
    rw [jump_spec]
    change (oeval (chi X) (Code.ofNatCode (Encodable.encode
      (Code.comp (lift c) (Code.comp query (Code.const x))))) (k x)).Dom ↔ _
    rw [code_roundtrip, oeval_comp, oeval_comp_const, oeval_query, oeval_lift, hc]
    cases hx : X x <;> simp [chi, bitNat, loopO, hx]
  cases hx : X x <;> cases hj : jump X (k x) <;> simp_all

/-- The Turing jump is monotone under Turing reducibility. -/
theorem jump_mono {X Y : ℕ → Bool} (h : TuringReducible (chi X) (chi Y)) :
    TuringReducible (chi (jump X)) (chi (jump Y)) := by
  obtain ⟨r0, hr0⟩ := coverage (chi Y) (RecursiveIn.iff_nat.mp h)
  let r := Code.comp Code.id r0
  have hr : r.encodeCode ≠ 0 := mu_not_query r0
  have hrv : oeval (chi Y) r = chi X := (oeval_comp_id _ _).trans hr0
  let k : ℕ → ℕ := fun n =>
    Encodable.encode (Code.comp (plug r (Code.ofNatCode n)) (Code.const n))
  have hk : Computable k :=
    (Primrec.encode.comp (Code.primrec₂_comp.comp
      (primrec_plug.comp ((Primrec.const r).pair primrec_ofNatCode)) Code.primrec_const)).to_comp
  apply turing_of_map hk id
  intro n
  apply Bool.eq_iff_iff.mpr
  change jump X n = true ↔ jump Y (k n) = true
  rw [jump_spec, jump_spec]
  change (oeval (chi X) (Code.ofNatCode n) n).Dom ↔
    (oeval (chi Y) (Code.ofNatCode (Encodable.encode
      (Code.comp (plug r (Code.ofNatCode n)) (Code.const n)))) (k n)).Dom
  rw [code_roundtrip, oeval_comp_const, oeval_plug _ hr, hrv]

theorem chi_empty : chi (fun _ => false) = Code.zero.eval := by
  funext n
  rfl

/-- The jump of the empty set is Turing equivalent to the diagonal halting set. -/
theorem jump_empty_equiv :
    TuringReducible (chi (jump fun _ => false)) ordinaryKPF ∧
    TuringReducible ordinaryKPF (chi (jump fun _ => false)) := by
  constructor
  · let k : ℕ → ℕ := fun n => haltIndex (plug Code.zero (Code.ofNatCode n)) n
    have hk : Computable k :=
      (Primrec.encode.comp (Code.primrec₂_comp.comp
        (primrec_plug.comp ((Primrec.const Code.zero).pair primrec_ofNatCode))
        Code.primrec_const)).to_comp
    change TuringReducible (chi (jump fun _ => false)) (chi ordinaryKOracle)
    apply turing_of_map hk id
    intro n
    apply Bool.eq_iff_iff.mpr
    change jump (fun _ => false) n = true ↔ ordinaryKOracle (k n) = true
    rw [jump_spec, ← ordinaryKOracle_spec, haltIndex_spec, eval_plug, chi_empty]
  · have hpart : Partrec (fun n => (Code.ofNatCode n).eval n) :=
      Code.eval_part.comp primrec_ofNatCode.to_comp Computable.id
    obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hpart)
    let k : ℕ → ℕ := fun n => Encodable.encode (Code.comp (lift c) (Code.const n))
    have hk : Computable k :=
      (Primrec.encode.comp
        (Code.primrec₂_comp.comp (Primrec.const (lift c)) Code.primrec_const)).to_comp
    change TuringReducible (chi ordinaryKOracle) (chi (jump fun _ => false))
    apply turing_of_map hk id
    intro n
    apply Bool.eq_iff_iff.mpr
    change ordinaryKOracle n = true ↔ jump (fun _ => false) (k n) = true
    rw [← ordinaryKOracle_spec, jump_spec]
    change KPComplete.ordinaryK n ↔ (oeval (chi fun _ => false)
      (Code.ofNatCode (Encodable.encode (Code.comp (lift c) (Code.const n)))) (k n)).Dom
    rw [code_roundtrip, oeval_comp_const, oeval_lift, hc]
    rfl

/-- The halting set is not Turing reducible to the empty oracle. -/
theorem zero_lt_zeroJump : ¬ TuringReducible ordinaryKPF (chi fun _ => false) := by
  intro h
  exact jump_not_le (fun _ => false) (jump_empty_equiv.1.trans h)

/-- Every c.e. set is Turing reducible to the jump of the empty set. -/
theorem re_le_jump_empty {X : ℕ → Bool} (hX : REPred (fun n => X n = true)) :
    TuringReducible (chi X) (chi (jump fun _ => false)) :=
  (re_le_K hX).trans jump_empty_equiv.2

end CETheory


