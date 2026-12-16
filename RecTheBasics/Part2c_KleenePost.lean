import RecTheBasics.Part2b_KleenePostCore

/-! ## Concrete reductions and effective construction
Finite support transfers Mathlib reductions to the abstract core. An effective
selector and a halting-set-relative iteration supply the upper degree bounds.
-/

namespace KPComplete

open Nat.Partrec
open Nat.Partrec.Code

theorem finite_sound {e : ℕ} {p : List Bool} {X : KleenePost.Oracle}
    {x y : ℕ} (hfin : y ∈ oeval (finOracle p) (Code.ofNatCode e) x)
    (hp : KleenePost.Agrees p X) :
    y ∈ oeval (chi X) (Code.ofNatCode e) x := by
  obtain ⟨u, hu⟩ := support_eval (Code.ofNatCode e) x (finOracle p) y hfin
  have hbelow : SameBelow (finOracle p) (chi X) u := by
    intro i _ v hv
    exact finiteOracle_inclusion hp i v hv
  exact hu (chi X) hbelow

theorem finite_complete {e : ℕ} {X : KleenePost.Oracle} {x y n : ℕ}
    (htotal : y ∈ oeval (chi X) (Code.ofNatCode e) x) :
    ∃ p : List Bool, n ≤ p.length ∧ KleenePost.Agrees p X ∧
      y ∈ oeval (finOracle p) (Code.ofNatCode e) x := by
  obtain ⟨u, hu⟩ := support_eval (Code.ofNatCode e) x (chi X) y htotal
  let p := (List.range (max n u)).map X
  have hlen : n ≤ p.length := by simp [p]
  have hagree : KleenePost.Agrees p X := by
    intro i hi
    have hip : i < max n u := by
      simpa [p] using hi
    exact range_lookup X hip
  have hbelow : SameBelow (chi X) (finOracle p) u := by
    intro i hi v hv
    have hip : i < max n u := by
      exact lt_of_lt_of_le hi (Nat.le_max_right n u)
    rw [range_finOracle_eq X hip]
    exact hv
  exact ⟨p, hlen, hagree, hu (finOracle p) hbelow⟩

def concrete : KleenePost.Semantics where
  finite e p x y := y ∈ oeval (finOracle p) (Code.ofNatCode e) x
  total e X x y := y ∈ oeval (chi X) (Code.ofNatCode e) x
  sound := by
    intro e p X x y hfin hp
    exact finite_sound hfin hp
  complete := by
    intro e X x y htotal n
    exact finite_complete htotal
  unique := by
    intro e X x y z hy hz
    exact Part.mem_unique hy hz

theorem transfer {X Y : KleenePost.Oracle}
    (h : TuringReducible (chi Y) (chi X)) :
    KleenePost.Reduces concrete Y X := by
  have hn : Nat.RecursiveIn ({chi X} : Set PF) (chi Y) :=
    RecursiveIn.iff_nat.mp h
  obtain ⟨c, hc⟩ := coverage (chi X) hn
  refine ⟨Encodable.encode c, ?_⟩
  intro x
  change KleenePost.bitNat (Y x) ∈
    oeval (chi X) (Code.ofNatCode (Encodable.encode c)) x
  rw [code_roundtrip, hc]
  change bitNat (Y x) ∈ Part.some (bitNat (Y x))
  simp

/-- The two constructed characteristic functions are Turing incomparable. -/
theorem mathlib_nonreductions (S : KleenePost.Selector concrete) :
    ¬ TuringReducible (chi (KleenePost.left S)) (chi (KleenePost.right S)) ∧
    ¬ TuringReducible (chi (KleenePost.right S)) (chi (KleenePost.left S)) := by
  obtain ⟨hR, hL⟩ := KleenePost.finite_extension_incomparable S
  exact ⟨fun h => hL (transfer h), fun h => hR (transfer h)⟩

set_option maxHeartbeats 600000 in
theorem primrec_plug : Primrec (fun p : Code × Code => plug p.1 p.2) := by
  let T := (Code × Code) × Code × Code × Code × Code
  have hL : Primrec (fun t : T => t.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hR : Primrec (fun t : T => t.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  let U := (Code × Code) × Code × Code
  have hchild : Primrec (fun t : U => t.2.1) := Primrec.fst.comp Primrec.snd
  have hcode : Primrec (fun c : Code => c.encodeCode) := by
    simpa only [← Code.encodeCode_eq] using (Primrec.encode (α := Code))
  have htest : Primrec (fun t : U => decide (t.2.1.encodeCode = 0)) := by
    exact (Primrec.eq.comp (hcode.comp hchild) (Primrec.const 0)).decide
  let rf : (Code × Code) → Code → Code → Code :=
    fun p child result =>
      if child.encodeCode = 0 then p.1 else Code.rfind' result
  have hrf : Primrec (fun t : U => rf t.1 t.2.1 t.2.2) := by
    simpa only [Bool.cond_decide] using
      (Primrec.cond htest (Primrec.fst.comp Primrec.fst)
        (Code.primrec_rfind'.comp (Primrec.snd.comp Primrec.snd)))
  let pr : (Code × Code) → Code → Code → Code → Code → Code :=
    fun _ _ _ f g => Code.pair f g
  let co : (Code × Code) → Code → Code → Code → Code → Code :=
    fun _ _ _ f g => Code.comp f g
  let pc : (Code × Code) → Code → Code → Code → Code → Code :=
    fun _ _ _ f g => Code.prec f g
  have hpr : Primrec (fun t : T =>
      pr t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) :=
    (Code.primrec₂_pair.comp hL hR).of_eq (by intro t; rfl)
  have hco : Primrec (fun t : T =>
      co t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) :=
    (Code.primrec₂_comp.comp hL hR).of_eq (by intro t; rfl)
  have hpc : Primrec (fun t : T =>
      pc t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) :=
    (Code.primrec₂_prec.comp hL hR).of_eq (by intro t; rfl)
  have hp := Code.primrec_recOn (Primrec.snd : Primrec (fun p : Code × Code => p.2))
    (Primrec.const Code.zero) (Primrec.const Code.succ)
    (Primrec.const Code.left) (Primrec.const Code.right)
    (pr := pr) hpr (co := co) hco (pc := pc) hpc (rf := rf) hrf
  let F (a : Code × Code) (c : Code) : Code :=
    Code.recOn c Code.zero Code.succ Code.left Code.right
      (pr a) (co a) (pc a) (rf a)
  have hrec : ∀ (q ctx c : Code), F (q, ctx) c = plug q c := by
    intro q ctx c
    induction c with
    | zero => rfl
    | succ => rfl
    | left => rfl
    | right => rfl
    | pair f g ihf ihg => simp [F, pr, plug, ihf, ihg]
    | comp f g ihf ihg => simp [F, co, plug, ihf, ihg]
    | prec f g ihf ihg => simp [F, pc, plug, ihf, ihg]
    | rfind' f ih => simp [F, rf, plug, ih]
  refine hp.of_eq ?_
  rintro ⟨q, c⟩
  exact hrec q c c

theorem plug_const (q : Code) (a : ℕ) :
    plug q (Code.const a) = Code.const a := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [Code.const, plug, ih]

theorem oeval_const (Q : PF) (a x : ℕ) :
    oeval Q (Code.const a) x = Part.some a := by
  induction a with
  | zero => rfl
  | succ a ih =>
      change (oeval Q (Code.const a) x).bind (oeval Q Code.succ) = _
      rw [ih, Part.bind_some]
      rfl

theorem eval_comp_const_at (c : Code) (a x : ℕ) :
    (Code.comp c (Code.const a)).eval x = c.eval a := by
  have hp : plug c (Code.comp query (Code.const a)) = Code.comp c (Code.const a) := by
    change Code.comp (plug c query) (plug c (Code.const a)) = _
    rw [plug_const]
    have hq : plug c query = c := by simp [plug, query, encodeCode]
    rw [hq]
  calc
    (Code.comp c (Code.const a)).eval x =
        (plug c (Code.comp query (Code.const a))).eval x := by rw [hp]
    _ = oeval (fun z => c.eval z) (Code.comp query (Code.const a)) x :=
      congrFun (eval_plug c (Code.comp query (Code.const a))) x
    _ = c.eval a := by
      change (oeval (fun z => c.eval z) (Code.const a) x).bind
        (oeval (fun z => c.eval z) query) = _
      rw [oeval_const, oeval_query, Part.bind_some]

theorem haltIndex_spec (c : Code) (a : ℕ) :
    ordinaryK (haltIndex c a) ↔ (c.eval a).Dom := by
  let n : ℕ := haltIndex c a
  change ((Code.ofNatCode n).eval n).Dom ↔ (c.eval a).Dom
  have hcode : Code.ofNatCode n = Code.comp c (Code.const a) := code_roundtrip _
  rw [hcode, eval_comp_const_at]

def readOpt (z : ℕ) : Option ℕ :=
  let a := Nat.unpair z
  let p := (Encodable.decode (α := List Bool) a.1).getD []
  (p[a.2]?).map bitNat

theorem readOpt_computable : Computable readOpt := by
  have hlist : Primrec (fun n : ℕ =>
      (Encodable.decode (α := List Bool) n).getD []) :=
    Primrec.option_getD.comp Primrec.decode (Primrec.const [])
  have hlookup : Primrec (fun z : ℕ =>
      let a := Nat.unpair z
      let p := (Encodable.decode (α := List Bool) a.1).getD []
      p[a.2]?) := by
    simpa only [Function.comp_apply] using
      (Primrec.list_getElem?.comp
        (hlist.comp (Primrec.fst.comp Primrec.unpair))
        (Primrec.snd.comp Primrec.unpair))
  have hbit : Primrec bitNat := by
    change Primrec (fun b : Bool => if b then 1 else 0)
    exact (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq
      (by intro b; cases b <;> rfl)
  have hmap : Primrec (fun o : Option Bool => o.map bitNat) :=
    Primrec.option_map₁ hbit
  exact Computable.of_eq (hmap.comp hlookup).to_comp (by intro z; rfl)

theorem reader_exists :
    ∃ reader : Code, reader.eval = fun z => (readOpt z : Part ℕ) := by
  apply Code.exists_code.mp
  exact Partrec.nat_iff.mp (Computable.ofOption readOpt_computable)

theorem reader_correct (reader : Code)
    (hreader : reader.eval = fun z => (readOpt z : Part ℕ)) (p : List Bool) :
    (reader.curry (Encodable.encode p)).eval = finOracle p := by
  funext i
  rw [Code.eval_curry, hreader]
  simp [readOpt, finOracle, bitLookup, Nat.unpair_pair]

def run (reader : Code) (e : ℕ) (p : List Bool) (x fuel : ℕ) : Option ℕ :=
  Code.evaln fuel
    (plug (reader.curry (Encodable.encode p)) (Code.ofNatCode e)) x

theorem run_spec (reader : Code)
    (hreader : reader.eval = fun z => (readOpt z : Part ℕ))
    (e : ℕ) (p : List Bool) (x y : ℕ) :
    y ∈ oeval (finOracle p) (Code.ofNatCode e) x ↔
      ∃ fuel, run reader e p x fuel = some y := by
  have heval :
      (plug (reader.curry (Encodable.encode p)) (Code.ofNatCode e)).eval =
        oeval (finOracle p) (Code.ofNatCode e) := by
    rw [eval_plug, reader_correct reader hreader p]
  rw [← heval]
  rw [Code.evaln_complete]
  simp [run, Option.mem_def, eq_comm]

abbrev RunArgs := ((ℕ × List Bool) × ℕ) × ℕ

def runOn (reader : Code) (a : RunArgs) : Option ℕ :=
  run reader a.1.1.1 a.1.1.2 a.1.2 a.2

theorem runOn_primrec (reader : Code) : Primrec (runOn reader) := by
  have hencode : Primrec (fun a : RunArgs => Encodable.encode a.1.1.2) :=
    Primrec.encode.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have he : Primrec (fun a : RunArgs => a.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hx : Primrec (fun a : RunArgs => a.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hcurry : Primrec (fun a : RunArgs =>
      reader.curry (Encodable.encode a.1.1.2)) :=
    Code.primrec₂_curry.comp (Primrec.const reader) hencode
  have hofNat : Primrec (fun n : ℕ => Code.ofNatCode n) := by
    simpa only [← Code.ofNatCode_eq] using (Primrec.ofNat Code)
  have hcode : Primrec (fun a : RunArgs =>
      plug (reader.curry (Encodable.encode a.1.1.2))
        (Code.ofNatCode a.1.1.1)) :=
    primrec_plug.comp (hcurry.pair (hofNat.comp he))
  have hfuel : Primrec (fun a : RunArgs => a.2) := Primrec.snd
  have hev : Primrec (fun a : RunArgs => Code.evaln (a.2)
      (plug (reader.curry (Encodable.encode a.1.1.2))
        (Code.ofNatCode a.1.1.1)) a.1.2) :=
    Code.primrec_evaln.comp ((hfuel.pair hcode).pair hx)
  exact hev.of_eq (by intro a; rfl)

theorem runOn_computable (reader : Code) : Computable (runOn reader) :=
  (runOn_primrec reader).to_comp

def prefixCheck (p tau : List Bool) : Bool :=
  decide (p = tau.take p.length)

theorem prefixCheck_eq_true (p tau : List Bool) :
    prefixCheck p tau = true ↔ KleenePost.Prefix p tau := by
  simp only [prefixCheck, decide_eq_true_eq]
  rw [← List.prefix_iff_eq_take, List.prefix_iff_getElem?]
  simp only [KleenePost.Prefix]
  constructor
  · intro h
    have hlen : p.length ≤ tau.length := by
      by_contra hnot
      have hi : tau.length < p.length := Nat.lt_of_not_ge hnot
      have hbad := h tau.length hi
      simp only [List.getElem?_length] at hbad
      contradiction
    refine ⟨hlen, ?_⟩
    intro i hi
    have hiTau : i < tau.length := lt_of_lt_of_le hi hlen
    have hopt := h i hi
    have htau := List.getElem?_eq_getElem hiTau
    have hp := List.getElem?_eq_getElem hi
    have hval : tau[i] = p[i] := Option.some.inj (htau.symm.trans hopt)
    rw [hp, htau, hval]
  · rintro ⟨hlen, hlookup⟩ i hi
    have hiTau : i < tau.length := lt_of_lt_of_le hi hlen
    have hp := List.getElem?_eq_getElem hi
    have htau := List.getElem?_eq_getElem hiTau
    have hopt : some p[i] = some tau[i] := by
      calc
        some p[i] = p[i]? := hp.symm
        _ = tau[i]? := hlookup i hi
        _ = some tau[i] := htau
    have hval : p[i] = tau[i] := Option.some.inj hopt
    rw [htau, hval]

abbrev CandidateArgs := (ℕ × List Bool × ℕ) × ℕ

def candidateBody (reader : Code) (v : CandidateArgs) (tau : List Bool) :
    Option (List Bool × ℕ) :=
  let d := Nat.unpair v.2
  if prefixCheck v.1.2.1 tau = true then
    (run reader v.1.1 tau v.1.2.2 d.2).map (fun y => (tau, y))
  else Option.none

def candidate (reader : Code) (a : ℕ × List Bool × ℕ) (k : ℕ) :
    Option (List Bool × ℕ) :=
  let d := Nat.unpair k
  match Encodable.decode (α := List Bool) d.1 with
  | Option.none => Option.none
  | some tau => candidateBody reader (a, k) tau

theorem candidate_sound (reader : Code)
    (hreader : reader.eval = fun z => (readOpt z : Part ℕ))
    (e x k : ℕ) (p tau : List Bool) (y : ℕ)
    (hc : candidate reader (e, p, x) k = some (tau, y)) :
    KleenePost.Good concrete e p x (tau, y) := by
  let d := Nat.unpair k
  cases hdecode : Encodable.decode (α := List Bool) d.1 with
  | none => simp [candidate, d, hdecode] at hc
  | some tau' =>
      by_cases hpref : prefixCheck p tau' = true
      · cases hrun : run reader e tau' x d.2 with
        | none => simp [candidate, candidateBody, d, hdecode, hpref, hrun] at hc
        | some y' =>
            simp [candidate, candidateBody, d, hdecode, hpref, hrun] at hc
            rcases hc with ⟨rfl, rfl⟩
            constructor
            · exact prefixCheck_eq_true p tau' |>.mp hpref
            · exact (run_spec reader hreader e tau' x y').mpr
                ⟨d.2, by simpa [run] using hrun⟩
      · simp [candidate, candidateBody, d, hdecode, hpref] at hc

theorem candidate_complete (reader : Code)
    (hreader : reader.eval = fun z => (readOpt z : Part ℕ))
    (e x : ℕ) (p tau : List Bool) (y : ℕ)
    (hg : KleenePost.Good concrete e p x (tau, y)) :
    ∃ k, candidate reader (e, p, x) k = some (tau, y) := by
  rcases hg with ⟨hpref, hfinite⟩
  change y ∈ oeval (finOracle tau) (Code.ofNatCode e) x at hfinite
  obtain ⟨fuel, hrun⟩ := (run_spec reader hreader e tau x y).mp hfinite
  have hcheck : prefixCheck p tau = true :=
    prefixCheck_eq_true p tau |>.mpr hpref
  refine ⟨Nat.pair (Encodable.encode tau) fuel, ?_⟩
  simp [candidate, candidateBody, hcheck, Nat.unpair_pair]
  rw [hrun]

set_option maxHeartbeats 600000 in
theorem candidate_body_primrec (reader : Code) :
    Primrec (fun v : CandidateArgs × List Bool =>
      candidateBody reader v.1 v.2) := by
  have ha : Primrec (fun v : CandidateArgs × List Bool => v.1) := Primrec.fst
  have haa : Primrec (fun v : CandidateArgs × List Bool => v.1.1) :=
    Primrec.fst.comp ha
  have hapx : Primrec (fun v : CandidateArgs × List Bool => v.1.1.2) :=
    Primrec.snd.comp haa
  have he : Primrec (fun v : CandidateArgs × List Bool => v.1.1.1) :=
    Primrec.fst.comp haa
  have hp : Primrec (fun v : CandidateArgs × List Bool => v.1.1.2.1) :=
    Primrec.fst.comp hapx
  have hx : Primrec (fun v : CandidateArgs × List Bool => v.1.1.2.2) :=
    Primrec.snd.comp hapx
  have hk : Primrec (fun v : CandidateArgs × List Bool => v.1.2) :=
    Primrec.snd.comp ha
  have hfuel : Primrec (fun v : CandidateArgs × List Bool =>
      (Nat.unpair (v.1.2)).2) :=
    Primrec.snd.comp (Primrec.unpair.comp hk)
  have htau : Primrec (fun v : CandidateArgs × List Bool => v.2) :=
    Primrec.snd
  have htake : Primrec (fun v : CandidateArgs × List Bool =>
      (v.2).take ((v.1.1.2.1).length)) :=
    Primrec.list_take.comp (Primrec.list_length.comp hp) htau
  have hcheck : Primrec (fun v : CandidateArgs × List Bool =>
      prefixCheck v.1.1.2.1 v.2) := by
    change Primrec (fun v : CandidateArgs × List Bool =>
      decide (v.1.1.2.1 = v.2.take (v.1.1.2.1).length))
    exact (Primrec.eq.comp hp htake).decide
  have hargs : Primrec (fun v : CandidateArgs × List Bool =>
      (((v.1.1.1, v.2), v.1.1.2.2), (Nat.unpair v.1.2).2)) :=
    ((he.pair htau).pair hx).pair hfuel
  have hrun : Primrec (fun v : CandidateArgs × List Bool =>
      runOn reader (((v.1.1.1, v.2), v.1.1.2.2), (Nat.unpair v.1.2).2)) :=
    runOn_primrec reader |>.comp hargs
  have hpair : Primrec (fun v : (CandidateArgs × List Bool) × ℕ =>
      (v.1.2, v.2)) :=
    Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hmap : Primrec (fun v : CandidateArgs × List Bool =>
      (runOn reader (((v.1.1.1, v.2), v.1.1.2.2), (Nat.unpair v.1.2).2)).map
        (fun y => (v.2, y))) :=
    Primrec.option_map hrun hpair.to₂
  have hcond := Primrec.cond hcheck hmap
    (Primrec.const (Option.none : Option (List Bool × ℕ)))
  refine hcond.of_eq ?_
  intro v
  simp [candidateBody, prefixCheck, runOn]

theorem candidate_computable (reader : Code) :
    Computable₂ (candidate reader) := by
  have hdecode : Primrec (fun v : CandidateArgs =>
      Encodable.decode (α := List Bool) (Nat.unpair v.2).1) :=
    Primrec.decode.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
  have hbody := candidate_body_primrec reader
  have hfinal : Primrec (fun v : CandidateArgs =>
      (Encodable.decode (α := List Bool) (Nat.unpair v.2).1).bind
        (fun tau => candidateBody reader v tau)) :=
    Primrec.option_bind hdecode hbody.to₂
  have hspec : ∀ v : CandidateArgs,
      (Encodable.decode (α := List Bool) (Nat.unpair v.2).1).bind
        (fun tau => candidateBody reader v tau) =
          candidate reader v.1 v.2 := by
    intro ⟨a, k⟩
    cases hd : Encodable.decode (α := List Bool) (Nat.unpair k).1 <;>
      simp [candidate, candidateBody, hd]
  exact Computable.to₂ (Computable.of_eq hfinal.to_comp hspec)

def candidateTest (reader : Code) (a : ℕ × List Bool × ℕ) (k : ℕ) : Bool :=
  (candidate reader a k).isSome

theorem candidateTest_computable (reader : Code) :
    Computable₂ (candidateTest reader) := by
  have h : Computable (fun p : (ℕ × List Bool × ℕ) × ℕ =>
      (candidate reader p.1 p.2).isSome) :=
    (Primrec.option_isSome.to_comp).comp (candidate_computable reader)
  exact h.to₂

theorem candidateTest_iff_good (reader : Code)
    (hreader : reader.eval = fun z => (readOpt z : Part ℕ))
    (e x : ℕ) (p : List Bool) :
    (∃ k, candidateTest reader (e, p, x) k = true) ↔
      ∃ tau y, KleenePost.Good concrete e p x (tau, y) := by
  constructor
  · rintro ⟨k, ht⟩
    unfold candidateTest at ht
    cases hc : candidate reader (e, p, x) k with
    | none => simp [hc] at ht
    | some out =>
        cases out with
        | mk tau y =>
            simp [hc] at ht
            exact ⟨tau, y, candidate_sound reader hreader e x k p tau y hc⟩
  · rintro ⟨tau, y, hg⟩
    obtain ⟨k', hc⟩ := candidate_complete reader hreader e x p tau y hg
    exact ⟨k', by simp [candidateTest, hc]⟩

def candidateSearch (reader : Code) (a : ℕ × List Bool × ℕ) : Part ℕ :=
  Nat.rfind (fun k => (candidateTest reader a k : Part Bool))

theorem candidateSearch_partrec (reader : Code) :
    Partrec (candidateSearch reader) :=
  Partrec.rfind (candidateTest_computable reader).partrec₂

def decodeSearchArgs (n : ℕ) : ℕ × List Bool × ℕ :=
  (Encodable.decode (α := ℕ × List Bool × ℕ) n).getD (0, [], 0)

theorem decodeSearchArgs_primrec : Primrec decodeSearchArgs := by
  have hd : Primrec (fun n : ℕ =>
      Encodable.decode (α := ℕ × List Bool × ℕ) n) :=
    Primrec.decode.comp Primrec.id
  exact Primrec.option_getD.comp hd (Primrec.const (0, [], 0))

def candidateSearchNat (reader : Code) (n : ℕ) : Part ℕ :=
  candidateSearch reader (decodeSearchArgs n)

theorem candidateSearchNat_partrec (reader : Code) :
    Partrec (candidateSearchNat reader) :=
  (candidateSearch_partrec reader).comp decodeSearchArgs_primrec.to_comp

theorem candidateSearch_code_exists (reader : Code) :
    ∃ c : Code, c.eval = candidateSearchNat reader := by
  exact Code.exists_code.mp
    (Partrec.nat_iff.mp (candidateSearchNat_partrec reader))

/-- The Boolean characteristic function of the diagonal halting set. -/
noncomputable def ordinaryKOracle : ℕ → Bool := by
  classical
  exact fun n => if ordinaryK n then true else false

theorem ordinaryKOracle_spec (n : ℕ) :
    ordinaryK n ↔ ordinaryKOracle n = true := by
  classical
  simp [ordinaryKOracle]

theorem candidateSearch_dom_iff_good (reader : Code)
    (hreader : reader.eval = fun z => (readOpt z : Part ℕ))
    (e x : ℕ) (p : List Bool) :
    (candidateSearch reader (e, p, x)).Dom ↔
      ∃ tau y, KleenePost.Good concrete e p x (tau, y) := by
  let pred : ℕ →. Bool := fun k => (candidateTest reader (e, p, x) k : Part Bool)
  change (Nat.rfind pred).Dom ↔ _
  rw [Nat.rfind_dom (p := pred)]
  constructor
  · rintro ⟨k, hyes, _⟩
    have ht : candidateTest reader (e, p, x) k = true := by
      simpa [pred] using hyes
    exact candidateTest_iff_good reader hreader e x p |>.mp ⟨k, ht⟩
  · intro hg
    obtain ⟨k, ht⟩ := candidateTest_iff_good reader hreader e x p |>.mpr hg
    exact ⟨k, by simpa [pred] using ht, fun _ => by simp [pred]⟩

theorem candidateSearchNat_dom_encode (reader : Code)
    (hreader : reader.eval = fun z => (readOpt z : Part ℕ))
    (e : ℕ) (p : List Bool) (x : ℕ) :
    (candidateSearchNat reader (Encodable.encode (e, p, x))).Dom ↔
      ∃ tau y, KleenePost.Good concrete e p x (tau, y) := by
  simpa [candidateSearchNat, decodeSearchArgs] using
    (candidateSearch_dom_iff_good reader hreader e x p)

def sentinel (b : Bool) (q : ℕ) (p : ℕ → Bool) : Bool :=
  match q with
  | 0 => b
  | k + 1 => p k

theorem sentinelSearch_dom (b : Bool) (p : ℕ → Bool)
    (h : b = false → ∃ k, p k = true) :
    (Nat.rfind (fun q => (sentinel b q p : Part Bool))).Dom := by
  apply Nat.rfind_dom'.mpr
  cases hb : b with
  | false =>
      obtain ⟨k, hk⟩ := h hb
      refine ⟨k + 1, ?_, ?_⟩
      · simp [sentinel, hk]
      · intro q hq
        simp
  | true =>
      refine ⟨0, ?_, ?_⟩
      · simp [sentinel]
      · intro q hq
        simp

theorem sentinelSearch_zero_mem (b : Bool) (p : ℕ → Bool) :
    0 ∈ Nat.rfind (fun q => (sentinel b q p : Part Bool)) ↔ b = true := by
  let pred : ℕ →. Bool := fun q => (sentinel b q p : Part Bool)
  change 0 ∈ Nat.rfind pred ↔ _
  rw [Nat.mem_rfind]
  simp [pred, sentinel]

theorem sentinelSearch_succ_mem (b : Bool) (p : ℕ → Bool)
    {k : ℕ} (h : k + 1 ∈ Nat.rfind (fun q => (sentinel b q p : Part Bool))) :
    p k = true := by
  let pred : ℕ →. Bool := fun q => (sentinel b q p : Part Bool)
  change k + 1 ∈ Nat.rfind pred at h
  have hm := (Nat.mem_rfind.mp h).1
  simpa [pred, sentinel] using hm

def TotIn (O : Set PF) (f : ℕ → ℕ) : Prop :=
  Nat.RecursiveIn O (fun n => Part.some (f n))

theorem computable_totIn {O : Set PF} {f : ℕ → ℕ}
    (hf : Computable f) : TotIn O f :=
  Nat.Partrec.recursiveIn (Partrec.nat_iff.mp hf.partrec)

theorem totIn_comp {O : Set PF} {f g : ℕ → ℕ}
    (hf : TotIn O f) (hg : TotIn O g) :
    TotIn O (fun n => f (g n)) := by
  have h := Nat.RecursiveIn.comp hf hg
  apply Nat.RecursiveIn.of_eq h
  intro n
  simp [Part.bind_some]

theorem totIn_pair {O : Set PF} {f g : ℕ → ℕ}
    (hf : TotIn O f) (hg : TotIn O g) :
    TotIn O (fun n => Nat.pair (f n) (g n)) := by
  apply Nat.RecursiveIn.of_eq (Nat.RecursiveIn.pair hf hg)
  intro n
  simp [Seq.seq, Part.bind_some_eq_map]

/-- The total partial function representing the halting-set characteristic function. -/
noncomputable def ordinaryKPF : PF :=
  chi ordinaryKOracle

theorem ordinaryKPF_totIn :
    TotIn {ordinaryKPF} (fun n => bitNat (ordinaryKOracle n)) := by
  change Nat.RecursiveIn {ordinaryKPF} ordinaryKPF
  exact Nat.RecursiveIn.oracle ordinaryKPF (by rfl)

theorem haltIndex_query_totIn (c : Code) :
    TotIn {ordinaryKPF} (fun a => bitNat (ordinaryKOracle (haltIndex c a))) :=
  totIn_comp ordinaryKPF_totIn (computable_totIn (primrec_haltIndex c).to_comp)

theorem kSearch_correct (reader : Code)
    (hreader : reader.eval = fun z => (readOpt z : Part ℕ))
    (c : Code) (hc : c.eval = candidateSearchNat reader)
    (e : ℕ) (p : List Bool) (x : ℕ) :
    ordinaryKOracle (haltIndex c (Encodable.encode (e, p, x))) = true ↔
      ∃ tau y, KleenePost.Good concrete e p x (tau, y) := by
  constructor
  · intro hk
    have hk' := (ordinaryKOracle_spec _).2 hk
    have hdom := (haltIndex_spec c _).1 hk'
    rw [hc] at hdom
    exact (candidateSearchNat_dom_encode reader hreader e p x).mp hdom
  · intro hg
    have hdom := (candidateSearchNat_dom_encode reader hreader e p x).mpr hg
    rw [← hc] at hdom
    have hk' := (haltIndex_spec c _).2 hdom
    exact (ordinaryKOracle_spec _).1 hk'

end KPComplete

namespace KPComplete

open Nat.Partrec
open Nat.Partrec.Code

def testNat (reader : Code) (a k : ℕ) : Bool :=
  candidateTest reader (decodeSearchArgs a) k

noncomputable def sentinelTest (reader c : Code) (a q : ℕ) : Bool :=
  sentinel (!ordinaryKOracle (haltIndex c a)) q (testNat reader a)

noncomputable def relativeSearch (reader c : Code) (a : ℕ) : Part ℕ :=
  Nat.rfind (fun q => (sentinelTest reader c a q : Part Bool))

theorem search_yes_iff (reader c : Code)
    (hc : c.eval = candidateSearchNat reader) (a : ℕ) :
    ordinaryKOracle (haltIndex c a) = true ↔ ∃ k, testNat reader a k = true := by
  rw [← ordinaryKOracle_spec, haltIndex_spec, hc]
  let p : ℕ →. Bool := fun k => (testNat reader a k : Part Bool)
  change (Nat.rfind p).Dom ↔ _
  rw [Nat.rfind_dom (p := p)]
  constructor
  · rintro ⟨k, hyes, _⟩
    exact ⟨k, by simpa [p] using hyes⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by simpa [p] using hk, fun _ => by simp [p]⟩

theorem relativeSearch_dom (reader c : Code)
    (hc : c.eval = candidateSearchNat reader) (a : ℕ) :
    (relativeSearch reader c a).Dom := by
  unfold relativeSearch sentinelTest
  apply sentinelSearch_dom
  intro h
  apply (search_yes_iff reader c hc a).mp
  cases hK : ordinaryKOracle (haltIndex c a) <;> simp_all

noncomputable def selectionIndex (reader c : Code)
    (hc : c.eval = candidateSearchNat reader) (a : ℕ) : ℕ :=
  (relativeSearch reader c a).get (relativeSearch_dom reader c hc a)

def pickAt (reader : Code) (a q : ℕ) : Option (List Bool × ℕ) :=
  match q with
  | 0 => none
  | k + 1 => candidate reader (decodeSearchArgs a) k

noncomputable def chosenPick (reader c : Code)
    (hc : c.eval = candidateSearchNat reader) (e : ℕ) (p : List Bool) (x : ℕ) :
    Option (List Bool × ℕ) :=
  let a := Encodable.encode (e, p, x)
  pickAt reader a (selectionIndex reader c hc a)

theorem decodeSearchArgs_encode (e : ℕ) (p : List Bool) (x : ℕ) :
    decodeSearchArgs (Encodable.encode (e, p, x)) = (e, p, x) := by
  simp [decodeSearchArgs]

noncomputable def effectiveSelector (reader : Code)
    (hreader : reader.eval = fun z => (readOpt z : Part ℕ))
    (c : Code) (hc : c.eval = candidateSearchNat reader) :
    KleenePost.Selector concrete where
  pick := chosenPick reader c hc
  some_good := by
    intro e p x q hpick
    rcases q with ⟨tau, y⟩
    let a := Encodable.encode (e, p, x)
    let j := selectionIndex reader c hc a
    have hj : j ∈ relativeSearch reader c a := Part.get_mem _
    have hdecode : decodeSearchArgs a = (e, p, x) := by
      change decodeSearchArgs (Encodable.encode (e, p, x)) = _
      exact decodeSearchArgs_encode e p x
    have hdecode' :
        decodeSearchArgs (Nat.pair e (Nat.pair (Encodable.encode p) x)) = (e, p, x) := by
      change decodeSearchArgs (Encodable.encode (e, p, x)) = _
      exact decodeSearchArgs_encode e p x
    change pickAt reader (Nat.pair e (Nat.pair (Encodable.encode p) x))
      (selectionIndex reader c hc (Nat.pair e (Nat.pair (Encodable.encode p) x))) =
        some (tau, y) at hpick
    cases hji : j with
    | zero =>
        have hsel : selectionIndex reader c hc a = 0 := by
          simpa [j] using hji
        have hsel' : selectionIndex reader c hc
            (Nat.pair e (Nat.pair (Encodable.encode p) x)) = 0 := by
          change selectionIndex reader c hc (Encodable.encode (e, p, x)) = 0
          exact hsel
        rw [hsel'] at hpick
        simp [pickAt] at hpick
    | succ k =>
        have hsel : selectionIndex reader c hc a = k + 1 := by
          simpa [j] using hji
        have hsel' : selectionIndex reader c hc
            (Nat.pair e (Nat.pair (Encodable.encode p) x)) = k + 1 := by
          change selectionIndex reader c hc (Encodable.encode (e, p, x)) = k + 1
          exact hsel
        have hj' : k + 1 ∈ relativeSearch reader c a := by
          simpa [j, hji] using hj
        have htest : testNat reader a k = true :=
          sentinelSearch_succ_mem _ _ (by
            simpa [relativeSearch, sentinelTest] using hj')
        rw [hsel'] at hpick
        simp [pickAt] at hpick
        rw [hdecode'] at hpick
        have hcand : candidate reader (e, p, x) k = some (tau, y) := by
          exact hpick
        exact candidate_sound reader hreader e x k p tau y hcand
  none_no := by
    intro e p x hpick hgood
    let a := Encodable.encode (e, p, x)
    let j := selectionIndex reader c hc a
    have hj : j ∈ relativeSearch reader c a := Part.get_mem _
    have hdecode : decodeSearchArgs a = (e, p, x) := by
      change decodeSearchArgs (Encodable.encode (e, p, x)) = _
      exact decodeSearchArgs_encode e p x
    have hdecode' :
        decodeSearchArgs (Nat.pair e (Nat.pair (Encodable.encode p) x)) = (e, p, x) := by
      change decodeSearchArgs (Encodable.encode (e, p, x)) = _
      exact decodeSearchArgs_encode e p x
    change pickAt reader (Nat.pair e (Nat.pair (Encodable.encode p) x))
      (selectionIndex reader c hc (Nat.pair e (Nat.pair (Encodable.encode p) x))) =
        (none : Option (List Bool × ℕ)) at hpick
    cases hji : j with
    | zero =>
        have hsel : selectionIndex reader c hc a = 0 := by
          simpa [j] using hji
        have hsel' : selectionIndex reader c hc
            (Nat.pair e (Nat.pair (Encodable.encode p) x)) = 0 := by
          change selectionIndex reader c hc (Encodable.encode (e, p, x)) = 0
          exact hsel
        have hj' : 0 ∈ relativeSearch reader c a := by
          simpa [j, hji] using hj
        have hnotK : ordinaryKOracle (haltIndex c a) = false := by
          have hb := (sentinelSearch_zero_mem
            (!ordinaryKOracle (haltIndex c a)) (testNat reader a)).mp
            (by simpa [relativeSearch, sentinelTest] using hj')
          cases hK : ordinaryKOracle (haltIndex c a) <;> simp_all
        have hnotTest : ¬ ∃ k, testNat reader a k = true := by
          intro ht
          have hK := (search_yes_iff reader c hc a).2 ht
          simp [hnotK] at hK
        rcases hgood with ⟨q, hgood⟩
        rcases q with ⟨tau, y⟩
        obtain ⟨k, htest⟩ :=
          (candidateTest_iff_good reader hreader e x p).mpr ⟨tau, y, hgood⟩
        apply hnotTest
        exact ⟨k, by simpa [testNat, hdecode] using htest⟩
    | succ k =>
        have hsel : selectionIndex reader c hc a = k + 1 := by
          simpa [j] using hji
        have hsel' : selectionIndex reader c hc
            (Nat.pair e (Nat.pair (Encodable.encode p) x)) = k + 1 := by
          change selectionIndex reader c hc (Encodable.encode (e, p, x)) = k + 1
          exact hsel
        have hj' : k + 1 ∈ relativeSearch reader c a := by
          simpa [j, hji] using hj
        have htest : testNat reader a k = true :=
          sentinelSearch_succ_mem _ _ (by
            simpa [relativeSearch, sentinelTest] using hj')
        have htest' : candidateTest reader (e, p, x) k = true := by
          simpa [testNat, hdecode] using htest
        have hcand : candidate reader (e, p, x) k ≠
            (none : Option (List Bool × ℕ)) := by
          intro heq
          simp [candidateTest, heq] at htest'
        rw [hsel'] at hpick
        simp [pickAt] at hpick
        rw [hdecode'] at hpick
        have hnone : candidate reader (e, p, x) k =
            (none : Option (List Bool × ℕ)) := by
          exact hpick
        exact hcand hnone

end KPComplete

namespace KPComplete

def iterateNat (seed : ℕ) (update : ℕ → ℕ) : ℕ → ℕ
  | 0 => seed
  | j + 1 => update (Nat.pair j (iterateNat seed update j))

theorem iterate_totIn {O : Set PF} (seed : ℕ) {update : ℕ → ℕ}
    (hu : TotIn O update) : TotIn O (iterateNat seed update) := by
  let F : PF := fun _ => Part.some seed
  let G : PF := fun z => Part.some (update (Nat.unpair z).2)
  have hF : Nat.RecursiveIn O F := computable_totIn (Primrec.const seed).to_comp
  have hG : Nat.RecursiveIn O G :=
    totIn_comp hu (computable_totIn (Primrec.snd.comp Primrec.unpair).to_comp)
  have hRec : Nat.RecursiveIn O (pprec F G) := by
    apply Nat.RecursiveIn.of_eq (Nat.RecursiveIn.prec hF hG)
    intro z
    rcases hz : Nat.unpair z with ⟨a, n⟩
    simp [pprec, hz]
  have hpoint (n : ℕ) :
      pprec F G (Nat.pair 0 n) = Part.some (iterateNat seed update n) := by
    induction n with
    | zero =>
        simp [pprec, Nat.unpair_pair, F, iterateNat]
    | succ n ih =>
        have hsucc : pprec F G (Nat.pair 0 (n + 1)) =
            (pprec F G (Nat.pair 0 n)).bind
              (fun v => G (Nat.pair 0 (Nat.pair n v))) := by
          simp only [pprec, Nat.unpair_pair]
        rw [hsucc, ih, Part.bind_some]
        simp [G, Nat.unpair_pair, iterateNat]
  have hArg : TotIn O (fun n => Nat.pair 0 n) :=
    totIn_pair (computable_totIn (Primrec.const 0).to_comp)
      (computable_totIn Primrec.id.to_comp)
  apply Nat.RecursiveIn.of_eq (Nat.RecursiveIn.comp hRec hArg)
  intro n
  change (Part.some (Nat.pair 0 n)).bind (pprec F G) = _
  simpa only [Part.bind_some] using hpoint n

end KPComplete

namespace KPComplete

open Nat.Partrec
open Nat.Partrec.Code

theorem testNat_computable (reader : Code) : Computable₂ (testNat reader) := by
  exact (candidateTest_computable reader).comp
    (decodeSearchArgs_primrec.comp Primrec.fst).to_comp
    Primrec.snd.to_comp

def postZ (w : ℕ) : ℕ := (Nat.unpair w).1
def postAns (w : ℕ) : ℕ := (Nat.unpair w).2
def postA (w : ℕ) : ℕ := (Nat.unpair (postZ w)).1
def postQ (w : ℕ) : ℕ := (Nat.unpair (postZ w)).2

def sentinelPost (reader c : Code) (w : ℕ) : ℕ :=
  bif decide (postQ w = 0) then
    bif decide (postAns w = 0) then 0 else 1
  else bif testNat reader (postA w) (postQ w - 1) then 0 else 1

theorem sentinelPost_computable (reader c : Code) :
    Computable (sentinelPost reader c) := by
  have hz : Primrec postZ := Primrec.fst.comp Primrec.unpair
  have ha : Primrec postA := Primrec.fst.comp (Primrec.unpair.comp hz)
  have hq : Primrec postQ := Primrec.snd.comp (Primrec.unpair.comp hz)
  have hans : Primrec postAns := Primrec.snd.comp Primrec.unpair
  have hqzero : Computable (fun w : ℕ => decide (postQ w = 0)) :=
    (Primrec.eq.comp hq (Primrec.const 0)).decide.to_comp
  have hanszero : Computable (fun w : ℕ => decide (postAns w = 0)) :=
    (Primrec.eq.comp hans (Primrec.const 0)).decide.to_comp
  have htest : Computable (fun w : ℕ =>
      testNat reader (postA w) (postQ w - 1)) :=
    (testNat_computable reader).comp ha.to_comp
      ((Primrec.nat_sub.comp hq (Primrec.const 1)).to_comp)
  have hzeroAns := Computable.cond hanszero (Computable.const 0) (Computable.const 1)
  have htestOut := Computable.cond htest (Computable.const 0) (Computable.const 1)
  exact (Computable.cond hqzero hzeroAns htestOut).of_eq
    (by intro w; rfl)

noncomputable def relativeQuery (c : Code) (z : ℕ) : ℕ :=
  bitNat (ordinaryKOracle (haltIndex c (Nat.unpair z).1))

noncomputable def relativeOutput (reader c : Code) (z : ℕ) : ℕ :=
  sentinelPost reader c (Nat.pair z (relativeQuery c z))

theorem relativeSearch_recursive (reader c : Code)
    (_hc : c.eval = candidateSearchNat reader) :
    Nat.RecursiveIn {ordinaryKPF} (relativeSearch reader c) := by
  have hquery : TotIn {ordinaryKPF} (relativeQuery c) :=
    by
      change TotIn {ordinaryKPF} (fun z =>
        bitNat (ordinaryKOracle (haltIndex c (Nat.unpair z).1)))
      exact totIn_comp (haltIndex_query_totIn c)
        (computable_totIn ((Primrec.fst.comp Primrec.unpair).to_comp))
  have hpair : TotIn {ordinaryKPF} (fun z => Nat.pair z (relativeQuery c z)) :=
    totIn_pair (computable_totIn Primrec.id.to_comp) hquery
  have hout : TotIn {ordinaryKPF} (relativeOutput reader c) :=
    by
      change TotIn {ordinaryKPF} (fun z =>
        sentinelPost reader c (Nat.pair z (relativeQuery c z)))
      exact totIn_comp (computable_totIn (sentinelPost_computable reader c)) hpair
  have hpred (a : ℕ) :
      (fun q => (fun m : ℕ => decide (m = 0)) <$> Part.some
        (relativeOutput reader c (Nat.pair a q))) =
      (fun q => (sentinelTest reader c a q : Part Bool)) := by
    funext q
    cases q with
    | zero =>
        simp [relativeOutput, relativeQuery, sentinelPost, postZ, postAns, postA,
          postQ, sentinelTest, sentinel, bitNat, Nat.unpair_pair]
    | succ q =>
        simp [relativeOutput, relativeQuery, sentinelPost, postZ, postAns, postA,
          postQ, sentinelTest, sentinel, Nat.unpair_pair]
  have hsearch := Nat.RecursiveIn.rfind hout
  apply Nat.RecursiveIn.of_eq hsearch
  intro a
  change Nat.rfind
      (fun q => (fun m : ℕ => decide (m = 0)) <$> Part.some
        (relativeOutput reader c (Nat.pair a q))) =
    Nat.rfind (fun q => (sentinelTest reader c a q : Part Bool))
  exact congrArg Nat.rfind (hpred a)

-- The selection index is computable relative to the halting-set oracle.
theorem selectionIndex_totIn (reader c : Code)
    (hc : c.eval = candidateSearchNat reader) :
    TotIn {ordinaryKPF} (selectionIndex reader c hc) :=
  Nat.RecursiveIn.of_eq_tot (relativeSearch_recursive reader c hc)
    (fun _a => Part.get_mem _)

end KPComplete

namespace KPComplete

open Nat.Partrec

theorem stamp_primrec :
    Primrec (fun v : List Bool × ℕ × Bool =>
      KleenePost.stamp v.1 v.2.1 v.2.2) := by
  have hcount : Primrec (fun v : List Bool × ℕ × Bool =>
      v.2.1 - v.1.length) :=
    Primrec.nat_sub.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.list_length.comp Primrec.fst)
  have hrep : Primrec (fun v : List Bool × ℕ × Bool =>
      List.replicate (v.2.1 - v.1.length) false) := by
    have hrange : Primrec (fun v : List Bool × ℕ × Bool =>
        List.range (v.2.1 - v.1.length)) :=
      Primrec.list_range.comp hcount
    have hmap : Primrec (fun v : List Bool × ℕ × Bool =>
        (List.range (v.2.1 - v.1.length)).map (fun _ : ℕ => false)) :=
      Primrec.list_map hrange (Primrec.const false).to₂
    exact hmap.of_eq (by intro v; simp)
  have hbase : Primrec (fun v : List Bool × ℕ × Bool =>
      v.1 ++ List.replicate (v.2.1 - v.1.length) false) :=
    Primrec.list_append.comp Primrec.fst hrep
  have hlast : Primrec (fun v : List Bool × ℕ × Bool =>
      (v.1 ++ List.replicate (v.2.1 - v.1.length) false) ++ [v.2.2]) :=
    Primrec.list_append.comp hbase
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const []))
  exact hlast.of_eq (by intro v; rfl)

end KPComplete

namespace KPComplete

open Nat.Partrec

abbrev PureArgs := (KleenePost.Str × KleenePost.Str) ×
  Option (KleenePost.Str × ℕ)

def pureFresh (v : PureArgs) : ℕ :=
  KleenePost.fresh v.1.1 v.1.2

def pureAct (v : PureArgs) : KleenePost.State :=
  let p := v.1.1
  let q := v.1.2
  let w := v.2
  let x := pureFresh v
  if w.isSome then
    let r := (w.getD ([], 0)).1
    let y := (w.getD ([], 0)).2
    (KleenePost.stamp r (max x r.length) false,
      KleenePost.stamp q x (KleenePost.flip y))
  else
    (KleenePost.stamp p x false, KleenePost.stamp q x false)

theorem pureFresh_primrec : Primrec pureFresh := by
  exact Primrec.succ.comp
    (Primrec.nat_max.comp
      (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)))

theorem pureAct_primrec : Primrec pureAct := by
  have hp : Primrec (fun v : PureArgs => v.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.id)
  have hq : Primrec (fun v : PureArgs => v.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hw : Primrec (fun v : PureArgs => v.2.getD ([], 0)) :=
    (Primrec.option_getD.comp Primrec.snd (Primrec.const ([], 0)))
  have hr : Primrec (fun v : PureArgs => (v.2.getD ([], 0)).1) :=
    Primrec.fst.comp hw
  have hy : Primrec (fun v : PureArgs => (v.2.getD ([], 0)).2) :=
    Primrec.snd.comp hw
  have hx := pureFresh_primrec
  have hnoneP : Primrec (fun v : PureArgs =>
      (v.1.1, (pureFresh v, false))) :=
    Primrec.pair hp (Primrec.pair hx (Primrec.const false))
  have hnoneQ : Primrec (fun v : PureArgs =>
      (v.1.2, (pureFresh v, false))) :=
    Primrec.pair hq (Primrec.pair hx (Primrec.const false))
  have hnone : Primrec (fun v : PureArgs =>
      (KleenePost.stamp v.1.1 (pureFresh v) false,
       KleenePost.stamp v.1.2 (pureFresh v) false)) :=
    Primrec.pair (stamp_primrec.comp hnoneP) (stamp_primrec.comp hnoneQ)
  have hmax : Primrec (fun v : PureArgs => max (pureFresh v) (List.length (v.2.getD ([], 0)).1)) :=
    Primrec.nat_max.comp hx (Primrec.list_length.comp hr)
  have hflip : Primrec (fun v : PureArgs => KleenePost.flip (v.2.getD ([], 0)).2) :=
    Primrec.beq.comp hy (Primrec.const 0)
  have hsomeP : Primrec (fun v : PureArgs =>
      ((v.2.getD ([], 0)).1, (max (pureFresh v) (List.length (v.2.getD ([], 0)).1), false))) :=
    Primrec.pair hr (Primrec.pair hmax (Primrec.const false))
  have hsomeQ : Primrec (fun v : PureArgs =>
      (v.1.2, (pureFresh v, KleenePost.flip (v.2.getD ([], 0)).2))) :=
    Primrec.pair hq (Primrec.pair hx hflip)
  have hsome : Primrec (fun v : PureArgs =>
      (KleenePost.stamp (v.2.getD ([], 0)).1
          (max (pureFresh v) (List.length (v.2.getD ([], 0)).1)) false,
       KleenePost.stamp v.1.2 (pureFresh v)
          (KleenePost.flip (v.2.getD ([], 0)).2))) :=
    Primrec.pair (stamp_primrec.comp hsomeP) (stamp_primrec.comp hsomeQ)
  have hsomeFlag : Primrec (fun v : PureArgs => v.2.isSome) :=
    Primrec.option_isSome.comp Primrec.snd
  refine (Primrec.cond hsomeFlag hsome hnone).of_eq ?_
  rintro ⟨pq, w⟩
  cases w <;> simp [pureAct, pureFresh]

theorem pureAct_eq_act (S : KleenePost.Selector concrete)
    (e : ℕ) (p q : KleenePost.Str) :
    pureAct ((p, q), S.pick e p (KleenePost.fresh p q)) =
      KleenePost.act S e p q := by
  cases h : S.pick e p (KleenePost.fresh p q) with
  | none => simp [pureAct, pureFresh, KleenePost.act, h]
  | some w =>
      rcases w with ⟨r, y⟩
      simp [pureAct, pureFresh, KleenePost.act, h]


-- Section 4a: Basic pieces

theorem fresh_primrec :
    Primrec (fun z : KleenePost.State => KleenePost.fresh z.1 z.2) :=
  Primrec.succ.comp (Primrec.nat_max.comp
    (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd))

def decState (a : ℕ) : KleenePost.State :=
  (Encodable.decode (α := KleenePost.State) a).getD ([], [])

theorem decState_encode (z : KleenePost.State) :
    decState (Encodable.encode z) = z := by simp [decState]

theorem decState_primrec : Primrec decState :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const ([], []))

def orient (j : ℕ) (z : KleenePost.State) : KleenePost.State :=
  if j % 2 = 0 then z else KleenePost.swap z

theorem orient_primrec : Primrec (fun v : ℕ × KleenePost.State => orient v.1 v.2) := by
  have hm : Primrec (fun v : ℕ × KleenePost.State => v.1 % 2) :=
    Primrec.nat_mod.comp Primrec.fst (Primrec.const 2)
  have hb : Primrec (fun v : ℕ × KleenePost.State => decide (v.1 % 2 = 0)) :=
    (Primrec.eq.comp hm (Primrec.const 0)).decide
  have hs : Primrec (fun v : ℕ × KleenePost.State => KleenePost.swap v.2) :=
    (Primrec.snd.comp Primrec.snd).pair (Primrec.fst.comp Primrec.snd)
  simpa only [orient, Bool.cond_decide] using (Primrec.cond hb Primrec.snd hs)

theorem step_eq_orient (S : KleenePost.Selector concrete) (j : ℕ) (z : KleenePost.State) :
    KleenePost.step S j z =
      orient j (KleenePost.act S (j / 2) (orient j z).1 (orient j z).2) := by
  by_cases h : j % 2 = 0 <;> simp [KleenePost.step, orient, h, KleenePost.swap]

-- Section 4b: The update

def updIn (z : ℕ) : KleenePost.State :=
  orient (Nat.unpair z).1 (decState (Nat.unpair z).2)

def updKey (z : ℕ) : ℕ :=
  Encodable.encode ((Nat.unpair z).1 / 2, (updIn z).1,
    KleenePost.fresh (updIn z).1 (updIn z).2)

def updOut (reader : Code) (w : ℕ) : ℕ :=
  let z := (Nat.unpair w).1
  Encodable.encode (orient (Nat.unpair z).1
    (pureAct (updIn z, pickAt reader (updKey z) (Nat.unpair w).2)))

theorem updIn_primrec : Primrec updIn :=
  orient_primrec.comp (Primrec.fst.comp Primrec.unpair |>.pair
    (decState_primrec.comp (Primrec.snd.comp Primrec.unpair)))

theorem updKey_primrec : Primrec updKey := by
  have je : Primrec (fun z : ℕ => (Nat.unpair z).1 / 2) :=
    Primrec.nat_div.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 2)
  have hp : Primrec (fun z : ℕ => (updIn z).1) :=
    Primrec.fst.comp updIn_primrec
  have hx : Primrec (fun z : ℕ => KleenePost.fresh (updIn z).1 (updIn z).2) :=
    fresh_primrec.comp updIn_primrec
  exact Primrec.encode.comp (je.pair (hp.pair hx))

theorem pickAt_computable₂ (reader : Code) : Computable₂ (pickAt reader) := by
  have hz : Computable (fun p : ℕ × ℕ => decide (p.2 = 0)) :=
    (Primrec.eq.comp Primrec.snd (Primrec.const 0)).decide.to_comp
  have hc : Computable (fun p : ℕ × ℕ =>
      candidate reader (decodeSearchArgs p.1) (p.2 - 1)) :=
    (candidate_computable reader).comp
      (decodeSearchArgs_primrec.comp Primrec.fst).to_comp
      (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)).to_comp
  have h : Computable (fun p : ℕ × ℕ =>
      if p.2 = 0 then (none : Option (List Bool × ℕ))
      else candidate reader (decodeSearchArgs p.1) (p.2 - 1)) := by
    simpa only [Bool.cond_decide] using
      (Computable.cond hz (Computable.const (none : Option (List Bool × ℕ))) hc)
  have hp : Computable (fun p : ℕ × ℕ => pickAt reader p.1 p.2) :=
    h.of_eq (by rintro ⟨a, q⟩; cases q <;> simp [pickAt])
  exact hp.to₂

theorem updOut_computable (reader : Code) : Computable (updOut reader) := by
  have hz : Primrec (fun w : ℕ => (Nat.unpair w).1) := Primrec.fst.comp Primrec.unpair
  have hq : Primrec (fun w : ℕ => (Nat.unpair w).2) := Primrec.snd.comp Primrec.unpair
  have hj : Primrec (fun w : ℕ => (Nat.unpair (Nat.unpair w).1).1) :=
    Primrec.fst.comp (Primrec.unpair.comp hz)
  have hin : Primrec (fun w : ℕ => updIn (Nat.unpair w).1) := updIn_primrec.comp hz
  have hkey : Primrec (fun w : ℕ => updKey (Nat.unpair w).1) := updKey_primrec.comp hz
  have hpick : Computable (fun w : ℕ =>
      pickAt reader (updKey (Nat.unpair w).1) (Nat.unpair w).2) :=
    (pickAt_computable₂ reader).comp hkey.to_comp hq.to_comp
  have hargs : Computable (fun w : ℕ =>
      (updIn (Nat.unpair w).1,
        pickAt reader (updKey (Nat.unpair w).1) (Nat.unpair w).2)) :=
    hin.to_comp.pair hpick
  have hact := pureAct_primrec.to_comp.comp hargs
  have hor := orient_primrec.to_comp.comp (hj.to_comp.pair hact)
  exact Primrec.encode.to_comp.comp hor

noncomputable def upd (reader c : Code)
    (hc : c.eval = candidateSearchNat reader) (z : ℕ) : ℕ :=
  updOut reader (Nat.pair z (selectionIndex reader c hc (updKey z)))

theorem upd_totIn (reader c : Code)
    (hc : c.eval = candidateSearchNat reader) : TotIn {ordinaryKPF} (upd reader c hc) := by
  have hkey : TotIn {ordinaryKPF} updKey := computable_totIn updKey_primrec.to_comp
  have hsel : TotIn {ordinaryKPF} (fun z => selectionIndex reader c hc (updKey z)) :=
    totIn_comp (selectionIndex_totIn reader c hc) hkey
  have hpair : TotIn {ordinaryKPF}
      (fun z => Nat.pair z (selectionIndex reader c hc (updKey z))) :=
    totIn_pair (computable_totIn Primrec.id.to_comp) hsel
  have hout : TotIn {ordinaryKPF} (updOut reader) :=
    computable_totIn (updOut_computable reader)
  have hcomp : TotIn {ordinaryKPF}
      (fun z => updOut reader (Nat.pair z (selectionIndex reader c hc (updKey z)))) :=
    totIn_comp hout hpair
  exact hcomp

-- Section 4c: Key equality

theorem upd_spec (reader : Code)
    (hreader : reader.eval = fun z => (readOpt z : Part ℕ)) (c : Code)
    (hc : c.eval = candidateSearchNat reader) (j : ℕ) (z : KleenePost.State) :
    upd reader c hc (Nat.pair j (Encodable.encode z)) =
      Encodable.encode (KleenePost.step (effectiveSelector reader hreader c hc) j z) := by
  have hin : updIn (Nat.pair j (Encodable.encode z)) = orient j z := by
    simp [updIn, Nat.unpair_pair, decState_encode]
  have hkey : updKey (Nat.pair j (Encodable.encode z)) =
      Encodable.encode (j / 2, (orient j z).1,
        KleenePost.fresh (orient j z).1 (orient j z).2) := by
    simp [updKey, hin, Nat.unpair_pair]
  have hpick : pickAt reader (updKey (Nat.pair j (Encodable.encode z)))
        (selectionIndex reader c hc (updKey (Nat.pair j (Encodable.encode z)))) =
      (effectiveSelector reader hreader c hc).pick (j / 2) (orient j z).1
        (KleenePost.fresh (orient j z).1 (orient j z).2) := by
    rw [hkey]
    rfl
  have hact := pureAct_eq_act (effectiveSelector reader hreader c hc) (j / 2)
    (orient j z).1 (orient j z).2
  rw [step_eq_orient]
  unfold upd updOut
  simp only [Nat.unpair_pair]
  rw [hin, hpick]
  exact congrArg (fun w => Encodable.encode (orient j w)) hact

-- Iteration tracks the finite-extension stages and extracts their limit bits.

def updSeed : ℕ := Encodable.encode (([], []) : KleenePost.State)

theorem updTrack (reader : Code)
    (hreader : reader.eval = fun z => (readOpt z : Part ℕ)) (c : Code)
    (hc : c.eval = candidateSearchNat reader) (j : ℕ) :
    iterateNat updSeed (upd reader c hc) j =
      Encodable.encode (KleenePost.stage (effectiveSelector reader hreader c hc) j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterateNat, ih, upd_spec reader hreader c hc]
    rfl

def readOut (proj : KleenePost.State → KleenePost.Str) (z : ℕ) : ℕ :=
  bitNat ((proj (decState (Nat.unpair z).2)).getD (Nat.unpair z).1 false)

theorem bitNat_primrec : Primrec bitNat :=
  (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq
    (by intro b; cases b <;> rfl)

theorem readOut_primrec {proj : KleenePost.State → KleenePost.Str}
    (hp : Primrec proj) : Primrec (readOut proj) := by
  have hlist := hp.comp (decState_primrec.comp (Primrec.snd.comp Primrec.unpair))
  have hget := (Primrec.list_getD false).comp hlist (Primrec.fst.comp Primrec.unpair)
  exact bitNat_primrec.comp hget

theorem readOut_bound (reader : Code)
    (hreader : reader.eval = fun z => (readOpt z : Part ℕ)) (c : Code)
    (hc : c.eval = candidateSearchNat reader) {proj : KleenePost.State → KleenePost.Str}
    (hp : Primrec proj) :
    TuringReducible (chi (fun k =>
      (proj (KleenePost.stage (effectiveSelector reader hreader c hc) (k + 1))).getD k false))
      ordinaryKPF := by
  let track := iterateNat updSeed (upd reader c hc)
  have ht : TotIn {ordinaryKPF} track :=
    iterate_totIn updSeed (upd_totIn reader c hc)
  have hs : TotIn {ordinaryKPF} (fun k => track (k + 1)) :=
    totIn_comp ht (computable_totIn Primrec.succ.to_comp)
  have h := totIn_comp (computable_totIn (readOut_primrec hp).to_comp)
    (totIn_pair (computable_totIn Primrec.id.to_comp) hs)
  apply RecursiveIn.iff_nat.mpr
  apply Nat.RecursiveIn.of_eq h
  intro k
  change Part.some (readOut proj (Nat.pair k (track (k + 1)))) = _
  simp only [readOut, Nat.unpair_pair, track, updTrack reader hreader c hc,
    decState_encode, chi]

-- Section 4e: Assembly

/-- Two sets below the halting set have incomparable Turing degrees. -/
theorem kleene_post : ∃ A B : ℕ → Bool,
    TuringReducible (chi A) ordinaryKPF ∧
    TuringReducible (chi B) ordinaryKPF ∧
    ¬ TuringReducible (chi A) (chi B) ∧
    ¬ TuringReducible (chi B) (chi A) := by
  obtain ⟨reader, hreader⟩ := reader_exists
  obtain ⟨c, hc⟩ := candidateSearch_code_exists reader
  let S := effectiveSelector reader hreader c hc
  obtain ⟨hAB, hBA⟩ := mathlib_nonreductions S
  exact ⟨KleenePost.left S, KleenePost.right S,
    readOut_bound reader hreader c hc (proj := Prod.fst) Primrec.fst,
    readOut_bound reader hreader c hc (proj := Prod.snd) Primrec.snd, hAB, hBA⟩


end KPComplete

