import RecTheBasics.Part1_Friedberg

/-! # Part II. The Kleene-Post theorem -/

/-! ## Part II: Kleene-Post incomparability
Oracle-program semantics and finite use support an abstract finite-extension
construction, which is then made computable in the halting set.
-/

namespace KPComplete

open Nat.Partrec
open Nat.Partrec.Code

abbrev PF := ℕ → Part ℕ

def query : Code := .rfind' .zero

/-- Convert a Boolean truth value to its numeric characteristic value. -/
def bitNat (b : Bool) : ℕ := if b then 1 else 0

/-- The total 0/1 characteristic function of a Boolean set. -/
def chi (X : ℕ → Bool) : PF := fun n => Part.some (bitNat (X n))

def shifted (F : PF) (z : ℕ) : Part ℕ :=
  let (a,m) := Nat.unpair z
  (Nat.rfind fun k =>
    (fun v => decide (v = 0)) <$> F (Nat.pair a (m + k))).map (fun k => m + k)

def oeval (Q : PF) : Code → PF
  | .zero => fun _ => Part.some 0
  | .succ => fun x => Part.some (x + 1)
  | .left => fun x => Part.some (Nat.unpair x).1
  | .right => fun x => Part.some (Nat.unpair x).2
  | .pair f g => fun x => do
      let u ← oeval Q f x
      let v ← oeval Q g x
      pure (Nat.pair u v)
  | .comp f g => fun x => (oeval Q g x).bind (oeval Q f)
  | .prec f g => fun z =>
      let (a,n) := Nat.unpair z
      Nat.rec (oeval Q f a)
        (fun i r => r.bind (fun v => oeval Q g (Nat.pair a (Nat.pair i v)))) n
  | .rfind' f =>
      if f.encodeCode = 0 then Q else shifted (oeval Q f)

def mu (f : Code) : Code :=
  Code.comp (Code.rfind' (Code.comp Code.id f)) (Code.pair Code.id Code.zero)

theorem oeval_id (Q : PF) (x : ℕ) :
    oeval Q .id x = Part.some x := by
  simp [oeval, Nat.Partrec.Code.id]

theorem oeval_query (Q : PF) :
    oeval Q query = Q := by
  funext x
  simp [oeval, query, encodeCode]

theorem mu_not_query (f : Code) :
    (Code.comp Code.id f).encodeCode ≠ 0 := by
  simp [encodeCode]

theorem oeval_comp_id (Q : PF) (f : Code) :
    oeval Q (Code.comp Code.id f) = oeval Q f := by
  funext x
  simp [oeval]
  have hid : oeval Q Code.id = fun y => Part.some y :=
    funext (oeval_id Q)
  rw [hid]
  exact Part.bind_some_right _

theorem oeval_pair_id_zero (Q : PF) (a : ℕ) :
    oeval Q (Code.pair Code.id Code.zero) a =
      Part.some (Nat.pair a 0) := by
  simp [oeval]
  have hid : oeval Q Code.id = fun y => Part.some y :=
    funext (oeval_id Q)
  rw [hid]
  simp

theorem shifted_zero (F : PF) (a : ℕ) :
    shifted F (Nat.pair a 0) =
      Nat.rfind (fun n =>
        (fun v => decide (v = 0)) <$>
          F (Nat.pair a n)) := by
  simp only [shifted, Nat.unpair_pair, Nat.zero_add]
  rw [Part.map_id' (fun _ => rfl)]

theorem oeval_mu_to_shifted (Q : PF) (f : Code) (a : ℕ) :
    oeval Q (mu f) a = shifted (oeval Q f) (Nat.pair a 0) := by
  change (oeval Q (Code.pair Code.id Code.zero) a).bind
    (oeval Q (Code.rfind' (Code.comp Code.id f))) = _
  rw [oeval_pair_id_zero]
  rw [Part.bind_some]
  simp only [oeval, mu_not_query, ite_false]
  have hcomp : (fun x => (oeval Q f x).bind (oeval Q Code.id)) = oeval Q f := by
    funext x
    exact congrFun (oeval_comp_id Q f) x
  rw [hcomp]

theorem oeval_mu (Q : PF) (f : Code) (a : ℕ) :
    oeval Q (mu f) a =
      Nat.rfind (fun n =>
        (fun v => decide (v = 0)) <$>
          oeval Q f (Nat.pair a n)) :=
  (oeval_mu_to_shifted Q f a).trans (shifted_zero (oeval Q f) a)

theorem pair_part (u v : Part ℕ) :
    (u.bind fun a => v.bind fun b => Part.some (Nat.pair a b)) =
      Nat.pair <$> u <*> v := by
  simp [Seq.seq, Part.bind_some_eq_map]

def pprec (f g : PF) (z : ℕ) : Part ℕ :=
  match Nat.unpair z with
  | (a,n) => Nat.rec (motive := fun _ => Part ℕ) (f a)
      (fun i r => r.bind (fun v => g (Nat.pair a (Nat.pair i v)))) n

theorem oeval_prec (Q : PF) (c d : Code) :
    oeval Q (Code.prec c d) = pprec (oeval Q c) (oeval Q d) := by
  funext z
  rfl

theorem coverage_aux (Q : PF) (O : Set PF)
    (hO : ∀ g ∈ O, ∃ c : Code, oeval Q c = g)
    {g : PF} (hg : Nat.RecursiveIn O g) : ∃ c : Code, oeval Q c = g := by
  induction hg with
  | zero => exact ⟨Code.zero, rfl⟩
  | succ => exact ⟨Code.succ, rfl⟩
  | left => exact ⟨Code.left, rfl⟩
  | right => exact ⟨Code.right, rfl⟩
  | oracle o ho => exact hO o ho
  | pair hf hh ihf ihh =>
      obtain ⟨c, hc⟩ := ihf
      obtain ⟨d, hd⟩ := ihh
      refine ⟨Code.pair c d, ?_⟩
      funext x
      change ((oeval Q c x).bind fun u =>
        (oeval Q d x).bind fun v => Part.some (Nat.pair u v)) = _
      exact (pair_part _ _).trans (by rw [hc, hd])
  | comp hf hh ihf ihh =>
      obtain ⟨c, hc⟩ := ihf
      obtain ⟨d, hd⟩ := ihh
      refine ⟨Code.comp c d, ?_⟩
      funext x
      change (oeval Q d x).bind (oeval Q c) = _
      rw [hc, hd]
      rfl
  | prec hf hh ihf ihh =>
      obtain ⟨c, hc⟩ := ihf
      obtain ⟨d, hd⟩ := ihh
      refine ⟨Code.prec c d, ?_⟩
      rw [oeval_prec, hc, hd]
      funext z
      rcases h : Nat.unpair z with ⟨a,n⟩
      simp [pprec, h]
  | rfind hf ihf =>
      obtain ⟨c, hc⟩ := ihf
      refine ⟨mu c, ?_⟩
      funext a
      rw [oeval_mu, hc]

theorem coverage (Q : PF) {g : PF}
    (hg : Nat.RecursiveIn ({Q} : Set PF) g) : ∃ c : Code, oeval Q c = g := by
  refine coverage_aux Q {Q} ?_ hg
  intro o ho
  exact ⟨query, (oeval_query Q).trans (Set.mem_singleton_iff.mp ho).symm⟩

theorem code_roundtrip (c : Code) :
    Code.ofNatCode (Encodable.encode c) = c := by
  rw [← Code.ofNatCode_eq, Denumerable.ofNat_encode]

def plug (q : Code) : Code → Code
  | .zero => .zero
  | .succ => .succ
  | .left => .left
  | .right => .right
  | .pair f g => .pair (plug q f) (plug q g)
  | .comp f g => .comp (plug q f) (plug q g)
  | .prec f g => .prec (plug q f) (plug q g)
  | .rfind' f => if f.encodeCode = 0 then q else .rfind' (plug q f)

theorem eval_plug (q c : Code) : (plug q c).eval = oeval q.eval c := by
  induction c with
  | zero => rfl
  | succ => rfl
  | left => rfl
  | right => rfl
  | pair c d hc hd =>
      funext x
      simp only [plug, Code.eval, oeval, hc, hd]
      exact (pair_part _ _).symm
  | comp c d hc hd =>
      funext x
      simp only [plug, Code.eval, oeval, hc, hd]
      rfl
  | prec c d hc hd =>
      funext z
      simp only [plug, Code.eval, oeval, hc, hd]
      rfl
  | rfind' c hc =>
      funext z
      by_cases h : c.encodeCode = 0
      · simp [plug, oeval, h]
      · simp only [plug, oeval, h, ite_false, Code.eval, hc]
        cases hz : Nat.unpair z with
        | mk a m =>
            simp [shifted, hz, h, Nat.add_comm]

/-- The diagonal halting set: program `n` halts on input `n`. -/
def ordinaryK (n : ℕ) : Prop :=
  ((Code.ofNatCode n).eval n).Dom

def haltIndex (c : Code) (a : ℕ) : ℕ :=
  Encodable.encode (Code.comp c (Code.const a))

theorem primrec_haltIndex (c : Code) : Primrec (haltIndex c) := by
  exact Primrec.encode.comp
    (Code.primrec₂_comp.comp (Primrec.const c) Code.primrec_const)

def SameBelow (Q R : PF) (u : ℕ) : Prop :=
  ∀ i, i < u → ∀ v, v ∈ Q i → v ∈ R i

theorem below_mono {Q R : PF} {u w : ℕ}
    (h : u ≤ w) (hR : SameBelow Q R w) : SameBelow Q R u :=
  fun i hi v hv => hR i (lt_of_lt_of_le hi h) v hv

def Supports {α : Type} (F : PF → Part α) : Prop :=
  ∀ Q v, v ∈ F Q → ∃ u, ∀ R, SameBelow Q R u → v ∈ F R

theorem support_const {α : Type} (a : Part α) :
    Supports (fun _ => a) :=
  fun _ _ h => ⟨0, fun _ _ => h⟩

theorem support_query (x : ℕ) : Supports (fun Q => Q x) :=
  fun _ v hv => ⟨x+1, fun _ h => h x (Nat.lt_succ_self x) v hv⟩

theorem support_bind {α β : Type} {F : PF → Part α}
    {G : α → PF → Part β} (hF : Supports F) (hG : ∀ a, Supports (G a)) :
    Supports (fun Q => (F Q).bind (fun a => G a Q)) := by
  intro Q v hv
  obtain ⟨a, ha, hav⟩ := (Part.mem_bind_iff).mp hv
  obtain ⟨u, hu⟩ := hF Q a ha
  obtain ⟨w, hw⟩ := hG a Q v hav
  refine ⟨max u w, fun R h => (Part.mem_bind_iff).mpr ⟨a, ?_, ?_⟩⟩
  · exact hu R (below_mono (Nat.le_max_left u w) h)
  · exact hw R (below_mono (Nat.le_max_right u w) h)

theorem support_map {α β : Type} {F : PF → Part α}
    (hF : Supports F) (g : α → β) : Supports (fun Q => (F Q).map g) := by
  intro Q v hv
  obtain ⟨a, ha, heq⟩ := (Part.mem_map_iff g).mp hv
  obtain ⟨u, hu⟩ := hF Q a ha
  exact ⟨u, fun R h => (Part.mem_map_iff g).mpr ⟨a, hu R h, heq⟩⟩

theorem support_search {P : ℕ → PF → Part Bool}
    (hP : ∀ i, Supports (P i)) : Supports (fun Q => Nat.rfind (fun i => P i Q)) := by
  intro Q k hk
  obtain ⟨hyes, hno⟩ := Nat.mem_rfind.mp hk
  obtain ⟨a, ha⟩ := hP k Q true hyes
  have combine : ∀ j, j ≤ k → ∃ b, ∀ R, SameBelow Q R b →
      ∀ i, i < j → false ∈ P i R := by
    intro j
    induction j with
    | zero =>
        intro _
        exact ⟨0, by intro R h i hi; omega⟩
    | succ j ih =>
        intro hj
        obtain ⟨b, hb⟩ := ih (by omega)
        obtain ⟨c, hc⟩ := hP j Q false (hno (by omega : j < k))
        refine ⟨max b c, fun R h i hi => ?_⟩
        by_cases hij : i < j
        · exact hb R (below_mono (Nat.le_max_left b c) h) i hij
        · have e : i = j := by omega
          subst i
          exact hc R (below_mono (Nat.le_max_right b c) h)
  obtain ⟨b,hb⟩ := combine k le_rfl
  refine ⟨max a b, fun R h =>
    Nat.mem_rfind.mpr
      ⟨ha R (below_mono (Nat.le_max_left a b) h),
        fun {i} hi => hb R (below_mono (Nat.le_max_right a b) h) i hi⟩⟩

def runPrec (F G : ℕ → PF → Part ℕ) (a n : ℕ) (Q : PF) : Part ℕ :=
  Nat.rec (motive := fun _ => Part ℕ) (F a Q)
    (fun i r => r.bind (fun v => G (Nat.pair a (Nat.pair i v)) Q)) n

theorem support_prec (F G : ℕ → PF → Part ℕ)
    (hF : ∀ a, Supports (F a)) (hG : ∀ a, Supports (G a)) (a n : ℕ) :
    Supports (runPrec F G a n) := by
  induction n with
  | zero => exact hF a
  | succ n ih =>
      change Supports (fun Q => (runPrec F G a n Q).bind
        (fun v => G (Nat.pair a (Nat.pair n v)) Q))
      exact support_bind ih (fun v => hG (Nat.pair a (Nat.pair n v)))

theorem support_shifted (F : ℕ → PF → Part ℕ)
    (hF : ∀ x, Supports (F x)) (x : ℕ) :
    Supports (fun Q => shifted (fun i => F i Q) x) := by
  rcases h : Nat.unpair x with ⟨a,m⟩
  let P (k : ℕ) (Q : PF) : Part Bool :=
    (fun v => decide (v = 0)) <$> F (Nat.pair a (m+k)) Q
  have hP : ∀ k, Supports (P k) :=
    fun k => support_map (hF (Nat.pair a (m+k))) (fun v => decide (v = 0))
  have hS : Supports (fun Q => (Nat.rfind (fun k => P k Q)).map (fun k => m+k)) :=
    support_map (support_search hP) (fun k => m+k)
  simpa only [shifted, h, P] using hS

-- Finite use: every terminating oracle computation has a finite supporting prefix.
theorem support_eval (c : Code) (x : ℕ) :
    Supports (fun Q => oeval Q c x) := by
  induction c generalizing x with
  | zero => exact support_const _
  | succ => exact support_const _
  | left => exact support_const _
  | right => exact support_const _
  | pair c d hc hd =>
      change Supports (fun Q => (oeval Q c x).bind fun u =>
        (oeval Q d x).bind fun v => Part.some (Nat.pair u v))
      exact support_bind (hc x) (fun u => support_bind (hd x) (fun v => support_const _))
  | comp c d hc hd =>
      change Supports (fun Q => (oeval Q d x).bind fun v => oeval Q c v)
      exact support_bind (hd x) hc
  | prec c d hc hd =>
      cases h : Nat.unpair x with
      | mk a n =>
          simp only [oeval, h]
          have hp := support_prec
            (fun i Q => oeval Q c i) (fun i Q => oeval Q d i) hc hd a n
          change Supports (runPrec
            (fun i Q => oeval Q c i)
            (fun i Q => oeval Q d i) a n)
          exact hp
  | rfind' c hc =>
      by_cases h : c.encodeCode = 0
      · simpa only [oeval, h, ite_true] using support_query x
      · simpa only [oeval, h, ite_false] using
          support_shifted (fun i Q => oeval Q c i) hc x

def bitLookup (p : List Bool) (x : ℕ) : Option ℕ :=
  (p[x]?).map bitNat

def finOracle (p : List Bool) : PF :=
  fun x => (bitLookup p x : Part ℕ)

theorem finiteOracle_inclusion {p : List Bool} {X : ℕ → Bool}
    (hp : ∀ i, i < p.length → p[i]? = some (X i)) :
    ∀ i v, v ∈ finOracle p i → v ∈ chi X i := by
  intro i v hv
  unfold finOracle bitLookup chi at *
  cases hlookup : p[i]? with
  | none =>
      simp [hlookup] at hv
  | some b =>
      have hil : i < p.length := by
        by_contra hnot
        have hnone : p[i]? = (none : Option Bool) :=
          List.getElem?_eq_none (by omega)
        rw [hlookup] at hnone
        contradiction
      have hlook : p[i]? = some (X i) := hp i hil
      rw [hlook] at hv
      change v ∈ (Option.some (bitNat (X i)) : Part ℕ) at hv
      simpa only [Part.mem_some_iff] using Part.mem_some_iff.mp hv

theorem range_lookup (X : ℕ → Bool) {bound i : ℕ} (hi : i < bound) :
    ((List.range bound).map X)[i]? = some (X i) := by
  simp [hi]

theorem range_finOracle_eq (X : ℕ → Bool) {bound i : ℕ}
    (hi : i < bound) :
    finOracle ((List.range bound).map X) i = chi X i := by
  unfold finOracle bitLookup chi
  rw [range_lookup X hi]
  rfl



end KPComplete

