import Mathlib


/-! # Part I. Friedberg's enumeration theorem -/

/-! ## Part I: Friedberg enumeration
Stage approximations support a uniformly computable construction whose limit sets
enumerate all computably enumerable sets exactly once.
-/

namespace Friedberg

open Nat.Partrec

/-- `W e` is the `e`-th c.e. set: the domain of the `e`-th partial recursive function. -/
def W (e : ℕ) : Set ℕ :=
  {x | ((Code.ofNatCode e).eval x).Dom}

/-- Stage-`s` approximation `W_{e,s}`, a finite subset of `[0, s)`. -/
noncomputable def Ws (e s : ℕ) : Finset ℕ :=
  (Finset.range s).filter fun x => ((Code.evaln s (Code.ofNatCode e) x).isSome)

/-! ## P0. Interface with Mathlib -/

theorem Ws_subset_range (e s : ℕ) : Ws e s ⊆ Finset.range s := by
  exact Finset.filter_subset _ _

theorem Ws_mono (e s : ℕ) : Ws e s ⊆ Ws e (s + 1) := by
  intro x hx
  simp only [Ws, Finset.mem_filter, Finset.mem_range] at hx ⊢
  refine ⟨Nat.lt_succ_of_lt hx.1, ?_⟩
  rcases Option.isSome_iff_exists.mp hx.2 with ⟨y, hy⟩
  exact Option.isSome_iff_exists.mpr
    ⟨y, Code.evaln_mono (Nat.le_succ s) hy⟩

theorem mem_W_iff (e x : ℕ) : x ∈ W e ↔ ∃ s, x ∈ Ws e s := by
  constructor
  · intro hx
    change ((Code.ofNatCode e).eval x).Dom at hx
    rw [Part.dom_iff_mem] at hx
    rcases hx with ⟨y, hy⟩
    rw [Code.evaln_complete] at hy
    rcases hy with ⟨s, hs⟩
    let t := max (s + 1) (x + 1)
    refine ⟨t, ?_⟩
    simp only [Ws, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.lt_of_succ_le (Nat.le_max_right (s + 1) (x + 1)), ?_⟩
    exact Option.isSome_iff_exists.mpr
      ⟨y, Code.evaln_mono (Nat.le_trans (Nat.le_succ s) (Nat.le_max_left _ _)) hs⟩
  · rintro ⟨s, hx⟩
    simp only [Ws, Finset.mem_filter] at hx
    rcases Option.isSome_iff_exists.mp hx.2 with ⟨y, hy⟩
    change ((Code.ofNatCode e).eval x).Dom
    rw [Part.dom_iff_mem]
    exact ⟨y, Code.evaln_sound hy⟩

/-- Every `W e` is c.e. in Mathlib's sense. -/
theorem W_REPred (e : ℕ) : REPred fun x => x ∈ W e := by
  have hpart : Partrec fun x : ℕ => (Code.ofNatCode e).eval x :=
    Code.eval_part.comp (Computable.const (Code.ofNatCode e)) Computable.id
  exact (Partrec.dom_re hpart).of_eq fun x => Iff.rfl

/-- Bridge: every c.e. predicate is some `W e`. -/
theorem REPred_exists_W {p : ℕ → Prop} (hp : REPred p) :
    ∃ e, ∀ x, x ∈ W e ↔ p x := by
  have hg : Partrec fun a : ℕ =>
      (Part.assert (p a) fun _ => Part.some ()).map (fun _ => (0 : ℕ)) :=
    Partrec.map hp (Computable.const 0).to₂
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hg)
  refine ⟨Encodable.encode c, fun x => ?_⟩
  have hcode : Code.ofNatCode (Encodable.encode c) = c := by
    rw [← Code.ofNatCode_eq]
    exact Denumerable.ofNat_encode c
  show ((Code.ofNatCode (Encodable.encode c)).eval x).Dom ↔ p x
  rw [hcode, hc]
  simp [Part.assert]

/-! ## The statement -/

/-- A family of sets is uniformly c.e. if the set of pairs `(i, x)` with `x ∈ V i` is c.e. -/
def UniformlyCE (V : ℕ → Set ℕ) : Prop :=
  REPred fun p : ℕ => (Nat.unpair p).2 ∈ V (Nat.unpair p).1

/-! ## Reduction to a stage-by-stage construction (P3 side)

A stage function `V i s` (the finite set `V_{i,s}`), increasing in `s`, with computable
membership, has c.e. limit sets, uniformly.
-/

/-- Membership in the stage function is a computable predicate. -/
def StageComputable (V : ℕ → ℕ → Finset ℕ) : Prop :=
  ComputablePred fun p : ℕ × ℕ × ℕ => p.2.2 ∈ V p.1 p.2.1

theorem uniformlyCE_of_stages (V : ℕ → ℕ → Finset ℕ)
    (_hmono : ∀ i s, V i s ⊆ V i (s + 1)) (hcomp : StageComputable V) :
    UniformlyCE fun i => {x | ∃ s, x ∈ V i s} := by
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.mp hcomp
  let p : ℕ → ℕ →. Bool :=
    fun a s => Part.some (f ((Nat.unpair a).1, s, (Nat.unpair a).2))
  let g : ℕ → Part ℕ :=
    fun a => Nat.rfind (p a)
  have hp : Partrec₂ fun a s =>
      (Part.some (f ((Nat.unpair a).1, s, (Nat.unpair a).2)) : Part Bool) := by
    have hfst : Computable fun z : ℕ × ℕ =>
        (Nat.unpair z.1).1 := by
      exact Computable.fst.comp (Computable.unpair.comp Computable.fst)
    have hsnd : Computable fun z : ℕ × ℕ =>
        z.2 := Computable.snd
    have hx : Computable fun z : ℕ × ℕ =>
        (Nat.unpair z.1).2 := by
      exact Computable.snd.comp (Computable.unpair.comp Computable.fst)
    have htriple : Computable fun z : ℕ × ℕ =>
        ((Nat.unpair z.1).1, z.2, (Nat.unpair z.1).2) := by
      exact hfst.pair (hsnd.pair hx)
    exact (hf.comp htriple).to₂
  have hg : Partrec g := by
    exact Partrec.rfind hp
  have hdom : ∀ a,
      (g a).Dom ↔ (Nat.unpair a).2 ∈
        {x | ∃ s, x ∈ V (Nat.unpair a).1 s} := by
    intro a
    unfold g
    rw [Nat.rfind_dom']
    constructor
    · rintro ⟨s, hs, -⟩
      unfold p at hs
      simp only [Part.mem_some_iff] at hs
      have hm := congrFun hfeq
        ((Nat.unpair a).1, s, (Nat.unpair a).2)
      exact ⟨s, hm.mpr hs.symm⟩
    · rintro ⟨s, hs⟩
      refine ⟨s, ?_, ?_⟩
      · unfold p
        simp only [Part.mem_some_iff]
        have hm := congrFun hfeq
          ((Nat.unpair a).1, s, (Nat.unpair a).2)
        exact (hm.mp hs).symm
      · intro m hm
        unfold p
        trivial
  exact (Partrec.dom_re hg).of_eq hdom

/-! ## Construction: states and one stage
Entries represent active guesses or finite garbage sets. Each step retires
incorrect guesses and assigns successors fresh slots.
-/

inductive Info
  | reserved : Info
  | active (e t : ℕ) : Info
  | garbage (n : ℕ) : Info

structure State where
  c : ℕ
  l : List Info

def State.init : State := ⟨0, [Info.reserved]⟩

noncomputable def Info.set (s : ℕ) : Info → Finset ℕ
  | .reserved => ∅
  | .active e _ => Ws e s
  | .garbage n => Finset.range n

def killed (s : ℕ) (l : List Info) (i : ℕ) : Prop :=
  match l[i]? with
  | some (Info.active e t) =>
      (∃ e', e' < e ∧ (Ws e' (s + 1)).filter (· < t) = (Ws e (s + 1)).filter (· < t)) ∨
      (∃ (j n : ℕ), l[j]? = some (Info.garbage n) ∧
        (Finset.range n).filter (· < t) = (Ws e (s + 1)).filter (· < t))
  | _ => False

open Classical in
noncomputable def killStep (base s : ℕ) (l : List Info) : List Info :=
  (List.range l.length).map fun i =>
    if killed s l i then Info.garbage (base + i) else l.getD i Info.reserved

open Classical in
noncomputable def heirSlots (base s : ℕ) (l : List Info) : List Info :=
  (List.range l.length).map fun j =>
    if killed s l j then
      match l[j]? with
      | some (Info.active e _) => Info.active e (base + j)
      | _ => Info.garbage (base + l.length + j)
    else Info.garbage (base + l.length + j)

open Classical in
noncomputable def startIdx (s : ℕ) (l : List Info) : Option ℕ :=
  (List.range (s + 1)).find? fun e =>
    decide ((Ws e (s + 1)).Nonempty ∧ ¬ ∃ (i t : ℕ), l[i]? = some (Info.active e t))

open Classical in
noncomputable def State.step (s : ℕ) (σ : State) : State :=
  let base := max σ.c (s + 2)
  let n := σ.l.length
  let l1 := killStep base s σ.l ++ heirSlots base s σ.l
  let slot : Info :=
    match startIdx s l1 with
    | some e => Info.active e (base + 2 * n)
    | Option.none => Info.garbage (base + 2 * n)
  { c := base + 2 * n + 1
    l := l1 ++ [slot] }

noncomputable def State.run : ℕ → State
  | 0 => State.init
  | s + 1 => (State.run s).step s

noncomputable def Vst (i s : ℕ) : Finset ℕ :=
  match (State.run s).l[i]? with
  | some st => st.set s
  | Option.none => ∅

theorem not_killed_of_not_active {s : ℕ} {l : List Info} {i : ℕ}
    (h : ∀ e t, l[i]? ≠ some (Info.active e t)) : ¬ killed s l i := by
  intro hk
  unfold killed at hk
  split at hk
  · rename_i e t heq
    exact (h e t heq).elim
  · exact hk

theorem step_length_le (s : ℕ) (σ : State) : σ.l.length ≤ (σ.step s).l.length := by
  have hlen : (killStep (max σ.c (s + 2)) s σ.l).length = σ.l.length := by
    simp [killStep]
  simp only [State.step, List.length_append]
  rw [hlen]
  omega

theorem step_getElem_killed {s : ℕ} {σ : State} {i : ℕ} (hi : i < σ.l.length)
    (h : killed s σ.l i) :
    (σ.step s).l[i]? = some (Info.garbage (max σ.c (s + 2) + i)) := by
  simp only [State.step]
  simp only [List.append_assoc]
  rw [List.getElem?_append_left (by simpa [killStep] using hi)]
  simp [killStep, hi, h]

theorem step_getElem_not_killed {s : ℕ} {σ : State} {i : ℕ} (hi : i < σ.l.length)
    (h : ¬ killed s σ.l i) :
    (σ.step s).l[i]? = σ.l[i]? := by
  simp only [State.step]
  simp only [List.append_assoc]
  rw [List.getElem?_append_left (by simpa [killStep] using hi)]
  simp [killStep, hi, h]

theorem Vst_mono (i s : ℕ) : Vst i s ⊆ Vst i (s + 1) := by
  classical
  let σ := State.run s
  change (match σ.l[i]? with
    | some st => st.set s
    | Option.none => ∅) ⊆
    (match (σ.step s).l[i]? with
    | some st => st.set (s + 1)
    | Option.none => ∅)
  have index_lt {x : Info} (hx : σ.l[i]? = some x) : i < σ.l.length := by
    by_contra hnot
    have hnone := List.getElem?_eq_none (Nat.le_of_not_gt hnot)
    rw [hx] at hnone
    cases hnone
  cases hget : σ.l[i]? with
  | none => simp
  | some st =>
    cases st with
    | reserved => simp [Info.set]
    | active e t =>
      have hi := index_lt hget
      by_cases hk : killed s σ.l i
      · rw [step_getElem_killed hi hk]
        simp only [Info.set]
        have hbase : s ≤ max σ.c (s + 2) :=
          le_trans (Nat.le_add_right s 2) (Nat.le_max_right _ _)
        exact Finset.Subset.trans (Ws_subset_range e s)
          (Finset.range_mono (by omega))
      · rw [step_getElem_not_killed hi hk]
        simpa [Info.set, hget] using Ws_mono e s
    | garbage n =>
      have hi := index_lt hget
      have hnot : ¬ killed s σ.l i :=
        not_killed_of_not_active (s := s) (l := σ.l) (i := i) (by
          intro e t he
          rw [hget] at he
          cases he)
      rw [step_getElem_not_killed hi hnot]
      simp [Info.set, hget]

theorem step_length (s : ℕ) (σ : State) :
    (σ.step s).l.length = 2 * σ.l.length + 1 := by
  have hkill : (killStep (max σ.c (s + 2)) s σ.l).length = σ.l.length := by
    simp [killStep]
  have hheir : (heirSlots (max σ.c (s + 2)) s σ.l).length = σ.l.length := by
    simp [heirSlots]
  simp only [State.step, List.length_append, List.length_cons, List.length_nil]
  rw [hkill, hheir]
  omega

theorem step_c (s : ℕ) (σ : State) :
    (σ.step s).c = max σ.c (s + 2) + 2 * σ.l.length + 1 := by
  rfl

theorem step_entry_heir_active {s : ℕ} {σ : State} {j e t : ℕ}
    (hj : j < σ.l.length) (hk : killed s σ.l j)
    (h : σ.l[j]? = some (Info.active e t)) :
    (σ.step s).l[σ.l.length + j]? = some (Info.active e (max σ.c (s + 2) + j)) := by
  have hkill : (killStep (max σ.c (s + 2)) s σ.l).length = σ.l.length := by
    simp [killStep]
  have hheir : (heirSlots (max σ.c (s + 2)) s σ.l).length = σ.l.length := by
    simp [heirSlots]
  have hval : σ.l[j] = Info.active e t := by
    rw [List.getElem?_eq_getElem hj] at h
    exact Option.some.inj h
  simp only [State.step]
  rw [List.getElem?_append_left (by simp only [List.length_append, hkill, hheir]; omega)]
  rw [List.getElem?_append_right (by rw [hkill]; omega)]
  simp [heirSlots, hkill, hj, hk, hval]

theorem step_entry_heir_garbage {s : ℕ} {σ : State} {j : ℕ}
    (hj : j < σ.l.length)
    (h : ¬ (killed s σ.l j ∧ ∃ e t, σ.l[j]? = some (Info.active e t))) :
    (σ.step s).l[σ.l.length + j]? =
      some (Info.garbage (max σ.c (s + 2) + σ.l.length + j)) := by
  have hkill : (killStep (max σ.c (s + 2)) s σ.l).length = σ.l.length := by
    simp [killStep]
  have hheir : (heirSlots (max σ.c (s + 2)) s σ.l).length = σ.l.length := by
    simp [heirSlots]
  simp only [State.step]
  rw [List.getElem?_append_left (by simp only [List.length_append, hkill, hheir]; omega)]
  rw [List.getElem?_append_right (by rw [hkill]; omega)]
  simp only [hkill, Nat.add_sub_cancel_left]
  by_cases hk : killed s σ.l j
  · have hnotActive : ∀ e t, σ.l[j] ≠ Info.active e t := by
      intro e t hval
      have hget : σ.l[j]? = some (Info.active e t) := by
        rw [List.getElem?_eq_getElem hj, hval]
      exact h ⟨hk, ⟨e, t, hget⟩⟩
    cases hval : σ.l[j] with
    | reserved => simp [heirSlots, hj, hk, hval]
    | active e t => exact (hnotActive e t hval).elim
    | garbage n => simp [heirSlots, hj, hk, hval]
  · simp [heirSlots, hj, hk]

section
local notation l "[" i "]?" => getElem? l (i : ℕ)

theorem step_entry_slot (s : ℕ) (σ : State) :
    ∃ info, (σ.step s).l[2 * σ.l.length]? = some info ∧
      ((∃ e, info = Info.active e (max σ.c (s + 2) + 2 * σ.l.length) ∧
          (Ws e (s + 1)).Nonempty ∧
          ∀ i t, (killStep (max σ.c (s + 2)) s σ.l ++
                  heirSlots (max σ.c (s + 2)) s σ.l)[i]? ≠ some (Info.active e t)) ∨
       info = Info.garbage (max σ.c (s + 2) + 2 * σ.l.length)) := by
  classical
  let base := max σ.c (s + 2)
  let n := σ.l.length
  let l1 := killStep base s σ.l ++ heirSlots base s σ.l
  have hlen : l1.length = 2 * n := by
    simp [l1, n, killStep, heirSlots]
    omega
  let slot : Info :=
    match startIdx s l1 with
    | some e => Info.active e (base + 2 * n)
    | Option.none => Info.garbage (base + 2 * n)
  have hread : (l1 ++ [slot])[l1.length]? = some slot := by
    rw [List.getElem?_append_right (by omega)]
    simp
  have hindex : (σ.step s).l[2 * σ.l.length]? = some slot := by
    simpa [State.step, base, n, l1, slot, hlen] using hread
  refine ⟨slot, hindex, ?_⟩
  cases hs : startIdx s l1 with
  | none =>
      exact Or.inr (by simp [slot, hs, base, n])
  | some e =>
      have hfind : List.find? (fun x : ℕ =>
          decide ((Ws x (s + 1)).Nonempty ∧
            ¬ ∃ (i t : ℕ), l1[i]? = some (Info.active x t)))
          (List.range (s + 1)) = some e := by
        simpa [startIdx] using hs
      have hpred := List.find?_some hfind
      have hstart := of_decide_eq_true hpred
      refine Or.inl ⟨e, ?_, hstart.1, ?_⟩
      · simp [slot, hs, base, n]
      · simpa [base, l1] using hstart.2
end

theorem step_entry_beyond {s : ℕ} {σ : State} {k : ℕ}
    (hk : 2 * σ.l.length < k) : (σ.step s).l[k]? = Option.none := by
  apply List.getElem?_eq_none
  rw [step_length]
  omega

theorem garbage_below_counter (s i n : ℕ)
    (h : (State.run s).l[i]? = some (Info.garbage n)) :
    n < (State.run s).c := by
  induction s generalizing i n with
  | zero =>
      cases i <;> simp [State.run, State.init] at h
  | succ s ih =>
      simp only [State.run] at h ⊢
      let σ := State.run s
      change (σ.step s).l[i]? = some (Info.garbage n) at h
      change n < (σ.step s).c
      let base := max σ.c (s + 2)
      have hcounter : (σ.step s).c = base + 2 * σ.l.length + 1 := by
        rw [step_c]
      have hbase : σ.c ≤ base := by
        simp [base]
      by_cases hi : i < σ.l.length
      · by_cases hk : killed s σ.l i
        · rw [step_getElem_killed hi hk] at h
          injection h with hinfo
          injection hinfo with hnum
          rw [hcounter, ← hnum, Nat.add_assoc]
          exact Nat.add_lt_add_left (by omega) base
        · have hold : σ.l[i]? = some (Info.garbage n) := by
            rw [step_getElem_not_killed hi hk] at h
            exact h
          have hprev := ih i n hold
          have hnew : σ.c < (σ.step s).c := by
            rw [hcounter, Nat.add_assoc]
            exact lt_of_le_of_lt hbase (by omega)
          exact lt_trans hprev hnew
      · by_cases hbig : 2 * σ.l.length < i
        · rw [step_entry_beyond hbig] at h
          cases h
        · by_cases hslot : i = 2 * σ.l.length
          · subst i
            obtain ⟨info, hslot, hinfo⟩ := step_entry_slot s σ
            have heq : info = Info.garbage n := Option.some.inj (hslot.symm.trans h)
            rcases hinfo with ⟨e, hactive, _, _⟩ | hgarbage
            · rw [heq] at hactive
              cases hactive
            · have hnum : n = base + 2 * σ.l.length := by
                have hnum' : Info.garbage n =
                    Info.garbage (base + 2 * σ.l.length) :=
                  heq.symm.trans (by simpa [base] using hgarbage)
                injection hnum' with hnum
              rw [hnum, hcounter]
              exact Nat.lt_succ_self _
          · have hsmall : i < 2 * σ.l.length := by omega
            let j := i - σ.l.length
            have hj : j < σ.l.length := by dsimp [j]; omega
            have hdecomp : i = σ.l.length + j := by dsimp [j]; omega
            rw [hdecomp] at h
            by_cases hactive : killed s σ.l j ∧
                ∃ e t, σ.l[j]? = some (Info.active e t)
            · obtain ⟨hk, ⟨e, t, hget⟩⟩ := hactive
              rw [step_entry_heir_active hj hk hget] at h
              cases h
            · rw [step_entry_heir_garbage hj hactive] at h
              have hnum : base + σ.l.length + j = n := by
                injection h with hinfo
                injection hinfo with hnum
              have hbound : σ.l.length + j < 2 * σ.l.length + 1 := by omega
              rw [hcounter, ← hnum, Nat.add_assoc]
              exact Nat.add_lt_add_left hbound base

theorem step_garbage_cases {s : ℕ} {σ : State} {k m : ℕ}
    (h : (σ.step s).l[k]? = some (Info.garbage m)) :
    (k < σ.l.length ∧ σ.l[k]? = some (Info.garbage m)) ∨
      m = max σ.c (s + 2) + k := by
  by_cases hk : k < σ.l.length
  · by_cases hkill : killed s σ.l k
    · rw [step_getElem_killed hk hkill] at h
      right
      injection h with hinfo
      injection hinfo with hm
      exact hm.symm
    · rw [step_getElem_not_killed hk hkill] at h
      exact Or.inl ⟨hk, h⟩
  · by_cases hbig : 2 * σ.l.length < k
    · rw [step_entry_beyond hbig] at h
      cases h
    · by_cases hslot : k = 2 * σ.l.length
      · subst k
        obtain ⟨info, hentry, hinfo⟩ := step_entry_slot s σ
        have hgarbage : info = Info.garbage m := Option.some.inj (hentry.symm.trans h)
        rcases hinfo with ⟨e, hactive, _, _⟩ | hslotGarbage
        · rw [hgarbage] at hactive
          cases hactive
        · right
          have heq : Info.garbage m =
              Info.garbage (max σ.c (s + 2) + 2 * σ.l.length) :=
            hgarbage.symm.trans hslotGarbage
          injection heq with hm
      · have hsmall : k < 2 * σ.l.length := by omega
        let j := k - σ.l.length
        have hj : j < σ.l.length := by dsimp [j]; omega
        have hdecomp : k = σ.l.length + j := by dsimp [j]; omega
        rw [hdecomp] at h
        by_cases hactive : killed s σ.l j ∧
            ∃ e t, σ.l[j]? = some (Info.active e t)
        · obtain ⟨hkill, ⟨e, t, hentry⟩⟩ := hactive
          rw [step_entry_heir_active hj hkill hentry] at h
          cases h
        · rw [step_entry_heir_garbage hj hactive] at h
          right
          injection h with hinfo
          injection hinfo with hm
          omega

theorem garbage_inj (s i j n m : ℕ)
    (hi : (State.run s).l[i]? = some (Info.garbage n))
    (hj : (State.run s).l[j]? = some (Info.garbage m))
    (hij : i ≠ j) : n ≠ m := by
  induction s generalizing i j n m with
  | zero =>
      cases i <;> simp [State.run, State.init] at hi
  | succ s ih =>
      simp only [State.run] at hi hj
      let σ := State.run s
      change (σ.step s).l[i]? = some (Info.garbage n) at hi
      change (σ.step s).l[j]? = some (Info.garbage m) at hj
      have hgi := step_garbage_cases hi
      have hgj := step_garbage_cases hj
      rcases hgi with ⟨hiOld, hOldI⟩ | hNewI
      · rcases hgj with ⟨hjOld, hOldJ⟩ | hNewJ
        · exact ih i j n m hOldI hOldJ hij
        · intro hnm
          have hlt : n < σ.c := by
            simpa [σ] using garbage_below_counter s i n hOldI
          have hbase : σ.c ≤ max σ.c (s + 2) := Nat.le_max_left _ _
          rw [hNewJ] at hnm
          omega
      · rcases hgj with ⟨hjOld, hOldJ⟩ | hNewJ
        · intro hnm
          have hlt : m < σ.c := by
            simpa [σ] using garbage_below_counter s j m hOldJ
          have hbase : σ.c ≤ max σ.c (s + 2) := Nat.le_max_left _ _
          rw [hNewI] at hnm
          omega
        · intro hnm
          rw [hNewI, hNewJ] at hnm
          exact hij (Nat.add_left_cancel hnm)

section
local notation l "[" i "]?" => getElem? l (i : ℕ)

/-! ## Part 0: new definitions -/

abbrev Act (s i e t : ℕ) : Prop := (State.run s).l[i]? = some (Info.active e t)

noncomputable def L1 (s : ℕ) (σ : State) : List Info :=
  killStep (max σ.c (s + 2)) s σ.l ++ heirSlots (max σ.c (s + 2)) s σ.l

def Lim (i : ℕ) : Set ℕ := {x | ∃ s, x ∈ Vst i s}

noncomputable def Vshift : ℕ → ℕ → Finset ℕ
  | 0, s => Finset.range s
  | i + 1, s => Vst i s

/-! ## Part A: stage invariants
Monotonicity and persistence control the evolution of entries and their sets.
The reserved and garbage cases provide stable reference points.
-/

theorem Ws_mono_le {e s s' : ℕ} (h : s ≤ s') : Ws e s ⊆ Ws e s' := by
  induction s' generalizing s with
  | zero =>
      have hs : s = 0 := by omega
      subst s
      exact Finset.Subset.rfl
  | succ s' ih =>
      by_cases hs : s ≤ s'
      · exact Finset.Subset.trans (ih hs) (Ws_mono e s')
      · have hs' : s = s' + 1 := by omega
        subst s
        exact Finset.Subset.rfl

theorem Ws_subset_W {e s x : ℕ} (h : x ∈ Ws e s) : x ∈ W e := by
  exact (mem_W_iff e x).2 ⟨s, h⟩

theorem Ws_stable_below (e t : ℕ) :
    ∃ s1, ∀ s, s1 ≤ s → ∀ x, x < t → (x ∈ Ws e s ↔ x ∈ W e) := by
  induction t with
  | zero =>
      refine ⟨0, ?_⟩
      intro s hs x hx
      omega
  | succ t ih =>
      obtain ⟨s0, hs0⟩ := ih
      by_cases ht : t ∈ W e
      · rcases (mem_W_iff e t).1 ht with ⟨sx, hx⟩
        refine ⟨max s0 sx, ?_⟩
        intro s hs x hxlt
        by_cases hxt : x < t
        · exact hs0 s (le_trans (Nat.le_max_left _ _) hs) x hxt
        · have hxt' : x = t := by omega
          subst x
          constructor
          · exact Ws_subset_W
          · intro _
            exact Ws_mono_le (le_trans (Nat.le_max_right _ _) hs) hx
      · refine ⟨s0, ?_⟩
        intro s hs x hxlt
        by_cases hxt : x < t
        · exact hs0 s hs x hxt
        · have hxt' : x = t := by omega
          subst x
          constructor
          · intro hxmem
            exact (ht (Ws_subset_W hxmem)).elim
          · intro hw
            exact (ht hw).elim

theorem Vst_mono_le (i : ℕ) {s s' : ℕ} (h : s ≤ s') : Vst i s ⊆ Vst i s' := by
  induction s' generalizing s with
  | zero =>
      have hs : s = 0 := by omega
      subst s
      exact Finset.Subset.rfl
  | succ s' ih =>
      by_cases hs : s ≤ s'
      · exact Finset.Subset.trans (ih hs) (Vst_mono i s')
      · have hs' : s = s' + 1 := by omega
        subst s
        exact Finset.Subset.rfl

theorem len_run_ge (s : ℕ) : s + 1 ≤ (State.run s).l.length := by
  induction s with
  | zero =>
      simp [State.run, State.init]
  | succ s ih =>
      simp only [State.run, step_length]
      omega

theorem index0_reserved (s : ℕ) : (State.run s).l[0]? = some Info.reserved := by
  induction s with
  | zero =>
      simp [State.run, State.init]
  | succ s ih =>
      let σ := State.run s
      have hnot : ¬ killed s σ.l 0 := by
        change ¬ killed s (State.run s).l 0
        simp [killed, ih]
      have hi : 0 < σ.l.length := by
        have hlen : s + 1 ≤ σ.l.length := by
          simpa [σ] using len_run_ge s
        omega
      simpa [State.run, σ, ih] using
        (step_getElem_not_killed (s := s) (σ := σ) (i := 0) hi hnot)

theorem step_reserved_cases {s : ℕ} {σ : State} {k : ℕ}
    (h : (σ.step s).l[k]? = some Info.reserved) :
    k < σ.l.length ∧ σ.l[k]? = some Info.reserved := by
  by_cases hk : k < σ.l.length
  · by_cases hkill : killed s σ.l k
    · have hget := step_getElem_killed (s := s) (σ := σ) (i := k) hk hkill
      rw [hget] at h
      cases h
    · have hget := step_getElem_not_killed (s := s) (σ := σ) (i := k) hk hkill
      rw [hget] at h
      exact ⟨hk, h⟩
  · by_cases hmid : k < 2 * σ.l.length
    · have hk' : σ.l.length ≤ k := Nat.le_of_not_gt hk
      let j := k - σ.l.length
      have hkeq : k = σ.l.length + j := by
        dsimp [j]
        omega
      have hj : j < σ.l.length := by
        dsimp [j]
        omega
      have hentry := h
      rw [hkeq] at hentry
      by_cases hc : killed s σ.l j ∧
          ∃ e t, σ.l[j]? = some (Info.active e t)
      · rcases hc with ⟨hkill, e, t, hactive⟩
        have hheir := step_entry_heir_active (s := s) (σ := σ) hj hkill hactive
        rw [hkeq] at h
        rw [hheir] at h
        cases h
      · have hheir := step_entry_heir_garbage (s := s) (σ := σ) hj hc
        rw [hkeq] at h
        rw [hheir] at h
        cases h
    · have hle : 2 * σ.l.length ≤ k := Nat.le_of_not_gt hmid
      by_cases heq : k = 2 * σ.l.length
      · subst k
        obtain ⟨info, hslot, hcases⟩ := step_entry_slot s σ
        rw [hslot] at h
        have : info = Info.reserved := by
          cases info <;> simp_all
        rcases hcases with hactive | hgarb
        · rcases hactive with ⟨e, rfl, _, _⟩
          cases this
        · rw [hgarb] at this
          cases this
      · have hgt : 2 * σ.l.length < k := by omega
        rw [step_entry_beyond (s := s) (σ := σ) hgt] at h
        cases h

theorem reserved_only_zero {s i : ℕ}
    (h : (State.run s).l[i]? = some Info.reserved) : i = 0 := by
  induction s with
  | zero =>
      cases i with
      | zero => rfl
      | succ i => simp [State.run, State.init] at h
  | succ s ih =>
      exact ih (step_reserved_cases (s := s) (σ := State.run s) h).2

theorem garbage_persist {s i n : ℕ}
    (h : (State.run s).l[i]? = some (Info.garbage n)) :
    (State.run (s + 1)).l[i]? = some (Info.garbage n) := by
  have hi : i < (State.run s).l.length := by
    by_contra hnot
    have hnone := List.getElem?_eq_none (Nat.le_of_not_gt hnot)
    rw [h] at hnone
    cases hnone
  have hnot : ¬ killed s (State.run s).l i :=
    not_killed_of_not_active (s := s) (l := (State.run s).l) (i := i) (by
      intro e t he
      rw [h] at he
      cases he)
  have hstep := step_getElem_not_killed (s := s) (σ := State.run s) hi hnot
  rw [h] at hstep
  simpa [State.run] using hstep

theorem garbage_persist_le {s s' i n : ℕ} (hs : s ≤ s')
    (h : (State.run s).l[i]? = some (Info.garbage n)) :
    (State.run s').l[i]? = some (Info.garbage n) := by
  induction s' generalizing s with
  | zero =>
      have hzero : s = 0 := by omega
      subst s
      exact h
  | succ s' ih =>
      by_cases hle : s ≤ s'
      · have hp := ih hle h
        simpa [Nat.succ_eq_add_one] using garbage_persist hp
      · have heq : s = s' + 1 := by omega
        subst s
        exact h

theorem garbage_ge_two {s i n : ℕ}
    (h : (State.run s).l[i]? = some (Info.garbage n)) : 2 ≤ n := by
  induction s with
  | zero =>
      cases i <;> simp [State.run, State.init] at h
  | succ s ih =>
      rcases step_garbage_cases (s := s) (σ := State.run s) h with hOld | hNew
      · exact ih hOld.2
      · rw [hNew]
        have hbase : s + 2 ≤ max (State.run s).c (s + 2) :=
          Nat.le_max_right _ _
        omega

theorem garbage_unbounded (s : ℕ) :
    ∃ i n, (State.run (s + 1)).l[i]? = some (Info.garbage n) ∧ s + 2 ≤ n := by
  let σ := State.run s
  let base := max σ.c (s + 2)
  have hzero := index0_reserved s
  have hlen : 0 < σ.l.length := by
    have hlen' : s + 1 ≤ σ.l.length := by
      simpa [σ] using len_run_ge s
    omega
  have hnot : ¬ (killed s σ.l 0 ∧
      ∃ e t, σ.l[0]? = some (Info.active e t)) := by
    rintro ⟨_, e, t, hactive⟩
    change (State.run s).l[0]? = some (Info.active e t) at hactive
    rw [hzero] at hactive
    cases hactive
  have hentry := step_entry_heir_garbage (s := s) (σ := σ) hlen hnot
  refine ⟨σ.l.length, base + σ.l.length, ?_, ?_⟩
  · simpa [State.run, σ, base] using hentry
  · dsimp [base]
    exact le_trans (Nat.le_max_right _ _) (Nat.le_add_right _ _)

/-! ## Part B: structure of the active entries
Each active entry is either preserved, inherited from a killed entry, or newly
started. These alternatives underpin the later uniqueness argument.
-/

theorem step_active_cases {s : ℕ} {σ : State} {k e t' : ℕ}
    (h : (σ.step s).l[k]? = some (Info.active e t')) :
    (k < σ.l.length ∧ σ.l[k]? = some (Info.active e t') ∧ ¬ killed s σ.l k) ∨
    (∃ j, j < σ.l.length ∧ k = σ.l.length + j ∧ killed s σ.l j ∧
        ∃ t, σ.l[j]? = some (Info.active e t) ∧ t' = max σ.c (s + 2) + j) ∨
    (k = 2 * σ.l.length ∧ t' = max σ.c (s + 2) + 2 * σ.l.length ∧
        (Ws e (s + 1)).Nonempty ∧
        ∀ i t, (L1 s σ)[i]? ≠ some (Info.active e t)) := by
  by_cases hk : k < σ.l.length
  · by_cases hkill : killed s σ.l k
    · rw [step_getElem_killed (s := s) (σ := σ) hk hkill] at h
      cases h
    · rw [step_getElem_not_killed (s := s) (σ := σ) hk hkill] at h
      exact Or.inl ⟨hk, h, hkill⟩
  · by_cases hmid : k < 2 * σ.l.length
    · have hk' : σ.l.length ≤ k := Nat.le_of_not_gt hk
      let j := k - σ.l.length
      have hkeq : k = σ.l.length + j := by
        dsimp [j]
        omega
      have hj : j < σ.l.length := by
        dsimp [j]
        omega
      have h' := h
      rw [hkeq] at h'
      by_cases hc : killed s σ.l j ∧
          ∃ e₀ t₀, σ.l[j]? = some (Info.active e₀ t₀)
      · rcases hc with ⟨hkill, e₀, t₀, hold⟩
        have hheir := step_entry_heir_active (s := s) (σ := σ) hj hkill hold
        rw [hkeq] at h
        rw [hheir] at h
        injection h with hactiveEq
        injection hactiveEq with he ht
        subst e₀
        subst t'
        exact Or.inr (Or.inl ⟨j, hj, hkeq, hkill, t₀, hold, rfl⟩)
      · have hheir := step_entry_heir_garbage (s := s) (σ := σ) hj hc
        rw [hkeq] at h
        rw [hheir] at h
        cases h
    · have hle : 2 * σ.l.length ≤ k := Nat.le_of_not_gt hmid
      by_cases heq : k = 2 * σ.l.length
      · subst k
        obtain ⟨info, hslot, hcases⟩ := step_entry_slot s σ
        have hinfo : info = Info.active e t' := Option.some.inj (hslot.symm.trans h)
        rcases hcases with ⟨e₀, he₀, hne, hnone⟩ | hgarb
        · have hactive : Info.active e₀ (max σ.c (s + 2) + 2 * σ.l.length) =
              Info.active e t' := he₀.symm.trans hinfo
          injection hactive with he ht
          subst e₀
          subst t'
          exact Or.inr (Or.inr ⟨rfl, rfl, hne, hnone⟩)
        · have hcontra : Info.active e t' = Info.garbage
              (max σ.c (s + 2) + 2 * σ.l.length) := hinfo.symm.trans hgarb
          cases hcontra
      · have hgt : 2 * σ.l.length < k := by omega
        rw [step_entry_beyond (s := s) (σ := σ) hgt] at h
        cases h

theorem L1_old_not_killed {s : ℕ} {σ : State} {i e t : ℕ}
    (h : σ.l[i]? = some (Info.active e t)) (hk : ¬ killed s σ.l i) :
    (L1 s σ)[i]? = some (Info.active e t) := by
  have hi : i < σ.l.length := by
    by_contra hnot
    have hnone := List.getElem?_eq_none (Nat.le_of_not_gt hnot)
    rw [h] at hnone
    cases hnone
  change (killStep (max σ.c (s + 2)) s σ.l ++
      heirSlots (max σ.c (s + 2)) s σ.l)[i]? = some (Info.active e t)
  rw [List.getElem?_append_left (by simpa [killStep] using hi)]
  have hval : σ.l[i] = Info.active e t := by
    have hh := h
    rw [List.getElem?_eq_getElem hi] at hh
    injection hh
  simp [killStep, hi, hk, hval]

theorem L1_heir {s : ℕ} {σ : State} {j e t : ℕ}
    (h : σ.l[j]? = some (Info.active e t)) (hk : killed s σ.l j) :
    (L1 s σ)[σ.l.length + j]? = some (Info.active e (max σ.c (s + 2) + j)) := by
  have hj : j < σ.l.length := by
    by_contra hnot
    have hnone := List.getElem?_eq_none (Nat.le_of_not_gt hnot)
    rw [h] at hnone
    cases hnone
  change (killStep (max σ.c (s + 2)) s σ.l ++
      heirSlots (max σ.c (s + 2)) s σ.l)[σ.l.length + j]? = _
  have hlenKill : (killStep (max σ.c (s + 2)) s σ.l).length = σ.l.length := by
    simp [killStep]
  rw [List.getElem?_append_right (by rw [hlenKill]; omega)]
  rw [hlenKill]
  have hsub : σ.l.length + j - σ.l.length = j := by omega
  rw [hsub]
  have hval : σ.l[j] = Info.active e t := by
    have hh := h
    rw [List.getElem?_eq_getElem hj] at hh
    injection hh
  simp [heirSlots, hj, hk, hval]

theorem L1_active_old {s : ℕ} {σ : State} {i e t : ℕ}
    (h : (L1 s σ)[i]? = some (Info.active e t)) :
    ∃ i' t', σ.l[i']? = some (Info.active e t') := by
  have hiL1 : i < (L1 s σ).length := by
    by_contra hnot
    have hnone := List.getElem?_eq_none (Nat.le_of_not_gt hnot)
    rw [h] at hnone
    cases hnone
  have hlen : (killStep (max σ.c (s + 2)) s σ.l ++
      heirSlots (max σ.c (s + 2)) s σ.l).length = 2 * σ.l.length := by
    simp [killStep, heirSlots]
    omega
  have hstep : (σ.step s).l[i]? = some (Info.active e t) := by
    change ((killStep (max σ.c (s + 2)) s σ.l ++
      heirSlots (max σ.c (s + 2)) s σ.l) ++
      [match startIdx s
          (killStep (max σ.c (s + 2)) s σ.l ++ heirSlots (max σ.c (s + 2)) s σ.l) with
        | some e => Info.active e (max σ.c (s + 2) + 2 * σ.l.length)
        | Option.none => Info.garbage (max σ.c (s + 2) + 2 * σ.l.length)])[i]? =
      some (Info.active e t)
    rw [List.getElem?_append_left (by simpa [L1] using hiL1)]
    exact h
  rcases step_active_cases (s := s) (σ := σ) (k := i) hstep with hold | hheir | hslot
  · exact ⟨i, t, hold.2.1⟩
  · rcases hheir with ⟨j, _, _, _, t₀, hold, _⟩
    exact ⟨j, t₀, hold⟩
  · have : i = 2 * σ.l.length := hslot.1
    have hilt : i < 2 * σ.l.length := by
      rw [← hlen]
      simpa [L1] using hiL1
    omega

theorem act_forward_not_killed {s i e t : ℕ} (h : Act s i e t)
    (hk : ¬ killed s (State.run s).l i) : Act (s + 1) i e t := by
  have hi : i < (State.run s).l.length := by
    by_contra hnot
    have hnone := List.getElem?_eq_none (Nat.le_of_not_gt hnot)
    rw [h] at hnone
    cases hnone
  change (State.run (s + 1)).l[i]? = some (Info.active e t)
  rw [State.run, step_getElem_not_killed hi hk]
  exact h

theorem act_forward_killed {s i e t : ℕ} (h : Act s i e t)
    (hk : killed s (State.run s).l i) :
    (State.run (s + 1)).l[i]? =
        some (Info.garbage (max (State.run s).c (s + 2) + i)) ∧
    Act (s + 1) ((State.run s).l.length + i) e
      (max (State.run s).c (s + 2) + i) := by
  have hi : i < (State.run s).l.length := by
    by_contra hnot
    have hnone := List.getElem?_eq_none (Nat.le_of_not_gt hnot)
    rw [h] at hnone
    cases hnone
  constructor
  · simpa [State.run] using
      (step_getElem_killed (s := s) (σ := State.run s) hi hk)
  · change (State.run (s + 1)).l[(State.run s).l.length + i]? =
      some (Info.active e (max (State.run s).c (s + 2) + i))
    rw [State.run]
    exact step_entry_heir_active (s := s) (σ := State.run s) hi hk h

theorem active_nonempty {s i e t : ℕ} (h : Act s i e t) : (Ws e s).Nonempty := by
  induction s generalizing i e t with
  | zero =>
      cases i <;> simp [Act, State.run, State.init] at h
  | succ s ih =>
      rcases step_active_cases (s := s) (σ := State.run s) h with hold | hheir | hslot
      · exact (ih hold.2.1).mono (Ws_mono e s)
      · rcases hheir with ⟨j, _, _, _, t₀, hold, _⟩
        exact (ih hold).mono (Ws_mono e s)
      · exact hslot.2.2.1

theorem active_test_lt_counter {s i e t : ℕ} (h : Act s i e t) :
    t < (State.run s).c := by
  induction s generalizing i e t with
  | zero =>
      cases i <;> simp [Act, State.run, State.init] at h
  | succ s ih =>
      rcases step_active_cases (s := s) (σ := State.run s) h with hold | hheir | hslot
      · have hlt := ih hold.2.1
        rw [State.run, step_c]
        omega
      · rcases hheir with ⟨j, hj, _, _, t₀, _, ht⟩
        rw [State.run, step_c]
        omega
      · rcases hslot with ⟨_, ht, _, _⟩
        rw [State.run, step_c]
        omega

theorem act_heir {s i e t : ℕ} (h : Act s i e t)
    (hk : killed s (State.run s).l i) :
    ∃ t', t < t' ∧ Act (s + 1) ((State.run s).l.length + i) e t' := by
  let base := max (State.run s).c (s + 2)
  rcases act_forward_killed h hk with ⟨_, hnew⟩
  refine ⟨base + i, ?_, ?_⟩
  · have hlt := active_test_lt_counter h
    dsimp [base]
    omega
  · simpa [base] using hnew

theorem act_unique {s i j e t t' : ℕ} (hi : Act s i e t) (hj : Act s j e t') :
    i = j := by
  induction s generalizing i j t t' with
  | zero =>
      cases i <;> simp [Act, State.run, State.init] at hi
  | succ s ih =>
      rcases step_active_cases (s := s) (σ := State.run s) hi with
        hiOld | hiHeir | hiSlot
      · rcases step_active_cases (s := s) (σ := State.run s) hj with
          hjOld | hjHeir | hjSlot
        · exact ih hiOld.2.1 hjOld.2.1
        · rcases hjHeir with ⟨j₀, _, _, hkill, t₀, hactive, _⟩
          have hij := ih hiOld.2.1 hactive
          subst j₀
          exact (hiOld.2.2 hkill).elim
        · rcases hjSlot with ⟨_, _, _, hno⟩
          have hold := L1_old_not_killed hiOld.2.1 hiOld.2.2
          exact (hno i t hold).elim
      · rcases hiHeir with ⟨i₀, _, hiEq, hkill, t₀, hactive, _⟩
        rcases step_active_cases (s := s) (σ := State.run s) hj with
          hjOld | hjHeir | hjSlot
        · have hij := ih hactive hjOld.2.1
          subst i₀
          exact (hjOld.2.2 hkill).elim
        · rcases hjHeir with ⟨j₀, _, hjEq, _, t₁, hactive₁, _⟩
          have hindices := ih hactive hactive₁
          calc
            i = (State.run s).l.length + i₀ := hiEq
            _ = (State.run s).l.length + j₀ := by rw [hindices]
            _ = j := hjEq.symm
        · rcases hjSlot with ⟨_, _, _, hno⟩
          have hheir := L1_heir hactive hkill
          exact (hno ((State.run s).l.length + i₀)
            (max (State.run s).c (s + 2) + i₀) hheir).elim
      · rcases hiSlot with ⟨hiIndex, _, _, hno⟩
        rcases step_active_cases (s := s) (σ := State.run s) hj with
          hjOld | hjHeir | hjSlot
        · have hold := L1_old_not_killed hjOld.2.1 hjOld.2.2
          exact (hno j t' hold).elim
        · rcases hjHeir with ⟨j₀, _, _, hkill, t₀, hactive, _⟩
          have hheir := L1_heir hactive hkill
          exact (hno ((State.run s).l.length + j₀)
            (max (State.run s).c (s + 2) + j₀) hheir).elim
        · exact hiIndex.trans hjSlot.1.symm

theorem exists_act_succ {s e : ℕ} (h : ∃ i t, Act s i e t) :
    ∃ i t, Act (s + 1) i e t := by
  rcases h with ⟨i, t, hit⟩
  by_cases hk : killed s (State.run s).l i
  · rcases act_forward_killed hit hk with ⟨_, hheir⟩
    exact ⟨(State.run s).l.length + i,
      max (State.run s).c (s + 2) + i, hheir⟩
  · exact ⟨i, t, act_forward_not_killed hit hk⟩

theorem act_kill_or_forever {s i e t : ℕ} (h : Act s i e t) :
    (∀ s', s ≤ s' → Act s' i e t) ∨
    ∃ s'', s ≤ s'' ∧ Act s'' i e t ∧ killed s'' (State.run s'').l i := by
  by_cases hforever : ∀ s', s ≤ s' → Act s' i e t
  · exact Or.inl hforever
  · by_cases hkill : ∃ s'', s ≤ s'' ∧ Act s'' i e t ∧ killed s'' (State.run s'').l i
    · exact Or.inr hkill
    · have hall : ∀ n, s ≤ n → Act n i e t := by
        intro n hn
        induction n with
        | zero =>
            have hs : s = 0 := by omega
            subst s
            exact h
        | succ n ih =>
            by_cases hs : s ≤ n
            · have hprev := ih hs
              have hnot : ¬ killed n (State.run n).l i := by
                intro hk
                exact hkill ⟨n, hs, hprev, hk⟩
              exact act_forward_not_killed hprev hnot
            · have heq : s = n + 1 := by omega
              subst s
              exact h
      exact (hforever hall).elim

/-! ## Part C: a copy of every e is eventually started -/

theorem startIdx_eligible {s : ℕ} {l : List Info} {e : ℕ}
    (h : startIdx s l = some e) :
    e ≤ s ∧ (Ws e (s + 1)).Nonempty ∧
      ¬ ∃ i t, l[i]? = some (Info.active e t) := by
  classical
  simp only [startIdx] at h
  have hmem : e ∈ List.range (s + 1) := List.mem_of_find?_eq_some h
  have hp : decide ((Ws e (s + 1)).Nonempty ∧
      ¬ ∃ i t, l[i]? = some (Info.active e t)) = true :=
    List.find?_some (p := fun e' => decide ((Ws e' (s + 1)).Nonempty ∧
      ¬ ∃ i t, l[i]? = some (Info.active e' t))) h
  have hpred : (Ws e (s + 1)).Nonempty ∧
      ¬ ∃ i t, l[i]? = some (Info.active e t) := of_decide_eq_true hp
  have hlt : e < s + 1 := List.mem_range.mp hmem
  have hele : e ≤ s := by omega
  exact ⟨hele, hpred⟩

theorem startIdx_exists {s : ℕ} {l : List Info} {e0 : ℕ} (hle : e0 ≤ s)
    (hne : (Ws e0 (s + 1)).Nonempty) (hno : ¬ ∃ i t, l[i]? = some (Info.active e0 t)) :
    ∃ e, startIdx s l = some e ∧ e ≤ e0 := by
  classical
  let p : ℕ → Bool := fun e =>
    decide ((Ws e (s + 1)).Nonempty ∧
      ¬ ∃ i t, l[i]? = some (Info.active e t))
  have hp0 : p e0 = true := decide_eq_true ⟨hne, hno⟩
  have hmem0 : e0 ∈ List.range (s + 1) := List.mem_range.mpr (by omega)
  have hisome : ((List.range (s + 1)).find? p).isSome := by
    rw [List.find?_isSome]
    exact ⟨e0, hmem0, hp0⟩
  rcases Option.isSome_iff_exists.mp hisome with ⟨e, he⟩
  have hfind := (List.find?_eq_some_iff_getElem.mp he)
  rcases hfind with ⟨_, q, hq, hqe, hbefore⟩
  have hqe' : q = e := by simpa using hqe
  have hbound : e ≤ e0 := by
    by_contra hnot
    have hlt : e0 < q := by omega
    have hfalse := hbefore e0 hlt
    have hrange : e0 < (List.range (s + 1)).length := by simp; omega
    rw [List.getElem_range hrange] at hfalse
    simp [p] at hfalse
    rcases hfalse with hEmpty | hExists
    · rcases hne with ⟨x, hx⟩
      rw [hEmpty] at hx
      simp at hx
    · exact hno hExists
  refine ⟨e, ?_, hbound⟩
  simpa [startIdx, p] using he

theorem new_start {s e0 : ℕ} (hle : e0 ≤ s) (hne : (Ws e0 (s + 1)).Nonempty)
    (hno : ¬ ∃ i t, Act s i e0 t) :
    ∃ e, e ≤ e0 ∧ (¬ ∃ i t, Act s i e t) ∧ ∃ i t, Act (s + 1) i e t := by
  let σ := State.run s
  have hnoL1 : ¬ ∃ i t, (L1 s σ)[i]? = some (Info.active e0 t) := by
    rintro ⟨i, t, hL⟩
    obtain ⟨i', t', hold⟩ := L1_active_old hL
    exact hno ⟨i', t', hold⟩
  obtain ⟨e, hstart, hele⟩ := startIdx_exists hle hne hnoL1
  obtain ⟨_, hne', hnoL1e⟩ := startIdx_eligible hstart
  have hnoe : ¬ ∃ i t, Act s i e t := by
    rintro ⟨i, t, hact⟩
    by_cases hk : killed s σ.l i
    · exact hnoL1e ⟨σ.l.length + i, max σ.c (s + 2) + i,
        L1_heir hact hk⟩
    · exact hnoL1e ⟨i, t, L1_old_not_killed hact hk⟩
  refine ⟨e, hele, hnoe, ?_⟩
  change ∃ i t, (State.run (s + 1)).l[i]? = some (Info.active e t)
  refine ⟨2 * σ.l.length, max σ.c (s + 2) + 2 * σ.l.length, ?_⟩
  have hlen : (L1 s σ).length = 2 * σ.l.length := by
    simp [L1, killStep, heirSlots]
    omega
  change ((L1 s σ) ++
      [match startIdx s (L1 s σ) with
        | some e => Info.active e (max σ.c (s + 2) + 2 * σ.l.length)
        | Option.none => Info.garbage (max σ.c (s + 2) + 2 * σ.l.length)])
      [2 * σ.l.length]? =
      some (Info.active e (max σ.c (s + 2) + 2 * σ.l.length))
  rw [hstart]
  rw [List.getElem?_append_right (by rw [hlen])]
  rw [hlen]
  simp

theorem eventually_started {e0 : ℕ} (hne : ∃ x, x ∈ W e0) :
    ∃ s i t, Act s i e0 t := by
  classical
  by_contra hNo
  let E : ℕ → ℕ → Prop := fun e s => ∃ i t, Act s i e t
  have E_mono {e s s' : ℕ} (hs : s ≤ s') (hE : E e s) : E e s' := by
    induction s' generalizing s with
    | zero =>
        have heq : s = 0 := by omega
        subst s
        exact hE
    | succ s' ih =>
        by_cases hle : s ≤ s'
        · have hprev : E e s' := ih hle hE
          change ∃ i t, Act s' i e t at hprev
          rcases hprev with ⟨i, t, hact⟩
          rcases exists_act_succ ⟨i, t, hact⟩ with ⟨i', t', hact'⟩
          exact ⟨i', t', hact'⟩
        · have heq : s = s' + 1 := by omega
          subst s
          exact hE
  have stable_one (e : ℕ) :
      ∃ b, ∀ s, b ≤ s → (E e s ↔ E e (s + 1)) := by
    by_cases hex : ∃ s, E e s
    · rcases hex with ⟨b, hb⟩
      refine ⟨b, ?_⟩
      intro s hbs
      have hs : E e s := E_mono (e := e) (s := b) (s' := s) hbs hb
      have hs' : E e (s + 1) :=
        E_mono (e := e) (s := b) (s' := s + 1) (by omega) hb
      exact ⟨fun _ => hs', fun _ => hs⟩
    · refine ⟨0, ?_⟩
      intro s _
      constructor
      · intro h
        exact (hex ⟨s, h⟩).elim
      · intro h
        exact (hex ⟨s + 1, h⟩).elim
  have stable_below : ∀ n, ∃ S, ∀ e, e < n → ∀ s, S ≤ s →
      (E e s ↔ E e (s + 1)) := by
    intro n
    induction n with
    | zero =>
        exact ⟨0, by intro e he; omega⟩
    | succ n ih =>
        obtain ⟨S, hS⟩ := ih
        obtain ⟨b, hb⟩ := stable_one n
        refine ⟨max S b, ?_⟩
        intro e he s hs
        by_cases heq : e = n
        · subst e
          exact hb s (by omega)
        · exact hS e (by omega) s (by omega)
  obtain ⟨S, hS⟩ := stable_below e0
  rcases hne with ⟨x, hxW⟩
  obtain ⟨u, hxu⟩ := (mem_W_iff e0 x).1 hxW
  let s := max e0 (max S u)
  have hsE : e0 ≤ s := by
    dsimp [s]
    omega
  have hsS : S ≤ s := by
    dsimp [s]
    omega
  have hus : u ≤ s + 1 := by
    dsimp [s]
    omega
  have hneS : (Ws e0 (s + 1)).Nonempty :=
    ⟨x, Ws_mono_le hus hxu⟩
  have hnoe0 : ¬ ∃ i t, Act s i e0 t := by
    rintro ⟨i, t, hact⟩
    exact hNo ⟨s, i, t, hact⟩
  obtain ⟨e, hele, hnoe, hnew⟩ := new_start hsE hneS hnoe0
  rcases hnew with ⟨i, t, hact⟩
  by_cases heq : e = e0
  · subst e
    exact hNo ⟨s + 1, i, t, hact⟩
  · have hlt : e < e0 := by omega
    have hstable := hS e hlt s hsS
    have hEsucc : E e (s + 1) := ⟨i, t, hact⟩
    have hEs : E e s := hstable.mpr hEsucc
    exact (hnoe hEs).elim

/-! ## Part D: what a permanent copy can look like -/

theorem perm_not_killed {s0 i e t : ℕ}
    (h : ∀ s, s0 ≤ s → Act s i e t) :
    ∀ s, s0 ≤ s → ¬ killed s (State.run s).l i := by
  intro s hs hk
  have hnext := act_forward_killed (h s hs) hk
  have hstill := h (s + 1) (by omega)
  change (State.run (s + 1)).l[i]? = some (Info.active e t) at hstill
  rw [hnext.1] at hstill
  cases hstill

theorem perm_min {s0 i e t : ℕ}
    (h : ∀ s, s0 ≤ s → Act s i e t) :
    ∀ e', e' < e → W e' ≠ W e := by
  intro e' hlt heq
  obtain ⟨s1, hs1⟩ := Ws_stable_below e' t
  obtain ⟨s2, hs2⟩ := Ws_stable_below e t
  let s := max s0 (max s1 s2)
  have hs0 : s0 ≤ s := by dsimp [s]; omega
  have hs1' : s1 ≤ s := by dsimp [s]; omega
  have hs2' : s2 ≤ s := by dsimp [s]; omega
  have hstab1 := hs1 (s + 1) (by omega)
  have hstab2 := hs2 (s + 1) (by omega)
  have hfilters :
      (Ws e' (s + 1)).filter (· < t) = (Ws e (s + 1)).filter (· < t) := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hxt⟩
      have hw : x ∈ W e' := (hstab1 x hxt).mp hx
      rw [heq] at hw
      exact ⟨(hstab2 x hxt).mpr hw, hxt⟩
    · rintro ⟨hx, hxt⟩
      have hw : x ∈ W e := (hstab2 x hxt).mp hx
      rw [← heq] at hw
      exact ⟨(hstab1 x hxt).mpr hw, hxt⟩
  have hact := h s hs0
  change (State.run s).l[i]? = some (Info.active e t) at hact
  have hkill : killed s (State.run s).l i := by
    simp only [killed, hact]
    exact Or.inl ⟨e', hlt, hfilters⟩
  exact (perm_not_killed h s hs0) hkill

theorem perm_not_univ {s0 i e t : ℕ}
    (h : ∀ s, s0 ≤ s → Act s i e t) : ¬ ∀ x, x ∈ W e := by
  intro huniv
  obtain ⟨s1, hs1⟩ := Ws_stable_below e t
  let s := max s0 (max s1 t)
  have hs0 : s0 ≤ s := by dsimp [s]; omega
  have hs1' : s1 ≤ s := by dsimp [s]; omega
  have ht : t ≤ s := by dsimp [s]; omega
  obtain ⟨j, n, hgar, hlarge⟩ := garbage_unbounded s
  have hstab := hs1 (s + 2) (by omega)
  have hfilters :
      (Finset.range n).filter (· < t) =
        (Ws e (s + 2)).filter (· < t) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hxt⟩
      have hw : x ∈ W e := huniv x
      exact ⟨(hstab x hxt).mpr hw, hxt⟩
    · rintro ⟨_, hxt⟩
      exact ⟨by omega, hxt⟩
  have hact := h (s + 1) (by omega)
  change (State.run (s + 1)).l[i]? = some (Info.active e t) at hact
  have hkill : killed (s + 1) (State.run (s + 1)).l i := by
    simp only [killed, hact]
    exact Or.inr ⟨j, n, hgar, hfilters⟩
  exact (perm_not_killed h (s + 1) (by omega)) hkill

theorem perm_not_garbage {s0 i e t : ℕ}
    (h : ∀ s, s0 ≤ s → Act s i e t) :
    ∀ s j n, (State.run s).l[j]? = some (Info.garbage n) →
      W e ≠ {x | x < n} := by
  intro s j n hgar hEq
  obtain ⟨s1, hs1⟩ := Ws_stable_below e t
  let q := max s0 (max s1 s)
  have hq0 : s0 ≤ q := by dsimp [q]; omega
  have hq1 : s1 ≤ q := by dsimp [q]; omega
  have hqs : s ≤ q := by dsimp [q]; omega
  have hgarq : (State.run q).l[j]? = some (Info.garbage n) :=
    garbage_persist_le hqs hgar
  have hstab := hs1 (q + 1) (by omega)
  have hfilters :
      (Finset.range n).filter (· < t) =
        (Ws e (q + 1)).filter (· < t) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hxn, hxt⟩
      have hw : x ∈ W e := by
        rw [hEq]
        exact hxn
      exact ⟨(hstab x hxt).mpr hw, hxt⟩
    · rintro ⟨hx, hxt⟩
      have hw : x ∈ W e := (hstab x hxt).mp hx
      rw [hEq] at hw
      exact ⟨hw, hxt⟩
  have hact := h q hq0
  change (State.run q).l[i]? = some (Info.active e t) at hact
  have hkill : killed q (State.run q).l i := by
    simp only [killed, hact]
    exact Or.inr ⟨j, n, hgarq, hfilters⟩
  exact (perm_not_killed h q hq0) hkill

theorem perm_nonempty {s0 i e t : ℕ}
    (h : ∀ s, s0 ≤ s → Act s i e t) : ∃ x, x ∈ W e := by
  obtain ⟨x, hx⟩ := active_nonempty (h s0 (Nat.le_refl _))
  exact ⟨x, Ws_subset_W hx⟩

/-! ## Part E: existence of a permanent copy -/

theorem no_kill_K1 (e0 : ℕ) (hmin : ∀ e', e' < e0 → W e' ≠ W e0) :
    ∃ T s2, ∀ s, s2 ≤ s → ∀ t, T ≤ t → ∀ e', e' < e0 →
      (Ws e' (s + 1)).filter (· < t) ≠ (Ws e0 (s + 1)).filter (· < t) := by
  classical
  have aux : ∀ m, m ≤ e0 →
      ∃ T s2, ∀ s, s2 ≤ s → ∀ t, T ≤ t → ∀ e', e' < m →
        (Ws e' (s + 1)).filter (· < t) ≠ (Ws e0 (s + 1)).filter (· < t) := by
    intro m hm
    induction m with
    | zero =>
        exact ⟨0, 0, by intro s hs t ht e' he'; omega⟩
    | succ m ih =>
        have hm' : m ≤ e0 := by omega
        obtain ⟨T, s2, hprev⟩ := ih hm'
        have hmlt : m < e0 := by omega
        have hneq := hmin m hmlt
        have hdiff : ∃ x, (x ∈ W m ∧ x ∉ W e0) ∨
            (x ∉ W m ∧ x ∈ W e0) := by
          by_contra hnone
          apply hneq
          ext x
          by_cases hxm : x ∈ W m
          · constructor
            · intro _
              by_contra hxe
              exact hnone ⟨x, Or.inl ⟨hxm, hxe⟩⟩
            · intro _
              exact hxm
          · constructor
            · intro hx
              exact (hxm hx).elim
            · intro hxe
              by_contra hx
              exact hnone ⟨x, Or.inr ⟨hx, hxe⟩⟩
        rcases hdiff with ⟨x, hdiff⟩
        obtain ⟨b1, hb1⟩ := Ws_stable_below m (x + 1)
        obtain ⟨b2, hb2⟩ := Ws_stable_below e0 (x + 1)
        let T' := x + 1
        let s2' := max b1 b2
        have hnew : ∀ s, s2' ≤ s → ∀ t, T' ≤ t →
            (Ws m (s + 1)).filter (· < t) ≠
              (Ws e0 (s + 1)).filter (· < t) := by
          intro s hs t ht heq
          have hxt : x < t := by dsimp [T'] at ht; omega
          have hstab1 := hb1 (s + 1) (by dsimp [s2'] at hs; omega)
          have hstab2 := hb2 (s + 1) (by dsimp [s2'] at hs; omega)
          rcases hdiff with ⟨hxm, hxe⟩ | ⟨hxm, hxe⟩
          · have hmem : x ∈ (Ws m (s + 1)).filter (· < t) :=
              Finset.mem_filter.mpr ⟨(hstab1 x (by omega)).mpr hxm, hxt⟩
            rw [heq] at hmem
            have hxws := (Finset.mem_filter.mp hmem).1
            exact hxe ((hstab2 x (by omega)).mp hxws)
          · have hmem : x ∈ (Ws e0 (s + 1)).filter (· < t) :=
              Finset.mem_filter.mpr ⟨(hstab2 x (by omega)).mpr hxe, hxt⟩
            rw [← heq] at hmem
            have hxws := (Finset.mem_filter.mp hmem).1
            exact hxm ((hstab1 x (by omega)).mp hxws)
        refine ⟨max T T', max s2 s2', ?_⟩
        intro s hs t ht e' he'
        by_cases heq : e' = m
        · subst e'
          exact hnew s (by dsimp [s2']; omega) t (by dsimp [T']; omega)
        · exact hprev s (by omega) t (by omega) e' (by omega)
  exact aux e0 (Nat.le_refl _)

theorem no_kill_K2 (e0 : ℕ) (huniv : ¬ ∀ x, x ∈ W e0)
    (hgar : ∀ s j n, (State.run s).l[j]? = some (Info.garbage n) →
      W e0 ≠ {x | x < n}) :
    ∃ T s2, ∀ s, s2 ≤ s → ∀ t, T ≤ t → ∀ j n,
      (State.run s).l[j]? = some (Info.garbage n) →
      (Finset.range n).filter (· < t) ≠ (Ws e0 (s + 1)).filter (· < t) := by
  classical
  by_cases hdown : ∀ a b, a < b → b ∈ W e0 → a ∈ W e0
  · have hmiss : ∃ x, x ∉ W e0 := by
      by_contra h
      apply huniv
      intro x
      by_contra hx
      exact h ⟨x, hx⟩
    let m0 := Nat.find hmiss
    have hmiss0 : m0 ∉ W e0 := Nat.find_spec hmiss
    have hmin : ∀ x, x < m0 → x ∈ W e0 := by
      intro x hx
      by_contra hxW
      have hmle : m0 ≤ x := Nat.find_min' hmiss hxW
      exact (Nat.not_lt_of_ge hmle) (by simpa [m0] using hx)
    have hW : W e0 = {x | x < m0} := by
      ext x
      constructor
      · intro hx
        by_contra hnot
        have hmle : m0 ≤ x := Nat.le_of_not_gt hnot
        by_cases heq : x = m0
        · subst x
          exact hmiss0 hx
        · exact hmiss0 (hdown m0 x (Nat.lt_of_le_of_ne hmle (Ne.symm heq)) hx)
      · intro hx
        exact hmin x (by simpa using hx)
    obtain ⟨b, hb⟩ := Ws_stable_below e0 m0
    have hWs : ∀ s, b ≤ s → Ws e0 (s + 1) = Finset.range m0 := by
      intro s hs
      ext x
      constructor
      · intro hx
        have hxW := Ws_subset_W hx
        rw [hW] at hxW
        simpa using hxW
      · intro hxm
        have hxm' : x < m0 := by simpa using hxm
        have hxW : x ∈ W e0 := by rw [hW]; exact hxm'
        exact (hb (s + 1) (by omega) x hxm').mpr hxW
    refine ⟨m0 + 1, b, ?_⟩
    intro s hs t ht j n hentry hfilters
    have ht0 : m0 ≤ t := by omega
    have hWs' := hWs s hs
    rw [hWs'] at hfilters
    have hrange : (Finset.range m0).filter (· < t) = Finset.range m0 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · exact fun h => h.1
      · intro hx
        exact ⟨hx, by omega⟩
    have heq : (Finset.range n).filter (· < t) = Finset.range m0 :=
      hfilters.trans hrange
    have hne : n ≠ m0 := by
      intro hnm
      subst n
      exact hgar s j m0 hentry hW
    rcases Nat.lt_or_gt_of_ne hne with hn | hn
    · have hmem : n ∈ Finset.range m0 := Finset.mem_range.mpr hn
      rw [← heq] at hmem
      simp only [Finset.mem_filter, Finset.mem_range] at hmem
      omega
    · have hmem : m0 ∈ (Finset.range n).filter (· < t) := by
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨hn, by omega⟩
      rw [heq] at hmem
      simp only [Finset.mem_range] at hmem
      omega
  · push Not at hdown
    rcases hdown with ⟨a, b, hab, hb, ha⟩
    obtain ⟨u, hbu⟩ := (mem_W_iff e0 b).1 hb
    refine ⟨b + 1, u, ?_⟩
    intro s hs t ht j n hentry hfilters
    have hbt : b < t := by omega
    have hbWs : b ∈ Ws e0 (s + 1) :=
      Ws_mono_le (by omega) hbu
    have hbRight : b ∈ (Ws e0 (s + 1)).filter (· < t) :=
      Finset.mem_filter.mpr ⟨hbWs, hbt⟩
    rw [← hfilters] at hbRight
    have hbn : b < n := Finset.mem_range.mp (Finset.mem_filter.mp hbRight).1
    have haLeft : a ∈ (Finset.range n).filter (· < t) := by
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    rw [hfilters] at haLeft
    have haWs : a ∈ Ws e0 (s + 1) := (Finset.mem_filter.mp haLeft).1
    exact ha (Ws_subset_W haWs)

theorem perm_exists {e0 : ℕ} (hmin : ∀ e', e' < e0 → W e' ≠ W e0)
    (huniv : ¬ ∀ x, x ∈ W e0) (hne : ∃ x, x ∈ W e0)
    (hgar : ∀ s j n, (State.run s).l[j]? = some (Info.garbage n) →
      W e0 ≠ {x | x < n}) :
    ∃ i t s0, ∀ s, s0 ≤ s → Act s i e0 t := by
  obtain ⟨T1, s21, hK1⟩ := no_kill_K1 e0 hmin
  obtain ⟨T2, s22, hK2⟩ := no_kill_K2 e0 huniv hgar
  let T := max T1 T2
  let s2 := max s21 s22
  have hnoKill {s i t : ℕ} (hs : s2 ≤ s) (ht : T ≤ t)
      (hact : Act s i e0 t) : ¬ killed s (State.run s).l i := by
    change (State.run s).l[i]? = some (Info.active e0 t) at hact
    simp only [killed, hact]
    rintro (⟨e', hlt, hEq⟩ | ⟨j, n, hentry, hEq⟩)
    · have hneq := hK1 s (by dsimp [s2] at hs; omega) t
        (by dsimp [T] at ht; omega) e' hlt
      exact hneq hEq
    · have hneq := hK2 s (by dsimp [s2] at hs; omega) t
        (by dsimp [T] at ht; omega) j n hentry
      exact hneq hEq
  have P : ∀ k s i t, s2 ≤ s → Act s i e0 t → T - t ≤ k →
      ∃ i' t' s0, ∀ s', s0 ≤ s' → Act s' i' e0 t' := by
    intro k
    induction k with
    | zero =>
        intro s i t hs hact hbound
        have ht : T ≤ t := by omega
        rcases act_kill_or_forever hact with hforever | hkill
        · exact ⟨i, t, s, hforever⟩
        · rcases hkill with ⟨s', hs', hact', hk⟩
          exact (hnoKill (le_trans hs hs') ht hact' hk).elim
    | succ k ih =>
        intro s i t hs hact hbound
        rcases act_kill_or_forever hact with hforever | hkill
        · exact ⟨i, t, s, hforever⟩
        · rcases hkill with ⟨s', hs', hact', hk⟩
          obtain ⟨t', hgrow, hheir⟩ := act_heir hact' hk
          have hmeasure : T - t' ≤ k := by omega
          exact ih (s' + 1) ((State.run s').l.length + i) t'
            (by omega) hheir hmeasure
  have E_mono {s s' : ℕ} (hs : s ≤ s')
      (hE : ∃ i t, Act s i e0 t) : ∃ i t, Act s' i e0 t := by
    induction s' generalizing s with
    | zero =>
        have heq : s = 0 := by omega
        subst s
        exact hE
    | succ s' ih =>
        by_cases hle : s ≤ s'
        · rcases ih hle hE with ⟨i, t, hact⟩
          exact exists_act_succ ⟨i, t, hact⟩
        · have heq : s = s' + 1 := by omega
          subst s
          exact hE
  obtain ⟨s1, i1, t1, hact1⟩ := eventually_started hne
  let s3 := max s1 s2
  obtain ⟨i3, t3, hact3⟩ := E_mono (Nat.le_max_left _ _)
    ⟨i1, t1, hact1⟩
  exact P T s3 i3 t3 (Nat.le_max_right _ _) hact3 (Nat.sub_le _ _)

/-! ## Part F: limit sets -/

theorem Lim_reserved : Lim 0 = ∅ := by
  ext x
  simp [Lim, Vst, index0_reserved, Info.set]

theorem Lim_garbage {s i n : ℕ}
    (h : (State.run s).l[i]? = some (Info.garbage n)) :
    Lim i = {x | x < n} := by
  ext x
  constructor
  · rintro ⟨s', hx⟩
    let r := max s s'
    have hgarR : (State.run r).l[i]? = some (Info.garbage n) :=
      garbage_persist_le (Nat.le_max_left _ _) h
    have hxR : x ∈ Vst i r :=
      Vst_mono_le i (Nat.le_max_right _ _) hx
    have hset : Vst i r = Finset.range n := by
      simp [Vst, hgarR, Info.set]
    rw [hset] at hxR
    exact Finset.mem_range.mp hxR
  · intro hx
    refine ⟨s, ?_⟩
    simpa [Vst, h, Info.set] using (Finset.mem_range.mpr hx)

theorem Lim_perm {s0 i e t : ℕ}
    (h : ∀ s, s0 ≤ s → Act s i e t) : Lim i = W e := by
  ext x
  constructor
  · rintro ⟨s', hx⟩
    let r := max s0 s'
    have hact := h r (Nat.le_max_left _ _)
    change (State.run r).l[i]? = some (Info.active e t) at hact
    have hset : Vst i r = Ws e r := by
      simp [Vst, hact, Info.set]
    have hxR : x ∈ Vst i r :=
      Vst_mono_le i (Nat.le_max_right _ _) hx
    rw [hset] at hxR
    exact Ws_subset_W hxR
  · intro hxW
    obtain ⟨s', hx⟩ := (mem_W_iff e x).1 hxW
    let r := max s0 s'
    have hact := h r (Nat.le_max_left _ _)
    change (State.run r).l[i]? = some (Info.active e t) at hact
    have hset : Vst i r = Ws e r := by
      simp [Vst, hact, Info.set]
    have hxR : x ∈ Ws e r := Ws_mono_le (Nat.le_max_right _ _) hx
    refine ⟨r, ?_⟩
    rw [hset]
    exact hxR

theorem index_cases (i : ℕ) :
    i = 0 ∨ (∃ s n, (State.run s).l[i]? = some (Info.garbage n)) ∨
    ∃ e t s0, ∀ s, s0 ≤ s → Act s i e t := by
  have hlen : i < (State.run i).l.length := by
    have := len_run_ge i
    omega
  have hnotnone : (State.run i).l[i]? ≠ Option.none := by
    intro hnone
    have hbound := (List.getElem?_eq_none_iff).mp hnone
    omega
  cases hget : (State.run i).l[i]? with
  | none =>
      exact (hnotnone hget).elim
  | some info =>
      cases info with
      | reserved =>
          exact Or.inl (reserved_only_zero hget)
      | garbage n =>
          exact Or.inr (Or.inl ⟨i, n, hget⟩)
      | active e t =>
          rcases act_kill_or_forever hget with hforever | hkill
          · exact Or.inr (Or.inr ⟨e, t, i, hforever⟩)
          · rcases hkill with ⟨s', hs', hact, hk⟩
            rcases act_forward_killed hact hk with ⟨hgar, _⟩
            exact Or.inr (Or.inl ⟨s' + 1, max (State.run s').c (s' + 2) + i, hgar⟩)

/-! ## Part G: the combinatorial theorem
The limit sets comprise the universal set, distinct finite garbage sets, and
permanent copies. These cases give a unique index for each standard c.e. set.
-/

theorem Vshift_mono (i s : ℕ) : Vshift i s ⊆ Vshift i (s + 1) := by
  cases i with
  | zero =>
      exact Finset.range_mono (by omega)
  | succ i =>
      exact Vst_mono i s

theorem Vshift_zero_lim : {x | ∃ s, x ∈ Vshift 0 s} = Set.univ := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact ⟨x + 1, Finset.mem_range.mpr (by omega)⟩

theorem Vshift_succ_lim (i : ℕ) :
    {x | ∃ s, x ∈ Vshift (i + 1) s} = Lim i := by
  rfl

theorem friedberg_combinatorial : ∀ e, ∃! i, {x | ∃ s, x ∈ Vshift i s} = W e := by
  classical
  intro e
  let U : ℕ → Set ℕ := fun i => {x | ∃ s, x ∈ Vshift i s}
  have hzero_univ : U 0 = Set.univ := by
    change {x | ∃ s, x ∈ Vshift 0 s} = Set.univ
    exact Vshift_zero_lim
  have hsucc (i : ℕ) : U (i + 1) = Lim i := by
    change {x | ∃ s, x ∈ Vshift (i + 1) s} = Lim i
    exact Vshift_succ_lim i
  change ∃! i, U i = W e
  by_cases huniv : ∀ x, x ∈ W e
  · have hW : W e = Set.univ := Set.eq_univ_iff_forall.mpr huniv
    refine ⟨0, hzero_univ.trans hW.symm, ?_⟩
    intro k hk
    cases k with
    | zero => rfl
    | succ k =>
        have hlim : Lim k = Set.univ := by
          rw [hsucc] at hk
          rw [hW] at hk
          exact hk
        rcases index_cases k with hk0 | ⟨s, n, hgar⟩ | ⟨e', t, s0, hperm⟩
        · rw [hk0, Lim_reserved] at hlim
          have hfalse : (0 : ℕ) ∈ (∅ : Set ℕ) := by
            rw [hlim]
            exact Set.mem_univ 0
          simp at hfalse
        · have hn : n ∈ Lim k := by rw [hlim]; exact Set.mem_univ n
          rw [Lim_garbage hgar] at hn
          simp at hn
        · have hWe' : W e' = Set.univ := (Lim_perm hperm).symm.trans hlim
          have hall : ∀ x, x ∈ W e' := by
            intro x
            rw [hWe']
            exact Set.mem_univ x
          exact False.elim ((perm_not_univ hperm) hall)
  · by_cases hempty : W e = ∅
    · have hW := hempty
      have hchosen : U 1 = W e := by
        rw [hsucc, Lim_reserved, hW]
      refine ⟨1, hchosen, ?_⟩
      intro k hk
      cases k with
      | zero =>
          rw [hzero_univ, hW] at hk
          simp at hk
      | succ k =>
          have hlim : Lim k = ∅ := by
            rw [hsucc] at hk
            rw [hW] at hk
            exact hk
          rcases index_cases k with hk0 | ⟨s, n, hgar⟩ | ⟨e', t, s0, hperm⟩
          · rw [hk0, Lim_reserved] at hlim
            omega
          · have hn : 0 < n := by have := garbage_ge_two hgar; omega
            have hzero : (0 : ℕ) ∈ Lim k := by
              rw [Lim_garbage hgar]
              exact hn
            rw [hlim] at hzero
            simp at hzero
          · have hWe' : W e' = ∅ := (Lim_perm hperm).symm.trans hlim
            obtain ⟨x, hx⟩ := perm_nonempty hperm
            rw [hWe'] at hx
            exact False.elim hx
    · have hne : ∃ x, x ∈ W e := by
        by_contra h
        have hnot : ∀ x, x ∉ W e := by simpa using h
        apply hempty
        ext x
        simp [hnot x]
      by_cases hgarb : ∃ s j n, (State.run s).l[j]? = some (Info.garbage n) ∧
          W e = {x | x < n}
      · rcases hgarb with ⟨s, j, n, hj, hW⟩
        have hchosen : U (j + 1) = W e := by
          rw [hsucc, Lim_garbage hj]
          exact hW.symm
        refine ⟨j + 1, hchosen, ?_⟩
        intro k hk
        cases k with
        | zero =>
            rw [hzero_univ, hW] at hk
            have hnmem : n ∈ (Set.univ : Set ℕ) := Set.mem_univ n
            rw [hk] at hnmem
            simp at hnmem
        | succ k =>
            have hlim : Lim k = W e := by
              rw [hsucc] at hk
              exact hk
            rcases index_cases k with hk0 | ⟨s', n', hgar'⟩ |
              ⟨e', t', s0', hperm⟩
            · have : Lim 0 = W e := by simpa [hk0] using hlim
              rw [Lim_reserved] at this
              have hn : 0 < n := by have := garbage_ge_two hj; omega
              have hfalse : (0 : ℕ) ∈ (∅ : Set ℕ) := by
                rw [this, hW]
                exact hn
              simp at hfalse
            · have hsegments : {x | x < n'} = {x | x < n} := by
                calc
                  {x | x < n'} = Lim k := (Lim_garbage hgar').symm
                  _ = W e := hlim
                  _ = {x | x < n} := hW
              have hnn : n' = n := by
                by_contra hneq
                by_cases hlt : n' < n
                · have hmem := congrArg (fun A : Set ℕ => n' ∈ A) hsegments
                  simp [hlt] at hmem
                · have hlt' : n < n' := by omega
                  have hmem := congrArg (fun A : Set ℕ => n ∈ A) hsegments
                  simp [hlt'] at hmem
              let r := max s s'
              have hgarR := garbage_persist_le (Nat.le_max_left s s') hj
              have hgar'R := garbage_persist_le (Nat.le_max_right s s') hgar'
              have hidx : k = j := by
                by_contra hneidx
                have hneq := garbage_inj r j k n n' hgarR hgar'R (Ne.symm hneidx)
                exact hneq hnn.symm
              omega
            · have hWe' : W e' = {x | x < n} :=
                (Lim_perm hperm).symm.trans hlim |>.trans hW
              exact False.elim ((perm_not_garbage hperm s j n hj) hWe')
      · have hnoGar : ∀ s j n, (State.run s).l[j]? = some (Info.garbage n) →
            W e ≠ {x | x < n} := by
          intro s j n hj hEq
          exact hgarb ⟨s, j, n, hj, hEq⟩
        let P : ℕ → Prop := fun q => W q = W e
        have hPex : ∃ q, P q := ⟨e, rfl⟩
        let e0 := Nat.find hPex
        have hPe0 : W e0 = W e := Nat.find_spec hPex
        have hmin : ∀ e', e' < e0 → W e' ≠ W e0 := by
          intro e' hlt heq
          have hle := Nat.find_min' hPex (show P e' by
            change W e' = W e
            rw [heq, hPe0])
          omega
        have hgar0 : ∀ s j n, (State.run s).l[j]? = some (Info.garbage n) →
            W e0 ≠ {x | x < n} := by
          intro s j n hj heq
          apply hnoGar s j n hj
          exact hPe0.symm.trans heq
        obtain ⟨i, t, s0, hperm⟩ := perm_exists hmin
          (by simpa [hPe0] using (show ¬ ∀ x, x ∈ W e from huniv))
          (by simpa [hPe0] using hne) hgar0
        have hchosen : U (i + 1) = W e := by
          rw [hsucc, Lim_perm hperm, hPe0]
        refine ⟨i + 1, hchosen, ?_⟩
        intro k hk
        cases k with
        | zero =>
            rw [hzero_univ] at hk
            have hall : ∀ x, x ∈ W e := by
              intro x
              have hx : x ∈ Set.univ := Set.mem_univ x
              rw [hk] at hx
              exact hx
            exact False.elim (huniv hall)
        | succ k =>
            have hlim : Lim k = W e := by
              rw [hsucc] at hk
              exact hk
            rcases index_cases k with hk0 | ⟨s, n, hgar⟩ |
              ⟨e', t', s0', hperm'⟩
            · have hEmpty : Lim 0 = W e := by simpa [hk0] using hlim
              rw [Lim_reserved] at hEmpty
              obtain ⟨x, hx⟩ := hne
              have hfalse : x ∈ (∅ : Set ℕ) := by rw [hEmpty]; exact hx
              exact False.elim (by simp at hfalse)
            · have hEq : W e = {x | x < n} := hlim.symm.trans (Lim_garbage hgar)
              exact False.elim ((hnoGar s k n hgar) hEq)
            · have hWe'e0 : W e' = W e0 :=
                (Lim_perm hperm').symm.trans hlim |>.trans hPe0.symm
              have hle : e0 ≤ e' := by
                by_contra hn
                have hlt : e' < e0 := Nat.lt_of_not_ge hn
                have hle := Nat.find_min' hPex (show P e' by
                  change W e' = W e
                  exact hWe'e0.trans hPe0)
                omega
              have hle' : e' ≤ e0 := by
                by_contra hn
                have hlt : e0 < e' := Nat.lt_of_not_ge hn
                exact (perm_min hperm' e0 hlt) hWe'e0.symm
              have heq : e' = e0 := Nat.le_antisymm hle' hle
              subst e'
              let r := max s0 s0'
              have hsame := act_unique (hperm r (Nat.le_max_left s0 s0'))
                (hperm' r (Nat.le_max_right s0 s0'))
              omega
end

/-! ## Computability of the stages
A numeric shadow uses bounded tests and tracks the original construction.
Its primitive recursiveness yields computability of stage membership.
-/

/-! ## Part 1. Shadow definitions -/

/-- Triples of naturals, used as a numeric shadow of `Info`. -/
abbrev Tri : Type := ℕ × ℕ × ℕ

/-- Shadow of `Info`: `reserved ↦ (0,0,0)`, `active e t ↦ (1,e,t)`, `garbage n ↦ (2,n,0)`. -/
def Info.toS : Info → Tri
  | Info.reserved => (0, 0, 0)
  | Info.active e t => (1, e, t)
  | Info.garbage n => (2, n, 0)

/-- Shadow of a state: counter and list of triples. -/
def State.toS (σ : State) : ℕ × List Tri := (σ.c, σ.l.map Info.toS)

/-- Boolean version of `x ∈ Ws e s`. -/
def wsB (e s x : ℕ) : Bool :=
  decide (x < s) && (Code.evaln s (Code.ofNatCode e) x).isSome

/-- `wsB` at stage `s + 1`, argument order `(s, e, x)`. -/
def wsB1 (s e x : ℕ) : Bool := wsB e (s + 1) x

/-- Boolean version of `(Ws e' (s+1)).filter (· < t) = (Ws e (s+1)).filter (· < t)`. -/
def eqWW (s e' e t : ℕ) : Bool :=
  (List.range t).all fun x => decide (wsB1 s e' x = wsB1 s e x)

/-- Boolean version of `(Finset.range n).filter (· < t) = (Ws e (s+1)).filter (· < t)`. -/
def eqGW (s n e t : ℕ) : Bool :=
  (List.range t).all fun x => decide (decide (x < n) = wsB1 s e x)

/-- Boolean version of `killed`, with the entry `q` (the shadow of `l[i]?`) passed explicitly. -/
def killedQ (s : ℕ) (l : List Tri) (q : Tri) : Bool :=
  decide (q.1 = 1) &&
    (((List.range q.2.1).any fun e' => eqWW s e' q.2.1 q.2.2) ||
     (l.any fun r => decide (r.1 = 2) && eqGW s r.2.1 q.2.1 q.2.2))

/-- Boolean version of `killed s l i` on a shadow list. -/
def killedB (s : ℕ) (l : List Tri) (i : ℕ) : Bool := killedQ s l (l.getD i (0, 0, 0))

/-- Shadow of `killStep`. -/
def killStepS (base s : ℕ) (l : List Tri) : List Tri :=
  (List.range l.length).map fun i =>
    cond (killedB s l i) (2, base + i, 0) (l.getD i (0, 0, 0))

/-- Shadow of `heirSlots`. -/
def heirSlotsS (base s : ℕ) (l : List Tri) : List Tri :=
  (List.range l.length).map fun j =>
    cond (killedB s l j) (1, (l.getD j (0, 0, 0)).2.1, base + j)
      (2, base + l.length + j, 0)

/-- `(Ws e (s+1)).Nonempty`, as a Bool. -/
def neB (s e : ℕ) : Bool := (List.range (s + 1)).any fun x => wsB1 s e x

/-- "some entry of the shadow list is `active e _`", as a Bool. -/
def hasActB (l : List Tri) (e : ℕ) : Bool :=
  l.any fun r => decide (r.1 = 1) && decide (r.2.1 = e)

/-- Shadow of `startIdx`. -/
def startIdxS (s : ℕ) (l : List Tri) : Option ℕ :=
  (List.range (s + 1)).find? fun e => neB s e && !(hasActB l e)

/-- Shadow of `max σ.c (s + 2)`. -/
def baseS (s c : ℕ) : ℕ := cond (decide (c ≤ s + 2)) (s + 2) c

/-- The new slot, given `base`, the old length `n`, and the result `r` of `startIdxS`. -/
def slotS (base n : ℕ) (r : Option ℕ) : Tri :=
  cond r.isSome (1, r.getD 0, base + 2 * n) (2, base + 2 * n, 0)

/-- Shadow of `killStep ++ heirSlots`. -/
def L1S (s c : ℕ) (l : List Tri) : List Tri :=
  killStepS (baseS s c) s l ++ heirSlotsS (baseS s c) s l

/-- Shadow of `State.step`. -/
def stepS (s : ℕ) (σ : ℕ × List Tri) : ℕ × List Tri :=
  (baseS s σ.1 + 2 * σ.2.length + 1,
   L1S s σ.1 σ.2 ++
     [slotS (baseS s σ.1) σ.2.length (startIdxS s (L1S s σ.1 σ.2))])

/-- Shadow of `State.run`. -/
def runS : ℕ → ℕ × List Tri
  | 0 => (0, [(0, 0, 0)])
  | s + 1 => stepS s (runS s)

/-- Membership of `x` in the set carried by the shadow entry `q` at stage `s`. -/
def infoMemS (s : ℕ) (q : Tri) (x : ℕ) : Bool :=
  (decide (q.1 = 1) && wsB q.2.1 s x) || (decide (q.1 = 2) && decide (x < q.2.1))

/-- Shadow of `x ∈ Vshift i s`. -/
def memS (i s x : ℕ) : Bool :=
  cond (decide (i = 0)) (decide (x < s))
    (infoMemS s ((runS s).2.getD (i - 1) (0, 0, 0)) x)

/-! ## Part 2. The shadow agrees with the real construction (no computability here) -/

/-- English: unfold both sides; `x ∈ Finset.filter p (Finset.range s) ↔ x ∈ range s ∧ p x`,
and `decide (x < s) && b = true ↔ x < s ∧ b = true`. -/
theorem wsB_iff (e s x : ℕ) : wsB e s x = true ↔ x ∈ Ws e s := by
  simp [wsB, Ws]

theorem wsB1_iff (s e x : ℕ) : wsB1 s e x = true ↔ x ∈ Ws e (s + 1) := by
  simpa [wsB1] using wsB_iff e (s + 1) x

/-- English: `List.all_eq_true` turns the left side into `∀ x < t, wsB1 s e' x = wsB1 s e x`.
Forward: extensionality on the two filters; for `x < t` use `wsB1_iff` to move between
`Bool` equality and membership. Backward: for `x < t` the filter equality gives
`x ∈ Ws e' (s+1) ↔ x ∈ Ws e (s+1)`; then `Bool.eq_iff_iff` and `wsB1_iff`. -/
theorem eqWW_iff (s e' e t : ℕ) :
    eqWW s e' e t = true ↔
      (Ws e' (s + 1)).filter (· < t) = (Ws e (s + 1)).filter (· < t) := by
  unfold eqWW
  rw [List.all_eq_true]
  constructor
  · intro h
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hxt⟩
      have h1 := h x (List.mem_range.mpr hxt)
      have h2 : wsB1 s e' x = wsB1 s e x := of_decide_eq_true h1
      have h3 : wsB1 s e' x = true := (wsB1_iff s e' x).mpr hx
      rw [h2] at h3
      exact ⟨(wsB1_iff s e x).mp h3, hxt⟩
    · rintro ⟨hx, hxt⟩
      have h1 := h x (List.mem_range.mpr hxt)
      have h2 : wsB1 s e' x = wsB1 s e x := of_decide_eq_true h1
      have h3 : wsB1 s e x = true := (wsB1_iff s e x).mpr hx
      rw [← h2] at h3
      exact ⟨(wsB1_iff s e' x).mp h3, hxt⟩
  · intro h x hx
    have hxt : x < t := List.mem_range.mp hx
    have key : x ∈ Ws e' (s + 1) ↔ x ∈ Ws e (s + 1) := by
      have := Finset.ext_iff.mp h x
      simpa [Finset.mem_filter, hxt] using this
    apply decide_eq_true
    rw [Bool.eq_iff_iff, wsB1_iff, wsB1_iff]
    exact key

/-- English: same proof as `eqWW_iff`, with `x ∈ Ws e' (s+1)` replaced by `x < n`
(`Finset.mem_range`, `decide_eq_true_eq`). -/
theorem eqGW_iff (s n e t : ℕ) :
    eqGW s n e t = true ↔
      (Finset.range n).filter (· < t) = (Ws e (s + 1)).filter (· < t) := by
  unfold eqGW
  rw [List.all_eq_true]
  constructor
  · intro h
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hx, hxt⟩
      have h1 := h x (List.mem_range.mpr hxt)
      have h2 : decide (x < n) = wsB1 s e x := of_decide_eq_true h1
      have h3 : decide (x < n) = true := decide_eq_true hx
      rw [h2] at h3
      exact ⟨(wsB1_iff s e x).mp h3, hxt⟩
    · rintro ⟨hx, hxt⟩
      have h1 := h x (List.mem_range.mpr hxt)
      have h2 : decide (x < n) = wsB1 s e x := of_decide_eq_true h1
      have h3 : wsB1 s e x = true := (wsB1_iff s e x).mpr hx
      rw [← h2] at h3
      exact ⟨of_decide_eq_true h3, hxt⟩
  · intro h x hx
    have hxt : x < t := List.mem_range.mp hx
    have key : x < n ↔ x ∈ Ws e (s + 1) := by
      have := Finset.ext_iff.mp h x
      simpa [Finset.mem_filter, Finset.mem_range, hxt] using this
    apply decide_eq_true
    rw [Bool.eq_iff_iff, wsB1_iff]
    simpa using key

/-- English: unfold `killed`; the first match arm gives the claim, the fallback arm is `False`. -/
theorem killed_active {s : ℕ} {l : List Info} {i : ℕ} (h : killed s l i) :
    ∃ e t, l[i]? = some (Info.active e t) := by
  unfold killed at h
  split at h
  · rename_i e t heq
    exact ⟨e, t, heq⟩
  · exact h.elim

/-- English: `List.getD_eq_getElem?_getD`, `List.getElem?_map`, then cases on `l[i]?`. -/
theorem getD_map_toS (l : List Info) (i : ℕ) :
    (l.map Info.toS).getD i (0, 0, 0) = Info.toS (l.getD i Info.reserved) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp [Info.toS]

/-- English. Unfold `killedB`, rewrite with `getD_map_toS`, and case on `l[i]?`.
* `none`, `some reserved`, `some (garbage n)`: the shadow entry has tag 0 or 2, so `killedQ` is
  `false`; and `killed` is `False` (fallback arm of its `match`).
* `some (active e t)`: the shadow entry is `(1, e, t)`, so `killedQ` is `A || B` with
  `A = (List.range e).any (fun e' => eqWW s e' e t)` and
  `B = (l.map toS).any (fun r => decide (r.1 = 2) && eqGW s r.2.1 e t)`.
  `A = true ↔ ∃ e' < e, filters equal` by `List.any_eq_true`, `List.mem_range`, `eqWW_iff`.
  `B = true ↔ ∃ j n, l[j]? = some (garbage n) ∧ filters equal`: an element `r` of `l.map toS`
  with tag 2 is `toS (garbage n)`, i.e. `garbage n ∈ l`, and `List.mem_iff_getElem?` gives `j`;
  conversely use `List.mem_map_of_mem`. Use `eqGW_iff`. -/
theorem killedB_iff (s : ℕ) (l : List Info) (i : ℕ) :
    killedB s (l.map Info.toS) i = true ↔ killed s l i := by
  classical
  unfold killedB
  rw [getD_map_toS]
  have hgd : l.getD i Info.reserved = (l[i]?).getD Info.reserved := by
    simp [List.getD_eq_getElem?_getD]
  unfold killed
  cases hli : l[i]? with
  | none => simp [hli, killedQ, Info.toS]
  | some info =>
    cases info with
    | reserved => simp [hli, killedQ, Info.toS]
    | garbage n => simp [hli, killedQ, Info.toS]
    | active e t =>
      simp only [hgd, hli, Option.getD_some, Info.toS, killedQ, decide_true, Bool.true_and,
        Bool.or_eq_true, List.any_eq_true, List.mem_range, eqWW_iff]
      apply or_congr Iff.rfl
      constructor
      · rintro ⟨r, hr, h⟩
        rw [List.mem_map] at hr
        obtain ⟨info', hinfo', rfl⟩ := hr
        cases info' with
        | reserved => simp [Info.toS] at h
        | active e' t' => simp [Info.toS] at h
        | garbage n =>
          simp only [Info.toS, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hinfo'
          exact ⟨j, n, hj, (eqGW_iff s n e t).mp h.2⟩
      · rintro ⟨j, n, hj, h⟩
        have hmem : Info.garbage n ∈ l := List.mem_iff_getElem?.mpr ⟨j, hj⟩
        refine ⟨Info.toS (Info.garbage n), List.mem_map_of_mem hmem, ?_⟩
        simp [Info.toS, (eqGW_iff s n e t).mpr h]

/-- English: unfold both, `List.length_map`, `List.map_map`, `List.map_congr_left`; then for each
`i` split on `killed s l i`, using `killedB_iff` to rewrite the Bool, and `getD_map_toS`
in the unkilled case. -/
theorem killStepS_eq (base s : ℕ) (l : List Info) :
    killStepS base s (l.map Info.toS) = (killStep base s l).map Info.toS := by
  classical
  unfold killStepS killStep
  rw [List.length_map, List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp]
  by_cases hk : killed s l i
  · have hkb : killedB s (l.map Info.toS) i = true := (killedB_iff s l i).mpr hk
    rw [ite_eq_left hk, hkb]
    rfl
  · have hkb : killedB s (l.map Info.toS) i = false := by
      cases h : killedB s (l.map Info.toS) i
      · rfl
      · exact absurd ((killedB_iff s l i).mp h) hk
    rw [ite_eq_right hk, hkb]
    exact getD_map_toS l i

/-- English: as `killStepS_eq`. If `killed s l j`, then `killed_active` gives
`l[j]? = some (active e t)`, the real `match` returns `active e (base + j)` and the shadow
returns `(1, e, base + j)` (the middle component is
`((l.map toS).getD j (0,0,0)).2.1 = e` by `getD_map_toS`). If not killed, both sides are
`garbage (base + l.length + j)` (use `List.length_map`). -/
theorem heirSlotsS_eq (base s : ℕ) (l : List Info) :
    heirSlotsS base s (l.map Info.toS) = (heirSlots base s l).map Info.toS := by
  classical
  unfold heirSlotsS heirSlots
  rw [List.length_map, List.map_map]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp]
  by_cases hk : killed s l j
  · obtain ⟨e, t, hj⟩ := killed_active hk
    have hkb : killedB s (l.map Info.toS) j = true := (killedB_iff s l j).mpr hk
    have hgd : (l.map Info.toS).getD j (0, 0, 0) = (1, e, t) := by
      rw [getD_map_toS]
      simp [List.getD_eq_getElem?_getD, hj, Info.toS]
    rw [ite_eq_left hk, hkb, hgd]
    simp [hj, Info.toS]
  · have hkb : killedB s (l.map Info.toS) j = false := by
      cases h : killedB s (l.map Info.toS) j
      · rfl
      · exact absurd ((killedB_iff s l j).mp h) hk
    rw [ite_eq_right hk, hkb]
    rfl

theorem neB_iff (s e : ℕ) : neB s e = true ↔ (Ws e (s + 1)).Nonempty := by
  unfold neB
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, _, hx⟩
    exact ⟨x, (wsB1_iff s e x).mp hx⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, List.mem_range.mpr ?_, (wsB1_iff s e x).mpr hx⟩
    exact Finset.mem_range.mp (Ws_subset_range e (s + 1) hx)

theorem hasActB_iff (l : List Info) (e : ℕ) :
    hasActB (l.map Info.toS) e = true ↔
      ∃ (i : ℕ) (t : ℕ), l[i]? = some (Info.active e t) := by
  unfold hasActB
  rw [List.any_eq_true]
  constructor
  · rintro ⟨r, hr, h⟩
    rw [List.mem_map] at hr
    obtain ⟨info, hinfo, rfl⟩ := hr
    cases info with
    | reserved => simp [Info.toS] at h
    | garbage n => simp [Info.toS] at h
    | active e' t =>
      simp only [Info.toS, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨j, hj⟩ :=
        (List.mem_iff_getElem? (a := Info.active e' t) (l := l)).mp hinfo
      have he : e' = e := of_decide_eq_true h.2
      subst he
      exact ⟨j, t, hj⟩
  · rintro ⟨i, t, hi⟩
    have hmem : Info.active e t ∈ l :=
      (List.mem_iff_getElem? (a := Info.active e t) (l := l)).mpr ⟨i, hi⟩
    exact ⟨Info.toS (Info.active e t), List.mem_map_of_mem hmem, by simp [Info.toS]⟩

/-- English: both sides are `(List.range (s+1)).find? _`. Show the two predicates are equal
as functions `ℕ → Bool` (`funext e`, `Bool.eq_iff_iff`, `neB_iff`, `hasActB_iff`,
`decide_eq_true_iff`, `Bool.not_eq_true`), then `congr`. -/
theorem startIdxS_eq (s : ℕ) (l : List Info) :
    startIdxS s (l.map Info.toS) = startIdx s l := by
  classical
  unfold startIdxS startIdx
  congr 1
  funext e
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, neB_iff]
  constructor
  · rintro ⟨hne, hno⟩
    refine ⟨hne, fun hex => ?_⟩
    have := (hasActB_iff l e).mpr hex
    rw [this] at hno
    cases hno
  · rintro ⟨hne, hno⟩
    refine ⟨hne, ?_⟩
    cases h : hasActB (l.map Info.toS) e
    · rfl
    · exact absurd ((hasActB_iff l e).mp h) hno

theorem baseS_eq (s c : ℕ) : baseS s c = max c (s + 2) := by
  unfold baseS
  by_cases h : c ≤ s + 2
  · simp [h]
  · have h' : s + 2 ≤ c := by omega
    simp [h, max_eq_left h']

/-- The next state has the specified counter and entry list. -/
theorem step_l_eq (s : ℕ) (σ : State) :
    (σ.step s).l =
      (killStep (max σ.c (s + 2)) s σ.l ++ heirSlots (max σ.c (s + 2)) s σ.l) ++
        [match startIdx s (killStep (max σ.c (s + 2)) s σ.l ++
              heirSlots (max σ.c (s + 2)) s σ.l) with
          | some e => Info.active e (max σ.c (s + 2) + 2 * σ.l.length)
          | Option.none => Info.garbage (max σ.c (s + 2) + 2 * σ.l.length)] := rfl

/-- English. Put `l1 := killStep .. ++ heirSlots ..`. Then
`L1S s σ.c (σ.l.map toS) = l1.map toS` (`baseS_eq`, `killStepS_eq`, `heirSlotsS_eq`,
`List.map_append`), `startIdxS s (l1.map toS) = startIdx s l1` (`startIdxS_eq`), the counters agree
(`step_c`, `baseS_eq`, `List.length_map`), and the lists agree (`step_l_eq`, `List.map_append`),
where the last entry is checked by cases on `startIdx s l1`:
`none ↦ (2, base + 2n, 0) = toS (garbage ..)`, `some e ↦ (1, e, base + 2n) = toS (active e ..)`. -/
theorem stepS_eq (s : ℕ) (σ : State) : stepS s σ.toS = (σ.step s).toS := by
  classical
  have hb : baseS s σ.c = max σ.c (s + 2) := baseS_eq s σ.c
  have hL1 : L1S s σ.c (σ.l.map Info.toS) =
      (killStep (max σ.c (s + 2)) s σ.l ++ heirSlots (max σ.c (s + 2)) s σ.l).map Info.toS := by
    unfold L1S
    rw [hb, killStepS_eq, heirSlotsS_eq, List.map_append]
  have hst := startIdxS_eq s (killStep (max σ.c (s + 2)) s σ.l ++
      heirSlots (max σ.c (s + 2)) s σ.l)
  have hc : (σ.step s).c = max σ.c (s + 2) + 2 * σ.l.length + 1 := step_c s σ
  have hl := step_l_eq s σ
  apply Prod.ext
  · show baseS s σ.c + 2 * (σ.l.map Info.toS).length + 1 = (σ.step s).c
    rw [hc, hb, List.length_map]
  · show L1S s σ.c (σ.l.map Info.toS) ++
        [slotS (baseS s σ.c) (σ.l.map Info.toS).length
          (startIdxS s (L1S s σ.c (σ.l.map Info.toS)))] = ((σ.step s).l).map Info.toS
    rw [hL1, hst, hl, List.map_append, hb, List.length_map]
    cases hs : startIdx s (killStep (max σ.c (s + 2)) s σ.l ++
        heirSlots (max σ.c (s + 2)) s σ.l) with
    | none => simp [slotS, Info.toS]
    | some e => simp [slotS, Info.toS]

/-- English: induction on `s`. Zero: both sides are `(0, [(0,0,0)])` (`rfl`).
Succ: `State.run (s+1) = (State.run s).step s`, then `stepS_eq`. -/
theorem runS_eq (s : ℕ) : runS s = (State.run s).toS := by
  induction s with
  | zero => rfl
  | succ s ih =>
    show stepS s (runS s) = ((State.run s).step s).toS
    rw [ih]
    exact stepS_eq s (State.run s)

/-- English: case on the option; the four cases are `simp [infoMemS, Info.toS, Info.set]`;
for `active e t` use `wsB_iff`; for `garbage n` use `Finset.mem_range`. -/
theorem infoMemS_iff (s x : ℕ) (o : Option Info) :
    infoMemS s ((o.map Info.toS).getD (0, 0, 0)) x = true ↔
      x ∈ (match o with
            | some st => st.set s
            | Option.none => (∅ : Finset ℕ)) := by
  cases o with
  | none => simp [infoMemS]
  | some st =>
    cases st with
    | reserved => simp [infoMemS, Info.toS, Info.set]
    | active e t => simp [infoMemS, Info.toS, Info.set, wsB_iff]
    | garbage n =>
      simp [infoMemS, Info.toS, Info.set, Finset.mem_range]
      constructor
      · exact of_decide_eq_true
      · exact decide_eq_true

/-- English. `i = 0`: `memS` is `decide (x < s)` and `Vshift 0 s = Finset.range s`.
`i = k + 1`: `i - 1 = k`, `decide (k+1 = 0) = false`; by `runS_eq`,
`(runS s).2.getD k d = (((State.run s).l[k]?).map toS).getD d`; then `infoMemS_iff`;
and `Vshift (k+1) s = Vst k s` unfolds to the same `match`. -/
theorem memS_iff (i s x : ℕ) : memS i s x = true ↔ x ∈ Vshift i s := by
  cases i with
  | zero => simp [memS, Vshift]
  | succ i =>
    have h1 : (runS s).2.getD i (0, 0, 0) =
        (((State.run s).l[i]?).map Info.toS).getD (0, 0, 0) := by
      rw [runS_eq]
      simp [State.toS, List.getD_eq_getElem?_getD, List.getElem?_map]
    have h2 := infoMemS_iff s x ((State.run s).l[i]?)
    have h3 : memS (i + 1) s x = infoMemS s ((runS s).2.getD i (0, 0, 0)) x := by
      simp [memS]
    rw [h3, h1, h2]
    simp [Vshift, Vst]

/-! ## Part 3. Generic `Primrec` toolkit -/

theorem primrec_decide_eq {α γ : Type*} [Primcodable α] [Primcodable γ] [DecidableEq γ]
    {f g : α → γ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => decide (f a = g a) := by
  exact (Primrec.eq.comp hf hg).decide

theorem primrec_decide_lt {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec fun a => decide (f a < g a) := by
  exact (Primrec.nat_lt.comp hf hg).decide

theorem primrec_decide_le {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec fun a => decide (f a ≤ g a) := by
  exact (Primrec.nat_le.comp hf hg).decide

theorem foldl_and_eq {δ : Type*} (p : δ → Bool) (l : List δ) (b : Bool) :
    l.foldl (fun s x => s && p x) b = (b && l.all p) := by
  induction l generalizing b with
  | nil => simp
  | cons x l ih => simp [List.foldl_cons, List.all_cons, ih, Bool.and_assoc]

theorem foldl_or_eq {δ : Type*} (p : δ → Bool) (l : List δ) (b : Bool) :
    l.foldl (fun s x => s || p x) b = (b || l.any p) := by
  induction l generalizing b with
  | nil => simp
  | cons x l ih => simp [List.foldl_cons, List.any_cons, ih, Bool.or_assoc]

/-- English: `List.all l p = l.foldl (fun s x => s && p x) true` (`foldl_and_eq`), and
`Primrec.list_foldl` applies. -/
theorem primrec_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).all (p a) := by
  have hstep : Primrec₂ fun (a : α) (sb : Bool × β) => sb.1 && p a sb.2 :=
    Primrec.and.comp (Primrec.fst.comp Primrec.snd)
      (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
  have h := Primrec.list_foldl hf (Primrec.const true) hstep
  refine h.of_eq fun a => ?_
  simp [foldl_and_eq]

theorem primrec_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).any (p a) := by
  have hstep : Primrec₂ fun (a : α) (sb : Bool × β) => sb.1 || p a sb.2 :=
    Primrec.or.comp (Primrec.fst.comp Primrec.snd)
      (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
  have h := Primrec.list_foldl hf (Primrec.const false) hstep
  refine h.of_eq fun a => ?_
  simp [foldl_or_eq]

/-- English: induction on `n` with `List.range_succ`, `List.foldl_append`, `List.find?_append`,
and a case split on `(List.range n).find? p`. -/
theorem find?_range_foldl (p : ℕ → Bool) (n : ℕ) :
    (List.range n).foldl
      (fun acc x => cond acc.isSome acc (cond (p x) (some x) Option.none)) Option.none =
    (List.range n).find? p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, List.find?_append]
    cases h : (List.range n).find? p with
    | none => by_cases hp : p n <;> simp [hp, List.find?]
    | some y => simp

theorem primrec_find?_range {α : Type*} [Primcodable α] {f : α → ℕ} {p : α → ℕ → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (List.range (f a)).find? (p a) := by
  have hstep : Primrec₂ fun (a : α) (ax : Option ℕ × ℕ) =>
      cond ax.1.isSome ax.1 (cond (p a ax.2) (some ax.2) Option.none) := by
    refine Primrec.cond (Primrec.option_isSome.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd) ?_
    exact Primrec.cond (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
      (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const Option.none)
  have h := Primrec.list_foldl (Primrec.list_range.comp hf)
    (Primrec.const (Option.none : Option ℕ)) hstep
  exact h.of_eq fun a => find?_range_foldl (p a) (f a)

/-! ## Part 4. The shadow functions are primitive recursive -/

section PrimPart
set_option maxHeartbeats 1000000

/-- Decoding natural numbers into program codes is primitive recursive. -/
theorem primrec_ofNatCode : Primrec Code.ofNatCode := by
  simpa only [Code.ofNatCode_eq] using (Primrec.ofNat Code)

theorem primrec_wsB : Primrec fun p : ℕ × ℕ × ℕ => wsB p.1 p.2.1 p.2.2 := by
  unfold wsB
  have h1 : Primrec fun p : ℕ × ℕ × ℕ => decide (p.2.2 < p.2.1) :=
    primrec_decide_lt (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)
  have harg : Primrec fun p : ℕ × ℕ × ℕ => ((p.2.1, Code.ofNatCode p.1), p.2.2) :=
    Primrec.pair
      (Primrec.pair (Primrec.fst.comp Primrec.snd) (primrec_ofNatCode.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd)
  have hev : Primrec fun p : ℕ × ℕ × ℕ =>
      Code.evaln p.2.1 (Code.ofNatCode p.1) p.2.2 :=
    Code.primrec_evaln.comp harg
  exact Primrec.and.comp h1 (Primrec.option_isSome.comp hev)

theorem primrec_wsB1 : Primrec fun p : ℕ × ℕ × ℕ => wsB1 p.1 p.2.1 p.2.2 := by
  unfold wsB1
  exact primrec_wsB.comp
    (Primrec.pair (Primrec.fst.comp Primrec.snd)
      (Primrec.pair (Primrec.succ.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))

theorem primrec_eqWW :
    Primrec fun a : ℕ × ℕ × ℕ × ℕ => eqWW a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  unfold eqWW
  refine primrec_list_all (f := fun a : ℕ × ℕ × ℕ × ℕ => List.range a.2.2.2)
    (p := fun (a : ℕ × ℕ × ℕ × ℕ) (x : ℕ) =>
      decide (wsB1 a.1 a.2.1 x = wsB1 a.1 a.2.2.1 x)) ?_ ?_
  · exact Primrec.list_range.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  · have hA : Primrec fun q : (ℕ × ℕ × ℕ × ℕ) × ℕ => wsB1 q.1.1 q.1.2.1 q.2 :=
      primrec_wsB1.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))
    have hB : Primrec fun q : (ℕ × ℕ × ℕ × ℕ) × ℕ => wsB1 q.1.1 q.1.2.2.1 q.2 :=
      primrec_wsB1.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd))
    exact primrec_decide_eq hA hB

theorem primrec_eqGW :
    Primrec fun a : ℕ × ℕ × ℕ × ℕ => eqGW a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  unfold eqGW
  refine primrec_list_all (f := fun a : ℕ × ℕ × ℕ × ℕ => List.range a.2.2.2)
    (p := fun (a : ℕ × ℕ × ℕ × ℕ) (x : ℕ) =>
      decide (decide (x < a.2.1) = wsB1 a.1 a.2.2.1 x)) ?_ ?_
  · exact Primrec.list_range.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  · have hA : Primrec fun q : (ℕ × ℕ × ℕ × ℕ) × ℕ => decide (q.2 < q.1.2.1) :=
      primrec_decide_lt Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    have hB : Primrec fun q : (ℕ × ℕ × ℕ × ℕ) × ℕ => wsB1 q.1.1 q.1.2.2.1 q.2 :=
      primrec_wsB1.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd))
    exact primrec_decide_eq hA hB

theorem primrec_killedQ :
    Primrec fun a : ℕ × List Tri × Tri => killedQ a.1 a.2.1 a.2.2 := by
  unfold killedQ
  have hs : Primrec fun a : ℕ × List Tri × Tri => a.1 := Primrec.fst
  have hl : Primrec fun a : ℕ × List Tri × Tri => a.2.1 := Primrec.fst.comp Primrec.snd
  have hq : Primrec fun a : ℕ × List Tri × Tri => a.2.2 := Primrec.snd.comp Primrec.snd
  have hq1 : Primrec fun a : ℕ × List Tri × Tri => a.2.2.1 := Primrec.fst.comp hq
  have hq2 : Primrec fun a : ℕ × List Tri × Tri => a.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp hq)
  have hq3 : Primrec fun a : ℕ × List Tri × Tri => a.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp hq)
  refine Primrec.and.comp (primrec_decide_eq hq1 (Primrec.const 1)) (Primrec.or.comp ?_ ?_)
  · refine primrec_list_any (f := fun a : ℕ × List Tri × Tri => List.range a.2.2.2.1)
      (p := fun (a : ℕ × List Tri × Tri) (e' : ℕ) => eqWW a.1 e' a.2.2.2.1 a.2.2.2.2)
      (Primrec.list_range.comp hq2) ?_
    exact primrec_eqWW.comp
      (Primrec.pair (hs.comp Primrec.fst)
        (Primrec.pair Primrec.snd
          (Primrec.pair (hq2.comp Primrec.fst) (hq3.comp Primrec.fst))))
  · refine primrec_list_any (f := fun a : ℕ × List Tri × Tri => a.2.1)
      (p := fun (a : ℕ × List Tri × Tri) (r : Tri) =>
        decide (r.1 = 2) && eqGW a.1 r.2.1 a.2.2.2.1 a.2.2.2.2) hl ?_
    have hr1 : Primrec fun q : (ℕ × List Tri × Tri) × Tri => q.2.1 :=
      Primrec.fst.comp Primrec.snd
    have hr2 : Primrec fun q : (ℕ × List Tri × Tri) × Tri => q.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    exact Primrec.and.comp (primrec_decide_eq hr1 (Primrec.const 2))
      (primrec_eqGW.comp
        (Primrec.pair (hs.comp Primrec.fst)
          (Primrec.pair hr2 (Primrec.pair (hq2.comp Primrec.fst) (hq3.comp Primrec.fst)))))

theorem primrec_killedB :
    Primrec fun a : ℕ × List Tri × ℕ => killedB a.1 a.2.1 a.2.2 := by
  unfold killedB
  exact primrec_killedQ.comp
    (Primrec.pair Primrec.fst
      (Primrec.pair (Primrec.fst.comp Primrec.snd)
        ((Primrec.list_getD (0, 0, 0)).comp (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp Primrec.snd))))

theorem primrec_killStepS :
    Primrec fun a : ℕ × ℕ × List Tri => killStepS a.1 a.2.1 a.2.2 := by
  unfold killStepS
  have hbase : Primrec fun a : ℕ × ℕ × List Tri => a.1 := Primrec.fst
  have hs : Primrec fun a : ℕ × ℕ × List Tri => a.2.1 := Primrec.fst.comp Primrec.snd
  have hl : Primrec fun a : ℕ × ℕ × List Tri => a.2.2 := Primrec.snd.comp Primrec.snd
  refine Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp hl)) ?_
  have hb' : Primrec fun q : (ℕ × ℕ × List Tri) × ℕ => q.1.1 := hbase.comp Primrec.fst
  have hs' : Primrec fun q : (ℕ × ℕ × List Tri) × ℕ => q.1.2.1 := hs.comp Primrec.fst
  have hl' : Primrec fun q : (ℕ × ℕ × List Tri) × ℕ => q.1.2.2 := hl.comp Primrec.fst
  have hi : Primrec fun q : (ℕ × ℕ × List Tri) × ℕ => q.2 := Primrec.snd
  refine Primrec.cond (primrec_killedB.comp (Primrec.pair hs' (Primrec.pair hl' hi))) ?_ ?_
  · exact Primrec.pair (Primrec.const 2)
      (Primrec.pair (Primrec.nat_add.comp hb' hi) (Primrec.const 0))
  · exact (Primrec.list_getD (0, 0, 0)).comp hl' hi

theorem primrec_heirSlotsS :
    Primrec fun a : ℕ × ℕ × List Tri => heirSlotsS a.1 a.2.1 a.2.2 := by
  unfold heirSlotsS
  have hbase : Primrec fun a : ℕ × ℕ × List Tri => a.1 := Primrec.fst
  have hs : Primrec fun a : ℕ × ℕ × List Tri => a.2.1 := Primrec.fst.comp Primrec.snd
  have hl : Primrec fun a : ℕ × ℕ × List Tri => a.2.2 := Primrec.snd.comp Primrec.snd
  refine Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp hl)) ?_
  have hb' : Primrec fun q : (ℕ × ℕ × List Tri) × ℕ => q.1.1 := hbase.comp Primrec.fst
  have hs' : Primrec fun q : (ℕ × ℕ × List Tri) × ℕ => q.1.2.1 := hs.comp Primrec.fst
  have hl' : Primrec fun q : (ℕ × ℕ × List Tri) × ℕ => q.1.2.2 := hl.comp Primrec.fst
  have hj : Primrec fun q : (ℕ × ℕ × List Tri) × ℕ => q.2 := Primrec.snd
  have hlen : Primrec fun q : (ℕ × ℕ × List Tri) × ℕ => q.1.2.2.length :=
    Primrec.list_length.comp hl'
  have hget : Primrec fun q : (ℕ × ℕ × List Tri) × ℕ => q.1.2.2.getD q.2 (0, 0, 0) :=
    (Primrec.list_getD (0, 0, 0)).comp hl' hj
  refine Primrec.cond (primrec_killedB.comp (Primrec.pair hs' (Primrec.pair hl' hj))) ?_ ?_
  · exact Primrec.pair (Primrec.const 1)
      (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp hget))
        (Primrec.nat_add.comp hb' hj))
  · exact Primrec.pair (Primrec.const 2)
      (Primrec.pair (Primrec.nat_add.comp (Primrec.nat_add.comp hb' hlen) hj)
        (Primrec.const 0))

theorem primrec_neB : Primrec fun a : ℕ × ℕ => neB a.1 a.2 := by
  unfold neB
  refine primrec_list_any (f := fun a : ℕ × ℕ => List.range (a.1 + 1))
    (p := fun (a : ℕ × ℕ) (x : ℕ) => wsB1 a.1 a.2 x)
    (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst)) ?_
  exact primrec_wsB1.comp
    (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))

theorem primrec_hasActB : Primrec fun a : List Tri × ℕ => hasActB a.1 a.2 := by
  unfold hasActB
  refine primrec_list_any (f := fun a : List Tri × ℕ => a.1)
    (p := fun (a : List Tri × ℕ) (r : Tri) => decide (r.1 = 1) && decide (r.2.1 = a.2))
    Primrec.fst ?_
  exact Primrec.and.comp
    (primrec_decide_eq (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
    (primrec_decide_eq (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.fst))

theorem primrec_startIdxS : Primrec fun a : ℕ × List Tri => startIdxS a.1 a.2 := by
  unfold startIdxS
  refine primrec_find?_range (f := fun a : ℕ × List Tri => a.1 + 1)
    (p := fun (a : ℕ × List Tri) (e : ℕ) => neB a.1 e && !(hasActB a.2 e))
    (Primrec.succ.comp Primrec.fst) ?_
  exact Primrec.and.comp
    (primrec_neB.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))
    (Primrec.not.comp
      (primrec_hasActB.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)))

theorem primrec_baseS : Primrec fun a : ℕ × ℕ => baseS a.1 a.2 := by
  unfold baseS
  have hs2 : Primrec fun a : ℕ × ℕ => a.1 + 2 :=
    Primrec.nat_add.comp Primrec.fst (Primrec.const 2)
  exact Primrec.cond (primrec_decide_le Primrec.snd hs2) hs2 Primrec.snd

theorem primrec_slotS : Primrec fun a : ℕ × ℕ × Option ℕ => slotS a.1 a.2.1 a.2.2 := by
  unfold slotS
  have hb : Primrec fun a : ℕ × ℕ × Option ℕ => a.1 := Primrec.fst
  have hn : Primrec fun a : ℕ × ℕ × Option ℕ => a.2.1 := Primrec.fst.comp Primrec.snd
  have hr : Primrec fun a : ℕ × ℕ × Option ℕ => a.2.2 := Primrec.snd.comp Primrec.snd
  have h2n : Primrec fun a : ℕ × ℕ × Option ℕ => a.1 + 2 * a.2.1 :=
    Primrec.nat_add.comp hb (Primrec.nat_mul.comp (Primrec.const 2) hn)
  exact Primrec.cond (Primrec.option_isSome.comp hr)
    (Primrec.pair (Primrec.const 1)
      (Primrec.pair (Primrec.option_getD.comp hr (Primrec.const 0)) h2n))
    (Primrec.pair (Primrec.const 2) (Primrec.pair h2n (Primrec.const 0)))

theorem primrec_L1S : Primrec fun a : ℕ × ℕ × List Tri => L1S a.1 a.2.1 a.2.2 := by
  unfold L1S
  have hs : Primrec fun a : ℕ × ℕ × List Tri => a.1 := Primrec.fst
  have hc : Primrec fun a : ℕ × ℕ × List Tri => a.2.1 := Primrec.fst.comp Primrec.snd
  have hl : Primrec fun a : ℕ × ℕ × List Tri => a.2.2 := Primrec.snd.comp Primrec.snd
  have hb : Primrec fun a : ℕ × ℕ × List Tri => baseS a.1 a.2.1 :=
    primrec_baseS.comp (Primrec.pair hs hc)
  exact Primrec.list_append.comp
    (primrec_killStepS.comp (Primrec.pair hb (Primrec.pair hs hl)))
    (primrec_heirSlotsS.comp (Primrec.pair hb (Primrec.pair hs hl)))

theorem primrec_stepS : Primrec fun a : ℕ × (ℕ × List Tri) => stepS a.1 a.2 := by
  unfold stepS
  have hs : Primrec fun a : ℕ × (ℕ × List Tri) => a.1 := Primrec.fst
  have hc : Primrec fun a : ℕ × (ℕ × List Tri) => a.2.1 := Primrec.fst.comp Primrec.snd
  have hl : Primrec fun a : ℕ × (ℕ × List Tri) => a.2.2 := Primrec.snd.comp Primrec.snd
  have hb : Primrec fun a : ℕ × (ℕ × List Tri) => baseS a.1 a.2.1 :=
    primrec_baseS.comp (Primrec.pair hs hc)
  have hL1 : Primrec fun a : ℕ × (ℕ × List Tri) => L1S a.1 a.2.1 a.2.2 :=
    primrec_L1S.comp (Primrec.pair hs (Primrec.pair hc hl))
  have hn : Primrec fun a : ℕ × (ℕ × List Tri) => a.2.2.length :=
    Primrec.list_length.comp hl
  have hslot : Primrec fun a : ℕ × (ℕ × List Tri) =>
      slotS (baseS a.1 a.2.1) a.2.2.length (startIdxS a.1 (L1S a.1 a.2.1 a.2.2)) :=
    primrec_slotS.comp
      (Primrec.pair hb (Primrec.pair hn (primrec_startIdxS.comp (Primrec.pair hs hL1))))
  refine Primrec.pair ?_ ?_
  · exact Primrec.nat_add.comp
      (Primrec.nat_add.comp hb (Primrec.nat_mul.comp (Primrec.const 2) hn))
      (Primrec.const 1)
  · exact Primrec.list_concat.comp hL1 hslot

/-- English: `runS s = Nat.rec init (fun n IH => stepS n IH) s`, by induction on `s`. -/
theorem runS_rec (s : ℕ) :
    runS s = Nat.rec (motive := fun _ => ℕ × List Tri) (0, [(0, 0, 0)])
      (fun n IH => stepS n IH) s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    show stepS s (runS s) = stepS s _
    rw [ih]

/-- The sequence of shadow states is primitive recursive. -/
theorem primrec_runS : Primrec runS := by
  have hg : Primrec₂ fun (_ : ℕ) (p : ℕ × (ℕ × List Tri)) => stepS p.1 p.2 :=
    primrec_stepS.comp Primrec.snd
  have h := Primrec.nat_rec (f := fun _ : ℕ => ((0, [(0, 0, 0)]) : ℕ × List Tri))
    (g := fun (_ : ℕ) (p : ℕ × (ℕ × List Tri)) => stepS p.1 p.2) (Primrec.const _) hg
  exact (h.comp (Primrec.const 0) Primrec.id).of_eq fun s => (runS_rec s).symm

theorem primrec_infoMemS : Primrec fun a : ℕ × Tri × ℕ => infoMemS a.1 a.2.1 a.2.2 := by
  unfold infoMemS
  have hs : Primrec fun a : ℕ × Tri × ℕ => a.1 := Primrec.fst
  have hq : Primrec fun a : ℕ × Tri × ℕ => a.2.1 := Primrec.fst.comp Primrec.snd
  have hx : Primrec fun a : ℕ × Tri × ℕ => a.2.2 := Primrec.snd.comp Primrec.snd
  have hq1 : Primrec fun a : ℕ × Tri × ℕ => a.2.1.1 := Primrec.fst.comp hq
  have hq21 : Primrec fun a : ℕ × Tri × ℕ => a.2.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp hq)
  exact Primrec.or.comp
    (Primrec.and.comp (primrec_decide_eq hq1 (Primrec.const 1))
      (primrec_wsB.comp (Primrec.pair hq21 (Primrec.pair hs hx))))
    (Primrec.and.comp (primrec_decide_eq hq1 (Primrec.const 2))
      (primrec_decide_lt hx hq21))

theorem primrec_memS : Primrec fun a : ℕ × ℕ × ℕ => memS a.1 a.2.1 a.2.2 := by
  unfold memS
  have hi : Primrec fun a : ℕ × ℕ × ℕ => a.1 := Primrec.fst
  have hs : Primrec fun a : ℕ × ℕ × ℕ => a.2.1 := Primrec.fst.comp Primrec.snd
  have hx : Primrec fun a : ℕ × ℕ × ℕ => a.2.2 := Primrec.snd.comp Primrec.snd
  have hlist : Primrec fun a : ℕ × ℕ × ℕ => (runS a.2.1).2 :=
    Primrec.snd.comp (primrec_runS.comp hs)
  have hq : Primrec fun a : ℕ × ℕ × ℕ => (runS a.2.1).2.getD (a.1 - 1) (0, 0, 0) :=
    (Primrec.list_getD (0, 0, 0)).comp hlist (Primrec.nat_sub.comp hi (Primrec.const 1))
  exact Primrec.cond (primrec_decide_eq hi (Primrec.const 0)) (primrec_decide_lt hx hs)
    (primrec_infoMemS.comp (Primrec.pair hs (Primrec.pair hq hx)))

end PrimPart

/-! ## Part 5. Assembly -/

/-- The stage function of the construction is computable. -/
theorem stageComputable_Vshift : StageComputable Vshift := by
  unfold StageComputable
  apply ComputablePred.computable_iff.mpr
  refine ⟨fun p => memS p.1 p.2.1 p.2.2, primrec_memS.to_comp, ?_⟩
  funext p
  exact propext (memS_iff p.1 p.2.1 p.2.2).symm

/-! ## Assembly
Combine the combinatorial uniqueness result with stage computability to obtain
the Friedberg enumeration and its formulation for all c.e. sets.
-/

theorem exists_friedberg_stages :
    ∃ V : ℕ → ℕ → Finset ℕ,
      (∀ i s, V i s ⊆ V i (s + 1)) ∧ StageComputable V ∧
      ∀ e, ∃! i, {x | ∃ s, x ∈ V i s} = W e := by
  exact ⟨Vshift, Vshift_mono, stageComputable_Vshift, friedberg_combinatorial⟩

/-- The main theorem follows from the core statement and the reduction. -/
theorem friedberg_enumeration' :
    ∃ V : ℕ → Set ℕ, UniformlyCE V ∧ ∀ e, ∃! i, V i = W e := by
  obtain ⟨V, hmono, hcomp, hex⟩ := exists_friedberg_stages
  exact ⟨fun i => {x | ∃ s, x ∈ V i s}, uniformlyCE_of_stages V hmono hcomp, hex⟩

/-- **Friedberg enumeration theorem.** Every c.e. set appears exactly once. -/
theorem friedberg_enumeration :
    ∃ V : ℕ → Set ℕ, UniformlyCE V ∧ ∀ e, ∃! i, V i = W e :=
  friedberg_enumeration'

/-- There is a uniformly c.e. family containing every c.e. set exactly once. -/
theorem friedberg_enumeration_all :
    ∃ V : ℕ → Set ℕ, UniformlyCE V ∧
      ∀ A : Set ℕ, REPred (fun x => x ∈ A) → ∃! i, V i = A := by
  obtain ⟨V, hV, hex⟩ := friedberg_enumeration'
  refine ⟨V, hV, fun A hA => ?_⟩
  obtain ⟨e, he⟩ := REPred_exists_W hA
  have hWA : W e = A := Set.ext he
  rw [← hWA]
  exact hex e

end Friedberg

