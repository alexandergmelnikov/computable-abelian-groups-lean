import RecTheBasics.Part2a_OracleBasics

/-! ## Finite-extension core
An abstract selector extends finite oracle prefixes to diagonalize against
every proposed reduction in both directions.
-/

namespace KleenePost

abbrev Str := List Bool
abbrev Oracle := ℕ → Bool
abbrev State := Str × Str

def bitNat (b : Bool) : ℕ := if b then 1 else 0
def flip (y : ℕ) : Bool := y == 0

theorem bitNat_flip_ne (y : ℕ) : bitNat (flip y) ≠ y := by
  cases y with
  | zero => decide
  | succ y => simp [bitNat, flip]

def Prefix (p q : Str) : Prop :=
  p.length ≤ q.length ∧ ∀ k, k < p.length → p[k]? = q[k]?

def Agrees (p : Str) (X : Oracle) : Prop :=
  ∀ k, k < p.length → p[k]? = some (X k)

theorem prefix_refl (p : Str) : Prefix p p :=
  ⟨le_rfl, fun _ _ => rfl⟩

theorem prefix_trans {p q r : Str} (hpq : Prefix p q) (hqr : Prefix q r) :
    Prefix p r := by
  refine ⟨le_trans hpq.1 hqr.1, ?_⟩
  intro k hk
  exact (hpq.2 k hk).trans (hqr.2 k (lt_of_lt_of_le hk hpq.1))

theorem prefix_agrees {p q : Str} {X : Oracle} (h : Prefix p q)
    (hq : Agrees q X) : Agrees p X := by
  intro k hk
  exact (h.2 k hk).trans (hq k (lt_of_lt_of_le hk h.1))

theorem prefix_of_agrees {p q : Str} {X : Oracle} (hp : Agrees p X)
    (hq : Agrees q X) (hlen : p.length ≤ q.length) : Prefix p q := by
  refine ⟨hlen, ?_⟩
  intro k hk
  exact (hp k hk).trans (hq k (lt_of_lt_of_le hk hlen)).symm

theorem prefix_append (p q : Str) : Prefix p (p ++ q) := by
  refine ⟨by simp, ?_⟩
  intro k hk
  rw [List.getElem?_append_left hk]

def stamp (p : Str) (i : ℕ) (b : Bool) : Str :=
  (p ++ List.replicate (i - p.length) false) ++ [b]

theorem prefix_stamp (p : Str) (i : ℕ) (b : Bool) : Prefix p (stamp p i b) :=
  prefix_trans (prefix_append _ _) (prefix_append _ _)

theorem stamp_length (p : Str) (i : ℕ) (b : Bool) (h : p.length ≤ i) :
    (stamp p i b).length = i+1 := by
  simp only [stamp, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]
  omega

theorem stamp_get (p : Str) (i : ℕ) (b : Bool) (h : p.length ≤ i) :
    (stamp p i b)[i]? = some b := by
  have hlen : (p ++ List.replicate (i - p.length) false).length = i := by
    simp only [List.length_append, List.length_replicate]
    omega
  unfold stamp
  rw [List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self]
  rfl

structure Semantics where
  finite : ℕ → Str → ℕ → ℕ → Prop
  total : ℕ → Oracle → ℕ → ℕ → Prop
  sound : ∀ {e p X x y}, finite e p x y → Agrees p X → total e X x y
  complete : ∀ {e X x y}, total e X x y →
    ∀ n : ℕ, ∃ p, n ≤ p.length ∧ Agrees p X ∧ finite e p x y
  unique : ∀ {e X x y z}, total e X x y → total e X x z → y = z

def Good (M : Semantics) (e : ℕ) (p : Str) (x : ℕ) (q : Str × ℕ) : Prop :=
  Prefix p q.1 ∧ M.finite e q.1 x q.2

structure Selector (M : Semantics) where
  pick : ℕ → Str → ℕ → Option (Str × ℕ)
  some_good : ∀ {e p x q}, pick e p x = some q → Good M e p x q
  none_no : ∀ {e p x}, pick e p x = none → ¬ ∃ q, Good M e p x q

def Reduces (M : Semantics) (Y X : Oracle) : Prop :=
  ∃ e, ∀ x, M.total e X x (bitNat (Y x))

def Blocks (M : Semantics) (e : ℕ) (p q : Str) : Prop :=
  ∀ X Y : Oracle, Agrees p X → Agrees q Y →
    ∃ x, ¬ M.total e X x (bitNat (Y x))

def fresh (p q : Str) : ℕ := max p.length q.length + 1

def act {M : Semantics} (S : Selector M) (e : ℕ) (p q : Str) : State :=
  let x := fresh p q
  match S.pick e p x with
  | none => (stamp p x false, stamp q x false)
  | some (r,y) => (stamp r (max x r.length) false, stamp q x (flip y))

theorem act_extends {M : Semantics} (S : Selector M) (e : ℕ) (p q : Str) :
    Prefix p (act S e p q).1 ∧ Prefix q (act S e p q).2 := by
  cases h : S.pick e p (fresh p q) with
  | none =>
      simpa only [act, h] using
        And.intro (prefix_stamp p (fresh p q) false) (prefix_stamp q (fresh p q) false)
  | some w =>
      rcases w with ⟨r,y⟩
      have hr := (S.some_good h).1
      simpa only [act, h] using
        And.intro (prefix_trans hr (prefix_stamp r (max (fresh p q) r.length) false))
          (prefix_stamp q (fresh p q) (flip y))

theorem act_grows {M : Semantics} (S : Selector M) (e : ℕ) (p q : Str) :
    fresh p q < (act S e p q).1.length ∧ fresh p q < (act S e p q).2.length := by
  let x := fresh p q
  have hp : p.length ≤ x := by
    simp [x, fresh]
    omega
  have hq : q.length ≤ x := by
    simp [x, fresh]
    omega
  cases h : S.pick e p x with
  | none =>
      have ha : (stamp p x false).length = x + 1 := stamp_length p x false hp
      have hb : (stamp q x false).length = x + 1 := stamp_length q x false hq
      simp [act, h, x, ha, hb]
  | some w =>
      rcases w with ⟨r,y⟩
      have hr : r.length ≤ max x r.length := Nat.le_max_right x r.length
      have ha : (stamp r (max x r.length) false).length = max x r.length + 1 :=
        stamp_length r (max x r.length) false hr
      have hb : (stamp q x (flip y)).length = x + 1 :=
        stamp_length q x (flip y) hq
      simp [act, h, x, ha, hb]

theorem no_extension_no_total {M : Semantics} {e x : ℕ} {p : Str} {X : Oracle}
    (hp : Agrees p X) (hn : ¬ ∃ z, Good M e p x z) :
    ∀ y, ¬ M.total e X x y := by
  intro y hy
  obtain ⟨r, hlen, hrX, hr⟩ := M.complete hy p.length
  exact hn ⟨(r,y), prefix_of_agrees hp hrX hlen, hr⟩

theorem act_blocks {M : Semantics} (S : Selector M) (e : ℕ) (p q : Str) :
    Blocks M e (act S e p q).1 (act S e p q).2 := by
  intro X Y hXp hYq
  let x := fresh p q
  cases h : S.pick e p x with
  | none =>
      simp [act, h, x] at hXp hYq
      have hsrc : Agrees p X := prefix_agrees (prefix_stamp p x false) hXp
      refine ⟨x, ?_⟩
      exact no_extension_no_total hsrc (S.none_no h) (bitNat (Y x))
  | some w =>
      rcases w with ⟨r,y⟩
      have hgood := S.some_good h
      simp [act, h, x] at hXp hYq
      have agree_r : Agrees r X :=
        prefix_agrees (prefix_stamp r (max x r.length) false) hXp
      have hc : M.total e X x y := M.sound hgood.2 agree_r
      have htgt : Y x = flip y := by
        have hget := stamp_get q x (flip y) (by
          simp [x, fresh]
          omega)
        have hb : (stamp q x (flip y)).length = x + 1 :=
          stamp_length q x (flip y) (by
            simp [x, fresh]
            omega)
        have hY := hYq x (by rw [hb]; omega)
        exact Option.some.inj (hY.symm.trans hget)
      refine ⟨x, ?_⟩
      intro hd
      have hy : bitNat (Y x) = y := M.unique hd hc
      rw [htgt] at hy
      exact bitNat_flip_ne y hy

def swap (z : State) : State := (z.2, z.1)

def step {M : Semantics} (S : Selector M) (j : ℕ) (z : State) : State :=
  if j % 2 = 0 then act S (j / 2) z.1 z.2
  else swap (act S (j / 2) z.2 z.1)

def stage {M : Semantics} (S : Selector M) : ℕ → State
  | 0 => ([], [])
  | n+1 => step S n (stage S n)

def left {M : Semantics} (S : Selector M) (k : ℕ) : Bool :=
  ((stage S (k+1)).1).getD k false

def right {M : Semantics} (S : Selector M) (k : ℕ) : Bool :=
  ((stage S (k+1)).2).getD k false

theorem step_even {M : Semantics} (S : Selector M) (e : ℕ) (z : State) :
    step S (2*e) z = act S e z.1 z.2 := by
  have hm : (2*e) % 2 = 0 := by omega
  have hd : (2*e) / 2 = e := by omega
  simp [step, hm, hd]

theorem step_odd {M : Semantics} (S : Selector M) (e : ℕ) (z : State) :
    step S (2*e+1) z = swap (act S e z.2 z.1) := by
  have hm : (2*e+1) % 2 ≠ 0 := by omega
  have hd : (2*e+1) / 2 = e := by omega
  simp [step, hd]

theorem stage_adjacent {M : Semantics} (S : Selector M) (j : ℕ) :
    Prefix (stage S j).1 (stage S (j+1)).1 ∧
    Prefix (stage S j).2 (stage S (j+1)).2 := by
  by_cases hj : j % 2 = 0
  · let e := j / 2
    have hjd : j = 2 * e := by omega
    rw [hjd]
    simp [stage, step_even]
    exact act_extends S e (stage S (2 * e)).1 (stage S (2 * e)).2
  · have hjodd : j % 2 = 1 := by omega
    let e := j / 2
    have hjd : j = 2 * e + 1 := by omega
    rw [hjd]
    simp [stage, step_odd]
    rcases act_extends S e (stage S (2 * e + 1)).2
        (stage S (2 * e + 1)).1 with ⟨hright, hleft⟩
    exact ⟨hleft, hright⟩

theorem stage_grows {M : Semantics} (S : Selector M) (s : ℕ) :
    s ≤ (stage S s).1.length ∧ s ≤ (stage S s).2.length := by
  induction s with
  | zero =>
      simp [stage]
  | succ s ih =>
      rw [show stage S (s + 1) = step S s (stage S s) by rfl]
      by_cases hj : s % 2 = 0
      · let e := s / 2
        have hd : s = 2 * e := by omega
        have heq : step S s (stage S s) =
            act S e (stage S s).1 (stage S s).2 := by
          rw [hd]
          exact step_even S e (stage S (2 * e))
        rw [heq]
        rcases act_grows S e (stage S s).1 (stage S s).2 with ⟨ha, hb⟩
        have hfresh : s + 1 ≤ fresh (stage S s).1 (stage S s).2 := by
          simp [fresh]
          omega
        omega
      · let e := s / 2
        have hd : s = 2 * e + 1 := by omega
        have heq : step S s (stage S s) =
            swap (act S e (stage S s).2 (stage S s).1) := by
          rw [hd]
          exact step_odd S e (stage S (2 * e + 1))
        rw [heq]
        rcases act_grows S e (stage S s).2 (stage S s).1 with ⟨ha, hb⟩
        have hfresh : s + 1 ≤ fresh (stage S s).2 (stage S s).1 := by
          simp [fresh]
          omega
        simp [swap]
        omega

theorem stage_prefix_monotone {M : Semantics} (S : Selector M) (s t : ℕ)
    (hst : s ≤ t) :
    Prefix (stage S s).1 (stage S t).1 ∧
    Prefix (stage S s).2 (stage S t).2 := by
  induction t with
  | zero =>
      have : s = 0 := by omega
      subst s
      exact ⟨prefix_refl _, prefix_refl _⟩
  | succ t ih =>
      by_cases hst' : s ≤ t
      · rcases ih hst' with ⟨hl, hr⟩
        rcases stage_adjacent S t with ⟨hal, har⟩
        exact ⟨prefix_trans hl hal, prefix_trans hr har⟩
      · have : s = t + 1 := by omega
        subst s
        exact ⟨prefix_refl _, prefix_refl _⟩

theorem stage_agrees_left {M : Semantics} (S : Selector M) (s k : ℕ)
    (hk : k < (stage S s).1.length) :
    ((stage S s).1)[k]? = some (left S k) := by
  have hg : k + 1 ≤ (stage S (k + 1)).1.length :=
    (stage_grows S (k + 1)).1
  have hD := stage_prefix_monotone S s (max s (k+1))
    (Nat.le_max_left s (k+1))
  have hD' := stage_prefix_monotone S (k+1) (max s (k+1))
    (Nat.le_max_right s (k+1))
  have hs_eq : ((stage S s).1)[k]? =
      ((stage S (max s (k+1))).1)[k]? :=
    hD.1.2 k hk
  have hk_lt_common : k < (stage S (k+1)).1.length := by omega
  have hkmax : k < (stage S (max s (k+1))).1.length := by
    exact lt_of_lt_of_le hk_lt_common hD'.1.1
  have hk_eq : ((stage S (k+1)).1)[k]? =
      ((stage S (max s (k+1))).1)[k]? := by
    simpa [hD'.1.1] using hD'.1.2 k hk_lt_common
  unfold left
  rw [hs_eq, ← hk_eq]
  rw [List.getElem?_eq_getElem hk_lt_common]
  rw [List.getD_eq_getElem (l := (stage S (k + 1)).1) (n := k) (d := false) hk_lt_common]

theorem stage_agrees_right {M : Semantics} (S : Selector M) (s k : ℕ)
    (hk : k < (stage S s).2.length) :
    ((stage S s).2)[k]? = some (right S k) := by
  have hg : k + 1 ≤ (stage S (k + 1)).2.length :=
    (stage_grows S (k + 1)).2
  have hD := stage_prefix_monotone S s (max s (k+1))
    (Nat.le_max_left s (k+1))
  have hD' := stage_prefix_monotone S (k+1) (max s (k+1))
    (Nat.le_max_right s (k+1))
  have hs_eq : ((stage S s).2)[k]? =
      ((stage S (max s (k+1))).2)[k]? :=
    hD.2.2 k hk
  have hk_lt_common : k < (stage S (k+1)).2.length := by omega
  have hkmax : k < (stage S (max s (k+1))).2.length :=
    lt_of_lt_of_le hk_lt_common hD'.2.1
  have hk_eq : ((stage S (k+1)).2)[k]? =
      ((stage S (max s (k+1))).2)[k]? := by
    simpa [hD'.2.1] using hD'.2.2 k hk_lt_common
  unfold right
  rw [hs_eq, ← hk_eq]
  rw [List.getElem?_eq_getElem hk_lt_common]
  rw [List.getD_eq_getElem (l := (stage S (k + 1)).2) (n := k) (d := false) hk_lt_common]

theorem stage_agrees_left_oracle {M : Semantics} (S : Selector M) (s : ℕ) :
    Agrees (stage S s).1 (left S) :=
  fun k hk => stage_agrees_left S s k hk

theorem stage_agrees_right_oracle {M : Semantics} (S : Selector M) (s : ℕ) :
    Agrees (stage S s).2 (right S) :=
  fun k hk => stage_agrees_right S s k hk

/-- The two oracles produced by a selector are incomparable for its semantics. -/
theorem finite_extension_incomparable {M : Semantics} (S : Selector M) :
    ¬ Reduces M (right S) (left S) ∧
    ¬ Reduces M (left S) (right S) := by
  constructor
  -- The even stage defeats a reduction of the right oracle to the left.
  · intro hred
    rcases hred with ⟨e, he⟩
    have hstep : stage S (2 * e + 1) =
        act S e (stage S (2 * e)).1 (stage S (2 * e)).2 := by
      simp [stage, step_even]
    have hleft := stage_agrees_left_oracle S (2 * e + 1)
    have hright := stage_agrees_right_oracle S (2 * e + 1)
    rw [hstep] at hleft hright
    rcases act_blocks S e (stage S (2 * e)).1 (stage S (2 * e)).2
        (left S) (right S)
        hleft hright with ⟨x, hx⟩
    exact hx (he x)
  -- The odd stage defeats a reduction of the left oracle to the right.
  · intro hred
    rcases hred with ⟨e, he⟩
    have hstep : stage S (2 * e + 2) =
        swap (act S e (stage S (2 * e + 1)).2
          (stage S (2 * e + 1)).1) := by
      simp [stage, step_odd]
    have hright : Agrees
        (act S e (stage S (2 * e + 1)).2
          (stage S (2 * e + 1)).1).1 (right S) := by
      have hz := stage_agrees_right_oracle S (2 * e + 2)
      rw [hstep] at hz
      simpa [swap] using hz
    have hleft : Agrees
        (act S e (stage S (2 * e + 1)).2
          (stage S (2 * e + 1)).1).2 (left S) := by
      have hz := stage_agrees_left_oracle S (2 * e + 2)
      rw [hstep] at hz
      simpa [swap] using hz
    rcases act_blocks S e (stage S (2 * e + 1)).2
        (stage S (2 * e + 1)).1 (right S) (left S)
        hright hleft with ⟨x, hx⟩
    exact hx (he x)

end KleenePost

