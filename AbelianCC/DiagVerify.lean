import AbelianCC.DiagSearch

/-!
# The verification of the diagonalization (§4.4), on codes

Uses `DiagSearch.lean`; `SelfQuot.lean` uses it. Source: the paper, §4.4:

*Lemma `lem:fin`. Every `R_k` is initialized only finitely often, and acts only finitely often.
Proof. By induction on `k`. Let `s_0` be a stage after which no `R_j`, `j < k`, acts or changes its
restraint. After `s_0` the elements `x_j`, `j ≤ k`, enter the domain by expansion steps and are
never removed, since every later action is by some `R_{k'}`, `k' ≥ k`, and fixes them; the numbers
`j ≤ k` enter `P'_s`, and `f_s⁻¹(j)` is never changed, for the same reason. So `S(k, s)` is
eventually constant, and `R_k` is not initialized after that. From then on it passes through (1) or
(2) at most once.*

*Lemma `lem:conv`. The limit `f = lim_s f_s` exists and is an isomorphism of pairs
`(P, χ) → (P', χ')`. ... for each `j` the values `f_s(x_j)` and `f_s⁻¹(j)` are defined and constant
from some stage on.*

*Lemma `lem:met`. Every requirement `R_k` is met. Proof. Let `k = ⟨i, e⟩` and suppose
`φ_e : G_i → B` is an isomorphism. Consider `R_k` after its last initialization. Its witnesses
exist, all `φ_e(w_ε)` converge, they are elements of order `p` of `B` (so `v_ε = 0`,
`p y_ε = 0 ≠ y_ε`), and they are additive; so `R_k` reaches (2) at some stage `s`. Let `ε` be the
vector chosen there and `z*` the unique element of `Res(k)` ... In both cases `f_{s+1}⁻¹(y_ε) = z*`
and `λ(z*) ≠ 0`. No later action moves `z*`, so `f⁻¹(y_ε) = z*`. ...*

Formalisation, for the construction `Ingr.stage` of `DiagConstruction.lean` under the hypotheses
`IsSem` of `DiagSearch.lean`:
* `req_eventually_const` is `lem:fin`: the record of every requirement is eventually constant (a
  record changes exactly when the requirement is initialized or fires). It holds for any
  ingredients: an action of `R_{k'}` is the identity on the generators recorded by `R_{k'}`, which
  contain the codes `j ≤ k'` in `F`, the entries `F[j]`, `j ≤ k'`, and the restraints of
  `R_0, …, R_{k'-1}`.
* `frame_length_unbounded`: the expansion step happens infinitely often (a ready requirement fires
  at a later stage, or one of higher priority does, by `exists_candidate`), and each one makes `F`
  longer.
* `frame_conv` and `frame_surj` are `lem:conv`, in the form of the hypotheses `hconv`, `hsurj` of
  `DiagFrame.exists_isComputablePair_of_frame`: the entry of every index converges (`f_s⁻¹(j)` is
  eventually constant), and every code is eventually the fixed entry of some index (`x_j` enters
  `D_s` and is not removed, and `f_s(x_j)` is eventually constant).
* `met` is `lem:met` on codes: let `k = ⟨i, e⟩` with `i < d`, and let `ψ n` be the value of `φ_e` at
  the `n`-th witness of `G_i`. If these values look like the images of the witnesses under an
  isomorphism onto `B` (the second coordinate is `0`, the first coordinates `y_n` are pairwise
  distinct, and the code eventually at index `y_n` is in `K[p]`), then for some `n` the code at
  index `y_n` is eventually a fixed code `z*` with `λ(z*~) ≠ 0` (`I.cz` false). `SelfQuot.lean`
  turns this into the contradiction of the paper's proof. The violation test (case (1)) does not
  fire on such values, since membership in `K[p]` of the code at a fixed index does not change from
  stage to stage (the frames change by injective homomorphisms that preserve `χ`).
-/

namespace AbelianCC

namespace DiagVerifyAux

open DiagCons DiagCons.Ingr DiagConsAux
section Refresh

/-- The entry of `refreshAux`. -/
def rEntry (F : List ℕ) (r : RState) (k : ℕ) (acc : List ℕ) : RState :=
  if r.1 = 0 ∨ r.2.2.1 ≠ gensOf F k acc then (1, F.length + 1, gensOf F k acc, []) else r

/-- The restraints of the first `k` entries of `R`. -/
def restr (R : List RState) (k : ℕ) : List ℕ := (R.take k).flatMap (fun q => q.2.2.2)

theorem refreshAux_succ (F : List ℕ) (req : List RState) (n : ℕ) :
    refreshAux F req (n + 1) = refreshAux F req n ++
      [rEntry F (req.getD n rInit) n ((refreshAux F req n).flatMap (fun q => q.2.2.2))] := rfl

theorem refreshAux_take (F : List ℕ) (req : List RState) {m n : ℕ} (h : m ≤ n) :
    (refreshAux F req n).take m = refreshAux F req m := by
  induction n with
  | zero => obtain rfl : m = 0 := by omega
            rfl
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with hm | hm
    · rw [refreshAux_succ, List.take_append_of_le_length (by rw [refreshAux_length]; omega)]
      exact ih (by omega)
    · obtain rfl : m = n + 1 := by omega
      apply List.take_of_length_le
      rw [refreshAux_length]

theorem refresh_take (F : List ℕ) (req : List RState) {m : ℕ} (h : m ≤ req.length) :
    (refresh F req).take m = refreshAux F req m := refreshAux_take F req h

theorem refresh_getD (F : List ℕ) (req : List RState) {k : ℕ} (hk : k < req.length) :
    (refresh F req).getD k rInit = rEntry F (req.getD k rInit) k (restr (refresh F req) k) := by
  have h1 : (refresh F req).take (k + 1) = refreshAux F req (k + 1) := refresh_take F req hk
  have h3 : refresh F req = refreshAux F req k ++
      [rEntry F (req.getD k rInit) k ((refreshAux F req k).flatMap (fun q => q.2.2.2))] ++
        (refresh F req).drop (k + 1) := by
    rw [← refreshAux_succ, ← h1, List.take_append_drop]
  have h4 : restr (refresh F req) k = (refreshAux F req k).flatMap (fun q => q.2.2.2) := by
    rw [restr, refresh_take F req hk.le]
  rw [h4]
  conv_lhs => rw [h3]
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by rw [refreshAux_length])]
  simp [refreshAux_length]

theorem rEntry_tag_ne (F r k acc) : (rEntry F r k acc).1 ≠ 0 := by
  unfold rEntry; split_ifs with h
  · simp
  · push Not at h; exact h.1

theorem rEntry_gens (F r k acc) : (rEntry F r k acc).2.2.1 = gensOf F k acc := by
  unfold rEntry; split_ifs with h
  · rfl
  · push Not at h; exact h.2

theorem rEntry_idem (F r k acc) : rEntry F (rEntry F r k acc) k acc = rEntry F r k acc := by
  have h1 := rEntry_tag_ne F r k acc
  have h2 := rEntry_gens F r k acc
  unfold rEntry at h1 h2 ⊢
  split_ifs at h1 h2 ⊢ with h3 h4 <;> simp_all

theorem rEntry_eq_self (F r k acc) (h1 : r.1 ≠ 0) (h2 : r.2.2.1 = gensOf F k acc) :
    rEntry F r k acc = r := by
  have h : ¬ (r.1 = 0 ∨ r.2.2.1 ≠ gensOf F k acc) := by push Not; exact ⟨h1, h2⟩
  simp only [rEntry, h, ↓reduceIte]

theorem rEntry_tag2 (F r k acc) (h : (rEntry F r k acc).1 = 2) : rEntry F r k acc = r := by
  unfold rEntry at h ⊢; split_ifs at h ⊢ with h'
  · simp at h
  · rfl

theorem refresh_idem (F : List ℕ) (req : List RState) {m : ℕ} (hm : m ≤ req.length) :
    refreshAux F ((refresh F req) ++ [rInit]) m = (refresh F req).take m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hlt : m < req.length := hm
    have hlt' : m < (refresh F req).length := by rw [refresh_length]; exact hlt
    rw [refreshAux_succ, ih hlt.le, List.getD_append _ _ _ _ hlt', refresh_getD F req hlt]
    rw [← restr]
    rw [rEntry_idem]
    rw [← refresh_getD F req hlt]
    rw [List.take_add_one, List.getElem?_eq_getElem hlt', List.getD_eq_getElem _ _ hlt']
    simp

end Refresh

section Basic
variable (I : Ingr)

/-- The refreshed records at stage `s`. -/
def Rl (s : ℕ) : List RState := refresh (I.frame s) (I.stage s).2
/-- The refreshed record of `R_k` at stage `s`. -/
def Rk (s k : ℕ) : RState := (Rl I s).getD k rInit
/-- The stored record of `R_k` at stage `s`. -/
def Sk (s k : ℕ) : RState := (I.stage s).2.getD k rInit
/-- The index of the least ready requirement at stage `s`. -/
def fireIdx (s : ℕ) : Option ℕ :=
  (List.range (Rl I s).length).find? (fun k => I.ready s (I.frame s) k (Rk I s k))
/-- `R_k` fires at stage `s` with new list `F'` and restraint `res`. -/
def Fires (s k : ℕ) (F' res : List ℕ) : Prop :=
  fireIdx I s = some k ∧ I.outcome s (I.frame s) k (Rk I s k) = some (F', res)

theorem Rl_length (s : ℕ) : (Rl I s).length = s := by
  simp [Rl, refresh_length, length_req]

theorem step_trichotomy (s : ℕ) :
    (fireIdx I s = none ∧ I.stage (s + 1) = (I.expand (I.frame s), Rl I s ++ [rInit])) ∨
    (∃ k, fireIdx I s = some k ∧ I.outcome s (I.frame s) k (Rk I s k) = none ∧
      I.stage (s + 1) = (I.frame s, Rl I s ++ [rInit])) ∨
    (∃ k F' res, Fires I s k F' res ∧ I.stage (s + 1) =
    (I.expand F', fireAt (Rl I s) k res ++ [rInit])) := by
  show _ ∨ _ ∨ _
  have h : I.stage (s + 1) = I.step s (I.stage s) := rfl
  unfold Ingr.step at h
  simp only [Rl, Rk, fireIdx, Fires, frame]
  split at h
  · rename_i hn
    left; exact ⟨hn, h⟩
  · rename_i k hk
    split at h
    · rename_i ho
      right; left; exact ⟨k, hk, ho, h⟩
    · rename_i F' res ho
      right; right; exact ⟨k, F', res, ⟨hk, ho⟩, h⟩

end Basic

section Stage
variable (I : Ingr)

theorem Sk_default (s k : ℕ) (h : s ≤ k) : Sk I s k = rInit := by
  unfold Sk
  apply List.getD_eq_default
  rw [length_req]; exact h

theorem Rk_eq {s k : ℕ} (hk : k < s) :
    Rk I s k = rEntry (I.frame s) (Sk I s k) k (restr (Rl I s) k) := by
  unfold Rk Rl Sk
  exact refresh_getD _ _ (by rw [length_req]; exact hk)

theorem Rk_gens {s k : ℕ} (hk : k < s) :
    (Rk I s k).2.2.1 = gensOf (I.frame s) k (restr (Rl I s) k) := by
  rw [Rk_eq I hk, rEntry_gens]

theorem Rk_tag_ne {s k : ℕ} (hk : k < s) : (Rk I s k).1 ≠ 0 := by
  rw [Rk_eq I hk]; exact rEntry_tag_ne _ _ _ _

theorem Rk_tag2 {s k : ℕ} (hk : k < s) (h : (Rk I s k).1 = 2) : Rk I s k = Sk I s k := by
  rw [Rk_eq I hk] at h ⊢; exact rEntry_tag2 _ _ _ _ h

theorem Rk_cases {s k : ℕ} (hk : k < s) :
    Rk I s k = Sk I s k ∨ Rk I s k =
    (1, (I.frame s).length + 1, gensOf (I.frame s) k (restr (Rl I s) k), []) := by
  rw [Rk_eq I hk]
  unfold rEntry; split_ifs
  · right; rfl
  · left; rfl

theorem Rk_kept {s k : ℕ} (hk : k < s) (h1 : (Sk I s k).1 ≠ 0)
    (h2 : (Sk I s k).2.2.1 = (Rk I s k).2.2.1) : Rk I s k = Sk I s k := by
  rw [Rk_gens I hk] at h2
  rw [Rk_eq I hk]; exact rEntry_eq_self _ _ _ _ h1 h2

theorem Fires_lt {s k : ℕ} {F' res : List ℕ} (h : Fires I s k F' res) : k < s := by
  have := (List.find?_range_eq_some.1 h.1).2.1
  rw [List.mem_range, Rl_length] at this; exact this

theorem Fires_ready {s k : ℕ} {F' res : List ℕ} (h : Fires I s k F' res) :
    I.ready s (I.frame s) k (Rk I s k) = true :=
  (List.find?_range_eq_some.1 h.1).1

theorem Fires_least {s k : ℕ} {F' res : List ℕ} (h : Fires I s k F' res) {j : ℕ} (hj : j < k) :
    I.ready s (I.frame s) j (Rk I s j) = false := by
  have := (List.find?_range_eq_some.1 h.1).2.2 j hj
  simpa using this

theorem Sk_succ_nofire {s k : ℕ} (hn : ∀ k F' res, ¬ Fires I s k F' res) (hk : k < s) :
    Sk I (s + 1) k = Rk I s k := by
  rcases step_trichotomy I s with ⟨-, h⟩ | ⟨k₀, -, -, h⟩ | ⟨k₀, F', res, hf, -⟩
  · unfold Sk; rw [h]; simp only
    rw [List.getD_append _ _ _ _ (by rw [Rl_length]; exact hk)]; rfl
  · unfold Sk; rw [h]; simp only
    rw [List.getD_append _ _ _ _ (by rw [Rl_length]; exact hk)]; rfl
  · exact absurd hf (hn _ _ _)

theorem fireAt_getD_lt (R : List RState) (k j : ℕ) (res : List ℕ) (hj : j < k) (hk : k ≤ R.length) :
    (fireAt R k res).getD j rInit = R.getD j rInit := by
  unfold fireAt
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
    List.getElem?_take_of_lt hj]

theorem fireAt_getD_eq (R : List RState) (k : ℕ) (res : List ℕ) (hk : k < R.length) :
    (fireAt R k res).getD k rInit = (2, (R.getD k rInit).2.1, (R.getD k rInit).2.2.1, res) := by
  unfold fireAt
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp)]
  simp [Nat.min_eq_left hk.le]

theorem fireAt_getD_gt (R : List RState) (k j : ℕ) (res : List ℕ) (hj : k < j) (hk : k < R.length) :
    (fireAt R k res).getD j rInit = rInit := by
  unfold fireAt
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp; omega)]
  simp [Nat.min_eq_left hk.le]

end Stage

section Trans
variable (I : Ingr)

theorem stage_fire {s k : ℕ} {F' res : List ℕ} (hf : Fires I s k F' res) :
    I.stage (s + 1) = (I.expand F', fireAt (Rl I s) k res ++ [rInit]) := by
  rcases step_trichotomy I s with ⟨h, -⟩ | ⟨k', h1, h2, -⟩ | ⟨k', F'', res'', hf', h⟩
  · rw [hf.1] at h; cases h
  · rw [hf.1] at h1
    obtain rfl : k = k' := Option.some.inj h1
    rw [hf.2] at h2; cases h2
  · have := hf.1.symm.trans hf'.1
    obtain rfl : k = k' := Option.some.inj this
    have h3 := hf.2.symm.trans hf'.2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h3)
    exact h

theorem fireAt_length' {s k : ℕ} {F' res : List ℕ} (hf : Fires I s k F' res) :
    (fireAt (Rl I s) k res).length = s := by
  rw [fireAt_length _ _ _ (by rw [Rl_length]; exact Fires_lt I hf), Rl_length]

theorem Sk_succ_self (s : ℕ) : Sk I (s + 1) s = rInit := by
  unfold Sk
  rcases step_trichotomy I s with ⟨-, h⟩ | ⟨k₀, -, -, h⟩ | ⟨k₀, F', res, hf, -⟩
  · rw [h]; simp only
    rw [List.getD_append_right _ _ _ _ (by rw [Rl_length])]; simp [Rl_length]
  · rw [h]; simp only
    rw [List.getD_append_right _ _ _ _ (by rw [Rl_length])]; simp [Rl_length]
  · rw [stage_fire I hf]; simp only
    rw [List.getD_append_right _ _ _ _ (by rw [fireAt_length' I hf])]; simp [fireAt_length' I hf]

theorem Sk_succ_lt {s k₀ k : ℕ} {F' res : List ℕ} (hf : Fires I s k₀ F' res) (hk : k < k₀) :
    Sk I (s + 1) k = Rk I s k := by
  have hk0 := Fires_lt I hf
  unfold Sk; rw [stage_fire I hf]; simp only
  rw [List.getD_append _ _ _ _ (by rw [fireAt_length' I hf]; omega),
    fireAt_getD_lt _ _ _ _ hk (by rw [Rl_length]; omega)]
  rfl

theorem Sk_succ_eq {s k : ℕ} {F' res : List ℕ} (hf : Fires I s k F' res) :
    Sk I (s + 1) k = (2, (Rk I s k).2.1, (Rk I s k).2.2.1, res) := by
  have hk0 := Fires_lt I hf
  unfold Sk; rw [stage_fire I hf]; simp only
  rw [List.getD_append _ _ _ _ (by rw [fireAt_length' I hf]; omega),
    fireAt_getD_eq _ _ _ (by rw [Rl_length]; omega)]
  rfl

theorem Sk_succ_gt {s k₀ k : ℕ} {F' res : List ℕ} (hf : Fires I s k₀ F' res) (hk : k₀ < k) :
    Sk I (s + 1) k = rInit := by
  have hk0 := Fires_lt I hf
  unfold Sk; rw [stage_fire I hf]; simp only
  by_cases hks : k < s
  · rw [List.getD_append _ _ _ _ (by rw [fireAt_length' I hf]; omega),
      fireAt_getD_gt _ _ _ _ hk (by rw [Rl_length]; omega)]
  · rw [List.getD_append_right _ _ _ _ (by rw [fireAt_length' I hf]; omega)]
    cases k - (fireAt (Rl I s) k₀ res).length <;> simp

theorem validAct_full {F gens : List ℕ} {y : ℕ} {gl : List ℕ} (h : I.validAct F gens y gl = true) :
    (∀ a, a < F.length → F.getD a 0 ∈ gens → gl.getD a 0 = F.getD a 0) ∧
      I.kp (gl.getD y 0) = true ∧ I.cz (gl.getD y 0) = false := by
  unfold Ingr.validAct at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨hl, hn⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨fun a ha hm => ?_, h6, h7⟩
  rcases h5 a ha with h | h
  · exact absurd hm h
  · exact h

/-- Firing changes the stored record of the firing requirement. -/
theorem Fires_changes {s k : ℕ} {F' res : List ℕ} (hf : Fires I s k F' res) : Sk I (s + 1) k ≠
    Sk I s k := by
  intro h
  have hk := Fires_lt I hf
  have hr := Fires_ready I hf
  have h1 : (Rk I s k).1 = 1 := by
    unfold Ingr.ready at hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    exact hr.1.1.1
  rw [Sk_succ_eq I hf] at h
  have h2 : Rk I s k = Sk I s k := by
    apply Rk_kept I hk
    · rw [← h]; simp
    · rw [← h]
  rw [h2, ← h] at h1
  simp at h1

end Trans

section FrameFacts
variable (I : Ingr)

theorem frame_succ_nofire {s : ℕ} (hn : ∀ k F' res, ¬ Fires I s k F' res) :
    I.frame (s + 1) = I.expand (I.frame s) ∨ I.frame (s + 1) = I.frame s := by
  rcases step_trichotomy I s with ⟨-, h⟩ | ⟨k₀, -, -, h⟩ | ⟨k₀, F', res, hf, -⟩
  · left; unfold Ingr.frame; rw [h]; rfl
  · right; unfold Ingr.frame; rw [h]; rfl
  · exact absurd hf (hn _ _ _)

theorem frame_succ_fire {s k : ℕ} {F' res : List ℕ} (hf : Fires I s k F' res) :
    I.frame (s + 1) = I.expand F' := by
  unfold Ingr.frame; rw [stage_fire I hf]

theorem fire_act {s k : ℕ} {F' res : List ℕ} (hf : Fires I s k F' res) :
    F' = I.frame s ∨ ∃ y, I.validAct (I.frame s) (Rk I s k).2.2.1 y F' = true :=
  outcome_spec I _ _ _ _ _ _ hf.2

theorem fire_len {s k : ℕ} {F' res : List ℕ} (hf : Fires I s k F' res) : F'.length =
    (I.frame s).length := by
  rcases fire_act I hf with h | ⟨y, h⟩
  · rw [h]
  · exact (validAct_spec I _ _ _ _ h).1

theorem frame_getD_nofire {s : ℕ} (hn : ∀ k F' res, ¬ Fires I s k F' res) {a : ℕ}
    (ha : a < (I.frame s).length) : (I.frame (s + 1)).getD a 0 = (I.frame s).getD a 0 := by
  rcases frame_succ_nofire I hn with h | h
  · rw [h]; exact getD_of_prefix (expand_prefix I _) ha
  · rw [h]

theorem frame_getD_fire {s k : ℕ} {F' res : List ℕ} (hf : Fires I s k F' res) {a : ℕ}
    (ha : a < (I.frame s).length) (hm : (I.frame s).getD a 0 ∈ (Rk I s k).2.2.1) :
    (I.frame (s + 1)).getD a 0 = (I.frame s).getD a 0 := by
  rw [frame_succ_fire I hf]
  have ha' : a < F'.length := by rw [fire_len I hf]; exact ha
  rw [getD_of_prefix (expand_prefix I _) ha']
  rcases fire_act I hf with h | ⟨y, h⟩
  · rw [h]
  · exact (validAct_full I h).1 a ha hm

theorem frame_len_succ (s : ℕ) : (I.frame s).length ≤ (I.frame (s + 1)).length := by
  obtain ⟨F', hl, hp, -⟩ := frame_step (I := I) s
  show (I.stage s).1.length ≤ (I.stage (s + 1)).1.length
  rw [← hl]; exact hp.length_le

theorem frame_len_mono {s t : ℕ} (h : s ≤ t) : (I.frame s).length ≤ (I.frame t).length := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (frame_len_succ I _)

theorem gensOf_mem_idx {F : List ℕ} {k : ℕ} {acc : List ℕ} {j : ℕ} (hj : j ≤ k)
    (hjl : j < F.length) : F.getD j 0 ∈ gensOf F k acc := by
  unfold gensOf
  simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact Or.inl (Or.inr ⟨j, ⟨by omega, hjl⟩, rfl⟩)

theorem gensOf_mem_code {F : List ℕ} {k : ℕ} {acc : List ℕ} {m : ℕ} (hm : m ≤ k) (hmF : m ∈ F) :
    m ∈ gensOf F k acc := by
  unfold gensOf
  simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact Or.inl (Or.inl ⟨by omega, hmF⟩)

theorem gensOf_mem_acc {F : List ℕ} {k : ℕ} {acc : List ℕ} {x : ℕ} (hx : x ∈ acc) : x ∈
    gensOf F k acc := by
  unfold gensOf
  simp only [List.mem_append]
  exact Or.inr hx

theorem mem_restr_of {R : List RState} {k j x : ℕ} (hj : j < k) (hkR : k ≤ R.length)
    (hx : x ∈ (R.getD j rInit).2.2.2) : x ∈ restr R k := by
  unfold restr
  rw [List.mem_flatMap]
  refine ⟨R.getD j rInit, ?_, hx⟩
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact List.mem_take_iff_getElem.2 ⟨j, by simp; omega, rfl⟩

/-- An action by `R_k` fixes the entries at indices `≤ k` and the entries that are codes `≤ k`. -/
theorem fire_fix {s k : ℕ} {F' res : List ℕ} (hf : Fires I s k F' res) {a : ℕ}
    (ha : a < (I.frame s).length) (h : a ≤ k ∨ (I.frame s).getD a 0 ≤ k) :
    (I.frame (s + 1)).getD a 0 = (I.frame s).getD a 0 := by
  apply frame_getD_fire I hf ha
  rw [Rk_gens I (Fires_lt I hf)]
  rcases h with h | h
  · exact gensOf_mem_idx h ha
  · exact gensOf_mem_code h (DiagFrameAux.getD_mem ha)

/-- An action by `R_k` fixes the entries equal to a restraint of `R_j`, `j < k`. -/
theorem fire_fix_restr {s k j x : ℕ} {F' res : List ℕ} (hf : Fires I s k F' res) {a : ℕ}
    (ha : a < (I.frame s).length) (hj : j < k) (hx : x ∈ (Rk I s j).2.2.2)
    (hxa : (I.frame s).getD a 0 = x) :
    (I.frame (s + 1)).getD a 0 = (I.frame s).getD a 0 := by
  apply frame_getD_fire I hf ha
  rw [Rk_gens I (Fires_lt I hf)]
  apply gensOf_mem_acc
  rw [hxa]
  apply mem_restr_of hj (by rw [Rl_length]; exact (Fires_lt I hf).le) hx

end FrameFacts

section Outcome
variable (I : Ingr)

theorem outs_mono {s t k N : ℕ} (hall : ((I.outs s k N).all fun o => o.isSome) = true)
    (hst : s ≤ t) : I.outs t k N = I.outs s k N := by
  unfold Ingr.outs at *
  simp only [List.all_eq_true, List.mem_map] at hall
  apply List.map_congr_left
  intro w hw
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hall _ ⟨w, hw, rfl⟩)
  rw [hv]
  exact Nat.Partrec.Code.evaln_mono hst hv

theorem ys_mono {s t k N : ℕ} (hall : ((I.outs s k N).all fun o => o.isSome) = true) (hst : s ≤ t) :
    I.ys t k N = I.ys s k N := by
  unfold Ingr.ys; rw [outs_mono I hall hst]

theorem viol_mono {s t k N : ℕ} {F : List ℕ} (hall : ((I.outs s k N).all fun o => o.isSome) = true)
    (hst : s ≤ t) : I.viol t F k N = I.viol s F k N := by
  unfold Ingr.viol; rw [outs_mono I hall hst, ys_mono I hall hst]

theorem ready_spec {s k : ℕ} {F : List ℕ} {r : RState} :
    I.ready s F k r = true ↔ r.1 = 1 ∧ k.unpair.1 < I.d ∧
    ((I.outs s k r.2.1).all fun o => o.isSome) = true ∧
      (∀ y ∈ I.ys s k r.2.1, y < F.length) := by
  unfold Ingr.ready
  simp [Bool.and_eq_true, List.all_eq_true, and_assoc]

theorem ready_mono {s t k : ℕ} {F : List ℕ} {r : RState} (h : I.ready s F k r = true)
    (hst : s ≤ t) : I.ready t F k r = true := by
  rw [ready_spec] at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [outs_mono I h3 hst]; exact h3
  · rw [ys_mono I h3 hst]; exact h4

theorem outcome_res {s : ℕ} {F : List ℕ} {k : ℕ} {r : RState} {F' res : List ℕ}
    (h : I.outcome s F k r = some (F', res)) (hv : I.viol s F k r.2.1 = false)
    (hy : ∀ y ∈ I.ys s k r.2.1, y < F.length) :
    ∃ y ∈ I.ys s k r.2.1, y < F'.length ∧ res = [F'.getD y 0] ∧ I.cz (F'.getD y 0) = false := by
  unfold Ingr.outcome at h
  rw [hv] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · rename_i y hy1
    have hp := List.find?_some hy1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    refine ⟨y, List.mem_of_find?_eq_some hy1, hy _ (List.mem_of_find?_eq_some hy1), rfl, ?_⟩
    simpa using hp
  · split at h
    · rename_i c hc
      have hcok := List.find?_some hc
      unfold Ingr.candOK at hcok
      split at h
      · rename_i j gl hd
        rw [hd] at hcok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcok
        obtain ⟨⟨hj, hva⟩⟩ := And.intro hcok (trivial)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        have hyj : (I.ys s k r.2.1).getD j 0 ∈ I.ys s k r.2.1 := by
          rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
        have hl := (validAct_spec I _ _ _ _ hva).1
        refine ⟨_, hyj, by rw [hl]; exact hy _ hyj, rfl, (validAct_full I hva).2.2⟩
      · simp at h
    · simp at h

theorem outcome_ne_none {s : ℕ} {F : List ℕ} {k : ℕ} {r : RState} (hv : I.viol s F k r.2.1 = false)
    {c : ℕ} (hc : c < s) (hok : I.candOK F r.2.2.1 (I.ys s k r.2.1) c = true) :
    I.outcome s F k r ≠ none := by
  intro h
  unfold Ingr.outcome at h
  rw [hv] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · simp at h
  · split at h
    · rename_i c' hc'
      split at h
      · simp at h
      · rename_i hd
        have hcok := List.find?_some hc'
        unfold Ingr.candOK at hcok
        rw [hd] at hcok
        simp at hcok
    · rename_i hn
      have := List.find?_eq_none.1 hn c (List.mem_range.2 hc)
      simp [hok] at this

end Outcome

section Util

theorem const_bounded {α : Type*} (f : ℕ → ℕ → α) (N : ℕ)
    (h : ∀ j < N, ∃ s₀, ∀ s, s₀ ≤ s → f s j = f s₀ j) :
    ∃ s₀, ∀ j < N, ∀ s, s₀ ≤ s → f s j = f s₀ j := by
  induction N with
  | zero => exact ⟨0, by simp⟩
  | succ N ih =>
    obtain ⟨a, ha⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨b, hb⟩ := h N (by omega)
    refine ⟨max a b, fun j hj s hs => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [ha j hj s (le_trans (le_max_left _ _) hs), ha j hj (max a b) (le_max_left _ _)]
    · rw [hb s (le_trans (le_max_right _ _) hs), hb (max a b) (le_max_right _ _)]

theorem antitone_const (f : ℕ → ℕ) (hm : ∀ s, f (s + 1) ≤ f s) :
    ∃ s₀, ∀ s, s₀ ≤ s → f s = f s₀ := by
  classical
  have hex : ∃ n, ∃ s, f s = n := ⟨f 0, 0, rfl⟩
  obtain ⟨s₀, hs₀⟩ := Nat.find_spec hex
  refine ⟨s₀, fun s hs => ?_⟩
  have h1 : f s ≤ f s₀ := by
    induction s, hs using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (hm _).trans ih
  have h2 : Nat.find hex ≤ f s := Nat.find_min' hex ⟨s, rfl⟩
  omega

theorem mono_bdd_const (f : ℕ → ℕ) (B : ℕ) (hm : ∀ s, f s ≤ f (s + 1)) (hb : ∀ s, f s ≤ B) :
    ∃ s₀, ∀ s, s₀ ≤ s → f s = f s₀ := by
  obtain ⟨s₀, h⟩ := antitone_const (fun s => B - f s)
      (fun s => by have := hm s; have := hb s; have := hb (s + 1); omega)
  refine ⟨s₀, fun s hs => ?_⟩
  have := h s hs
  have := hb s
  have := hb s₀
  omega

theorem restr_congr {R R' : List RState} {k : ℕ} (hR : k ≤ R.length) (hR' : k ≤ R'.length)
    (h : ∀ j < k, R.getD j rInit = R'.getD j rInit) : restr R k = restr R' k := by
  unfold restr
  congr 1
  apply List.ext_getElem (by simp; omega)
  intro j h1 h2
  simp only [List.getElem_take]
  have h3 : j < k := by simp at h1; omega
  have := h j h3
  rwa [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this

end Util

section Fin
variable (I : Ingr)

/-- Nothing fires below `k` at stage `s`. -/
def NoBelow (k s : ℕ) : Prop := ∀ k₀ F' res, Fires I s k₀ F' res → k ≤ k₀

theorem Sk_succ_keep {s j : ℕ} (hj : j < s) (hn : ∀ k₀ F' res, Fires I s k₀ F' res → j < k₀) :
    Sk I (s + 1) j = Rk I s j := by
  by_cases h : ∃ k₀ F' res, Fires I s k₀ F' res
  · obtain ⟨k₀, F', res, hf⟩ := h
    exact Sk_succ_lt I hf (hn _ _ _ hf)
  · push Not at h
    exact Sk_succ_nofire I (fun k F' res => h k F' res) hj

theorem nofire_of_const {k s₀ : ℕ} (h : ∀ s, s₀ ≤ s → Sk I s k = Sk I s₀ k) {s : ℕ} (hs : s₀ ≤ s)
    {F' res : List ℕ} : ¬ Fires I s k F' res :=
  fun hf => Fires_changes I hf ((h (s + 1) (by omega)).trans (h s hs).symm)

theorem noBelow_of_const {k s₀ : ℕ} (h : ∀ j < k, ∀ s, s₀ ≤ s → Sk I s j = Sk I s₀ j) {s : ℕ}
    (hs : s₀ ≤ s) : NoBelow I k s := by
  intro k₀ F' res hf
  by_contra hlt
  exact nofire_of_const I (h k₀ (by omega)) hs hf

theorem Rk_eq_Sk_below {k s₀ : ℕ} (h : ∀ j < k, ∀ s, s₀ ≤ s → Sk I s j = Sk I s₀ j) {s j : ℕ}
    (hs : s₀ ≤ s) (hjk : j < k) (hjs : j < s) : Rk I s j = Sk I s j := by
  have hnb := noBelow_of_const I h hs
  have := Sk_succ_keep I hjs (fun k₀ F' res hf => lt_of_lt_of_le hjk (hnb k₀ F' res hf))
  rw [← this, h j hjk (s + 1) (by omega), h j hjk s hs]

theorem restr_const {k s₀ : ℕ} (h : ∀ j < k, ∀ s, s₀ ≤ s → Sk I s j = Sk I s₀ j) (hk : k < s₀)
    {s : ℕ} (hs : s₀ ≤ s) : restr (Rl I s) k = restr (Rl I s₀) k := by
  apply restr_congr (by rw [Rl_length]; omega) (by rw [Rl_length]; omega)
  intro j hj
  have h1 := Rk_eq_Sk_below I h hs hj (by omega)
  have h2 := Rk_eq_Sk_below I h (le_refl s₀) hj (by omega)
  show Rk I s j = Rk I s₀ j
  rw [h1, h2, h j hj s hs]

theorem entry_step {k s : ℕ} (hnb : NoBelow I k s) {a : ℕ} (ha : a < (I.frame s).length)
    (h : a ≤ k ∨ (I.frame s).getD a 0 ≤ k) : (I.frame (s + 1)).getD a 0 = (I.frame s).getD a 0 := by
  by_cases hf : ∃ k₀ F' res, Fires I s k₀ F' res
  · obtain ⟨k₀, F', res, hf⟩ := hf
    have := hnb _ _ _ hf
    exact fire_fix I hf ha (by omega)
  · push Not at hf
    exact frame_getD_nofire I (fun k F' res => hf k F' res) ha

theorem entry_const {k s₀ : ℕ} (hnb : ∀ s, s₀ ≤ s → NoBelow I k s) {s t : ℕ} (hs : s₀ ≤ s)
    (hst : s ≤ t) {a : ℕ} (ha : a < (I.frame s).length) (hak : a ≤ k) :
    (I.frame t).getD a 0 = (I.frame s).getD a 0 := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t hst ih =>
    rw [entry_step I (hnb t (by omega)) (lt_of_lt_of_le ha (frame_len_mono I hst)) (Or.inl hak), ih]

theorem code_step {k s : ℕ} (hnb : NoBelow I k s) {m : ℕ} (hm : m ≤ k) (hmF : m ∈ I.frame s) :
    m ∈ I.frame (s + 1) := by
  obtain ⟨a, ha, hma⟩ := List.getElem_of_mem hmF
  have hga : (I.frame s).getD a 0 = m := by rw [List.getD_eq_getElem _ _ ha, hma]
  have := entry_step I hnb ha (Or.inr (by rw [hga]; exact hm))
  rw [hga] at this
  have ha' : a < (I.frame (s + 1)).length := lt_of_lt_of_le ha (frame_len_succ I s)
  rw [← this]
  exact DiagFrameAux.getD_mem ha'

end Fin

section Fin2
variable (I : Ingr)

theorem gens_const (k s₀ : ℕ) (hnb : ∀ s, s₀ ≤ s → NoBelow I k s) :
    ∃ s₁, s₀ ≤ s₁ ∧ ∀ A s, s₁ ≤ s → gensOf (I.frame s) k A = gensOf (I.frame s₁) k A := by
  classical
  let M : ℕ → Finset ℕ := fun s => (Finset.range (k + 1)).filter (fun j => j ∈ I.frame s)
  let L : ℕ → Finset ℕ := fun s => (Finset.range (k + 1)).filter (fun j => j < (I.frame s).length)
  have hM : ∀ s, s₀ ≤ s → M s ⊆ M (s + 1) := by
    intro s hs j hj
    simp only [M, Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨hj.1, code_step I (hnb s hs) (by omega) hj.2⟩
  have hMc : ∀ s t, s₀ ≤ s → s ≤ t → M s ⊆ M t := by
    intro s t hs hst
    induction t, hst using Nat.le_induction with
    | base => exact le_rfl
    | succ t hst ih => exact ih.trans (hM t (by omega))
  have hLc : ∀ s t, s ≤ t → L s ⊆ L t := by
    intro s t hst j hj
    simp only [L, Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨hj.1, lt_of_lt_of_le hj.2 (frame_len_mono I hst)⟩
  obtain ⟨n₀, hn₀⟩ := mono_bdd_const (fun n => (M (s₀ + n)).card + (L (s₀ + n)).card) (2 * (k + 1))
    (fun n => by
      have h1 := Finset.card_le_card (hMc (s₀ + n) (s₀ + (n + 1)) (by omega) (by omega))
      have h2 := Finset.card_le_card (hLc (s₀ + n) (s₀ + (n + 1)) (by omega))
      omega)
    (fun n => by
      have h1 : (M (s₀ + n)).card ≤ k + 1 := by
        calc (M (s₀ + n)).card ≤ (Finset.range (k + 1)).card := Finset.card_filter_le _ _
          _ = k + 1 := Finset.card_range _
      have h2 : (L (s₀ + n)).card ≤ k + 1 := by
        calc (L (s₀ + n)).card ≤ (Finset.range (k + 1)).card := Finset.card_filter_le _ _
          _ = k + 1 := Finset.card_range _
      omega)
  refine ⟨s₀ + n₀, by omega, fun A s hs => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, s = s₀ + n := ⟨s - s₀, by omega⟩
  have hn : n₀ ≤ n := by omega
  have e := hn₀ n hn
  have h1 := Finset.card_le_card (hMc (s₀ + n₀) (s₀ + n) (by omega) (by omega))
  have h2 := Finset.card_le_card (hLc (s₀ + n₀) (s₀ + n) (by omega))
  have eM : M (s₀ + n₀) = M (s₀ + n) :=
      Finset.eq_of_subset_of_card_le (hMc _ _ (by omega) (by omega)) (by omega)
  have eL : L (s₀ + n₀) = L (s₀ + n) := Finset.eq_of_subset_of_card_le (hLc _ _ (by omega))
      (by omega)
  unfold gensOf
  have f1 : (List.range (k + 1)).filter (fun j => decide (j ∈ I.frame (s₀ + n))) =
      (List.range (k + 1)).filter (fun j => decide (j ∈ I.frame (s₀ + n₀))) := by
    apply List.filter_congr
    intro j hj
    have := Finset.ext_iff.1 eM j
    simp only [M, Finset.mem_filter, Finset.mem_range, List.mem_range] at this hj
    simp only [decide_eq_decide]
    tauto
  have f2 : (List.range (k + 1)).filter (fun j => decide (j < (I.frame (s₀ + n)).length)) =
      (List.range (k + 1)).filter (fun j => decide (j < (I.frame (s₀ + n₀)).length)) := by
    apply List.filter_congr
    intro j hj
    have := Finset.ext_iff.1 eL j
    simp only [L, Finset.mem_filter, Finset.mem_range, List.mem_range] at this hj
    simp only [decide_eq_decide]
    tauto
  rw [f1, f2]
  congr 2
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
  exact entry_const I hnb (by omega) (by omega) hj.2 (by omega)

end Fin2

section Fin3
variable (I : Ingr)

theorem Sk_succ_cases {k t : ℕ} (hnb : NoBelow I k t) (hkt : k < t) :
    Sk I (t + 1) k = Rk I t k ∨
      ∃ F' res, Fires I t k F' res ∧ Sk I (t + 1) k =
      (2, (Rk I t k).2.1, (Rk I t k).2.2.1, res) := by
  by_cases hf : ∃ k₀ F' res, Fires I t k₀ F' res
  · obtain ⟨k₀, F', res, hf⟩ := hf
    have := hnb _ _ _ hf
    rcases Nat.lt_or_ge k k₀ with h | h
    · left; exact Sk_succ_lt I hf h
    · obtain rfl : k = k₀ := by omega
      right; exact ⟨F', res, hf, Sk_succ_eq I hf⟩
  · push Not at hf
    left; exact Sk_succ_nofire I (fun k F' res => hf k F' res) hkt

theorem fin_aux (k : ℕ) : ∃ s₀, ∀ s, s₀ ≤ s → Sk I s k = Sk I s₀ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  obtain ⟨s₀', hs₀'⟩ := const_bounded (fun s j => Sk I s j) k (fun j hj => ih j hj)
  have hc : ∀ j < k, ∀ s, max s₀' (k + 1) ≤ s → Sk I s j = Sk I (max s₀' (k + 1)) j := by
    intro j hj s hs
    have e1 := hs₀' j hj s (le_trans (le_max_left _ _) hs)
    have e2 := hs₀' j hj (max s₀' (k + 1)) (le_max_left _ _)
    rw [e1, e2]
  generalize hs₀ : max s₀' (k + 1) = s₀ at hc
  have hks₀ : k + 1 ≤ s₀ := by rw [← hs₀]; exact le_max_right _ _
  have hnb : ∀ s, s₀ ≤ s → NoBelow I k s := fun s hs => noBelow_of_const I hc hs
  obtain ⟨s₁, hs₁, hg⟩ := gens_const I k s₀ hnb
  have hgen : ∀ s, s₁ ≤ s → (Rk I s k).2.2.1 = gensOf (I.frame s₁) k (restr (Rl I s₀) k) := by
    intro s hs
    rw [Rk_gens I (by omega), restr_const I hc (by omega) (by omega), hg _ s hs]
  have claim1 : ∀ t, s₁ ≤ t → (Sk I (t + 1) k).1 ≠ 0 ∧
      (Sk I (t + 1) k).2.2.1 = gensOf (I.frame s₁) k (restr (Rl I s₀) k) := by
    intro t ht
    rcases Sk_succ_cases I (hnb t (by omega)) (by omega) with h | ⟨F', res, -, h⟩
    · rw [h]; exact ⟨Rk_tag_ne I (by omega), hgen t ht⟩
    · rw [h]; exact ⟨by simp, hgen t ht⟩
  have claim2 : ∀ t, s₁ + 1 ≤ t → Rk I t k = Sk I t k := by
    intro t ht
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    obtain ⟨h1, h2⟩ := claim1 t' (by omega)
    exact Rk_kept I (by omega) h1 (by rw [h2, hgen (t' + 1) (by omega)])
  by_cases hA : ∃ t, s₁ + 1 ≤ t ∧ (Sk I t k).1 = 2
  · obtain ⟨t, ht, ht2⟩ := hA
    refine ⟨t, fun u hu => ?_⟩
    induction u, hu using Nat.le_induction with
    | base => rfl
    | succ u hu ih =>
      rcases Sk_succ_cases I (hnb u (by omega)) (by omega) with h | ⟨F', res, hf, -⟩
      · rw [h, claim2 u (by omega), ih]
      · exfalso
        have hr := Fires_ready I hf
        rw [ready_spec] at hr
        have := hr.1
        rw [claim2 u (by omega), ih] at this
        rw [this] at ht2; omega
  · push Not at hA
    refine ⟨s₁ + 1, fun u hu => ?_⟩
    induction u, hu using Nat.le_induction with
    | base => rfl
    | succ u hu ih =>
      rcases Sk_succ_cases I (hnb u (by omega)) (by omega) with h | ⟨F', res, hf, h⟩
      · rw [h, claim2 u (by omega), ih]
      · exfalso
        have := hA (u + 1) (by omega)
        rw [h] at this
        simp at this

end Fin3

section Frozen
universe u
variable (I : Ingr)

theorem fireIdx_spec {s k : ℕ} (h : fireIdx I s = some k) :
    k < s ∧ I.ready s (I.frame s) k (Rk I s k) = true ∧
      ∀ j < k, I.ready s (I.frame s) j (Rk I s j) = false := by
  have h1 := List.find?_range_eq_some.1 h
  refine ⟨?_, h1.1, fun j hj => ?_⟩
  · have := h1.2.1
    rw [List.mem_range, Rl_length] at this; exact this
  · simpa using h1.2.2 j hj

theorem fireIdx_isSome {s k : ℕ} (hk : k < s) (hr : I.ready s (I.frame s) k (Rk I s k) = true) :
    ∃ j, fireIdx I s = some j ∧ j ≤ k := by
  have hne : fireIdx I s ≠ none := by
    intro hn
    unfold fireIdx at hn
    have := List.find?_eq_none.1 hn k (List.mem_range.2 (by rw [Rl_length]; exact hk))
    simp [hr] at this
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hne
  refine ⟨j, hj, ?_⟩
  by_contra hjk
  have := (fireIdx_spec I hj).2.2 k (by omega)
  rw [hr] at this; cases this

/-- The step at stage `s` is a frozen one: the least ready requirement is still searching. -/
def Frozen (s : ℕ) : Prop :=
  ∃ k, fireIdx I s = some k ∧ I.outcome s (I.frame s) k (Rk I s k) = none ∧
    I.stage (s + 1) = (I.frame s, Rl I s ++ [rInit])

theorem Frozen.frame {s : ℕ} (h : Frozen I s) : I.frame (s + 1) = I.frame s := by
  obtain ⟨k, -, -, h⟩ := h
  unfold Ingr.frame; rw [h]; rfl

theorem Frozen.Rk_succ {s : ℕ} (h : Frozen I s) {j : ℕ} (hj : j < s) : Rk I (s + 1) j =
    Rk I s j := by
  have hF := Frozen.frame I h
  obtain ⟨k, -, -, hst⟩ := h
  have h1 : (Rl I (s + 1)).take s = Rl I s := by
    have e1 : Rl I (s + 1) = refresh (I.frame s) (Rl I s ++ [rInit]) := by
      unfold Rl; rw [hF, hst]; rfl
    have e2 : (Rl I s).length = s := Rl_length I s
    rw [e1, refresh_take _ _ (by rw [List.length_append, e2]; simp)]
    have := refresh_idem (I.frame s) (I.stage s).2 (m := s) (by rw [length_req])
    unfold Rl at e2 ⊢
    rw [this, List.take_of_length_le e2.le]
  unfold Rk
  rw [← h1]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]

theorem Frozen.ready_succ {s k : ℕ} (h : Frozen I s) (hk : k < s)
    (hr : I.ready s (I.frame s) k (Rk I s k) = true) :
    I.ready (s + 1) (I.frame (s + 1)) k (Rk I (s + 1) k) = true := by
  rw [Frozen.frame I h, Frozen.Rk_succ I h hk]
  exact ready_mono I hr (by omega)

theorem expand_length_gt {P : Type u} [AddCommGroup P] {eP : ℕ ≃ P} (h : Cp I eP) {F : List ℕ}
    (hz : I.zero ∈ F) : F.length < (I.expand F).length := by
  have ho := ordMod_spec (I := I) F (leastNotIn F)
  have hx := leastNotIn_spec F
  have h2 : 2 ≤ I.ordMod F (leastNotIn F) := by
    by_contra hlt
    obtain h1 : I.ordMod F (leastNotIn F) = 1 := by omega
    rw [h1] at ho
    have e : I.nsmul 1 (leastNotIn F) = leastNotIn F := by
      apply eP.injective; rw [h.hnsmul]; simp
    rw [e] at ho
    rcases ho.2 with h3 | h3
    · exact hx h3
    · rw [h3] at hx; exact hx hz
  unfold Ingr.expand
  rw [List.length_append]
  have : 0 < ((List.range (I.ordMod F (leastNotIn F) - 1)).flatMap
      (fun n => F.map (fun c => I.add c (I.nsmul (n + 1) (leastNotIn F))))).length := by
    apply List.length_pos_of_mem (a := I.add I.zero (I.nsmul (0 + 1) (leastNotIn F)))
    rw [List.mem_flatMap]
    exact ⟨0, List.mem_range.2 (by omega), List.mem_map.2 ⟨I.zero, hz, rfl⟩⟩
  omega

theorem fire_zero_mem {P : Type u} [AddCommGroup P] {eP : ℕ ≃ P} (h : Cp I eP) {s k : ℕ}
    {F' res : List ℕ} (hf : Fires I s k F' res) (hz : I.zero ∈ I.frame s) : I.zero ∈ F' := by
  rcases fire_act I hf with h1 | ⟨y, h1⟩
  · rw [h1]; exact hz
  · exact zero_mem_validAct I h.hadd h.hzero hz h1

end Frozen

section Stuck
universe u
variable (I : Ingr)

theorem viol_false_of_none {s : ℕ} {F : List ℕ} {k : ℕ} {r : RState}
    (h : I.outcome s F k r = none) : I.viol s F k r.2.1 = false := by
  unfold Ingr.outcome at h
  by_contra hv
  rw [Bool.not_eq_false] at hv
  rw [hv] at h
  simp at h

/-- The construction cannot be frozen from some stage on. -/
theorem stuck {P : Type u} [AddCommGroup P] {r : ℕ} {χ : P →+ (Fin r → QZ)} {eP : ℕ ≃ P} {p : ℕ}
    (h : IsSem χ eP p I) {s₂ : ℕ} (hF : ∀ s, s₂ ≤ s → Frozen I s) : False := by
  let K : ℕ → ℕ := fun s => (fireIdx I s).getD 0
  have hK : ∀ s, s₂ ≤ s → fireIdx I s = some (K s) := by
    intro s hs
    obtain ⟨k, hk, -⟩ := hF s hs
    simp [K, hk]
  have hmono : ∀ n, K (s₂ + (n + 1)) ≤ K (s₂ + n) := by
    intro n
    have hs : s₂ ≤ s₂ + n := by omega
    obtain ⟨hlt, hrd, -⟩ := fireIdx_spec I (hK _ hs)
    have hrd' := Frozen.ready_succ I (hF _ hs) hlt hrd
    obtain ⟨-, -, hleast⟩ := fireIdx_spec I (hK (s₂ + (n + 1)) (by omega))
    by_contra hgt
    push Not at hgt
    have := hleast _ hgt
    rw [show s₂ + (n + 1) = s₂ + n + 1 by omega] at this
    rw [hrd'] at this
    cases this
  obtain ⟨n₀, hn₀⟩ := antitone_const (fun n => K (s₂ + n)) hmono
  have hKc : ∀ s, s₂ + n₀ ≤ s → K s = K (s₂ + n₀) := by
    intro s hs
    have := hn₀ (s - s₂) (by omega)
    rwa [show s₂ + (s - s₂) = s by omega] at this
  generalize hs₃ : s₂ + n₀ = s₃ at hKc
  have hs₃' : s₂ ≤ s₃ := by omega
  have hFr : ∀ s, s₃ ≤ s → I.frame s = I.frame s₃ := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => rfl
    | succ s hs ih => rw [Frozen.frame I (hF s (by omega)), ih]
  obtain ⟨hlt3, hrd3, -⟩ := fireIdx_spec I (hK s₃ hs₃')
  have hRk : ∀ s, s₃ ≤ s → Rk I s (K s₃) = Rk I s₃ (K s₃) := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => rfl
    | succ s hs ih => rw [Frozen.Rk_succ I (hF s (by omega)) (by omega), ih]
  have hout : ∀ s, s₃ ≤ s → I.outcome s (I.frame s) (K s₃) (Rk I s (K s₃)) = none := by
    intro s hs
    obtain ⟨k, hk, ho, -⟩ := hF s (by omega)
    have := hKc s hs
    have hk' : k = K s := by have := hK s (by omega); rw [hk] at this; exact Option.some.inj this
    rw [← this, ← hk']
    exact ho
  have hviol := viol_false_of_none I (hout s₃ le_rfl)
  obtain ⟨c₀, hc₀⟩ := Ingr.exists_candidate I h (s := s₃) (k := K s₃) hrd3 hviol
  have hall := ((ready_spec I).1 hrd3).2.2.1
  have hs : s₃ ≤ max s₃ (c₀ + 1) := le_max_left _ _
  have hfin := hout _ hs
  rw [hFr _ hs, hRk _ hs] at hfin
  refine outcome_ne_none I ?_ (c := c₀) (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)) ?_
      hfin
  · rw [viol_mono I hall hs]; exact hviol
  · rw [ys_mono I hall hs]; exact hc₀

end Stuck

section Surj
universe u
variable (I : Ingr)

theorem mem_of_lt_leastNotIn (F : List ℕ) {m : ℕ} (h : m < leastNotIn F) : m ∈ F := by
  unfold leastNotIn at h
  have := Nat.find_min (p := fun m => m ∉ F) _ h
  simpa using this

theorem leastNotIn_mem_expand {P : Type u} [AddCommGroup P] {eP : ℕ ≃ P} (h : Cp I eP) {F : List ℕ}
    (hz : I.zero ∈ F) : leastNotIn F ∈ I.expand F := by
  have ho := ordMod_spec (I := I) F (leastNotIn F)
  have hx := leastNotIn_spec F
  have h2 : 2 ≤ I.ordMod F (leastNotIn F) := by
    by_contra hlt
    obtain h1 : I.ordMod F (leastNotIn F) = 1 := by omega
    rw [h1] at ho
    have e : I.nsmul 1 (leastNotIn F) = leastNotIn F := by
      apply eP.injective; rw [h.hnsmul]; simp
    rw [e] at ho
    rcases ho.2 with h3 | h3
    · exact hx h3
    · rw [h3] at hx; exact hx hz
  rw [expand_mem h]
  refine ⟨1, by omega, I.zero, hz, ?_⟩
  apply eP.injective
  rw [eP_tm h, h.hzero]; simp

theorem expand_info {c t : ℕ} (hnb : NoBelow I c t) (hnf : ¬ Frozen I t) :
    ∃ F', I.frame (t + 1) = I.expand F' ∧ (I.frame t = F' ∨ ∃ k res, Fires I t k F' res) ∧
      ∀ a, a < (I.frame t).length → (I.frame t).getD a 0 ≤ c →
        a < F'.length ∧ F'.getD a 0 = (I.frame t).getD a 0 := by
  rcases step_trichotomy I t with ⟨-, hst⟩ | ⟨k, hk, ho, hst⟩ | ⟨k, F', res, hf, hst⟩
  · refine ⟨I.frame t, ?_, Or.inl rfl, fun a ha _ => ⟨ha, rfl⟩⟩
    unfold Ingr.frame; rw [hst]; rfl
  · exact absurd ⟨k, hk, ho, hst⟩ hnf
  · refine ⟨F', frame_succ_fire I hf, Or.inr ⟨k, res, hf⟩, fun a ha hac => ?_⟩
    have ha' : a < F'.length := by rw [fire_len I hf]; exact ha
    refine ⟨ha', ?_⟩
    have h1 := entry_step I hnb ha (Or.inr hac)
    rw [frame_succ_fire I hf, getD_of_prefix (expand_prefix I _) ha'] at h1
    exact h1

end Surj

section Surj2
universe u
variable (I : Ingr)

theorem surj_aux {P : Type u} [AddCommGroup P] {r : ℕ} {χ : P →+ (Fin r → QZ)} {eP : ℕ ≃ P} {p : ℕ}
    (h : IsSem χ eP p I) (c : ℕ) :
    ∃ j s₀, ∀ s, s₀ ≤ s → j < (I.frame s).length ∧ (I.frame s).getD j 0 = c := by
  have hcp : Cp I eP := ⟨h.add, h.nsmul, h.zero⟩
  obtain ⟨s₁, hs₁⟩ := const_bounded (fun s k => Sk I s k) c (fun k _ => fin_aux I k)
  have hnb : ∀ s, s₁ ≤ s → NoBelow I c s :=
    fun s hs => noBelow_of_const I (s₀ := s₁) (fun k hk s hs => hs₁ k hk s hs) hs
  let M : ℕ → Finset ℕ := fun s => (Finset.range (c + 1)).filter (fun j => j ∈ I.frame s)
  have hM : ∀ s, s₁ ≤ s → M s ⊆ M (s + 1) := by
    intro s hs j hj
    simp only [M, Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨hj.1, code_step I (hnb s hs) (by omega) hj.2⟩
  have hMc : ∀ s t, s₁ ≤ s → s ≤ t → M s ⊆ M t := by
    intro s t hs hst
    induction t, hst using Nat.le_induction with
    | base => exact le_rfl
    | succ t hst ih => exact ih.trans (hM t (by omega))
  obtain ⟨n₀, hn₀⟩ := mono_bdd_const (fun n => (M (s₁ + n)).card) (c + 1)
    (fun n => Finset.card_le_card (hMc (s₁ + n) (s₁ + (n + 1)) (by omega) (by omega)))
    (fun n => by
      calc (M (s₁ + n)).card ≤ (Finset.range (c + 1)).card := Finset.card_filter_le _ _
        _ = c + 1 := Finset.card_range _)
  have hMeq : ∀ s, s₁ + n₀ ≤ s → M s = M (s₁ + n₀) := by
    intro s hs
    obtain ⟨n, rfl⟩ : ∃ n, s = s₁ + n := ⟨s - s₁, by omega⟩
    have e := hn₀ n (by omega)
    exact (Finset.eq_of_subset_of_card_le (hMc _ _ (by omega) (by omega)) (by omega)).symm
  have hex : ∃ t, s₁ + n₀ ≤ t ∧ ¬ Frozen I t := by
    by_contra hcon
    push Not at hcon
    exact stuck I h hcon
  obtain ⟨t, ht, hnf⟩ := hex
  obtain ⟨F', hF1, hF2, hF3⟩ := expand_info I (hnb t (by omega)) hnf
  have hz := Ingr.zero_mem_frame I h.add h.nsmul h.zero t
  have hzF : I.zero ∈ F' := by
    rcases hF2 with h1 | ⟨k, res, hf⟩
    · rw [← h1]; exact hz
    · exact fire_zero_mem I hcp hf hz
  have hc : ∃ t', s₁ + n₀ ≤ t' ∧ c ∈ I.frame t' := by
    by_cases hxc : leastNotIn F' ≤ c
    · exfalso
      have hxm : leastNotIn F' ∈ I.frame (t + 1) := by
        rw [hF1]; exact leastNotIn_mem_expand I hcp hzF
      have hxM : leastNotIn F' ∈ M (t + 1) := by
        simp only [M, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hxm⟩
      rw [hMeq (t + 1) (by omega), ← hMeq t ht] at hxM
      have hxF : leastNotIn F' ∈ I.frame t := (Finset.mem_filter.1 hxM).2
      obtain ⟨a, ha, hax⟩ := List.getElem_of_mem hxF
      have hgd : (I.frame t).getD a 0 = leastNotIn F' := by rw [List.getD_eq_getElem _ _ ha, hax]
      obtain ⟨ha', hF'a⟩ := hF3 a ha (by rw [hgd]; exact hxc)
      apply leastNotIn_spec F'
      rw [← hgd, ← hF'a]
      exact DiagFrameAux.getD_mem ha'
    · push Not at hxc
      refine ⟨t + 1, by omega, ?_⟩
      rw [hF1]
      exact (expand_prefix I F').subset (mem_of_lt_leastNotIn F' hxc)
  obtain ⟨t', ht', hct'⟩ := hc
  obtain ⟨a, ha, hac⟩ := List.getElem_of_mem hct'
  have hga : (I.frame t').getD a 0 = c := by rw [List.getD_eq_getElem _ _ ha, hac]
  refine ⟨a, t', fun s hs => ?_⟩
  induction s, hs using Nat.le_induction with
  | base => exact ⟨ha, hga⟩
  | succ s hs ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨lt_of_lt_of_le h1 (frame_len_succ I s), ?_⟩
    rw [entry_step I (hnb s (by omega)) h1 (Or.inr (by rw [h2]))]
    exact h2

end Surj2

section Met
universe u
variable (I : Ingr)

theorem frozen_of_nofire {s : ℕ} (hfi : fireIdx I s ≠ none)
    (hnf : ∀ k F' res, ¬ Fires I s k F' res) : Frozen I s := by
  rcases step_trichotomy I s with ⟨h1, -⟩ | ⟨k, hk, ho, hst⟩ | ⟨k, F', res, hf, -⟩
  · exact absurd h1 hfi
  · exact ⟨k, hk, ho, hst⟩
  · exact absurd hf (hnf _ _ _)

/-- The last change of the stored record of `R_k`, to a record `r` of tag `2`: it is a firing of
`R_k`. -/
theorem last_change {k s₁ : ℕ} {r : RState} (hr : r.1 = 2) (hS : ∀ u, s₁ ≤ u → Sk I u k = r) :
    ∃ s' F' res, k < s' ∧ Fires I s' k F' res ∧ Sk I (s' + 1) k = r ∧
    (∀ t, s' + 1 ≤ t → Sk I t k = r) := by
  classical
  have hex : ∃ s, ∀ u, s ≤ u → Sk I u k = r := ⟨s₁, hS⟩
  have hs3 := Nat.find_spec hex
  have hpos : Nat.find hex ≠ 0 := by
    intro h0
    have := hs3 0 (by omega)
    rw [Sk_default I 0 k (by omega)] at this
    rw [← this] at hr
    simp [rInit] at hr
  obtain ⟨s', hs'⟩ : ∃ s', Nat.find hex = s' + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hmin : ¬ ∀ u, s' ≤ u → Sk I u k = r := Nat.find_min hex (by omega)
  rw [hs'] at hs3
  have hne : Sk I s' k ≠ r := by
    intro h
    apply hmin
    intro u hu
    rcases Nat.eq_or_lt_of_le hu with rfl | hlt
    · exact h
    · exact hs3 u hlt
  have hsucc : Sk I (s' + 1) k = r := hs3 _ le_rfl
  have hks : k < s' := by
    by_contra hge
    push Not at hge
    rcases Nat.eq_or_lt_of_le hge with h1 | h1
    · rw [← h1, Sk_succ_self] at hsucc
      rw [← hsucc] at hr; simp [rInit] at hr
    · rw [Sk_default I (s' + 1) k (by omega)] at hsucc
      rw [← hsucc] at hr; simp [rInit] at hr
  have hkept : Rk I s' k = r → False := by
    intro h
    have := Rk_tag2 I hks (by rw [h]; exact hr)
    exact hne (by rw [← this, h])
  by_cases hf : ∃ k₀ F' res, Fires I s' k₀ F' res
  · obtain ⟨k₀, F', res, hf⟩ := hf
    rcases lt_trichotomy k k₀ with h1 | rfl | h1
    · exfalso; rw [Sk_succ_lt I hf h1] at hsucc; exact hkept hsucc
    · exact ⟨s', F', res, hks, hf, hsucc, fun t ht => hs3 t ht⟩
    · exfalso
      rw [Sk_succ_gt I hf h1] at hsucc
      rw [← hsucc] at hr; simp [rInit] at hr
  · push Not at hf
    exfalso
    rw [Sk_succ_nofire I (fun k F' res => hf k F' res) hks] at hsucc
    exact hkept hsucc

/-- The restraint of a requirement whose record is constant from stage `t₀` on stays at its
index. -/
theorem restraint_stays {k t₀ : ℕ} {r : RState} (hS : ∀ t, t₀ ≤ t → Sk I t k = r)
    {z a : ℕ} (hz : z ∈ r.2.2.2) (ha : a < (I.frame t₀).length) (hFa : (I.frame t₀).getD a 0 = z) :
    ∀ t, t₀ ≤ t → a < (I.frame t).length ∧ (I.frame t).getD a 0 = z := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact ⟨ha, hFa⟩
  | succ t ht ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨lt_of_lt_of_le h1 (frame_len_succ I t), ?_⟩
    by_cases hf : ∃ k₀ F' res, Fires I t k₀ F' res
    · obtain ⟨k₀, F', res, hf⟩ := hf
      have hchg := Fires_changes I hf
      rcases lt_trichotomy k k₀ with h3 | rfl | h3
      · have hRk : Rk I t k = r := by
          rw [← Sk_succ_lt I hf h3, hS (t + 1) (by omega)]
        rw [fire_fix_restr I hf h1 h3 (x := z) (by rw [hRk]; exact hz) h2]
        exact h2
      · exact absurd ((hS (t + 1) (by omega)).trans (hS t ht).symm) hchg
      · exfalso
        have e := (hS (t + 1) (by omega)).symm.trans (Sk_succ_gt I hf h3)
        rw [e] at hz; simp [rInit] at hz
    · push Not at hf
      rw [frame_getD_nofire I (fun k F' res => hf k F' res) h1]
      exact h2

end Met

section Transfer
universe u
variable (I : Ingr) {P : Type u} [AddCommGroup P] {r : ℕ} {χ : P →+ (Fin r → QZ)} {eP : ℕ ≃ P}
    {p : ℕ}

theorem nsmul_stable (h : IsSem χ eP p I) {s t : ℕ} (hst : s ≤ t) {y : ℕ}
    (hy : y < (I.frame s).length) (n : ℕ) :
    n • eP ((I.frame s).getD y 0) = 0 ↔ n • eP ((I.frame t).getD y 0) = 0 := by
  have hfr := Ingr.isFrame_stage I (χ := χ) (eP := eP) h.add h.nsmul h.zero h.chiEq
  have hz := Ingr.zero_mem_frame I h.add h.nsmul h.zero s
  obtain ⟨w₀, hw₀, hw₀z⟩ := List.getElem_of_mem hz
  have hw₀s : eP ((I.frame s).getD w₀ 0) = 0 := by rw [List.getD_eq_getElem _ _ hw₀, hw₀z, h.zero]
  have hw₀t : eP ((I.frame t).getD w₀ 0) = 0 := by
    have := DiagFrameAux.hom_stable hfr hst hw₀ hw₀ hw₀ (by rw [hw₀s]; simp)
    simpa using this
  have key : ∀ n : ℕ, ∃ w, w < (I.frame s).length ∧ eP ((I.frame s).getD w 0) = n •
      eP ((I.frame s).getD y 0) ∧
      eP ((I.frame t).getD w 0) = n • eP ((I.frame t).getD y 0) := by
    intro n
    induction n with
    | zero => exact ⟨w₀, hw₀, by rw [zero_smul]; exact hw₀s, by rw [zero_smul]; exact hw₀t⟩
    | succ n ih =>
      obtain ⟨w, hw, h1, h2⟩ := ih
      have hmem := hfr.add_mem s _ (DiagFrameAux.getD_mem hw) _ (DiagFrameAux.getD_mem hy)
      obtain ⟨w', hw', hw'e⟩ := List.getElem_of_mem hmem
      have e1 : eP ((I.frame s).getD w' 0) = eP ((I.frame s).getD w 0) +
          eP ((I.frame s).getD y 0) := by
        rw [List.getD_eq_getElem _ _ hw', hw'e]; simp
      refine ⟨w', hw', ?_, ?_⟩
      · rw [e1, h1, succ_nsmul]
      · have := DiagFrameAux.hom_stable hfr hst hw' hw hy e1
        rw [this, h2, succ_nsmul]
  obtain ⟨w, hw, h1, h2⟩ := key n
  have hnds := hfr.nodup s
  have hndt := hfr.nodup t
  have hwt : w < (I.frame t).length := lt_of_lt_of_le hw (DiagFrameAux.len_mono hfr hst)
  have hw₀t' : w₀ < (I.frame t).length := lt_of_lt_of_le hw₀ (DiagFrameAux.len_mono hfr hst)
  constructor
  · intro hn
    rw [← h1] at hn
    have e : (I.frame s).getD w 0 = (I.frame s).getD w₀ 0 := eP.injective (by rw [hn, hw₀s])
    rw [List.getD_eq_getElem _ _ hw, List.getD_eq_getElem _ _ hw₀] at e
    have := (hnds.getElem_inj_iff).1 e
    subst this
    rw [← h2, hw₀t]
  · intro hn
    rw [← h2] at hn
    have e : (I.frame t).getD w 0 = (I.frame t).getD w₀ 0 := eP.injective (by rw [hn, hw₀t])
    rw [List.getD_eq_getElem _ _ hwt, List.getD_eq_getElem _ _ hw₀t'] at e
    have := (hndt.getElem_inj_iff).1 e
    subst this
    rw [← h1, hw₀s]

theorem kp_transfer (h : IsSem χ eP p I) {s t : ℕ} (hst : s ≤ t) {y : ℕ}
    (hy : y < (I.frame s).length) : I.kp ((I.frame s).getD y 0) = true ↔
    I.kp ((I.frame t).getD y 0) = true := by
  have hfr := Ingr.isFrame_stage I (χ := χ) (eP := eP) h.add h.nsmul h.zero h.chiEq
  rw [h.kp, h.kp, DiagFrameAux.chi_stable hfr hst hy, nsmul_stable I h hst hy p]

end Transfer

section Met2
universe u
variable (I : Ingr)

theorem Sk_tag_le (s k : ℕ) : (Sk I s k).1 ≤ 2 := by
  induction s generalizing k with
  | zero => rw [Sk_default I 0 k (by omega)]; simp [rInit]
  | succ s ih =>
    by_cases hks : k < s
    · by_cases hf : ∃ k₀ F' res, Fires I s k₀ F' res
      · obtain ⟨k₀, F', res, hf⟩ := hf
        rcases lt_trichotomy k k₀ with h1 | rfl | h1
        · rw [Sk_succ_lt I hf h1]
          rcases Rk_cases I hks with h | h
          · rw [h]; exact ih k
          · rw [h]; simp
        · rw [Sk_succ_eq I hf]
        · rw [Sk_succ_gt I hf h1]; simp [rInit]
      · push Not at hf
        rw [Sk_succ_nofire I (fun k F' res => hf k F' res) hks]
        rcases Rk_cases I hks with h | h
        · rw [h]; exact ih k
        · rw [h]; simp
    · rcases Nat.eq_or_lt_of_le (not_lt.1 hks) with h | h
      · rw [← h, Sk_succ_self]; simp [rInit]
      · rw [Sk_default I (s + 1) k (by omega)]; simp [rInit]

theorem eventually_all_lt {P : ℕ → ℕ → Prop} (h : ∀ n, ∃ s₀, ∀ s, s₀ ≤ s → P n s) (N : ℕ) :
    ∃ s₀, ∀ n < N, ∀ s, s₀ ≤ s → P n s := by
  induction N with
  | zero => exact ⟨0, by simp⟩
  | succ N ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := h N
    refine ⟨max a b, fun n hn s hs => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
    · exact ha n hn s (le_trans (le_max_left _ _) hs)
    · exact hb s (le_trans (le_max_right _ _) hs)

theorem evaln_conv {k : ℕ} {ψ : ℕ → ℕ}
    (hψ : ∀ n, ψ n ∈ (Nat.Partrec.Code.ofNatCode k.unpair.2).eval (I.wit k.unpair.1 n)) (N : ℕ) :
    ∃ s₀, ∀ n < N, ∀ s, s₀ ≤ s →
      Nat.Partrec.Code.evaln s (Nat.Partrec.Code.ofNatCode k.unpair.2) (I.wit k.unpair.1 n) =
      some (ψ n) := by
  apply eventually_all_lt
  intro n
  obtain ⟨s₀, hs₀⟩ := Nat.Partrec.Code.evaln_complete.1 (hψ n)
  exact ⟨s₀, fun s hs => Nat.Partrec.Code.evaln_mono hs hs₀⟩

theorem outs_eq {s k N : ℕ} {ψ : ℕ → ℕ}
    (hs : ∀ n < N, Nat.Partrec.Code.evaln s (Nat.Partrec.Code.ofNatCode k.unpair.2)
    (I.wit k.unpair.1 n) =
      some (ψ n)) :
    I.outs s k N = (List.range N).map (fun n => some (ψ n)) := by
  unfold Ingr.outs Ingr.wits
  rw [List.map_map]
  apply List.map_congr_left
  intro n hn
  exact hs n (List.mem_range.1 hn)

theorem ys_eq {s k N : ℕ} {ψ : ℕ → ℕ}
    (hs : ∀ n < N, Nat.Partrec.Code.evaln s (Nat.Partrec.Code.ofNatCode k.unpair.2)
    (I.wit k.unpair.1 n) =
      some (ψ n)) :
    I.ys s k N = (List.range N).map (fun n => I.enFst (ψ n)) := by
  unfold Ingr.ys
  rw [outs_eq I hs, List.map_map]
  rfl

theorem evaln_val {s k N : ℕ} {ψ : ℕ → ℕ}
    (hψ : ∀ n, ψ n ∈ (Nat.Partrec.Code.ofNatCode k.unpair.2).eval (I.wit k.unpair.1 n))
    (hall : ((I.outs s k N).all fun o => o.isSome) = true) :
    ∀ n < N, Nat.Partrec.Code.evaln s (Nat.Partrec.Code.ofNatCode k.unpair.2) (I.wit k.unpair.1 n) =
      some (ψ n) := by
  intro n hn
  unfold Ingr.outs Ingr.wits at hall
  simp only [List.all_eq_true, List.mem_map, List.mem_range] at hall
  have h1 := hall _ ⟨_, ⟨n, hn, rfl⟩, rfl⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h1
  rw [hv]
  have h2 : v ∈ (Nat.Partrec.Code.ofNatCode k.unpair.2).eval (I.wit k.unpair.1 n) :=
    Nat.Partrec.Code.evaln_sound hv
  rw [Part.mem_unique h2 (hψ n)]

end Met2

section Met3
universe u
variable (I : Ingr) {P : Type u} [AddCommGroup P] {r : ℕ} {χ : P →+ (Fin r → QZ)} {eP : ℕ ≃ P}
    {p : ℕ}

theorem met_aux (h : IsSem χ eP p I) {k : ℕ} (hk : k.unpair.1 < I.d) {ψ : ℕ → ℕ}
    (hψ : ∀ n, ψ n ∈ (Nat.Partrec.Code.ofNatCode k.unpair.2).eval (I.wit k.unpair.1 n))
    (hsnd : ∀ n, I.enSndZero (ψ n) = true) (hinj : Function.Injective fun n => I.enFst (ψ n))
    (hkp : ∀ n, ∃ s₀, ∀ s, s₀ ≤ s →
      I.enFst (ψ n) < (I.frame s).length ∧ I.kp ((I.frame s).getD (I.enFst (ψ n)) 0) = true) :
    ∃ n s₀, ∀ s, s₀ ≤ s →
      I.enFst (ψ n) < (I.frame s).length ∧ I.cz ((I.frame s).getD (I.enFst (ψ n)) 0) = false := by
  -- the stored records of `R_0, …, R_k` are eventually constant
  obtain ⟨s₁', hs₁'⟩ := const_bounded (fun s j => Sk I s j) (k + 1) (fun j _ => fin_aux I j)
  have hS' : ∀ j < k + 1, ∀ s, max s₁' (k + 1) ≤ s → Sk I s j = Sk I (max s₁' (k + 1)) j := by
    intro j hj s hs
    have e1 := hs₁' j hj s (le_trans (le_max_left _ _) hs)
    have e2 := hs₁' j hj (max s₁' (k + 1)) (le_max_left _ _)
    rw [e1, e2]
  have hks₁ : k + 1 ≤ max s₁' (k + 1) := le_max_right _ _
  generalize max s₁' (k + 1) = s₁ at hS' hks₁
  have hnb : ∀ s, s₁ ≤ s → NoBelow I (k + 1) s := fun s hs => noBelow_of_const I hS' hs
  have hRS : ∀ s, s₁ ≤ s → Rk I s k = Sk I s₁ k := by
    intro s hs
    rw [Rk_eq_Sk_below I hS' hs (by omega) (by omega), hS' k (by omega) s hs]
  have hSk : ∀ s, s₁ ≤ s → Sk I s k = Sk I s₁ k := fun s hs => hS' k (by omega) s hs
  generalize hrs : Sk I s₁ k = rs at hRS hSk
  have htag0 : rs.1 ≠ 0 := by
    have := Rk_tag_ne I (s := s₁) (k := k) (by omega)
    rwa [hRS s₁ le_rfl] at this
  have htag1 : rs.1 ≠ 1 := by
    intro h1
    obtain ⟨s₃, hs₃⟩ := evaln_conv I hψ rs.2.1
    obtain ⟨s₄, hs₄⟩ := eventually_all_lt (P := fun n s =>
      I.enFst (ψ n) < (I.frame s).length ∧ I.kp ((I.frame s).getD (I.enFst (ψ n)) 0) =
          true) hkp rs.2.1
    have hfroz : ∀ s, max s₁ (max s₃ s₄) ≤ s → Frozen I s := by
      intro s hs
      have hs1 : s₁ ≤ s := le_trans (le_max_left _ _) hs
      have hs3 : s₃ ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs
      have hs4 : s₄ ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs
      have hconv := hs₃
      have hrd : I.ready s (I.frame s) k (Rk I s k) = true := by
        rw [ready_spec, hRS s hs1]
        refine ⟨h1, hk, ?_, ?_⟩
        · rw [outs_eq I (fun n hn => hs₃ n hn s hs3)]
          simp
        · rw [ys_eq I (fun n hn => hs₃ n hn s hs3)]
          intro y hy
          simp only [List.mem_map, List.mem_range] at hy
          obtain ⟨n, hn, rfl⟩ := hy
          exact (hs₄ n hn s hs4).1
      obtain ⟨j, hj, hjk⟩ := fireIdx_isSome I (by omega) hrd
      refine frozen_of_nofire I (by rw [hj]; simp) (fun k₀ F' res hf => ?_)
      have e : k₀ = j := Option.some.inj (hf.1.symm.trans hj)
      have := hnb s hs1 k₀ F' res hf
      omega
    exact stuck I h hfroz
  have htag2 : rs.1 = 2 := by
    have := Sk_tag_le I s₁ k
    rw [hrs] at this
    omega
  obtain ⟨s', F', res, hks, hfire, hsucc, hall⟩ :=
      last_change I htag2 (fun u hu => by rw [hSk u hu])
  -- the data of the firing at `s'`
  have hrdy := Fires_ready I hfire
  rw [ready_spec] at hrdy
  obtain ⟨-, -, hrall, hrlt⟩ := hrdy
  have hrs' : rs = (2, (Rk I s' k).2.1, (Rk I s' k).2.2.1, res) := by
      rw [← hsucc, Sk_succ_eq I hfire]
  have hev := evaln_val I hψ hrall
  have hys := ys_eq I hev
  have houts := outs_eq I hev
  obtain ⟨s₄, hs₄⟩ := eventually_all_lt (P := fun n s =>
    I.enFst (ψ n) < (I.frame s).length ∧ I.kp ((I.frame s).getD (I.enFst (ψ n)) 0) = true) hkp
    (Rk I s' k).2.1
  have hkp' : ∀ n < (Rk I s' k).2.1, I.kp ((I.frame s').getD (I.enFst (ψ n)) 0) = true := by
    intro n hn
    have hlt : I.enFst (ψ n) < (I.frame s').length :=
      hrlt _ (by rw [hys]; exact List.mem_map.2 ⟨n, List.mem_range.2 hn, rfl⟩)
    exact (kp_transfer I h (le_max_left s' s₄) hlt).2 (hs₄ n hn _ (le_max_right _ _)).2
  have hviol : I.viol s' (I.frame s') k (Rk I s' k).2.1 = false := by
    unfold Ingr.viol
    rw [houts, hys]
    have h1 : ((List.range (Rk I s' k).2.1).map (fun n => some (ψ n))).all
        (fun o => I.kp ((I.frame s').getD (I.enFst (o.getD 0)) 0) && I.enSndZero (o.getD 0)) =
            true := by
      simp only [List.all_eq_true, List.mem_map, List.mem_range]
      rintro _ ⟨n, hn, rfl⟩
      show (I.kp ((I.frame s').getD (I.enFst (ψ n)) 0) && I.enSndZero (ψ n)) = true
      rw [hkp' n hn, hsnd n]; rfl
    have hnd : decide ((List.range (Rk I s' k).2.1).map (fun n => I.enFst (ψ n))).Nodup = true := by
      simp only [decide_eq_true_eq]
      exact (List.nodup_range).map hinj
    rw [h1, hnd]
    rfl
  obtain ⟨y, hy, hylt, hres, hcz⟩ := outcome_res I hfire.2 hviol hrlt
  rw [hys] at hy
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hy
  have hF1 := frame_succ_fire I hfire
  have hz : (F'.getD (I.enFst (ψ n)) 0) ∈ rs.2.2.2 := by
    rw [hrs']; simp [hres]
  have hlt1 : I.enFst (ψ n) < (I.frame (s' + 1)).length := by
    rw [hF1]; exact lt_of_lt_of_le hylt (expand_prefix I F').length_le
  have hga : (I.frame (s' + 1)).getD (I.enFst (ψ n)) 0 = F'.getD (I.enFst (ψ n)) 0 := by
    rw [hF1]; exact getD_of_prefix (expand_prefix I F') hylt
  have hst := restraint_stays I (k := k) (t₀ := s' + 1) (r := rs) hall hz hlt1 hga
  refine ⟨n, s' + 1, fun s hs => ?_⟩
  obtain ⟨h1, h2⟩ := hst s hs
  exact ⟨h1, by rw [h2]; exact hcz⟩

end Met3

end DiagVerifyAux

end AbelianCC

namespace AbelianCC

namespace DiagCons

namespace Ingr

universe u

variable (I : Ingr) {P : Type u} [AddCommGroup P] {r : ℕ} {χ : P →+ (Fin r → QZ)} {eP : ℕ ≃ P}
    {p : ℕ}

/-- **`lem:fin`**: every requirement is initialized and fires only finitely often, i.e. its record
is eventually constant. No hypothesis on the ingredients is needed. -/
theorem req_eventually_const (k : ℕ) :
    ∃ s₀, ∀ s, s₀ ≤ s → (I.stage s).2.getD k rInit = (I.stage s₀).2.getD k rInit := by
  exact DiagVerifyAux.fin_aux I k

/-- The expansion step happens infinitely often: the list `F` becomes arbitrarily long. -/
theorem frame_length_unbounded (h : IsSem χ eP p I) (n : ℕ) : ∃ s, n < (I.frame s).length := by
  by_contra hcon
  push Not at hcon
  have hcp : DiagConsAux.Cp I eP := ⟨h.add, h.nsmul, h.zero⟩
  obtain ⟨s₁, hs₁⟩ := DiagVerifyAux.mono_bdd_const (fun s => (I.frame s).length) n
    (DiagVerifyAux.frame_len_succ I) hcon
  refine DiagVerifyAux.stuck I h (s₂ := s₁) (fun s hs => ?_)
  have hlen : (I.frame (s + 1)).length = (I.frame s).length := by
    have h1 := hs₁ (s + 1) (by omega)
    have h2 := hs₁ s hs
    omega
  have hz := Ingr.zero_mem_frame I h.add h.nsmul h.zero s
  rcases DiagVerifyAux.step_trichotomy I s with ⟨-, hst⟩ | ⟨k, hk, ho, hst⟩ | ⟨k, F', res, hf, hst⟩
  · exfalso
    have e : I.frame (s + 1) = I.expand (I.frame s) := by unfold Ingr.frame; rw [hst]; rfl
    have := DiagVerifyAux.expand_length_gt I hcp hz
    rw [← e] at this
    omega
  · exact ⟨k, hk, ho, hst⟩
  · exfalso
    have e := DiagVerifyAux.frame_succ_fire I hf
    have := DiagVerifyAux.expand_length_gt I hcp (DiagVerifyAux.fire_zero_mem I hcp hf hz)
    rw [← e, DiagVerifyAux.fire_len I hf] at this
    omega

/-- **`lem:conv`**, first half: the entry of every index converges (`f_s⁻¹(j)` is eventually
constant). -/
theorem frame_conv (h : IsSem χ eP p I) (j : ℕ) :
    ∃ s₀, j < (I.frame s₀).length ∧ ∀ s, s₀ ≤ s → (I.frame s).getD j 0 = (I.frame s₀).getD j 0 := by
  obtain ⟨s₁, hs₁⟩ := frame_length_unbounded I h j
  obtain ⟨s₂, hs₂⟩ := DiagVerifyAux.const_bounded (fun s k => DiagVerifyAux.Sk I s k) j
    (fun k _ => DiagVerifyAux.fin_aux I k)
  have hnb : ∀ s, max s₁ s₂ ≤ s → DiagVerifyAux.NoBelow I j s := fun s hs =>
    DiagVerifyAux.noBelow_of_const I (s₀ := s₂) (fun k hk s hs => hs₂ k hk s hs)
        (le_trans (le_max_right _ _) hs)
  have hlt : j < (I.frame (max s₁ s₂)).length :=
    lt_of_lt_of_le hs₁ (DiagVerifyAux.frame_len_mono I (le_max_left _ _))
  exact ⟨max s₁ s₂, hlt, fun s hs => DiagVerifyAux.entry_const I hnb le_rfl hs hlt le_rfl⟩

/-- **`lem:conv`**, second half: every code is eventually the fixed entry of some index (`x_c`
enters `D_s` and stays, and `f_s(x_c)` is eventually constant). -/
theorem frame_surj (h : IsSem χ eP p I) (c : ℕ) :
    ∃ j s₀, ∀ s, s₀ ≤ s → j < (I.frame s).length ∧ (I.frame s).getD j 0 = c := by
  exact DiagVerifyAux.surj_aux I h c

/-- **`lem:met`**, on codes: if `φ_e` (`e = k.unpair.2`) takes at the `n`-th witness of `G_i`
(`i = k.unpair.1 < d`) a value `ψ n` with second coordinate `0` and first coordinate `y_n`, the
`y_n` pairwise distinct, and the code eventually at index `y_n` in `K[p]`, then for some `n` the
code at index `y_n` is eventually a fixed code with `λ ≠ 0`. -/
theorem met (h : IsSem χ eP p I) {k : ℕ} (hk : k.unpair.1 < I.d) {ψ : ℕ → ℕ}
    (hψ : ∀ n, ψ n ∈ (Nat.Partrec.Code.ofNatCode k.unpair.2).eval (I.wit k.unpair.1 n))
    (hsnd : ∀ n, I.enSndZero (ψ n) = true) (hinj : Function.Injective fun n => I.enFst (ψ n))
    (hkp : ∀ n, ∃ s₀, ∀ s, s₀ ≤ s →
      I.enFst (ψ n) < (I.frame s).length ∧ I.kp ((I.frame s).getD (I.enFst (ψ n)) 0) = true) :
    ∃ n s₀, ∀ s, s₀ ≤ s →
      I.enFst (ψ n) < (I.frame s).length ∧ I.cz ((I.frame s).getD (I.enFst (ψ n)) 0) = false := by
  exact DiagVerifyAux.met_aux I h hk hψ hsnd hinj hkp

end Ingr

end DiagCons

end AbelianCC
