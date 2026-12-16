import AbelianCC.DiagFrame

/-!
# The construction of the diagonalization (§4.3)

Source: the paper, §4.3 (the frame, the requirements and the strategy):

*We build a computable pair `(P', χ')` with domain `ω` as the union of finite groups
`P'_0 ≤ P'_1 ≤ ⋯`, together with finite subgroups `D_s ≤ P` and isomorphisms `f_s : D_s → P'_s` with
`χ' ∘ f_s = χ`. ... Each stage consists of at most one action followed by one expansion step. ...
The expansion step adjoins the least `x_k` not in the current domain `D`: `D_{s+1} = D + ⟨x_k⟩`, the
new elements receive the least unused numbers as images ... For `k = ⟨i, e⟩` (with `i < d`): `R_k`:
`φ_e` is not an isomorphism from `G_i` onto `B`. ... The subgroup protected from `R_k` at stage `s`
is `S(k, s) = ⟨{x_j : j ≤ k, x_j ∈ D_s} ∪ {f_s⁻¹(j) : j ≤ k, j ∈ P'_s} ∪ ⋃_{j<k} Res(j)⟩ ≤ D_s`, and
`R_k` is only allowed actions `g` that are the identity on `S(k, s)`. `R_k` is initialized (its
witnesses and restraint are discarded, and it is declared unsatisfied) whenever some `R_j` with
`j < k` acts or changes its restraint, or `S(k, s)` changes. ...
When `R_k` is unsatisfied and has no witnesses, let `S = S(k, s)` and `N = 1 + dim_{𝔽_p} S[p]`, and
let `w_1, …, w_N` be the first `N` linearly independent elements in a fixed enumeration of `W_i[p]`.
... Then wait for a stage `s` at which all `φ_e(w_ε)` have converged to elements `(y_ε, v_ε)` of `B`
with `y_ε ∈ P'_s`. (1) If the values violate `v_ε = 0`, `y_ε ≠ 0`, `p y_ε = 0`, or additivity ...,
declare `R_k` satisfied. (2) Otherwise `z_ε = f_s⁻¹(y_ε)` defines an injective linear map ... so we
can fix `ε` with `z = z_ε ∉ S`. (a) If `λ(z) ≠ 0`, set `Res(k) = {z}`. (b) If `λ(z) = 0`, ... act
with the map `g` of Lemma `lem:swap` and set `Res(k) = {z + t}`. ... At stage `s` only the
requirements `R_k` with `k < s` are considered ... The least such `R_k` that is ready to do (1) or
(2) does so; then the expansion step is performed.*

Formalisation. The construction is defined on codes only, from computable ingredients collected in
`Ingr`: the operations of a computable copy `eP` of the pair `(P, χ)` (addition, `n • x`, the code
of `0`, equality of `χ`, membership in `K[p] = ker χ ∩ P[p]`), the decision "`λ(z̃) = 0`"
(`DiagCert.exists_computable_certZeroP`), the witness sequences of the copies `G_i`
(`DiagSetup.exists_witnessSeq`), and the decoding of the uniform pullback copy of `B`
(`DiagFrame.exists_uniformPullback`: the number `y` and whether the `ℚ^r` part is `0`). The paper's
`x_k` is the element with code `k`. A stage is recorded as in `DiagFrame.lean`: a list `F` of codes
with `F[j]` the code of `f_s⁻¹(j)`, so `D_s = {eP c : c ∈ F}` and `P'_s` is the set of indices of
`F`. The differences from the paper, all of them harmless:
* **Witnesses.** The witnesses of `R_⟨i,e⟩` are the first `N` elements of the witness sequence of
  `G_i` (independent elements of `W_i[p]`), with `N = 1 + |D_s|` at the stage they are chosen
  (instead of `1 + dim S[p]`). Only these `N` elements are used (not their combinations `w_ε`): the
  paper needs the combinations to get an element `z_ε ∉ S` from an injective linear map; here the
  `N` values `z_j = f_s⁻¹(y_j)` are required to be distinct, and `N > |S(k, s)|` gives some
  `z_j ∉ S`. So case (1) is: some value is not of the form `(y, 0)` with `f_s⁻¹(y) ∈ K[p]`, or two
  values coincide.
* **The action is searched for directly.** In case (2) the requirement fires with the first `j` such
  that `λ(z_j) ≠ 0` (`Res(k) = {z_j}`, no action; this is case (a)); otherwise it searches for a
  pair `(j, g)` with `g` an allowed action on `D_s` (an injective homomorphism `D_s → P` with
  `χ ∘ g = χ`, the identity on the generators of `S(k, s)`) such that `g(z_j) ∈ K[p]` and
  `λ(g(z_j)~) ≠ 0`; then it acts with `g` and sets `Res(k) = {g(z_j)}`. Such a pair exists by
  `DiagCert.exists_swap_certP` (which covers cases (2)(a) and (2)(b)) applied to any `z_j ∉ S`; `g`
  is given by the list of codes of `g(F[0]), g(F[1]), …`. In case (a) `z_j` may lie in `S`: the
  paper needs `z ∉ S` only for the swap.
* **The search is spread over stages.** At stage `s` the candidates `(j, g)` with code `< s` are
  tried; while the least ready requirement has found none, the stage does nothing else (no action,
  no expansion step), so `D_s` stays the same until a candidate is found. Every stage is thus a
  finite computation, and `stage` is computable without any hypothesis on the ingredients beyond
  their computability (`computable_stage`). The search succeeds by the existence of a suitable `g`
  (`DiagSearch.lean`).
* **Initialization.** A requirement records the generators of `S(k, s)` (a list: the codes `j ≤ k`
  in `F`, the entries `F[j]` with `j ≤ k`, and the restraints of `R_0, …, R_{k-1}`) when it chooses
  its witnesses, and is initialized when the current list differs; at the same pass it chooses new
  witnesses. When `R_k` fires (case (1) or (2)), every `R_{k'}` with `k' > k` is initialized. Since
  the restraints of higher-priority requirements are among the generators, this covers "`R_j`,
  `j < k`, acts or changes its restraint, or `S(k, s)` changes".
* **Requirements `R_⟨i,e⟩` with `i ≥ d`** never act.

Main results:
* `computable_stage`: if the ingredients are computable, so is the construction.
* `isFrame_stage`: if the ingredients compute the operations of a copy `eP` of `(P, χ)`, the lists
  `frame s` satisfy the frame invariants `IsFrame` of `DiagFrame.lean`.
* `length_req`, `zero_mem_frame`: there are `s` requirements at stage `s`, and the code of `0` is
  always in `D_s`.
The verification (Lemmas `lem:fin`, `lem:conv`, `lem:met` and Theorem `thm:selfquot`) is in
`DiagSearch.lean`, `DiagVerify.lean` and `SelfQuot.lean`.
-/

namespace AbelianCC

namespace DiagCons

/-- The computable ingredients of the construction, as functions on codes: see the module
docstring. -/
structure Ingr where
  /-- The number `d` of computable copies in the list. -/
  d : ℕ
  /-- Addition of codes in the copy `eP` of `P`. -/
  add : ℕ → ℕ → ℕ
  /-- `n • x` on codes. -/
  nsmul : ℕ → ℕ → ℕ
  /-- The code of `0`. -/
  zero : ℕ
  /-- Whether `χ` takes the same value at two codes. -/
  chiEq : ℕ → ℕ → Bool
  /-- Whether a code is in `K[p] = ker χ ∩ P[p]`. -/
  kp : ℕ → Bool
  /-- Whether the certificate `λ(z̃)` of a code `z ∈ K[p]` is `0`. -/
  cz : ℕ → Bool
  /-- `wit i j`: the code in `G_i` of its `j`-th witness. -/
  wit : ℕ → ℕ → ℕ
  /-- The number `y ∈ P'` in (the code of) an element `(y, v)` of `B`. -/
  enFst : ℕ → ℕ
  /-- Whether the code of `v` in (the code of) an element `(y, v)` of `B` is that of `0`. -/
  enSndZero : ℕ → Bool
  /-- Every code has finite order (`P` is a torsion group). -/
  tors : ∀ x, ∃ n, 0 < n ∧ nsmul n x = zero

/-- The state `(tag, N, gens, res)` of a requirement `R_k`: `tag` is `0` (unsatisfied, without
witnesses), `1` (waiting, with the witnesses `w_0, …, w_{N-1}`) or `2` (satisfied); `gens` lists the
generators of `S(k, s)` at the stage at which the witnesses were chosen; `res` is the restraint
`Res(k)` (empty or one code). -/
abbrev RState : Type := ℕ × ℕ × List ℕ × List ℕ

/-- An unsatisfied requirement without witnesses. -/
def rInit : RState := (0, 0, [], [])

/-- The state of the construction at a stage: the list `F` (`F[j]` is the code of `f_s⁻¹(j)`) and
the states of the requirements `R_0, …, R_{s-1}`. -/
abbrev State : Type := List ℕ × List RState

/-- The generators of `S(k, s)`: the codes `j ≤ k` in `F` (the `x_j ∈ D_s`), the entries `F[j]` with
`j ≤ k` (the `f_s⁻¹(j)`, `j ∈ P'_s`), and the restraints `acc` of `R_0, …, R_{k-1}`. -/
def gensOf (F : List ℕ) (k : ℕ) (acc : List ℕ) : List ℕ :=
  (List.range (k + 1)).filter (fun j => decide (j ∈ F)) ++
    ((List.range (k + 1)).filter (fun j => decide (j < F.length))).map (fun j => F.getD j 0) ++ acc

/-- The first `n` requirements after initialization on a change of `S(k, s)` and the choice of
witnesses (`N = 1 + |F|`), in priority order. -/
def refreshAux (F : List ℕ) (req : List RState) : ℕ → List RState
  | 0 => []
  | n + 1 =>
    let out := refreshAux F req n
    let r := req.getD n rInit
    let g := gensOf F n (out.flatMap (fun q => q.2.2.2))
    out ++ [if r.1 = 0 ∨ r.2.2.1 ≠ g then (1, F.length + 1, g, []) else r]

/-- All requirements after initialization on a change of `S(k, s)` and the choice of witnesses. -/
def refresh (F : List ℕ) (req : List RState) : List RState :=
  refreshAux F req req.length

/-- `R_k` fires with restraint `res`: it is declared satisfied, and every `R_{k'}` with `k' > k` is
initialized. -/
def fireAt (req : List RState) (k : ℕ) (res : List ℕ) : List RState :=
  req.take k ++ [(2, (req.getD k rInit).2.1, (req.getD k rInit).2.2.1, res)] ++
    List.replicate (req.length - (k + 1)) rInit

/-- The least code not in `F` (the least `x_k ∉ D_s`). -/
def leastNotIn (F : List ℕ) : ℕ :=
  Nat.find (p := fun m => m ∉ F)
    (by obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset F.toFinset; exact ⟨m, fun h =>
        hm (List.mem_toFinset.2 h)⟩)

namespace Ingr

variable (I : Ingr)

/-- The witnesses of `R_k`, `k = ⟨i, e⟩`: the codes in `G_i` of the first `N` elements of its
witness sequence. -/
def wits (k N : ℕ) : List ℕ :=
  (List.range N).map (I.wit k.unpair.1)

/-- `φ_e` on the witnesses of `R_k`, `k = ⟨i, e⟩`, computed for `s` steps. -/
def outs (s k N : ℕ) : List (Option ℕ) :=
  (I.wits k N).map (fun w => Nat.Partrec.Code.evaln s (Nat.Partrec.Code.ofNatCode k.unpair.2) w)

/-- The numbers `y_j` of the values `φ_e(w_j) = (y_j, v_j)`. -/
def ys (s k N : ℕ) : List ℕ :=
  (I.outs s k N).map (fun o => I.enFst (o.getD 0))

/-- `R_k` (in state `r`) is ready at stage `s`: it is waiting for its witnesses, `i < d`, and all
`φ_e(w_j)` have converged within `s` steps to values `(y_j, v_j)` with `y_j ∈ P'_s`. -/
def ready (s : ℕ) (F : List ℕ) (k : ℕ) (r : RState) : Bool :=
  decide (r.1 = 1) && decide (k.unpair.1 < I.d) && (I.outs s k r.2.1).all (fun o => o.isSome) &&
    (I.ys s k r.2.1).all (fun y => decide (y < F.length))

/-- Case (1): some value is not of the form `(y, 0)` with `f_s⁻¹(y) ∈ K[p]`, or two values have the
same `y`. -/
def viol (s : ℕ) (F : List ℕ) (k N : ℕ) : Bool :=
  !((I.outs s k N).all (fun o => I.kp (F.getD (I.enFst (o.getD 0)) 0) && I.enSndZero (o.getD 0)) &&
    decide (I.ys s k N).Nodup)

/-- `gl` (with `gl[a]` the code of `g(F[a])`) is an allowed action on `D_s` (an injective
homomorphism with `χ ∘ g = χ`) which is the identity on the codes `gens`, such that `g(F[y]) ∈ K[p]`
and `λ(g(F[y])~) ≠ 0`. -/
def validAct (F gens : List ℕ) (y : ℕ) (gl : List ℕ) : Bool :=
  decide (gl.length = F.length) && decide gl.Nodup &&
    (List.range F.length).all
        (fun a => (List.range F.length).all (fun b => (List.range F.length).all (fun c =>
      !decide (F.getD a 0 = I.add (F.getD b 0) (F.getD c 0)) ||
        decide (gl.getD a 0 = I.add (gl.getD b 0) (gl.getD c 0))))) &&
    (List.range F.length).all (fun a => I.chiEq (gl.getD a 0) (F.getD a 0)) &&
    (List.range F.length).all
        (fun a => !decide (F.getD a 0 ∈ gens) || decide (gl.getD a 0 = F.getD a 0)) &&
    I.kp (gl.getD y 0) && !I.cz (gl.getD y 0)

/-- The number `c` codes a pair `(j, gl)` with `j` the index of a witness and `gl` a valid action
for `z_j = F[y_j]`. -/
def candOK (F gens ys : List ℕ) (c : ℕ) : Bool :=
  match Encodable.decode (α := ℕ × List ℕ) c with
  | some (j, gl) => decide (j < ys.length) && I.validAct F gens (ys.getD j 0) gl
  | none => false

/-- What the ready requirement `R_k` (in state `r`) does at stage `s`: `some (F', res)` if it fires,
with the new list `F'` (after its action, if any) and its restraint `res`; `none` if it is still
searching for an action. -/
def outcome (s : ℕ) (F : List ℕ) (k : ℕ) (r : RState) : Option (List ℕ × List ℕ) :=
  if I.viol s F k r.2.1 then some (F, [])
  else
    match (I.ys s k r.2.1).find? (fun y => !I.cz (F.getD y 0)) with
    | some y => some (F, [F.getD y 0])
    | none =>
      match (List.range s).find? (I.candOK F r.2.2.1 (I.ys s k r.2.1)) with
      | some c =>
        match Encodable.decode (α := ℕ × List ℕ) c with
        | some (j, gl) => some (gl, [gl.getD ((I.ys s k r.2.1).getD j 0) 0])
        | none => none
      | none => none

/-- The least `n > 0` with `n • x ∈ D` (or `n • x = 0`). -/
def ordMod (F : List ℕ) (x : ℕ) : ℕ :=
  Nat.find (p := fun n => 0 < n ∧ (I.nsmul n x ∈ F ∨ I.nsmul n x = I.zero))
    (by obtain ⟨n, hn, h⟩ := I.tors x; exact ⟨n, hn, Or.inr h⟩)

/-- The expansion step: `D + ⟨x⟩` for the least `x ∉ D`, the new elements `d + n • x` (`0 < n < `
the order of `x` modulo `D`) receiving the next numbers. -/
def expand (F : List ℕ) : List ℕ :=
  F ++ (List.range (I.ordMod F (leastNotIn F) - 1)).flatMap
    (fun n => F.map (fun c => I.add c (I.nsmul (n + 1) (leastNotIn F))))

/-- One stage: initialization and witnesses (`refresh`); the least ready requirement fires (followed
by the expansion step), or is still searching (nothing else happens); if no requirement is ready,
only the expansion step. Then `R_s` is added. -/
def step (s : ℕ) (st : State) : State :=
  match (List.range (refresh st.1 st.2).length).find?
      (fun k => I.ready s st.1 k ((refresh st.1 st.2).getD k rInit)) with
  | none => (I.expand st.1, refresh st.1 st.2 ++ [rInit])
  | some k =>
    match I.outcome s st.1 k ((refresh st.1 st.2).getD k rInit) with
    | none => (st.1, refresh st.1 st.2 ++ [rInit])
    | some (F', res) => (I.expand F', fireAt (refresh st.1 st.2) k res ++ [rInit])

/-- The state at stage `s`. Stage `0`: `D_0 = {0}`, no requirements. -/
def stage : ℕ → State
  | 0 => ([I.zero], [])
  | s + 1 => I.step s (stage s)

/-- The list `F` at stage `s`: `(frame s)[j]` is the code of `f_s⁻¹(j)`. -/
def frame (s : ℕ) : List ℕ :=
  (I.stage s).1


end Ingr

end DiagCons

namespace DiagConsAux
open DiagCons

theorem validAct_spec (I : Ingr) (F gens : List ℕ) (y : ℕ) (gl : List ℕ)
    (h : I.validAct F gens y gl = true) : gl.length = F.length ∧ gl.Nodup ∧
    (∀ a b c, a < F.length → b < F.length → c < F.length → F.getD a 0 =
    I.add (F.getD b 0) (F.getD c 0) →
      gl.getD a 0 = I.add (gl.getD b 0) (gl.getD c 0)) ∧
    (∀ a, a < F.length → I.chiEq (gl.getD a 0) (F.getD a 0) = true) := by
  unfold Ingr.validAct at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨hl, hn⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨hl, hn, fun a b c ha hb hc e => ?_, fun a ha => h4 a ha⟩
  have := h3 a ha b hb c hc
  rcases this with h | h
  · exact absurd e h
  · exact h

theorem refreshAux_length (F : List ℕ) (req : List RState) (n : ℕ) : (refreshAux F req n).length =
    n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [refreshAux, ih]

theorem refresh_length (F : List ℕ) (req : List RState) : (refresh F req).length = req.length := by
  simp [refresh, refreshAux_length]

theorem fireAt_length (req : List RState) (k : ℕ) (res : List ℕ) (hk : k < req.length) :
    (fireAt req k res).length = req.length := by
  simp [fireAt]; omega

theorem step_cases (I : Ingr) (s : ℕ) (st : State) :
    I.step s st = (I.expand st.1, refresh st.1 st.2 ++ [rInit]) ∨
    I.step s st = (st.1, refresh st.1 st.2 ++ [rInit]) ∨
    ∃ F' k res, k < (refresh st.1 st.2).length ∧
      I.outcome s st.1 k ((refresh st.1 st.2).getD k rInit) = some (F', res) ∧
      I.step s st = (I.expand F', fireAt (refresh st.1 st.2) k res ++ [rInit]) := by
  unfold Ingr.step
  split
  · left; rfl
  · rename_i k hk
    split
    · right; left; rfl
    · rename_i F' res ho
      right; right
      refine ⟨F', k, res, ?_, ho, rfl⟩
      have h2 := List.mem_of_find?_eq_some hk
      simpa using h2

theorem outcome_spec (I : Ingr) (s : ℕ) (F : List ℕ) (k : ℕ) (r : RState) (F' res : List ℕ)
    (h : I.outcome s F k r = some (F', res)) :
    F' = F ∨ ∃ y, I.validAct F r.2.2.1 y F' = true := by
  unfold Ingr.outcome at h
  split at h
  · simp at h; exact Or.inl h.1.symm
  · split at h
    · simp at h; exact Or.inl h.1.symm
    · split at h
      · rename_i c hc
        have hcok := List.find?_some hc
        unfold Ingr.candOK at hcok
        split at h
        · rename_i j gl hd
          simp at h
          rw [hd] at hcok
          simp at hcok
          exact Or.inr ⟨_, by rw [← h.1]; exact hcok.2⟩
        · simp at h
      · simp at h

theorem expand_prefix (I : Ingr) (F : List ℕ) : F <+: I.expand F := by
  unfold Ingr.expand; exact List.prefix_append _ _

theorem zero_mem_validAct {P : Type*} [AddCommGroup P] {eP : ℕ ≃ P} (I : Ingr)
    (hadd : ∀ m n, eP (I.add m n) = eP m + eP n) (hzero : eP I.zero = 0)
    {F gens : List ℕ} {y : ℕ} {gl : List ℕ} (hz : I.zero ∈ F) (h : I.validAct F gens y gl = true) :
    I.zero ∈ gl := by
  obtain ⟨hl, -, htab, -⟩ := validAct_spec I F gens y gl h
  obtain ⟨a, ha, hFa⟩ := List.getElem_of_mem hz
  have hFa' : F.getD a 0 = I.zero := by rw [List.getD_eq_getElem _ _ ha, hFa]
  have e : F.getD a 0 = I.add (F.getD a 0) (F.getD a 0) := by
    apply eP.injective
    rw [hadd, hFa', hzero]; simp
  have := htab a a a ha ha ha e
  have hga : a < gl.length := hl ▸ ha
  have h2 : eP (gl.getD a 0) = 0 := by
    have := congrArg eP this
    rw [hadd] at this
    have h3 : eP (gl.getD a 0) + eP (gl.getD a 0) = eP (gl.getD a 0) + 0 := by rw [← this]; simp
    simpa using add_left_cancel h3
  have : gl.getD a 0 = I.zero := eP.injective (by rw [h2, hzero])
  rw [← this, List.getD_eq_getElem _ _ hga]
  exact List.getElem_mem hga


/-- The hypotheses `hadd`, `hnsmul`, `hzero` of the copy `eP`. -/
structure Cp {P : Type*} [AddCommGroup P] (I : Ingr) (eP : ℕ ≃ P) : Prop where
  hadd : ∀ m n, eP (I.add m n) = eP m + eP n
  hnsmul : ∀ n x, eP (I.nsmul n x) = n • eP x
  hzero : eP I.zero = 0

/-- A finite list of codes without repetitions, containing `0` and closed under addition. -/
def Sub (I : Ingr) (F : List ℕ) : Prop :=
  F.Nodup ∧ I.zero ∈ F ∧ ∀ a ∈ F, ∀ b ∈ F, I.add a b ∈ F

section
variable {P : Type*} [AddCommGroup P] {eP : ℕ ≃ P} {I : Ingr}

theorem Cp.symm_zero (h : Cp I eP) : eP.symm 0 = I.zero := by
  rw [Equiv.symm_apply_eq, h.hzero]

theorem Cp.symm_add (h : Cp I eP) (a b : P) : eP.symm (a + b) = I.add (eP.symm a) (eP.symm b) := by
  apply eP.injective
  simp [h.hadd]

theorem Cp.symm_nsmul (h : Cp I eP) (n : ℕ) (a : P) : eP.symm (n • a) = I.nsmul n (eP.symm a) := by
  apply eP.injective
  simp [h.hnsmul]

/-- The subgroup `D` of `P` listed by `F`. -/
def subgrp (h : Cp I eP) {F : List ℕ} (hF : Sub I F) : AddSubgroup P where
  carrier := {g | eP.symm g ∈ F}
  zero_mem' := by
    show eP.symm 0 ∈ F
    rw [h.symm_zero]; exact hF.2.1
  add_mem' := by
    intro a b ha hb
    show eP.symm (a + b) ∈ F
    rw [h.symm_add]; exact hF.2.2 _ ha _ hb
  neg_mem' := by
    intro a ha
    have ha' : eP.symm a ∈ F := ha
    obtain ⟨n, hn, hn0⟩ := I.tors (eP.symm a)
    have h0 : n • a = 0 := by
      have := congrArg eP hn0
      rw [h.hnsmul, h.hzero] at this
      simpa using this
    have hneg : -a = (n - 1) • a := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      rw [succ_nsmul] at h0
      exact (eq_neg_of_add_eq_zero_left h0).symm
    show eP.symm (-a) ∈ F
    rw [hneg]
    -- closure under multiples
    have key : ∀ m : ℕ, eP.symm (m • a) ∈ F := by
      intro m
      induction m with
      | zero => simp only [zero_smul]; rw [h.symm_zero]; exact hF.2.1
      | succ m ih => rw [succ_nsmul, h.symm_add]; exact hF.2.2 _ ih _ ha'
    exact key _

theorem mem_subgrp (h : Cp I eP) {F : List ℕ} (hF : Sub I F) (g : P) : g ∈ subgrp h hF ↔ eP.symm g ∈
    F :=
  Iff.rfl

theorem mem_subgrp' (h : Cp I eP) {F : List ℕ} (hF : Sub I F) (c : ℕ) : eP c ∈ subgrp h hF ↔ c ∈
    F := by
  rw [mem_subgrp]; simp


/-- `c + m • x` on codes. -/
def tm (I : Ingr) (x m c : ℕ) : ℕ := I.add c (I.nsmul m x)

theorem eP_tm (h : Cp I eP) (x m c : ℕ) : eP (tm I x m c) = eP c + m • eP x := by
  simp [tm, h.hadd, h.hnsmul]

theorem tm_zero (h : Cp I eP) (x c : ℕ) : tm I x 0 c = c := by
  apply eP.injective; simp [eP_tm h]

theorem leastNotIn_spec (F : List ℕ) : leastNotIn F ∉ F := by
  unfold leastNotIn; exact Nat.find_spec (p := fun m => m ∉ F) _

theorem ordMod_spec (F : List ℕ) (x : ℕ) :
    0 < I.ordMod F x ∧ (I.nsmul (I.ordMod F x) x ∈ F ∨ I.nsmul (I.ordMod F x) x = I.zero) := by
  unfold Ingr.ordMod; exact Nat.find_spec
      (p := fun n => 0 < n ∧ (I.nsmul n x ∈ F ∨ I.nsmul n x = I.zero)) _

theorem ordMod_min (F : List ℕ) (x : ℕ) {n : ℕ} (hn : n < I.ordMod F x) :
    ¬ (0 < n ∧ (I.nsmul n x ∈ F ∨ I.nsmul n x = I.zero)) := by
  unfold Ingr.ordMod at hn
  exact Nat.find_min (p := fun n => 0 < n ∧ (I.nsmul n x ∈ F ∨ I.nsmul n x = I.zero)) _ hn

theorem expand_eq (h : Cp I eP) (F : List ℕ) :
    I.expand F = (List.range (I.ordMod F (leastNotIn F))).flatMap
      (fun m => F.map (tm I (leastNotIn F) m)) := by
  obtain ⟨k, hk⟩ : ∃ k, I.ordMod F (leastNotIn F) = k + 1 :=
      ⟨I.ordMod F (leastNotIn F) - 1, by have := (ordMod_spec (I := I) F (leastNotIn F)).1; omega⟩
  unfold Ingr.expand
  rw [hk, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, Nat.add_sub_cancel]
  congr 1
  · symm
    rw [List.map_congr_left (fun c _ => tm_zero h _ c)]; simp

/-- Facts on the order of `x` modulo `D`. -/
theorem ord_facts (h : Cp I eP) {F : List ℕ} (hF : Sub I F) :
    let x := eP (leastNotIn F)
    let o := I.ordMod F (leastNotIn F)
    0 < o ∧ x ∉ subgrp h hF ∧ o • x ∈ subgrp h hF ∧ ∀ n, 0 < n → n < o → n • x ∉ subgrp h hF := by
  intro x o
  have ho := ordMod_spec (I := I) F (leastNotIn F)
  refine ⟨ho.1, ?_, ?_, ?_⟩
  · rw [mem_subgrp' h hF]; exact leastNotIn_spec F
  · rw [← h.hnsmul, mem_subgrp' h hF]
    rcases ho.2 with h1 | h1
    · exact h1
    · rw [h1]; exact hF.2.1
  · intro n hn hno hmem
    apply ordMod_min (I := I) F (leastNotIn F) hno
    refine ⟨hn, Or.inl ?_⟩
    rw [← h.hnsmul, mem_subgrp' h hF] at hmem
    exact hmem


theorem tm_inj (h : Cp I eP) (x m : ℕ) : Function.Injective (tm I x m) := by
  intro c c' e
  have := congrArg eP e
  rw [eP_tm h, eP_tm h] at this
  exact eP.injective (add_right_cancel this)

theorem expand_mem (h : Cp I eP) (F : List ℕ) {e : ℕ} :
    e ∈ I.expand F ↔ ∃ m < I.ordMod F (leastNotIn F), ∃ c ∈ F, tm I (leastNotIn F) m c = e := by
  rw [expand_eq h]; simp [List.mem_flatMap, List.mem_map]

theorem expand_sub (h : Cp I eP) {F : List ℕ} (hF : Sub I F) : Sub I (I.expand F) := by
  obtain ⟨hopos, hx, hox, hmin⟩ := ord_facts h hF
  generalize hxc : leastNotIn F = xc at *
  generalize hoo : I.ordMod F xc = o at *
  have hoxF : I.nsmul o xc ∈ F := by
    have := (mem_subgrp' h hF (I.nsmul o xc)).1 (by rw [h.hnsmul]; exact hox)
    exact this
  refine ⟨?_, ?_, ?_⟩
  · rw [expand_eq h, hxc, hoo]
    rw [List.nodup_flatMap]
    refine ⟨fun m _ => hF.1.map (tm_inj h xc m), ?_⟩
    refine (List.pairwise_lt_range (n := o)).imp_of_mem ?_
    intro m m' hm hm' hlt
    rw [List.mem_range] at hm hm'
    intro e he he'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
    obtain ⟨c', hc', heq⟩ := List.mem_map.1 he'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have e1 := congrArg eP heq
    rw [eP_tm h, eP_tm h] at e1
    have e2 : (k + 1) • eP xc = eP c - eP c' := by
      rw [eq_sub_iff_add_eq]
      apply add_right_cancel (b := m • eP xc)
      rw [← e1]; module
    apply hmin (k + 1) (by omega) (by omega)
    rw [e2]
    exact sub_mem ((mem_subgrp' h hF c).2 hc) ((mem_subgrp' h hF c').2 hc')
  · rw [expand_mem h, hxc, hoo]
    exact ⟨0, hopos, I.zero, hF.2.1, tm_zero h _ _⟩
  · intro a ha b hb
    rw [expand_mem h, hxc, hoo] at ha hb ⊢
    obtain ⟨m, hm, c, hc, rfl⟩ := ha
    obtain ⟨m', hm', c', hc', rfl⟩ := hb
    by_cases hlt : m + m' < o
    · refine ⟨m + m', hlt, I.add c c', hF.2.2 _ hc _ hc', ?_⟩
      apply eP.injective
      simp only [eP_tm h, h.hadd]
      module
    · obtain ⟨m'', hm''⟩ := Nat.exists_eq_add_of_le (show o ≤ m + m' by omega)
      refine ⟨m'', by omega, I.add (I.add c c') (I.nsmul o xc), hF.2.2 _ (hF.2.2 _ hc _ hc') _ hoxF,
          ?_⟩
      apply eP.injective
      have e3 : (m + m') • eP xc = (o + m'') • eP xc := by rw [hm'']
      simp only [eP_tm h, h.hadd, h.hnsmul] 
      simp only [add_smul] at e3
      linear_combination (norm := module) -e3


theorem sub_of_validAct (h : Cp I eP) {F gens : List ℕ} {y : ℕ} {gl : List ℕ} (hF : Sub I F)
    (hv : I.validAct F gens y gl = true) : Sub I gl := by
  obtain ⟨hl, hnd, htab, -⟩ := validAct_spec I F gens y gl hv
  refine ⟨hnd, zero_mem_validAct I h.hadd h.hzero hF.2.1 hv, ?_⟩
  intro a ha b hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have hi' : i < F.length := hl ▸ hi
  have hj' : j < F.length := hl ▸ hj
  have hmem : I.add (F.getD i 0) (F.getD j 0) ∈ F :=
      hF.2.2 _ (List.getD_eq_getElem F 0 hi' ▸ List.getElem_mem hi')
    _ (List.getD_eq_getElem F 0 hj' ▸ List.getElem_mem hj')
  obtain ⟨l, hl', hlF⟩ := List.getElem_of_mem hmem
  have e := htab l i j hl' hi' hj' (by rw [List.getD_eq_getElem F 0 hl', hlF])
  have hl2 : l < gl.length := hl ▸ hl'
  rw [List.getD_eq_getElem gl 0 hl2, List.getD_eq_getElem gl 0 hi,
      List.getD_eq_getElem gl 0 hj] at e
  rw [← e]
  exact List.getElem_mem hl2

theorem stage_sub (h : Cp I eP) (s : ℕ) : Sub I (I.stage s).1 := by
  induction s with
  | zero =>
    refine ⟨by simp [Ingr.stage], by simp [Ingr.stage], ?_⟩
    intro a ha b hb
    simp only [Ingr.stage, List.mem_singleton] at ha hb ⊢
    subst ha; subst hb
    apply eP.injective; simp [h.hadd, h.hzero]
  | succ s ih =>
    show Sub I (I.step s (I.stage s)).1
    rcases step_cases I s (I.stage s) with e | e | ⟨F', k, res, hk, ho, e⟩ <;> rw [e]
    · exact expand_sub h ih
    · exact ih
    · refine expand_sub h ?_
      rcases outcome_spec I _ _ _ _ _ _ ho with h1 | ⟨y, h1⟩
      · rw [h1]; exact ih
      · exact sub_of_validAct h ih h1

theorem frame_step (s : ℕ) :
    ∃ F' : List ℕ, F'.length = (I.stage s).1.length ∧ F' <+: (I.stage (s + 1)).1 ∧
      (F' = (I.stage s).1 ∨ ∃ gens y, I.validAct (I.stage s).1 gens y F' = true) := by
  show ∃ F' : List ℕ, F'.length = (I.stage s).1.length ∧ F' <+: (I.step s (I.stage s)).1 ∧ _
  rcases step_cases I s (I.stage s) with e | e | ⟨F', k, res, hk, ho, e⟩ <;> rw [e]
  · exact ⟨_, rfl, expand_prefix I _, Or.inl rfl⟩
  · exact ⟨_, rfl, List.prefix_refl _, Or.inl rfl⟩
  · rcases outcome_spec I _ _ _ _ _ _ ho with h1 | ⟨y, h1⟩
    · exact ⟨F', by rw [h1], by rw [h1]; exact expand_prefix I _, Or.inl h1⟩
    · exact ⟨F', (validAct_spec I _ _ _ _ h1).1, expand_prefix I _, Or.inr ⟨_, y, h1⟩⟩

theorem getD_of_prefix {l l' : List ℕ} (hp : l <+: l') {i : ℕ} (hi : i < l.length) : l'.getD i 0 =
    l.getD i 0 := by
  have hi' : i < l'.length := lt_of_lt_of_le hi hp.length_le
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi']
  exact (hp.getElem hi).symm

end

section ListComp
variable {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]

theorem comp_list_foldl {f : α → List β} {g : α → σ} {h : α → σ × β → σ}
    (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
    Computable fun a => (f a).foldl (fun s b => h a (s, b)) (g a) := by
  have hstep : Computable (fun q : α × (ℕ × σ) =>
      Option.casesOn (motive := fun _ => σ) ((f q.1)[q.2.1]?) q.2.2
          (fun b => h q.1 (q.2.2, b))) := by
    refine Computable.option_casesOn (o := fun q : α × (ℕ × σ) => (f q.1)[q.2.1]?) 
      (g := fun (q : α × (ℕ × σ)) b => h q.1 (q.2.2, b)) ?_ ?_ ?_
    · exact Computable.list_getElem?.comp (hf.comp Computable.fst)
        (Computable.fst.comp Computable.snd)
    · exact Computable.snd.comp Computable.snd
    · exact hh.comp (Computable.fst.comp Computable.fst)
        (Computable.pair (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd)
  have := Computable.nat_rec (f := fun a => (f a).length) (g := g)
    (h := fun (a : α) (p : ℕ × σ) => Option.casesOn (motive := fun _ => σ) ((f a)[p.1]?) p.2
        (fun b => h a (p.2, b)))
    (Computable.list_length.comp hf) hg hstep
  refine this.of_eq fun a => ?_
  have key : ∀ n, Nat.rec (motive := fun _ => σ) (g a)
      (fun i acc => Option.casesOn (motive := fun _ => σ) ((f a)[i]?) acc (fun b => h a (acc, b)))
          n =
      ((f a).take n).foldl (fun s b => h a (s, b)) (g a) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.take_add_one, List.foldl_append]
      show Option.casesOn (motive := fun _ => σ) ((f a)[n]?) _ _ = _
      rw [ih]
      cases (f a)[n]? <;> simp
  rw [key]; simp

theorem comp_list_map {f : α → List β} {g : α → β → σ} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a => (f a).map (g a) := by
  have := comp_list_foldl (f := f) (g := fun _ => ([] : List σ))
    (h := fun a (p : List σ × β) => p.1 ++ [g a p.2]) hf (Computable.const _) (by
      exact Computable.list_append.comp (Computable.fst.comp Computable.snd)
        (Computable.list_cons.comp (hg.comp Computable.fst (Computable.snd.comp Computable.snd))
          (Computable.const []))) 
  refine this.of_eq fun a => ?_
  have key : ∀ (l : List β) (init : List σ), l.foldl (fun s b => s ++ [g a b]) init = init ++
      l.map (g a) := by
    intro l; induction l with
    | nil => intro init; simp
    | cons x l ih => intro init; simp [ih]
  simpa using key (f a) []

theorem comp_list_flatMap {f : α → List β} {g : α → β → List σ} (hf : Computable f)
    (hg : Computable₂ g) : Computable fun a => (f a).flatMap (g a) := by
  have := comp_list_foldl (f := f) (g := fun _ => ([] : List σ))
    (h := fun a (p : List σ × β) => p.1 ++ g a p.2) hf (Computable.const _) (by
      exact Computable.list_append.comp (Computable.fst.comp Computable.snd)
        (hg.comp Computable.fst (Computable.snd.comp Computable.snd)))
  refine this.of_eq fun a => ?_
  have key : ∀ (l : List β) (init : List σ), l.foldl (fun s b => s ++ g a b) init = init ++
      l.flatMap (g a) := by
    intro l; induction l with
    | nil => intro init; simp
    | cons x l ih => intro init; simp [ih]
  simpa using key (f a) []

theorem comp_list_all {f : α → List β} {p : α → β → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a => (f a).all (p a) := by
  have := comp_list_foldl (f := f) (g := fun _ => true)
    (h := fun a (q : Bool × β) => q.1 && p a q.2) hf (Computable.const _) (by
      exact Primrec.and.to_comp.comp (Computable.fst.comp Computable.snd)
        (hp.comp Computable.fst (Computable.snd.comp Computable.snd)))
  refine this.of_eq fun a => ?_
  have key : ∀ (l : List β) (init : Bool), l.foldl (fun s b => s && p a b) init =
      (init && l.all (p a)) := by
    intro l; induction l with
    | nil => intro init; simp
    | cons x l ih => intro init; simp [ih, Bool.and_assoc]
  simpa using key (f a) true

theorem comp_list_find {f : α → List β} {p : α → β → Bool} (hf : Computable f)
    (hp : Computable₂ p) : Computable fun a => (f a).find? (p a) := by
  have := comp_list_foldl (f := f) (g := fun _ => (none : Option β))
    (h := fun a (q : Option β × β) => Option.casesOn (motive := fun _ => Option β) q.1
      (cond (p a q.2) (some q.2) none) (fun x => some x)) hf (Computable.const _) (by
      refine Computable.option_casesOn (o := fun r : α × (Option β × β) => r.2.1)
        (g := fun (r : α × (Option β × β)) x => some x) ?_ ?_ ?_
      · exact Computable.fst.comp Computable.snd
      · exact Computable.cond (hp.comp Computable.fst (Computable.snd.comp Computable.snd))
          (Computable.option_some.comp (Computable.snd.comp Computable.snd)) (Computable.const none)
      · exact Computable.option_some.comp Computable.snd)
  refine this.of_eq fun a => ?_
  have key : ∀ (l : List β) (init : Option β),
      l.foldl (fun s b => Option.casesOn (motive := fun _ => Option β) s
      (cond (p a b) (some b) none) (fun x => some x)) init = init.or (l.find? (p a)) := by
    intro l; induction l with
    | nil => intro init; simp
    | cons x l ih =>
      intro init
      cases init with
      | some y =>
        simp only [List.foldl_cons, List.find?_cons]
        refine (ih (some y)).trans ?_
        cases p a x <;> simp
      | none =>
        simp only [List.foldl_cons, List.find?_cons]
        cases hx : p a x
        · simpa using ih none
        · simp only [Bool.cond_true]
          refine (ih (some x)).trans ?_
          simp
  simpa using key (f a) none

theorem comp_list_filter {f : α → List β} {p : α → β → Bool} (hf : Computable f)
    (hp : Computable₂ p) : Computable fun a => (f a).filter (p a) := by
  have := comp_list_foldl (f := f) (g := fun _ => ([] : List β))
    (h := fun a (q : List β × β) => cond (p a q.2) (q.1 ++ [q.2]) q.1) hf (Computable.const _) (by
      exact Computable.cond (hp.comp Computable.fst (Computable.snd.comp Computable.snd))
        (Computable.list_append.comp (Computable.fst.comp Computable.snd)
          (Computable.list_cons.comp (Computable.snd.comp Computable.snd) (Computable.const [])))
        (Computable.fst.comp Computable.snd))
  refine this.of_eq fun a => ?_
  have key : ∀ (l : List β) (init : List β), l.foldl (fun s b => cond (p a b) (s ++ [b]) s) init =
      init ++ l.filter (p a) := by
    intro l; induction l with
    | nil => intro init; simp
    | cons x l ih =>
      intro init
      cases hx : p a x <;> simp only [List.foldl_cons, hx, Bool.cond_false, Bool.cond_true,
          List.filter_cons, ih,
        List.append_assoc, Bool.false_eq_true, ite_false, ite_true, List.singleton_append]
  simpa using key (f a) []

end ListComp

section Pure

theorem primrec_mem : Primrec (fun p : ℕ × List ℕ => decide (p.1 ∈ p.2)) := by
  have : Primrec (fun p : ℕ × List ℕ => p.2.any (fun x => decide (x = p.1))) :=
    Primrec.list_any Primrec.snd
      (show Primrec₂ (fun (p : ℕ × List ℕ) (x : ℕ) => decide (x = p.1)) from
        (Primrec.eq.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).decide)
  refine this.of_eq fun p => ?_
  rw [Bool.eq_iff_iff]; simp

theorem primrec_nodup : Primrec (fun l : List ℕ => decide l.Nodup) := by
  have h : Primrec
      (fun l : List ℕ => (List.range l.length).all (fun i => decide (l.idxOf (l.getD i 0) = i))) :=
    Primrec.list_all (Primrec.list_range.comp Primrec.list_length)
      (show Primrec₂ (fun (l : List ℕ) (i : ℕ) => decide (l.idxOf (l.getD i 0) = i)) from
        (Primrec.eq.comp (Primrec.list_idxOf.comp
            ((Primrec.list_getD 0).comp Primrec.fst Primrec.snd) Primrec.fst) Primrec.snd).decide)
  refine h.of_eq fun l => ?_
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro H
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ e
    have e' : l[i] = l[j] := e
    have h1 := H i hi
    have h2 := H j hj
    rw [List.getD_eq_getElem _ _ hi] at h1
    rw [List.getD_eq_getElem _ _ hj] at h2
    apply Fin.ext
    show i = j
    rw [← h1, ← h2, e']
  · intro hnd i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact hnd.idxOf_getElem i hi

section PW
variable {α : Type*} [Primcodable α]

theorem cgetD {l : α → List ℕ} {i : α → ℕ} (hl : Computable l) (hi : Computable i) :
    Computable fun a => (l a).getD (i a) 0 := (Primrec.list_getD 0).to_comp.comp hl hi

theorem ceq {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => decide (f a = g a) :=
  (Primrec.eq.decide : Primrec₂ fun a b : ℕ => decide (a = b)).to_comp.comp hf hg

theorem clt {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => decide (f a < g a) :=
  (Primrec.nat_lt.decide : Primrec₂ fun a b : ℕ => decide (a < b)).to_comp.comp hf hg

theorem cnot {f : α → Bool} (hf : Computable f) : Computable fun a => !f a :=
    Primrec.not.to_comp.comp hf

theorem cor {f g : α → Bool} (hf : Computable f) (hg : Computable g) : Computable fun a =>
    f a || g a :=
  (Primrec.or.to_comp : Computable₂ fun a b : Bool => a || b).comp hf hg

theorem cand {f g : α → Bool} (hf : Computable f) (hg : Computable g) : Computable fun a =>
    f a && g a :=
  (Primrec.and.to_comp : Computable₂ fun a b : Bool => a && b).comp hf hg

theorem cmem {f : α → ℕ} {l : α → List ℕ} (hf : Computable f) (hl : Computable l) :
    Computable fun a => decide (f a ∈ l a) := primrec_mem.to_comp.comp (hf.pair hl)

theorem clen {l : α → List ℕ} (hl : Computable l) : Computable fun a => (l a).length :=
  Computable.list_length.comp hl

theorem clen' {β : Type*} [Primcodable β] {l : α → List β} (hl : Computable l) : Computable fun a =>
    (l a).length :=
  Computable.list_length.comp hl

theorem call_range {n : α → ℕ} {p : α → ℕ → Bool} (hn : Computable n) (hp : Computable₂ p) :
    Computable fun a => (List.range (n a)).all (p a) :=
  comp_list_all (Primrec.list_range.to_comp.comp hn) hp

end PW

theorem comp_band : Computable₂ (fun a b : Bool => a && b) := Primrec.and.to_comp

end Pure

section PW2
variable {α : Type*} [Primcodable α]

theorem ceqL {f g : α → List ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => decide (f a = g a) :=
  (Primrec.eq.decide : Primrec₂ fun a b : List ℕ => decide (a = b)).to_comp.comp hf hg

theorem comp_gensOf {F : α → List ℕ} {k : α → ℕ} {acc : α → List ℕ}
    (hF : Computable F) (hk : Computable k) (hacc : Computable acc) :
    Computable fun a => gensOf (F a) (k a) (acc a) := by
  have hr : Computable fun a => List.range (k a + 1) :=
      Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp hk)
  have h1 : Computable fun a => (List.range (k a + 1)).filter (fun j => decide (j ∈ F a)) :=
    comp_list_filter hr (cmem Computable.snd (hF.comp Computable.fst))
  have h2 : Computable fun a =>
      ((List.range (k a + 1)).filter (fun j => decide (j < (F a).length))).map
      (fun j => (F a).getD j 0) := by
    refine comp_list_map (comp_list_filter hr (clt Computable.snd (clen (hF.comp Computable.fst))))
        ?_
    exact cgetD (hF.comp Computable.fst) Computable.snd
  exact (Computable.list_append.comp (Computable.list_append.comp h1 h2) hacc).of_eq fun a => rfl

theorem comp_refreshAux : Computable fun p : (List ℕ × List RState) × ℕ =>
    refreshAux p.1.1 p.1.2 p.2 := by
  have hF : Computable fun q : ((List ℕ × List RState) × ℕ) × (ℕ × List RState) => q.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hreq : Computable fun q : ((List ℕ × List RState) × ℕ) × (ℕ × List RState) => q.1.1.2 :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hn : Computable fun q : ((List ℕ × List RState) × ℕ) × (ℕ × List RState) => q.2.1 :=
    Computable.fst.comp Computable.snd
  have hout : Computable fun q : ((List ℕ × List RState) × ℕ) × (ℕ × List RState) => q.2.2 :=
    Computable.snd.comp Computable.snd
  have hr : Computable fun q : ((List ℕ × List RState) × ℕ) × (ℕ × List RState) =>
      q.1.1.2.getD q.2.1 rInit :=
    (Primrec.list_getD rInit).to_comp.comp hreq hn
  have hacc : Computable fun q : ((List ℕ × List RState) × ℕ) × (ℕ × List RState) =>
      q.2.2.flatMap (fun q' => q'.2.2.2) :=
    comp_list_flatMap hout
        (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have hg : Computable fun q : ((List ℕ × List RState) × ℕ) × (ℕ × List RState) =>
      gensOf q.1.1.1 q.2.1 (q.2.2.flatMap (fun q' => q'.2.2.2)) := comp_gensOf hF hn hacc
  have hc : Computable fun q : ((List ℕ × List RState) × ℕ) × (ℕ × List RState) =>
      decide ((q.1.1.2.getD q.2.1 rInit).1 = 0) || !decide ((q.1.1.2.getD q.2.1 rInit).2.2.1 =
        gensOf q.1.1.1 q.2.1 (q.2.2.flatMap (fun q' => q'.2.2.2))) :=
    cor (ceq (Computable.fst.comp hr) (Computable.const 0))
      (cnot (ceqL (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hr))) hg))
  have hnew : Computable fun q : ((List ℕ × List RState) × ℕ) × (ℕ × List RState) =>
      ((1, q.1.1.1.length + 1, gensOf q.1.1.1 q.2.1 (q.2.2.flatMap (fun q' => q'.2.2.2)),
          []) : RState) :=
    (Computable.const 1).pair
        ((Primrec.succ.to_comp.comp (clen hF)).pair (hg.pair (Computable.const [])))
  have hite := Computable.cond hc hnew hr
  have hstep : Computable fun q : ((List ℕ × List RState) × ℕ) × (ℕ × List RState) =>
      q.2.2 ++ [if (q.1.1.2.getD q.2.1 rInit).1 = 0 ∨ (q.1.1.2.getD q.2.1 rInit).2.2.1 ≠
        gensOf q.1.1.1 q.2.1 (q.2.2.flatMap (fun q' => q'.2.2.2)) then
          ((1, q.1.1.1.length + 1, gensOf q.1.1.1 q.2.1 (q.2.2.flatMap (fun q' => q'.2.2.2)),
              []) : RState)
        else q.1.1.2.getD q.2.1 rInit] := by
    refine (Computable.list_append.comp hout
        (Computable.list_cons.comp hite (Computable.const []))).of_eq fun q => ?_
    by_cases h1 : (q.1.1.2.getD q.2.1 rInit).1 = 0 <;>
      by_cases h2 : (q.1.1.2.getD q.2.1 rInit).2.2.1 =
          gensOf q.1.1.1 q.2.1 (q.2.2.flatMap (fun q' => q'.2.2.2)) <;>
      simp_all
  have := Computable.nat_rec (f := fun p : (List ℕ × List RState) × ℕ => p.2)
      (g := fun _ => ([] : List RState))
    (h := fun (p : (List ℕ × List RState) × ℕ) (q : ℕ × List RState) =>
      q.2 ++ [if (p.1.2.getD q.1 rInit).1 = 0 ∨ (p.1.2.getD q.1 rInit).2.2.1 ≠
        gensOf p.1.1 q.1 (q.2.flatMap (fun q' => q'.2.2.2)) then
          ((1, p.1.1.length + 1, gensOf p.1.1 q.1 (q.2.flatMap (fun q' => q'.2.2.2)), []) : RState)
        else p.1.2.getD q.1 rInit])
    Computable.snd (Computable.const _) hstep
  refine this.of_eq fun p => ?_
  obtain ⟨⟨F, req⟩, n⟩ := p
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only at ih ⊢
    simp only [refreshAux]
    rw [← ih]

theorem comp_refresh {F : α → List ℕ} {req : α → List RState} (hF : Computable F)
    (hreq : Computable req) : Computable fun a => refresh (F a) (req a) :=
  comp_refreshAux.comp ((hF.pair hreq).pair (clen' hreq))

theorem comp_fireAt {req : α → List RState} {k : α → ℕ} {res : α → List ℕ}
    (hreq : Computable req) (hk : Computable k) (hres : Computable res) :
    Computable fun a => fireAt (req a) (k a) (res a) := by
  have h1 : Computable fun a => (req a).take (k a) := Primrec.list_take.to_comp.comp hk hreq
  have hr : Computable fun a => (req a).getD (k a) rInit :=
      (Primrec.list_getD rInit).to_comp.comp hreq hk
  have h2 : Computable fun a =>
      [((2 : ℕ), ((req a).getD (k a) rInit).2.1, ((req a).getD (k a) rInit).2.2.1, res a)] :=
    Computable.list_cons.comp ((Computable.const 2).pair
        ((Computable.fst.comp (Computable.snd.comp hr)).pair
      ((Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hr))).pair hres)))
          (Computable.const [])
  have h3 : Computable fun a => (List.range ((req a).length - (k a + 1))).map (fun _ => rInit) :=
    comp_list_map (Primrec.list_range.to_comp.comp (Primrec.nat_sub.to_comp.comp (clen' hreq)
      (Primrec.succ.to_comp.comp hk))) (Computable.const rInit)
  refine (Computable.list_append.comp (Computable.list_append.comp h1 h2) h3).of_eq fun a => ?_
  unfold fireAt
  congr 1
  simp [List.map_const']

theorem comp_leastNotIn : Computable leastNotIn := by
  have hex : ∀ F : List ℕ, ∃ n, (fun (F : List ℕ) (m : ℕ) => decide (m ∉ F)) F n = true :=
      fun F => by
    obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset F.toFinset
    exact ⟨m, by simpa using hm⟩
  have hp : Computable₂ (fun (F : List ℕ) (m : ℕ) => decide (m ∉ F)) := by
    have :=
        Primrec.not.to_comp.comp (primrec_mem.to_comp.comp (Computable.snd.pair Computable.fst) :
      Computable fun q : List ℕ × ℕ => decide (q.2 ∈ q.1))
    exact this.of_eq fun q => by simp
  obtain ⟨t, ht, hts⟩ := CompGroupsAux.exists_computable_least hp hex
  refine ht.of_eq fun F => ?_
  obtain ⟨h1, h2⟩ := hts F
  have hmem : leastNotIn F ∉ F := by
    unfold leastNotIn; exact Nat.find_spec (p := fun m => m ∉ F) _
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    have := h2 _ hlt
    simp [hmem] at this
  · unfold leastNotIn
    exact Nat.find_min' _ (by simpa using h1)

end PW2


/-- The ingredients are computable. -/
structure CompIngr (I : Ingr) : Prop where
  add : Computable₂ I.add
  nsmul : Computable₂ I.nsmul
  chi : Computable₂ I.chiEq
  kp : Computable I.kp
  cz : Computable I.cz
  wit : Computable₂ I.wit
  enF : Computable I.enFst
  enS : Computable I.enSndZero

section Ing
variable {I : Ingr} (hI : CompIngr I)
include hI
open Computable

theorem comp_wits : Computable (fun p : ℕ × ℕ => I.wits p.1 p.2) := by
  refine (comp_list_map (f := fun p : ℕ × ℕ => List.range p.2)
      (g := fun (p : ℕ × ℕ) (j : ℕ) => I.wit p.1.unpair.1 j)
    (Primrec.list_range.to_comp.comp Computable.snd) ?_).of_eq fun p => rfl
  exact hI.wit.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst))).to_comp
      Computable.snd

theorem comp_outs : Computable (fun p : ℕ × ℕ × ℕ => I.outs p.1 p.2.1 p.2.2) := by
  refine (comp_list_map (f := fun p : ℕ × ℕ × ℕ => I.wits p.2.1 p.2.2)
    (g := fun (p : ℕ × ℕ × ℕ) (w : ℕ) =>
      Nat.Partrec.Code.evaln p.1 (Nat.Partrec.Code.ofNatCode p.2.1.unpair.2) w) ?_ ?_).of_eq
          fun p => rfl
  · exact (comp_wits hI).comp (Computable.snd)
  · have hoc : Primrec Nat.Partrec.Code.ofNatCode := by
      rw [← Nat.Partrec.Code.ofNatCode_eq]; exact Primrec.ofNat _
    refine (Nat.Partrec.Code.primrec_evaln.comp (Primrec.pair
      (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (hoc.comp (Primrec.snd.comp
            (Primrec.unpair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))))
      Primrec.snd)).to_comp

theorem comp_ys : Computable (fun p : ℕ × ℕ × ℕ => I.ys p.1 p.2.1 p.2.2) := by
  refine (comp_list_map (f := fun p : ℕ × ℕ × ℕ => I.outs p.1 p.2.1 p.2.2)
    (g := fun (p : ℕ × ℕ × ℕ) (o : Option ℕ) => I.enFst (o.getD 0)) (comp_outs hI) ?_).of_eq
        fun p => rfl
  exact hI.enF.comp (Computable.option_getD Computable.snd (Computable.const 0))

theorem comp_ready :
    Computable (fun p : ℕ × List ℕ × ℕ × RState => I.ready p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hs : Computable (fun p : ℕ × List ℕ × ℕ × RState => p.1) := Computable.fst
  have hF : Computable (fun p : ℕ × List ℕ × ℕ × RState => p.2.1) :=
      Computable.fst.comp Computable.snd
  have hk : Computable (fun p : ℕ × List ℕ × ℕ × RState => p.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hr : Computable (fun p : ℕ × List ℕ × ℕ × RState => p.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hr1 : Computable (fun p : ℕ × List ℕ × ℕ × RState => p.2.2.2.1) := Computable.fst.comp hr
  have hrN : Computable (fun p : ℕ × List ℕ × ℕ × RState => p.2.2.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp hr)
  have c1 : Computable (fun p : ℕ × List ℕ × ℕ × RState => decide (p.2.2.2.1 = 1)) :=
    (Primrec.eq.comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.id))))
        (Primrec.const 1)).decide.to_comp
  have c2 : Computable (fun p : ℕ × List ℕ × ℕ × RState => decide (p.2.2.1.unpair.1 < I.d)) :=
    (Primrec.nat_lt.comp (Primrec.fst.comp
        (Primrec.unpair.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.id)))))
      (Primrec.const I.d)).decide.to_comp
  have c3 : Computable (fun p : ℕ × List ℕ × ℕ × RState =>
      (I.outs p.1 p.2.2.1 p.2.2.2.2.1).all (fun o => o.isSome)) := by
    refine comp_list_all (f := fun p : ℕ × List ℕ × ℕ × RState => I.outs p.1 p.2.2.1 p.2.2.2.2.1)
      (p := fun _ (o : Option ℕ) => o.isSome) ?_ ?_
    · exact (comp_outs hI).comp (hs.pair (hk.pair hrN))
    · exact (Primrec.option_isSome.comp Primrec.snd).to_comp
  have c4 : Computable (fun p : ℕ × List ℕ × ℕ × RState =>
      (I.ys p.1 p.2.2.1 p.2.2.2.2.1).all (fun y => decide (y < p.2.1.length))) := by
    refine comp_list_all (f := fun p : ℕ × List ℕ × ℕ × RState => I.ys p.1 p.2.2.1 p.2.2.2.2.1)
      (p := fun (p : ℕ × List ℕ × ℕ × RState) (y : ℕ) => decide (y < p.2.1.length)) ?_ ?_
    · have := (comp_ys hI).comp (hs.pair (hk.pair hrN))
      exact this
    · exact (Primrec.nat_lt.comp Primrec.snd
        (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))).decide.to_comp
  exact (comp_band.comp (comp_band.comp (comp_band.comp c1 c2) c3) c4)

theorem comp_viol {α : Type*} [Primcodable α] {s : α → ℕ} {F : α → List ℕ} {k N : α → ℕ}
    (hs : Computable s) (hF : Computable F) (hk : Computable k) (hN : Computable N) :
    Computable fun a => I.viol (s a) (F a) (k a) (N a) := by
  have hno : Computable fun a => I.outs (s a) (k a) (N a) :=
      (comp_outs hI).comp (hs.pair (hk.pair hN))
  have hys : Computable fun a => I.ys (s a) (k a) (N a) := (comp_ys hI).comp (hs.pair (hk.pair hN))
  have h1 : Computable fun a => (I.outs (s a) (k a) (N a)).all
      (fun o => I.kp ((F a).getD (I.enFst (o.getD 0)) 0) && I.enSndZero (o.getD 0)) := by
    refine comp_list_all hno ?_
    have ho : Computable fun q : α × Option ℕ => q.2.getD 0 :=
      Computable.option_getD Computable.snd (Computable.const 0)
    have hg : Computable fun q : α × Option ℕ => (F q.1).getD (I.enFst (q.2.getD 0)) 0 :=
      (Primrec.list_getD 0).to_comp.comp (hF.comp Computable.fst) (hI.enF.comp ho)
    exact comp_band.comp (hI.kp.comp hg) (hI.enS.comp ho)
  have h2 : Computable fun a => decide (I.ys (s a) (k a) (N a)).Nodup :=
      primrec_nodup.to_comp.comp hys
  have := Primrec.not.to_comp.comp (comp_band.comp h1 h2)
  exact this.of_eq fun a => rfl

theorem comp_validAct {α : Type*} [Primcodable α] {F gens : α → List ℕ} {y : α → ℕ}
    {gl : α → List ℕ} (hF : Computable F) (hg : Computable gens) (hy : Computable y)
    (hgl : Computable gl) : Computable fun a => I.validAct (F a) (gens a) (y a) (gl a) := by
  have hn : Computable fun a => (F a).length := clen hF
  -- the triple loop
  have h3 : Computable fun a =>
      (List.range (F a).length).all (fun x => (List.range (F a).length).all (fun b =>
      (List.range (F a).length).all (fun c =>
        !decide ((F a).getD x 0 = I.add ((F a).getD b 0) ((F a).getD c 0)) ||
          decide ((gl a).getD x 0 = I.add ((gl a).getD b 0) ((gl a).getD c 0))))) := by
    refine call_range hn ?_
    refine call_range (hn.comp Computable.fst) ?_
    refine call_range (hn.comp (Computable.fst.comp Computable.fst)) ?_
    -- context: ((a, x), b), c
    have hF4 : Computable fun q : ((α × ℕ) × ℕ) × ℕ => F q.1.1.1 :=
        hF.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
    have hgl4 : Computable fun q : ((α × ℕ) × ℕ) × ℕ => gl q.1.1.1 :=
        hgl.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
    have hx : Computable fun q : ((α × ℕ) × ℕ) × ℕ => q.1.1.2 :=
        Computable.snd.comp (Computable.fst.comp Computable.fst)
    have hb : Computable fun q : ((α × ℕ) × ℕ) × ℕ => q.1.2 := Computable.snd.comp Computable.fst
    have hc : Computable fun q : ((α × ℕ) × ℕ) × ℕ => q.2 := Computable.snd
    have e1 := ceq (cgetD hF4 hx) (hI.add.comp (cgetD hF4 hb) (cgetD hF4 hc))
    have e2 := ceq (cgetD hgl4 hx) (hI.add.comp (cgetD hgl4 hb) (cgetD hgl4 hc))
    exact cor (cnot e1) e2
  have h4 : Computable fun a =>
      (List.range (F a).length).all (fun x => I.chiEq ((gl a).getD x 0) ((F a).getD x 0)) := by
    refine call_range hn ?_
    have hF2 : Computable fun q : α × ℕ => F q.1 := hF.comp Computable.fst
    have hgl2 : Computable fun q : α × ℕ => gl q.1 := hgl.comp Computable.fst
    exact hI.chi.comp (cgetD hgl2 Computable.snd) (cgetD hF2 Computable.snd)
  have h5 : Computable fun a => (List.range (F a).length).all (fun x =>
      !decide ((F a).getD x 0 ∈ gens a) || decide ((gl a).getD x 0 = (F a).getD x 0)) := by
    refine call_range hn ?_
    have hF2 : Computable fun q : α × ℕ => F q.1 := hF.comp Computable.fst
    have hgl2 : Computable fun q : α × ℕ => gl q.1 := hgl.comp Computable.fst
    have hg2 : Computable fun q : α × ℕ => gens q.1 := hg.comp Computable.fst
    exact cor (cnot (cmem (cgetD hF2 Computable.snd) hg2))
        (ceq (cgetD hgl2 Computable.snd) (cgetD hF2 Computable.snd))
  have h1 := ceq (clen hgl) hn
  have h2 : Computable fun a => decide (gl a).Nodup := primrec_nodup.to_comp.comp hgl
  have h6 : Computable fun a => I.kp ((gl a).getD (y a) 0) := hI.kp.comp (cgetD hgl hy)
  have h7 : Computable fun a => !I.cz ((gl a).getD (y a) 0) := cnot (hI.cz.comp (cgetD hgl hy))
  exact (cand (cand (cand (cand (cand (cand h1 h2) h3) h4) h5) h6) h7).of_eq fun a => rfl

theorem comp_candOK {α : Type*} [Primcodable α] {F gens ys : α → List ℕ} {c : α → ℕ}
    (hF : Computable F) (hg : Computable gens) (hys : Computable ys) (hc : Computable c) :
    Computable fun a => I.candOK (F a) (gens a) (ys a) (c a) := by
  have hdec : Computable fun a => Encodable.decode (α := ℕ × List ℕ) (c a) :=
      Computable.decode.comp hc
  have := Computable.option_casesOn (σ := Bool) hdec (Computable.const false)
    (g := fun (a : α) (p : ℕ × List ℕ) => decide (p.1 < (ys a).length) && I.validAct (F a) (gens a)
        ((ys a).getD p.1 0) p.2) (by
      have hF2 : Computable fun q : α × (ℕ × List ℕ) => F q.1 := hF.comp Computable.fst
      have hg2 : Computable fun q : α × (ℕ × List ℕ) => gens q.1 := hg.comp Computable.fst
      have hys2 : Computable fun q : α × (ℕ × List ℕ) => ys q.1 := hys.comp Computable.fst
      have hj : Computable fun q : α × (ℕ × List ℕ) => q.2.1 := Computable.fst.comp Computable.snd
      have hgl : Computable fun q : α × (ℕ × List ℕ) => q.2.2 := Computable.snd.comp Computable.snd
      exact cand (clt hj (clen hys2)) (comp_validAct hI hF2 hg2 (cgetD hys2 hj) hgl))
  refine this.of_eq fun a => ?_
  unfold Ingr.candOK
  cases Encodable.decode (α := ℕ × List ℕ) (c a) <;> rfl

theorem comp_outcome {α : Type*} [Primcodable α] {s k : α → ℕ} {F : α → List ℕ} {r : α → RState}
    (hs : Computable s) (hk : Computable k) (hF : Computable F) (hr : Computable r) :
    Computable fun a => I.outcome (s a) (F a) (k a) (r a) := by
  have hN : Computable fun a => (r a).2.1 := Computable.fst.comp (Computable.snd.comp hr)
  have hgens : Computable fun a => (r a).2.2.1 :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hr))
  have hys : Computable fun a => I.ys (s a) (k a) (r a).2.1 :=
      (comp_ys hI).comp (hs.pair (hk.pair hN))
  have hviol : Computable fun a => I.viol (s a) (F a) (k a) (r a).2.1 := comp_viol hI hs hF hk hN
  have hf1 : Computable fun a =>
      (I.ys (s a) (k a) (r a).2.1).find? (fun y => !I.cz ((F a).getD y 0)) := by
    refine comp_list_find hys ?_
    exact cnot (hI.cz.comp (cgetD (hF.comp Computable.fst) Computable.snd))
  have hf2 : Computable fun a => (List.range (s a)).find?
      (I.candOK (F a) (r a).2.2.1 (I.ys (s a) (k a) (r a).2.1)) := by
    refine comp_list_find (Primrec.list_range.to_comp.comp hs) ?_
    exact comp_candOK hI (hF.comp Computable.fst) (hgens.comp Computable.fst)
        (hys.comp Computable.fst) Computable.snd
  -- the innermost: decode
  have hdecode : Computable fun a : α × ℕ => Encodable.decode (α := ℕ × List ℕ) a.2 :=
      Computable.decode.comp Computable.snd
  have hin : Computable fun a : α × ℕ =>
      Option.casesOn (motive := fun _ => Option (List ℕ × List ℕ))
      (Encodable.decode (α := ℕ × List ℕ) a.2) none
      (fun p => some (p.2, [p.2.getD ((I.ys (s a.1) (k a.1) (r a.1).2.1).getD p.1 0) 0])) := by
    refine Computable.option_casesOn hdecode (Computable.const none) ?_
    have hys3 : Computable fun q : (α × ℕ) × (ℕ × List ℕ) =>
        I.ys (s q.1.1) (k q.1.1) (r q.1.1).2.1 :=
      hys.comp (Computable.fst.comp Computable.fst)
    have hp : Computable fun q : (α × ℕ) × (ℕ × List ℕ) => q.2.2 :=
        Computable.snd.comp Computable.snd
    have hj : Computable fun q : (α × ℕ) × (ℕ × List ℕ) => q.2.1 :=
        Computable.fst.comp Computable.snd
    exact Computable.option_some.comp (Computable.pair hp
      (Computable.list_cons.comp (cgetD hp (cgetD hys3 hj)) (Computable.const [])))
  have hmid : Computable fun a => Option.casesOn (motive := fun _ => Option (List ℕ × List ℕ))
      ((List.range (s a)).find? (I.candOK (F a) (r a).2.2.1 (I.ys (s a) (k a) (r a).2.1))) none
      (fun c => Option.casesOn (motive := fun _ => Option (List ℕ × List ℕ))
        (Encodable.decode (α := ℕ × List ℕ) c) none
        (fun p => some (p.2, [p.2.getD ((I.ys (s a) (k a) (r a).2.1).getD p.1 0) 0]))) := by
    refine Computable.option_casesOn hf2 (Computable.const none) ?_
    exact hin
  have hF2 : Computable fun q : α × ℕ => F q.1 := hF.comp Computable.fst
  have hsome : Computable₂ fun (a : α) (y : ℕ) =>
      (some (F a, [(F a).getD y 0]) : Option (List ℕ × List ℕ)) :=
    Computable.option_some.comp (hF2.pair
        (Computable.list_cons.comp (cgetD hF2 Computable.snd) (Computable.const [])))
  have hall :=
      Computable.cond hviol (Computable.option_some.comp (hF.pair (Computable.const ([] : List ℕ))))
    (Computable.option_casesOn hf1 hmid hsome)
  refine hall.of_eq fun a => ?_
  unfold Ingr.outcome
  cases hv : I.viol (s a) (F a) (k a) (r a).2.1
  · simp only [Bool.false_eq_true, ite_false, Bool.cond_false]
    cases hf : (I.ys (s a) (k a) (r a).2.1).find? (fun y => !I.cz ((F a).getD y 0)) with
    | some y => rfl
    | none =>
      cases hg :
          (List.range (s a)).find? (I.candOK (F a) (r a).2.2.1 (I.ys (s a) (k a) (r a).2.1)) with
      | none => rfl
      | some c =>
        cases hd : Encodable.decode (α := ℕ × List ℕ) c with
        | none => simp
        | some p => obtain ⟨j, gl⟩ := p; simp
  · simp

theorem comp_ordMod : Computable fun q : List ℕ × ℕ => I.ordMod q.1 q.2 := by
  have hex : ∀ q : List ℕ × ℕ, ∃ n, (fun (q : List ℕ × ℕ) (n : ℕ) =>
      decide (0 < n) && (decide (I.nsmul n q.2 ∈ q.1) || decide (I.nsmul n q.2 = I.zero))) q n =
          true := fun q => by
    obtain ⟨n, hn, h⟩ := I.tors q.2
    exact ⟨n, by simp [hn, h]⟩
  have hp : Computable₂ (fun (q : List ℕ × ℕ) (n : ℕ) =>
      decide (0 < n) && (decide (I.nsmul n q.2 ∈ q.1) || decide (I.nsmul n q.2 = I.zero))) := by
    have hq1 : Computable fun w : (List ℕ × ℕ) × ℕ => w.1.1 := Computable.fst.comp Computable.fst
    have hq2 : Computable fun w : (List ℕ × ℕ) × ℕ => w.1.2 := Computable.snd.comp Computable.fst
    have hn : Computable fun w : (List ℕ × ℕ) × ℕ => w.2 := Computable.snd
    have hns : Computable fun w : (List ℕ × ℕ) × ℕ => I.nsmul w.2 w.1.2 := hI.nsmul.comp hn hq2
    exact cand (clt (Computable.const 0) hn)
        (cor (cmem hns hq1) (ceq hns (Computable.const I.zero)))
  obtain ⟨t, ht, hts⟩ := CompGroupsAux.exists_computable_least hp hex
  refine ht.of_eq fun q => ?_
  obtain ⟨h1, h2⟩ := hts q
  have hspec := ordMod_spec (I := I) q.1 q.2
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    have := h2 _ hlt
    have h' : (decide (0 < I.ordMod q.1 q.2) &&
        (decide (I.nsmul (I.ordMod q.1 q.2) q.2 ∈ q.1) || decide
            (I.nsmul (I.ordMod q.1 q.2) q.2 = I.zero))) = true := by
      simpa using hspec
    rw [h'] at this
    exact absurd this (by simp)
  · by_contra hlt
    push Not at hlt
    apply ordMod_min (I := I) q.1 q.2 hlt
    simpa using h1

theorem comp_expand {α : Type*} [Primcodable α] {F : α → List ℕ} (hF : Computable F) :
    Computable fun a => I.expand (F a) := by
  have hx : Computable fun a => leastNotIn (F a) := comp_leastNotIn.comp hF
  have ho : Computable fun a => I.ordMod (F a) (leastNotIn (F a)) :=
      (comp_ordMod hI).comp (hF.pair hx)
  have hF2 : Computable fun q : α × ℕ => F q.1 := hF.comp Computable.fst
  have hx2 : Computable fun q : α × ℕ => leastNotIn (F q.1) := hx.comp Computable.fst
  have hfm : Computable fun a => (List.range (I.ordMod (F a) (leastNotIn (F a)) - 1)).flatMap
      (fun n => (F a).map (fun c => I.add c (I.nsmul (n + 1) (leastNotIn (F a))))) := by
    refine comp_list_flatMap
        (Primrec.list_range.to_comp.comp (Primrec.nat_sub.to_comp.comp ho (Computable.const 1))) ?_
    refine comp_list_map hF2 ?_
    have hn : Computable fun w : (α × ℕ) × ℕ => w.1.2 := Computable.snd.comp Computable.fst
    have hc : Computable fun w : (α × ℕ) × ℕ => w.2 := Computable.snd
    have hx3 : Computable fun w : (α × ℕ) × ℕ => leastNotIn (F w.1.1) := hx2.comp Computable.fst
    exact hI.add.comp hc (hI.nsmul.comp (Primrec.succ.to_comp.comp hn) hx3)
  exact (Computable.list_append.comp hF hfm).of_eq fun a => rfl

theorem comp_step {α : Type*} [Primcodable α] {s : α → ℕ} {st : α → State}
    (hs : Computable s) (hst : Computable st) : Computable fun a => I.step (s a) (st a) := by
  have hF : Computable fun a => (st a).1 := Computable.fst.comp hst
  have hreq : Computable fun a => (st a).2 := Computable.snd.comp hst
  have hR : Computable fun a => refresh (st a).1 (st a).2 := comp_refresh hF hreq
  have hrI : Computable fun a => (refresh (st a).1 (st a).2 ++ [rInit]) :=
    Computable.list_append.comp hR (Computable.const _)
  have hfind : Computable fun a => (List.range (refresh (st a).1 (st a).2).length).find?
      (fun k => I.ready (s a) (st a).1 k ((refresh (st a).1 (st a).2).getD k rInit)) := by
    refine comp_list_find (Primrec.list_range.to_comp.comp (clen' hR)) ?_
    have hs2 : Computable fun q : α × ℕ => s q.1 := hs.comp Computable.fst
    have hF2 : Computable fun q : α × ℕ => (st q.1).1 := hF.comp Computable.fst
    have hR2 : Computable fun q : α × ℕ => refresh (st q.1).1 (st q.1).2 := hR.comp Computable.fst
    have hrr : Computable fun q : α × ℕ => (refresh (st q.1).1 (st q.1).2).getD q.2 rInit :=
      (Primrec.list_getD rInit).to_comp.comp hR2 Computable.snd
    have := (comp_ready hI).comp (hs2.pair (hF2.pair (Computable.snd.pair hrr)))
    exact this
  have hnone : Computable fun a =>
      ((I.expand (st a).1, refresh (st a).1 (st a).2 ++ [rInit]) : State) :=
    (comp_expand hI hF).pair hrI
  have hsome : Computable₂ fun (a : α) (k : ℕ) =>
      Option.casesOn (motive := fun _ => State)
        (I.outcome (s a) (st a).1 k ((refresh (st a).1 (st a).2).getD k rInit))
        ((st a).1, refresh (st a).1 (st a).2 ++ [rInit])
        (fun p => (I.expand p.1, fireAt (refresh (st a).1 (st a).2) k p.2 ++ [rInit])) := by
    have hs2 : Computable fun q : α × ℕ => s q.1 := hs.comp Computable.fst
    have hF2 : Computable fun q : α × ℕ => (st q.1).1 := hF.comp Computable.fst
    have hR2 : Computable fun q : α × ℕ => refresh (st q.1).1 (st q.1).2 := hR.comp Computable.fst
    have hrr : Computable fun q : α × ℕ => (refresh (st q.1).1 (st q.1).2).getD q.2 rInit :=
      (Primrec.list_getD rInit).to_comp.comp hR2 Computable.snd
    refine Computable.option_casesOn (comp_outcome hI hs2 Computable.snd hF2 hrr)
      (hF2.pair (Computable.list_append.comp hR2 (Computable.const _))) ?_
    have hR3 : Computable fun w : (α × ℕ) × (List ℕ × List ℕ) =>
        refresh (st w.1.1).1 (st w.1.1).2 :=
      hR.comp (Computable.fst.comp Computable.fst)
    have hk3 : Computable fun w : (α × ℕ) × (List ℕ × List ℕ) => w.1.2 :=
        Computable.snd.comp Computable.fst
    have hp1 : Computable fun w : (α × ℕ) × (List ℕ × List ℕ) => w.2.1 :=
        Computable.fst.comp Computable.snd
    have hp2 : Computable fun w : (α × ℕ) × (List ℕ × List ℕ) => w.2.2 :=
        Computable.snd.comp Computable.snd
    exact (comp_expand hI hp1).pair
        (Computable.list_append.comp (comp_fireAt hR3 hk3 hp2) (Computable.const _))
  have := Computable.option_casesOn hfind hnone hsome
  refine this.of_eq fun a => ?_
  unfold Ingr.step
  cases hf : (List.range (refresh (st a).1 (st a).2).length).find?
      (fun k => I.ready (s a) (st a).1 k ((refresh (st a).1 (st a).2).getD k rInit)) with
  | none => rfl
  | some k =>
    dsimp only
    cases ho : I.outcome (s a) (st a).1 k ((refresh (st a).1 (st a).2).getD k rInit) with
    | none => rfl
    | some p => obtain ⟨F', res⟩ := p; rfl

end Ing


end DiagConsAux

namespace DiagCons

namespace Ingr

variable (I : Ingr)

/-- The construction is computable when its ingredients are. -/
theorem computable_stage (hadd : Computable₂ I.add) (hnsmul : Computable₂ I.nsmul)
    (hchi : Computable₂ I.chiEq) (hkp : Computable I.kp) (hcz : Computable I.cz)
    (hwit : Computable₂ I.wit) (henF : Computable I.enFst) (henS : Computable I.enSndZero) :
    Computable I.stage := by
  have hI : DiagConsAux.CompIngr I := ⟨hadd, hnsmul, hchi, hkp, hcz, hwit, henF, henS⟩
  have := Computable.nat_rec (f := fun n : ℕ => n) (g := fun _ => (([I.zero], []) : State))
    (h := fun (_ : ℕ) (q : ℕ × State) => I.step q.1 q.2) Computable.id (Computable.const _)
    (DiagConsAux.comp_step hI (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd))
  refine this.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    show _ = I.step n (I.stage n)
    rw [← ih]

/-- There are `s` requirements at stage `s`. -/
theorem length_req (s : ℕ) : (I.stage s).2.length = s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    show (I.step s (I.stage s)).2.length = s + 1
    rcases DiagConsAux.step_cases I s (I.stage s) with h | h | ⟨F', k, res, hk, -, h⟩ <;> rw [h]
    · simp [DiagConsAux.refresh_length, ih]
    · simp [DiagConsAux.refresh_length, ih]
    · simp [DiagConsAux.fireAt_length _ _ _ hk, DiagConsAux.refresh_length, ih]

universe u

/-- If the ingredients compute addition, `n • x`, `0` and the equality of `χ` in a copy `eP` of the
pair `(P, χ)`, the lists `frame s` satisfy the frame invariants of §4.3. -/
theorem isFrame_stage {P : Type u} [AddCommGroup P] {r : ℕ} {χ : P →+ (Fin r → QZ)} {eP : ℕ ≃ P}
    (hadd : ∀ m n, eP (I.add m n) = eP m + eP n) (hnsmul : ∀ n x, eP (I.nsmul n x) = n • eP x)
    (hzero : eP I.zero = 0) (hchi : ∀ m n, I.chiEq m n = true ↔ χ (eP m) = χ (eP n)) :
    IsFrame χ eP I.frame := by
  have hc : DiagConsAux.Cp I eP := ⟨hadd, hnsmul, hzero⟩
  have hsub := DiagConsAux.stage_sub hc
  refine ⟨fun s => (hsub s).1, fun s c hc' c' hc'' => ?_, fun s => ?_, fun s i j k hi hj hk e => ?_,
    fun s j hj => ?_⟩
  · have : eP.symm (eP c + eP c') = I.add c c' := by rw [Equiv.symm_apply_eq, hadd]
    rw [this]; exact (hsub s).2.2 _ hc' _ hc''
  · obtain ⟨F', hl, hp, -⟩ := DiagConsAux.frame_step (I := I) s
    show (I.stage s).1.length ≤ (I.stage (s + 1)).1.length
    rw [← hl]; exact hp.length_le
  · obtain ⟨F', hl, hp, hF'⟩ := DiagConsAux.frame_step (I := I) s
    show eP ((I.stage (s + 1)).1.getD i 0) = eP ((I.stage (s + 1)).1.getD j 0) +
        eP ((I.stage (s + 1)).1.getD k 0)
    rw [DiagConsAux.getD_of_prefix hp (hl ▸ hi), DiagConsAux.getD_of_prefix hp (hl ▸ hj),
      DiagConsAux.getD_of_prefix hp (hl ▸ hk)]
    rcases hF' with rfl | ⟨gens, y, hv⟩
    · exact e
    · obtain ⟨-, -, htab, -⟩ := DiagConsAux.validAct_spec I _ _ _ _ hv
      have e' : (I.stage s).1.getD i 0 = I.add ((I.stage s).1.getD j 0)
          ((I.stage s).1.getD k 0) := by
        apply eP.injective; rw [hadd]; exact e
      have := htab i j k hi hj hk e'
      rw [this, hadd]
  · obtain ⟨F', hl, hp, hF'⟩ := DiagConsAux.frame_step (I := I) s
    show χ (eP ((I.stage (s + 1)).1.getD j 0)) = χ (eP ((I.stage s).1.getD j 0))
    rw [DiagConsAux.getD_of_prefix hp (hl ▸ hj)]
    rcases hF' with rfl | ⟨gens, y, hv⟩
    · rfl
    · obtain ⟨-, -, -, hch⟩ := DiagConsAux.validAct_spec I _ _ _ _ hv
      exact (hchi _ _).1 (hch j hj)

/-- The code of `0` is always in `D_s`. -/
theorem zero_mem_frame {P : Type u} [AddCommGroup P] {eP : ℕ ≃ P}
    (hadd : ∀ m n, eP (I.add m n) = eP m + eP n) (hnsmul : ∀ n x, eP (I.nsmul n x) = n • eP x)
    (hzero : eP I.zero = 0) (s : ℕ) : I.zero ∈ I.frame s := by
  induction s with
  | zero => simp [frame, stage]
  | succ s ih =>
    have ih' : I.zero ∈ (I.stage s).1 := ih
    show I.zero ∈ (I.step s (I.stage s)).1
    rcases DiagConsAux.step_cases I s (I.stage s) with h | h | ⟨F', k, res, hk, ho, h⟩ <;> rw [h]
    · exact (DiagConsAux.expand_prefix I _).subset ih'
    · exact ih'
    · refine (DiagConsAux.expand_prefix I _).subset ?_
      rcases DiagConsAux.outcome_spec I _ _ _ _ _ _ ho with h1 | ⟨y, h1⟩
      · rw [h1]; exact ih'
      · exact DiagConsAux.zero_mem_validAct I hadd hzero ih' h1

end Ingr

end DiagCons

end AbelianCC
