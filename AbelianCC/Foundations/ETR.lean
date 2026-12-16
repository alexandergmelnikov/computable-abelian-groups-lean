import AbelianCC.Foundations.HJump
import RecTheBasics.Part5_RelativeCE

/-!
# Effective transfinite recursion on `O`; degree invariance of jumps along notations

General foundations. This file imports only Mathlib,
RecTheBasics and `HJump.lean`; it says nothing about abelian groups and is meant to be reusable.

Contents.
* Case analysis on `O` (`inO_inv`, `inO_of_two_pow`) and the successor property `LtO.two_pow_le`
  (`b <_O a ⇒ 2^b ≤_O a`).
* `etr`: **effective transfinite recursion on `O`** (Ash–Knight, *Computable Structures and the
  Hyperarithmetical Hierarchy*, §5), obtained from Kleene's recursion theorem (Mathlib's
  `Nat.Partrec.Code.fixed_point₂`). Every "uniformly in the notation" argument of the paper (for
  instance the proof of Proposition `prop:bfcat`) is an application of it.
* Uniform codes for the jump: `dom_oeval_iff_jump` (the jump answers halting questions),
  `exists_le_jump_code` (`Y ≤_T Y'` by one fixed code) and `exists_jump_mono_code`
  (`X ≤_T Y ⇒ X' ≤_T Y'`, the new reduction computed primitive recursively from the old one).
* `exists_ltO_test`: below a limit notation `L ∈ O`, the relation `u <_O L` is decidable in `X^(L)`,
  by one fixed code (this uses the shape of `X^(L)`, which records `u <_O L` through the pairs
  `⟨u, v⟩`).
* Degree invariance of jumps along notations: `hjump_mono_uniform` (one index computes, for every
  `a ∈ O`, a reduction of `X^(a)` to `Y^(a)`), `hjump_mono` (`X ≤_T Y ⇒ X^(a) ≤_T Y^(a)`) and
  `hjump_congr`.

Conventions. Oracle programs are RecTheBasics' `oeval Q c` (Mathlib codes in which
`query = rfind' zero` asks the oracle `Q`); `lift` turns an ordinary code into an oracle code with
the same values (`oeval_lift`), and `plug r c` substitutes the program `r` for the oracle
(`oeval_plug`, which needs `r.encodeCode ≠ 0`). A code `c` with `oeval (chi Y) c = chi X` is a
Turing reduction of `X` to `Y` (`recursiveIn_iff_oeval`). `phi i` is the partial computable function
with index `i` (`KleeneO.lean`).
-/

namespace Foundations

open Nat.Partrec CETheory KPComplete

/-! ## Case analysis on `O` -/

/-- Every notation is `1`, a successor notation `2^c` with `c ∈ O`, or a limit notation `3·5^e`
whose fundamental sequence `φ_e` is total and `<_O`-increasing. -/
theorem inO_inv {a : ℕ} (h : InO a) :
    a = 1 ∨ (∃ c, a = 2 ^ c ∧ InO c) ∨
      ∃ (e : ℕ) (f : ℕ → ℕ), a = 3 * 5 ^ e ∧ (∀ n, f n ∈ phi e n) ∧ ∀ n, LtO (f n) (f (n + 1)) := by
  cases h with
  | one => exact Or.inl rfl
  | succ hc => exact Or.inr (Or.inl ⟨_, rfl, hc⟩)
  | lim f hf hm => exact Or.inr (Or.inr ⟨_, f, rfl, hf, hm⟩)

/-- If `2^c ∈ O` and `c ≠ 0` (note `2^0 = 1`), then `c ∈ O`. -/
theorem inO_of_two_pow {c : ℕ} (h : InO (2 ^ c)) (hc : c ≠ 0) : InO c := by
  rcases inO_inv h with h1 | ⟨d, hd, hdO⟩ | ⟨e, f, he, -⟩
  · exfalso
    apply hc
    simpa using h1
  · have : c = d := Nat.pow_right_injective (le_refl 2) hd
    exact this ▸ hdO
  · exfalso
    have h3 : 3 ∣ 2 ^ c := ⟨5 ^ e, he⟩
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
    omega

/-- The successor of a predecessor is at most the notation: `b <_O a ⇒ 2^b ≤_O a`.
Proof: induction on `a` (`ltO_wellFounded`), with `ltO_inv`; at a limit `3·5^e` use
`b ≤_O f n <_O f (n+1)`. -/
theorem LtO.two_pow_le {a b : ℕ} (h : LtO b a) : 2 ^ b = a ∨ LtO (2 ^ b) a := by
  induction a using ltO_wellFounded.induction generalizing b with
  | _ a ih =>
    rcases ltO_inv h with ⟨c, rfl, hc, hb⟩ | ⟨e, f, rfl, hf, hm, n, hb⟩
    · rcases hb with rfl | hb
      · exact Or.inl rfl
      · right
        rcases ih c (LtO.succ hc) hb with h2 | h2
        · rw [h2]; exact LtO.succ hc
        · exact LtO.trans h2 (LtO.succ hc)
    · right
      rcases hb with rfl | hb
      · rcases ih (f (n + 1)) (LtO.lim f hf hm (n + 1)) (hm n) with h2 | h2
        · rw [h2]; exact LtO.lim f hf hm (n + 1)
        · exact LtO.trans h2 (LtO.lim f hf hm (n + 1))
      · rcases ih (f n) (LtO.lim f hf hm n) hb with h2 | h2
        · rw [h2]; exact LtO.lim f hf hm n
        · exact LtO.trans h2 (LtO.lim f hf hm n)

/-! ## Effective transfinite recursion -/

/-- **Effective transfinite recursion on `O`.** Let `G i a` be a partial computable function of
`(i, a)`; think of it as computing the value at the notation `a` with the help of the function `φ_i`
at notations below `a`. Let `P i a v` say that `v` is a correct value at `a` (it may refer to the
index `i`). If, for every index `i` and every `a ∈ O`, correct values of `φ_i` at all `b <_O a` make
`G i a` a correct value at `a`, then some index `i` satisfies `φ_i = G i` and computes a correct
value at every `a ∈ O`.

Proof: Kleene's recursion theorem `Nat.Partrec.Code.fixed_point₂` applied to `fun c => G (encode c)`
gives `i` with `φ_i = G i`; then induction on `a` along `<_O` (`ltO_wellFounded`). -/
theorem etr {P : ℕ → ℕ → ℕ → Prop} {G : ℕ → ℕ →. ℕ} (hG : Partrec₂ G)
    (hstep : ∀ i a, InO a → (∀ b, LtO b a → ∃ v ∈ phi i b, P i b v) → ∃ v ∈ G i a, P i a v) :
    ∃ i, phi i = G i ∧ ∀ a, InO a → ∃ v ∈ phi i a, P i a v := by
  obtain ⟨c, hc⟩ := Code.fixed_point₂ (f := fun c : Code => G (Encodable.encode c))
    (hG.comp (Primrec.encode.comp Primrec.fst).to_comp Computable.snd)
  have hphi : phi (Encodable.encode c) = G (Encodable.encode c) := by
    unfold phi
    rw [← Code.ofNatCode_eq, Denumerable.ofNat_encode, hc]
  refine ⟨Encodable.encode c, hphi, fun a => ?_⟩
  induction a using ltO_wellFounded.induction with
  | _ a ih =>
    intro ha
    obtain ⟨v, hv, hP⟩ := hstep (Encodable.encode c) a ha (fun b hb => ih b hb hb.inO_left)
    exact ⟨v, hphi ▸ hv, hP⟩

/-! ## Uniform codes for the jump -/

/-! ### Combinators for oracle programs -/

/-- Every primitive recursive function is computed by an ordinary code. -/
theorem exists_code_of_primrec {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ c : Code, c.eval = fun n => Part.some (f n) :=
  Code.exists_code.mp (Partrec.nat_iff.mp hf.to_comp.partrec)

/-- `comp query (lift c)`: compute `f x` by the ordinary code `c`, then ask the oracle. -/
theorem oeval_query_lift (Z : ℕ → Bool) {c : Code} {f : ℕ → ℕ}
    (hc : c.eval = fun n => Part.some (f n)) (x : ℕ) :
    oeval (chi Z) (Code.comp query (lift c)) x = Part.some (bitNat (Z (f x))) := by
  rw [oeval_comp, oeval_lift, hc]
  simp [oeval_query, chi]

/-- Post-processing the oracle answer by an ordinary code. -/
theorem oeval_comp_lift (Q : PF) {c : Code} {f : ℕ → ℕ} (hc : c.eval = fun n => Part.some (f n))
    (d : Code) (x y : ℕ) (hd : oeval Q d x = Part.some y) :
    oeval Q (Code.comp (lift c) d) x = Part.some (f y) := by
  rw [oeval_comp, hd, Part.bind_some, oeval_lift, hc]

/-- Asking the oracle at the value of a program. -/
theorem oeval_query_comp (Z : ℕ → Bool) (D : Code) (x y : ℕ) (h : oeval (chi Z) D x = Part.some y) :
    oeval (chi Z) (Code.comp query D) x = Part.some (bitNat (Z y)) := by
  rw [oeval_comp, h, Part.bind_some, oeval_query]
  rfl

/-- The program `⟨a, x⟩` on input `x`. -/
theorem oeval_pair_const_id (Q : PF) (a x : ℕ) :
    oeval Q (Code.pair (Code.const a) Code.id) x = Part.some (Nat.pair a x) := by
  change (oeval Q (Code.const a) x).bind (fun u => (oeval Q Code.id x).bind
    fun v => Part.some (Nat.pair u v)) = _
  rw [oeval_const, oeval_id]
  simp

/-- The jump answers halting questions: the oracle program `c` halts on `x` relative to `Y` iff the
index of the program `c ∘ const x` is in `Y'` (`jump_spec`, `oeval_comp_const`,
`code_roundtrip`). -/
theorem dom_oeval_iff_jump (Y : ℕ → Bool) (c : Code) (x : ℕ) :
    (oeval (chi Y) c x).Dom ↔ jump Y (Encodable.encode (Code.comp c (Code.const x))) = true := by
  rw [jump_spec, code_roundtrip, oeval_comp_const]

/-- `Y ≤_T Y'` by one code that does not depend on `Y` (compare the proof of `le_jump`). -/
theorem exists_le_jump_code :
    ∃ J : Code, J.encodeCode ≠ 0 ∧ ∀ Y : ℕ → Bool, oeval (chi (jump Y)) J = chi Y := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp loop_partrec
  let k : ℕ → ℕ := fun x =>
    Encodable.encode (Code.comp (lift c) (Code.comp query (Code.const x)))
  have hk : Primrec k :=
    Primrec.encode.comp (Code.primrec₂_comp.comp (Primrec.const (lift c))
      (Code.primrec₂_comp.comp (Primrec.const query) Code.primrec_const))
  obtain ⟨kc, hkc⟩ := exists_code_of_primrec hk
  obtain ⟨nc, hnc⟩ := exists_code_of_primrec (f := fun v => 1 - v)
    (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id)
  refine ⟨Code.comp (lift nc) (Code.comp query (lift kc)), by simp [Code.encodeCode], fun Y => ?_⟩
  funext x
  rw [oeval_comp_lift _ hnc _ x _ (oeval_query_lift (jump Y) hkc x)]
  have hspec : jump Y (k x) = true ↔ Y x = false := by
    rw [jump_spec]
    change (oeval (chi Y) (Code.ofNatCode (Encodable.encode
      (Code.comp (lift c) (Code.comp query (Code.const x))))) (k x)).Dom ↔ _
    rw [code_roundtrip, oeval_comp, oeval_comp_const, oeval_query, oeval_lift, hc]
    cases hx : Y x <;> simp [chi, bitNat, loopO, hx]
  cases hx : Y x <;> cases hj : jump Y (k x) <;> simp_all [chi, bitNat]

/-- Uniform monotonicity of the jump: from a reduction `r` of `X` to `Y` one computes, primitive
recursively, a reduction `F r` of `X'` to `Y'` (compare the proof of `jump_mono`: `n ∈ X'` iff the
index of `plug r (ofNatCode n) ∘ const n` is in `Y'`). -/
theorem exists_jump_mono_code :
    ∃ F : Code → Code, Primrec F ∧ ∀ r : Code, r.encodeCode ≠ 0 →
      (F r).encodeCode ≠ 0 ∧ ∀ X Y : ℕ → Bool, oeval (chi Y) r = chi X →
      oeval (chi (jump Y)) (F r) = chi (jump X) := by
  let gz : ℕ → ℕ := fun z => Encodable.encode (Code.comp
    (plug (Code.ofNatCode (Nat.unpair z).1) (Code.ofNatCode (Nat.unpair z).2))
    (Code.const (Nat.unpair z).2))
  have hgz : Primrec gz := by
    have h1 : Primrec (fun z : ℕ => Code.ofNatCode (Nat.unpair z).1) :=
      primrec_ofNatCode.comp (Primrec.fst.comp Primrec.unpair)
    have h2 : Primrec (fun z : ℕ => Code.ofNatCode (Nat.unpair z).2) :=
      primrec_ofNatCode.comp (Primrec.snd.comp Primrec.unpair)
    exact Primrec.encode.comp (Code.primrec₂_comp.comp (primrec_plug.comp (h1.pair h2))
      (Code.primrec_const.comp (Primrec.snd.comp Primrec.unpair)))
  obtain ⟨gc, hgc⟩ := exists_code_of_primrec hgz
  let F : Code → Code := fun r =>
    Code.comp query (Code.comp (lift gc) (Code.pair (Code.const (Encodable.encode r)) Code.id))
  refine ⟨F, ?_, fun r hr => ⟨by simp [F, Code.encodeCode], fun X Y hrv => ?_⟩⟩
  · exact Code.primrec₂_comp.comp (Primrec.const query)
      (Code.primrec₂_comp.comp (Primrec.const (lift gc))
        (Code.primrec₂_pair.comp (Code.primrec_const.comp Primrec.encode)
          (Primrec.const Code.id)))
  funext n
  rw [oeval_query_comp _ _ n _ (oeval_comp_lift _ hgc _ n _ (oeval_pair_const_id _ _ n))]
  have hgz_eq : gz (Nat.pair (Encodable.encode r) n) =
      Encodable.encode (Code.comp (plug r (Code.ofNatCode n)) (Code.const n)) := by
    simp only [gz, Nat.unpair_pair, code_roundtrip]
  rw [hgz_eq]
  have hspec : jump Y (Encodable.encode (Code.comp (plug r (Code.ofNatCode n)) (Code.const n))) =
      jump X n := by
    apply Bool.eq_iff_iff.mpr
    rw [jump_spec, jump_spec]
    rw [code_roundtrip, oeval_comp_const, oeval_plug _ hr, hrv]
  rw [hspec]
  rfl

/-! ## Deciding `<_O` below a limit notation -/

/-- The program `⟨x, B x⟩`. -/
theorem oeval_pair_id (Q : PF) (B : Code) (x b : ℕ) (h : oeval Q B x = Part.some b) :
    oeval Q (Code.pair Code.id B) x = Part.some (Nat.pair x b) := by
  change (oeval Q Code.id x).bind (fun u => (oeval Q B x).bind
    fun v => Part.some (Nat.pair u v)) = _
  rw [oeval_id, h]
  simp

/-- The index of a program that halts on every input, for every oracle: it lies in `Z'` for every
`Z`. -/
def haltAllIdx : ℕ := Encodable.encode Code.zero

theorem jump_haltAllIdx (Z : ℕ → Bool) : jump Z haltAllIdx = true := by
  rw [jump_spec]
  simp [haltAllIdx, code_roundtrip, oeval]

/-- The oracle question used to test `u <_O L`: `⟨u, k⟩` for `u` even, `⟨u, ⟨2, k⟩⟩` for `u` odd. -/
def ltOQuery (u : ℕ) : ℕ :=
  Nat.pair u (if u % 2 = 0 then haltAllIdx else Nat.pair 2 haltAllIdx)

theorem primrec_ltOQuery : Primrec ltOQuery := by
  have h2 : PrimrecPred (fun u : ℕ => u % 2 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)
  exact Primrec₂.natPair.comp Primrec.id
    (Primrec.ite h2 (Primrec.const _)
      (Primrec₂.natPair.comp (Primrec.const 2) (Primrec.const haltAllIdx)))

/-- Post-processing of the answer in the test: `1` for `u = 1`, otherwise the oracle's answer. -/
def ltOPost (z : ℕ) : ℕ := if (Nat.unpair z).1 = 1 then 1 else (Nat.unpair z).2

theorem primrec_ltOPost : Primrec ltOPost := by
  exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 1))
    (Primrec.const 1) (Primrec.snd.comp Primrec.unpair)

theorem ltOQuery_spec (X : ℕ → Bool) {e u : ℕ} (hL : InO (3 * 5 ^ e)) (hu : u ≠ 1) :
    hjump X (3 * 5 ^ e) (ltOQuery u) = true ↔ LtO u (3 * 5 ^ e) := by
  rw [hjump_lim X hL]
  simp only [ltOQuery, Nat.unpair_pair]
  constructor
  · exact fun h => h.1
  · intro hlt
    refine ⟨hlt, ?_⟩
    rcases inO_inv hlt.inO_left with h1 | ⟨c, rfl, hc⟩ | ⟨d, f, rfl, hf, hm⟩
    · exact absurd h1 hu
    · have hc0 : c ≠ 0 := by
        rintro rfl
        exact hu rfl
      have : 2 ^ c % 2 = 0 := by
        obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc0
        rw [pow_succ]
        simp
      simp only [this, ↓reduceIte]
      rw [hjump_succ X hc]
      exact jump_haltAllIdx _
    · have hodd : ¬ (3 * 5 ^ d) % 2 = 0 := by
        have : Odd (3 * 5 ^ d) := Odd.mul (by decide) (Odd.pow (by decide))
        have := Nat.odd_iff.mp this
        omega
      simp only [hodd, ↓reduceIte]
      have hu' : InO (3 * 5 ^ d) := hlt.inO_left
      rw [hjump_lim X hu']
      simp only [Nat.unpair_pair]
      have hne : (3 * 5 ^ d : ℕ) ≠ 1 := hu
      refine ⟨?_, ?_⟩
      · have h1 := one_ltO hu' hne
        rcases LtO.two_pow_le h1 with h2 | h2
        · exfalso
          have : 0 < 5 ^ d := by positivity
          have h2' : (2 : ℕ) = 3 * 5 ^ d := by simpa using h2
          omega
        · simpa using h2
      · have := hjump_succ X (InO.one) 
        rw [hjump_one] at this
        have h22 : hjump X 2 = jump X := by simpa using this
        rw [h22]
        exact jump_haltAllIdx _

open Classical in
/-- Below a limit notation `L = 3·5^e ∈ O`, the relation `u <_O L` is decidable in `X^(L)` by one
fixed code `T` (independent of `X`, `e` and `u`). Sketch: `1 <_O L` always (`one_ltO`); for
`u = 2^c ≠ 1` ask whether `⟨u, k⟩ ∈ X^(L)`, where `k` is the index of a program that halts on every
input and for every oracle (so `k ∈ Z'` for every `Z`, and `X^(u) = (X^(c))'` when `c ∈ O`); for
`u = 3·5^d` ask whether `⟨u, ⟨2, k⟩⟩ ∈ X^(L)` (as `2 = 2^1 <_O u` and `k ∈ X^(2) = X'`); any other
`u` is not in `O`, so not `<_O L` (`LtO.inO_left`). Uses `hjump_lim`, `hjump_succ`,
`LtO.two_pow_le`. -/
theorem exists_ltO_test :
    ∃ T : Code, ∀ (X : ℕ → Bool) (e u : ℕ), InO (3 * 5 ^ e) →
      oeval (chi (hjump X (3 * 5 ^ e))) T u = Part.some (if LtO u (3 * 5 ^ e) then 1 else 0) := by
  obtain ⟨qc, hqc⟩ := exists_code_of_primrec primrec_ltOQuery
  obtain ⟨pc, hpc⟩ := exists_code_of_primrec primrec_ltOPost
  refine ⟨Code.comp (lift pc) (Code.pair Code.id (Code.comp query (lift qc))), fun X e u hL => ?_⟩
  rw [oeval_comp_lift _ hpc _ u _ (oeval_pair_id _ _ u _ (oeval_query_lift _ hqc u))]
  congr 1
  by_cases hu : u = 1
  · subst hu
    have : LtO 1 (3 * 5 ^ e) := by
      apply one_ltO hL
      have : 0 < 5 ^ e := by positivity
      omega
    simp [ltOPost, this]
  · have hspec := ltOQuery_spec X hL hu
    by_cases hlt : LtO u (3 * 5 ^ e)
    · have := hspec.mpr hlt
      simp [ltOPost, hu, hlt, this, bitNat]
    · have : hjump X (3 * 5 ^ e) (ltOQuery u) ≠ true := fun h => hlt (hspec.mp h)
      simp [ltOPost, hu, hlt, bitNat, Bool.eq_false_iff.mpr this]

/-! ## Degree invariance of jumps along notations -/

/-! ### Auxiliary codes for `hjump_mono_uniform` -/

/-- Partial function that halts (with `0`) iff its input is `1`. -/
def haltOne (v : ℕ) : Option ℕ := if v = 1 then some 0 else none

theorem exists_haltOne_code : ∃ c : Code, c.eval = fun v => (haltOne v : Part ℕ) := by
  have h : Computable haltOne := by
    have ht : Primrec (fun v : ℕ => decide (v = 1)) :=
      (Primrec.eq.comp Primrec.id (Primrec.const 1)).decide
    apply Computable.of_eq
      (Primrec.cond ht (Primrec.const (some 0)) (Primrec.const none)).to_comp
    intro v
    simp [haltOne]
  exact Code.exists_code.mp (Partrec.nat_iff.mp (Computable.ofOption h))

/-- An ordinary code for `haltOne`. -/
noncomputable def haltOneCode : Code := exists_haltOne_code.choose

theorem haltOneCode_eval : haltOneCode.eval = fun v => (haltOne v : Part ℕ) :=
  exists_haltOne_code.choose_spec

theorem exists_univ_code : ∃ c : Code,
    c.eval = fun z => (Code.ofNatCode (Nat.unpair z).1).eval (Nat.unpair z).2 := by
  have hpart : Partrec (fun z : ℕ =>
      (Code.ofNatCode (Nat.unpair z).1).eval (Nat.unpair z).2) :=
    Code.eval_part.comp (primrec_ofNatCode.to_comp.comp
      (Primrec.fst.comp Primrec.unpair).to_comp) (Primrec.snd.comp Primrec.unpair).to_comp
  exact Code.exists_code.mp (Partrec.nat_iff.mp hpart)

/-- An ordinary universal code: `univCode ⟨i, x⟩ = φ_i(x)`. -/
noncomputable def univCode : Code := exists_univ_code.choose

theorem univCode_eval (i x : ℕ) : univCode.eval (Nat.pair i x) = phi i x := by
  have := congrFun exists_univ_code.choose_spec (Nat.pair i x)
  simp only [Nat.unpair_pair] at this
  exact this

/-- A code that halts on `x` iff the program `c` outputs `1` on `v` (for the oracle in use). -/
theorem dom_haltIfOne (Q : PF) (c : Code) (v x : ℕ) :
    (oeval Q (Code.comp (Code.comp (lift haltOneCode) c) (Code.const v)) x).Dom ↔
      1 ∈ oeval Q c v := by
  rw [oeval_comp_const, oeval_comp, oeval_lift, haltOneCode_eval, Part.dom_iff_mem]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz, hy⟩ := Part.mem_bind_iff.mp hy
    by_cases h : z = 1
    · exact h ▸ hz
    · simp [haltOne, h] at hy
  · intro h
    exact ⟨0, Part.mem_bind_iff.mpr ⟨1, h, by simp [haltOne]⟩⟩

/-- Conditional: `ifOne t b` returns `0` if `t` returns `0`, and runs `b` (only then) if `t` returns
`1`. -/
def ifOne (t b : Code) : Code :=
  Code.comp (Code.prec Code.zero (Code.comp b Code.left)) (Code.pair Code.id t)

theorem oeval_ifOne_zero (Q : PF) (t b : Code) (z : ℕ) (ht : oeval Q t z = Part.some 0) :
    oeval Q (ifOne t b) z = Part.some 0 := by
  rw [ifOne, oeval_comp, oeval_pair_id Q t z 0 ht, Part.bind_some, oeval_prec]
  simp [pprec, oeval]

theorem oeval_ifOne_one (Q : PF) (t b : Code) (z : ℕ) (ht : oeval Q t z = Part.some 1) :
    oeval Q (ifOne t b) z = oeval Q b z := by
  rw [ifOne, oeval_comp, oeval_pair_id Q t z 1 ht, Part.bind_some, oeval_prec]
  simp [pprec, oeval]


/-- The oracle question asked in the limit case: given `⟨z, ρ⟩` with `z = ⟨u, v⟩`, ask `⟨2^u, k⟩`
where `k` is the index of "run `ρ` on `v` and halt iff the answer is `1`". -/
noncomputable def limQuery (w : ℕ) : ℕ :=
  Nat.pair (2 ^ (Nat.unpair (Nat.unpair w).1).1)
    (Encodable.encode (Code.comp (Code.comp (lift haltOneCode) (Code.ofNatCode (Nat.unpair w).2))
      (Code.const (Nat.unpair (Nat.unpair w).1).2)))

theorem primrec_limQuery : Primrec limQuery := by
  have hz : Primrec (fun w : ℕ => Nat.unpair (Nat.unpair w).1) :=
    Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)
  have hpow : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact Primrec₂.natPair.comp
    (hpow.comp (Primrec.const 2) (Primrec.fst.comp hz))
    (Primrec.encode.comp (Code.primrec₂_comp.comp
      (Code.primrec₂_comp.comp (Primrec.const _)
        (primrec_ofNatCode.comp (Primrec.snd.comp Primrec.unpair)))
      (Code.primrec_const.comp (Primrec.snd.comp hz))))

/-- The oracle code of `exists_ltO_test`, fixed once and for all. -/
noncomputable def ltOTestCode : Code := exists_ltO_test.choose

open Classical in
theorem ltOTestCode_spec : ∀ (X : ℕ → Bool) (e u : ℕ), InO (3 * 5 ^ e) →
    oeval (chi (hjump X (3 * 5 ^ e))) ltOTestCode u =
      Part.some (if LtO u (3 * 5 ^ e) then 1 else 0) :=
  exists_ltO_test.choose_spec

/-- An ordinary code for `limQuery`. -/
noncomputable def limQueryCode : Code := (exists_code_of_primrec primrec_limQuery).choose

theorem limQueryCode_eval : limQueryCode.eval = fun n => Part.some (limQuery n) :=
  (exists_code_of_primrec primrec_limQuery).choose_spec

/-- The code `limCode i` used at limit notations: on `⟨u, v⟩` it asks `u <_O a` with `ltOTestCode`
and, only if the answer is yes, computes `ρ = φ_i(u)` and asks the oracle `⟨2^u, k⟩`. -/
noncomputable def limCode (i : ℕ) : Code :=
  ifOne (Code.comp ltOTestCode Code.left)
    (Code.comp (Code.comp query (lift limQueryCode))
      (Code.pair Code.id (Code.comp (lift univCode) (Code.pair (Code.const i) Code.left))))

theorem primrec_limCode : Primrec limCode := by
  unfold limCode ifOne
  have hD : Primrec (fun i : ℕ => Code.comp (lift univCode) (Code.pair (Code.const i) Code.left)) :=
    Code.primrec₂_comp.comp (Primrec.const _)
      (Code.primrec₂_pair.comp Code.primrec_const (Primrec.const _))
  have hB : Primrec (fun i : ℕ => Code.comp (Code.comp query
      (lift limQueryCode))
      (Code.pair Code.id (Code.comp (lift univCode) (Code.pair (Code.const i) Code.left)))) :=
    Code.primrec₂_comp.comp (Primrec.const _) (Code.primrec₂_pair.comp (Primrec.const _) hD)
  exact Code.primrec₂_comp.comp
    (Code.primrec₂_prec.comp (Primrec.const _) (Code.primrec₂_comp.comp hB (Primrec.const _)))
    (Primrec.const _)

theorem limCode_encode_ne (i : ℕ) : (limCode i).encodeCode ≠ 0 := by
  simp [limCode, ifOne, Code.encodeCode]

/-- The program `⟨i, left x⟩`. -/
theorem oeval_pair_const_left (Q : PF) (i x : ℕ) :
    oeval Q (Code.pair (Code.const i) Code.left) x = Part.some (Nat.pair i (Nat.unpair x).1) := by
  change (oeval Q (Code.const i) x).bind (fun u => (oeval Q Code.left x).bind
    fun v => Part.some (Nat.pair u v)) = _
  rw [oeval_const]
  simp [oeval]

/-- The core of the limit case: for `u <_O a` the question `⟨2^u, k⟩` to `Y^(a)` is answered as the
reduction `ρ` of `X^(u)` to `Y^(u)` answers `v`. -/
theorem limQuery_iff {e : ℕ} (hL : InO (3 * 5 ^ e)) (X Y : ℕ → Bool) {u v ρ : ℕ}
    (hu : LtO u (3 * 5 ^ e))
    (hρ : oeval (chi (hjump Y u)) (Code.ofNatCode ρ) = chi (hjump X u)) :
    hjump Y (3 * 5 ^ e) (Nat.pair (2 ^ u) (Encodable.encode (Code.comp
        (Code.comp (lift haltOneCode) (Code.ofNatCode ρ)) (Code.const v)))) = true ↔
      hjump X u v = true := by
  rw [hjump_lim Y hL]
  simp only [Nat.unpair_pair]
  have hlt : LtO (2 ^ u) (3 * 5 ^ e) := by
    rcases LtO.two_pow_le hu with h | h
    · exfalso
      have h3 : 3 ∣ 2 ^ u := ⟨5 ^ e, h⟩
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
      omega
    · exact h
  rw [hjump_succ Y hu.inO_left, jump_spec, code_roundtrip, dom_haltIfOne, hρ]
  simp only [hlt, true_and]
  simp [chi, bitNat]

theorem limCode_spec {i e : ℕ} (hL : InO (3 * 5 ^ e)) (X Y : ℕ → Bool)
    (IH : ∀ b, LtO b (3 * 5 ^ e) → ∃ ρ ∈ phi i b,
      oeval (chi (hjump Y b)) (Code.ofNatCode ρ) = chi (hjump X b)) :
    oeval (chi (hjump Y (3 * 5 ^ e))) (limCode i) = chi (hjump X (3 * 5 ^ e)) := by
  funext z
  have hTest := ltOTestCode_spec Y e (Nat.unpair z).1 hL
  have hX := hjump_lim X hL z
  have ht : oeval (chi (hjump Y (3 * 5 ^ e))) (Code.comp ltOTestCode Code.left) z =
      oeval (chi (hjump Y (3 * 5 ^ e))) ltOTestCode (Nat.unpair z).1 := by
    rw [oeval_comp]
    change (Part.some (Nat.unpair z).1).bind _ = _
    rw [Part.bind_some]
  unfold limCode
  by_cases hlt : LtO (Nat.unpair z).1 (3 * 5 ^ e)
  · simp only [hlt, ↓reduceIte] at hTest
    rw [oeval_ifOne_one _ _ _ _ (ht.trans hTest)]
    obtain ⟨ρ, hρ, hρe⟩ := IH _ hlt
    have hD : oeval (chi (hjump Y (3 * 5 ^ e)))
        (Code.comp (lift univCode) (Code.pair (Code.const i) Code.left)) z = Part.some ρ := by
      rw [oeval_comp, oeval_pair_const_left, Part.bind_some, oeval_lift, univCode_eval]
      exact Part.eq_some_iff.mpr hρ
    rw [oeval_comp, oeval_pair_id _ _ z ρ hD, Part.bind_some,
      oeval_query_lift _ limQueryCode_eval]
    have hq : limQuery (Nat.pair z ρ) = Nat.pair (2 ^ (Nat.unpair z).1) (Encodable.encode
        (Code.comp (Code.comp (lift haltOneCode) (Code.ofNatCode ρ))
          (Code.const (Nat.unpair z).2))) := by
      simp [limQuery]
    rw [hq]
    have key := limQuery_iff hL X Y (v := (Nat.unpair z).2) hlt hρe
    have : hjump Y (3 * 5 ^ e) (Nat.pair (2 ^ (Nat.unpair z).1) (Encodable.encode
        (Code.comp (Code.comp (lift haltOneCode) (Code.ofNatCode ρ))
          (Code.const (Nat.unpair z).2)))) = hjump X (3 * 5 ^ e) z := by
      apply Bool.eq_iff_iff.mpr
      rw [key, hX]
      simp [hlt]
    rw [this]
    rfl
  · simp only [hlt, ↓reduceIte] at hTest
    rw [oeval_ifOne_zero _ _ _ _ (ht.trans hTest)]
    have : hjump X (3 * 5 ^ e) z = false := by
      rw [Bool.eq_false_iff]
      intro h
      exact hlt (hX.mp h).1
    simp [chi, bitNat, this]

/-- Primitive recursive decoding of `a = 2^c`: `dec2 (2^c) = c`. -/
def dec2 (a : ℕ) : ℕ := Nat.findGreatest (fun c => 2 ^ c ≤ a) a

/-- Primitive recursive decoding of `a = 3·5^e`: `dec5 (3·5^e) = e`. -/
def dec5 (a : ℕ) : ℕ := Nat.findGreatest (fun e => 3 * 5 ^ e ≤ a) a

theorem dec2_two_pow (c : ℕ) : dec2 (2 ^ c) = c := by
  unfold dec2
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(Nat.lt_two_pow_self).le, fun _ => le_rfl, fun n hn _ => ?_⟩
  exact not_le.mpr (Nat.pow_lt_pow_right (by norm_num) hn)

theorem dec5_form (e : ℕ) : dec5 (3 * 5 ^ e) = e := by
  unfold dec5
  rw [Nat.findGreatest_eq_iff]
  have h1 : e < 5 ^ e := Nat.lt_pow_self (by norm_num)
  refine ⟨by omega, fun _ => le_rfl, fun n hn _ => ?_⟩
  have := Nat.pow_lt_pow_right (by norm_num : 1 < 5) hn
  omega

theorem primrec_dec2 : Primrec dec2 := by
  have hpow : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact Primrec.nat_findGreatest Primrec.id
    (Primrec.nat_le.comp (hpow.comp (Primrec.const 2) Primrec.snd) Primrec.fst)

theorem primrec_dec5 : Primrec dec5 := by
  have hpow : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact Primrec.nat_findGreatest Primrec.id
    (Primrec.nat_le.comp (Primrec.nat_mul.comp (Primrec.const 3)
      (hpow.comp (Primrec.const 5) Primrec.snd)) Primrec.fst)

/-- The partial computable function `G` of the effective transfinite recursion in
`hjump_mono_uniform`. -/
noncomputable def stepFn (r : Code) (F : Code → Code) (i a : ℕ) : Part ℕ :=
  if a = 1 then Part.some (Encodable.encode r)
  else if 2 ^ dec2 a = a then
    (phi i (dec2 a)).map (fun d => Encodable.encode (F (Code.ofNatCode d)))
  else if 3 * 5 ^ dec5 a = a then Part.some (Encodable.encode (limCode i))
  else Part.none

theorem partrec_stepFn (r : Code) {F : Code → Code} (hF : Primrec F) :
    Partrec₂ (stepFn r F) := by
  have hpow : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have h1 : Computable (fun p : ℕ × ℕ => decide (p.2 = 1)) :=
    (Primrec.eq.comp Primrec.snd (Primrec.const 1)).decide.to_comp
  have h2 : Computable (fun p : ℕ × ℕ => decide (2 ^ dec2 p.2 = p.2)) :=
    (Primrec.eq.comp (hpow.comp (Primrec.const 2) (primrec_dec2.comp Primrec.snd))
      Primrec.snd).decide.to_comp
  have h3 : Computable (fun p : ℕ × ℕ => decide (3 * 5 ^ dec5 p.2 = p.2)) :=
    (Primrec.eq.comp (Primrec.nat_mul.comp (Primrec.const 3)
      (hpow.comp (Primrec.const 5) (primrec_dec5.comp Primrec.snd))) Primrec.snd).decide.to_comp
  have hphi : Partrec (fun p : ℕ × ℕ => phi p.1 (dec2 p.2)) :=
    Code.eval_part.comp (primrec_ofNatCode.comp Primrec.fst).to_comp
      (primrec_dec2.comp Primrec.snd).to_comp
  have hmap : Partrec (fun p : ℕ × ℕ =>
      (phi p.1 (dec2 p.2)).map (fun d => Encodable.encode (F (Code.ofNatCode d)))) :=
    Partrec.map hphi
        (Primrec.encode.comp (hF.comp (primrec_ofNatCode.comp Primrec.snd))).to_comp.to₂
  have hlim : Computable (fun p : ℕ × ℕ => Encodable.encode (limCode p.1)) :=
    (Primrec.encode.comp (primrec_limCode.comp Primrec.fst)).to_comp
  have := Partrec.cond h1 (Partrec.const' (Part.some (Encodable.encode r)))
    (Partrec.cond h2 hmap (Partrec.cond h3 hlim.partrec Partrec.none))
  refine this.of_eq fun p => ?_
  simp only [stepFn, Bool.cond_decide]
  rfl

/-- **Uniform degree monotonicity.** Let `r` be a reduction of `X` to `Y`. One index `i` (depending
only on `r`) computes, for every `a ∈ O`, a reduction `φ_i(a)` of `X^(a)` to `Y^(a)`.

Proof by `etr`, with `G i a` defined by cases on the form of `a`:
* `a = 1`: the code `r`;
* `a = 2^c`: `F (φ_i c)` with `F` from `exists_jump_mono_code`;
* `a = 3·5^e`: a code that, on `⟨u, v⟩`, first decides `u <_O a` with `exists_ltO_test` (answer `0`
  if not); if `u <_O a`, it computes the reduction `ρ = φ_i(u)` (ordinary computation, via `lift`)
  and asks the oracle `Y^(a)` whether `⟨2^u, k⟩ ∈ Y^(a)`, where `k` is the index of the program "run
  `ρ` on `v` and halt iff the answer is `1`": indeed `2^u <_O a` (`LtO.two_pow_le`),
  `Y^(2^u) = (Y^(u))'` (`hjump_succ`), and `ρ` is total with values in `{0, 1}`. No universal oracle
  machine is needed: the jump runs `ρ`.
The value at `u` must be computed only after the test succeeded (a conditional, e.g. with
`Code.prec`), since `φ_i(u)` may diverge when `u` is not `<_O a`. -/
theorem hjump_mono_uniform (r : Code) (hr : r.encodeCode ≠ 0) :
    ∃ i : ℕ, ∀ X Y : ℕ → Bool, oeval (chi Y) r = chi X → ∀ a, InO a →
      ∃ c ∈ phi i a, (Code.ofNatCode c).encodeCode ≠ 0 ∧
        oeval (chi (hjump Y a)) (Code.ofNatCode c) = chi (hjump X a) := by
  obtain ⟨F, hFp, hF⟩ := exists_jump_mono_code
  have hstep : ∀ i a, InO a →
      (∀ b, LtO b a → ∃ v ∈ phi i b, (Code.ofNatCode v).encodeCode ≠ 0 ∧
        ∀ X Y : ℕ → Bool, oeval (chi Y) r = chi X →
          oeval (chi (hjump Y b)) (Code.ofNatCode v) = chi (hjump X b)) →
      ∃ v ∈ stepFn r F i a, (Code.ofNatCode v).encodeCode ≠ 0 ∧
        ∀ X Y : ℕ → Bool, oeval (chi Y) r = chi X →
          oeval (chi (hjump Y a)) (Code.ofNatCode v) = chi (hjump X a) := by
    intro i a ha IH
    by_cases ha1 : a = 1
    · subst ha1
      refine ⟨Encodable.encode r, ?_, ?_, ?_⟩
      · simp [stepFn]
      · rwa [code_roundtrip]
      · intro X Y hXY
        rw [code_roundtrip, hjump_one, hjump_one]
        exact hXY
    rcases inO_inv ha with h | ⟨c, rfl, hc⟩ | ⟨e, f, rfl, hf, hm⟩
    · exact absurd h ha1
    · obtain ⟨v, hv, hv0, hvX⟩ := IH c (LtO.succ hc)
      have hc0 : c ≠ 0 := by
        rintro rfl
        exact ha1 rfl
      obtain ⟨hF0, hF1⟩ := hF (Code.ofNatCode v) hv0
      refine ⟨Encodable.encode (F (Code.ofNatCode v)), ?_, ?_, ?_⟩
      · simp only [stepFn, ha1, ↓reduceIte, dec2_two_pow]
        exact Part.mem_map_iff _ |>.mpr ⟨v, hv, rfl⟩
      · rwa [code_roundtrip]
      · intro X Y hXY
        rw [code_roundtrip, hjump_succ X hc, hjump_succ Y hc]
        exact hF1 _ _ (hvX X Y hXY)
    · have h2 : 2 ^ dec2 (3 * 5 ^ e) ≠ 3 * 5 ^ e := by
        intro h
        have h3 : 3 ∣ 2 ^ dec2 (3 * 5 ^ e) := ⟨5 ^ e, h⟩
        have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
        omega
      refine ⟨Encodable.encode (limCode i), ?_, ?_, ?_⟩
      · simp [stepFn, ha1, h2, dec5_form]
      · rw [code_roundtrip]
        exact limCode_encode_ne i
      · intro X Y hXY
        rw [code_roundtrip]
        refine limCode_spec ha X Y fun b hb => ?_
        obtain ⟨v, hv, -, hvX⟩ := IH b hb
        exact ⟨v, hv, hvX X Y hXY⟩
  obtain ⟨i, -, hi⟩ := etr (P := fun _ a v => (Code.ofNatCode v).encodeCode ≠ 0 ∧
      ∀ X Y : ℕ → Bool, oeval (chi Y) r = chi X →
        oeval (chi (hjump Y a)) (Code.ofNatCode v) = chi (hjump X a))
    (partrec_stepFn r hFp) hstep
  refine ⟨i, fun X Y hXY a ha => ?_⟩
  obtain ⟨v, hv, h1, h2⟩ := hi a ha
  exact ⟨v, hv, h1, h2 X Y hXY⟩

/-- **Degree monotonicity of jumps along notations**: `X ≤_T Y ⇒ X^(a) ≤_T Y^(a)` for every
`a ∈ O`. -/
theorem hjump_mono {X Y : ℕ → Bool} (h : TuringReducible (chi X) (chi Y)) {a : ℕ} (ha : InO a) :
    TuringReducible (chi (hjump X a)) (chi (hjump Y a)) := by
  obtain ⟨r0, hr0⟩ := (recursiveIn_iff_oeval _ _).mp (RecursiveIn.iff_nat.mp h)
  have hr : (Code.comp Code.id r0).encodeCode ≠ 0 := mu_not_query r0
  have hrv : oeval (chi Y) (Code.comp Code.id r0) = chi X := (oeval_comp_id _ _).trans hr0
  obtain ⟨i, hi⟩ := hjump_mono_uniform _ hr
  obtain ⟨c, -, -, hc⟩ := hi X Y hrv a ha
  exact RecursiveIn.iff_nat.mpr ((recursiveIn_iff_oeval _ _).mpr ⟨_, hc⟩)

/-- **Degree invariance of jumps along notations**: `X ≡_T Y ⇒ X^(a) ≡_T Y^(a)` for every
`a ∈ O`. -/
theorem hjump_congr {X Y : ℕ → Bool} (h : TuringEquivalent (chi X) (chi Y)) {a : ℕ} (ha : InO a) :
    TuringEquivalent (chi (hjump X a)) (chi (hjump Y a)) := by
  exact ⟨hjump_mono h.1 ha, hjump_mono h.2 ha⟩

end Foundations
