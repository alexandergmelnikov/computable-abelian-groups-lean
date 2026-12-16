import AbelianCC.Foundations.ETR

/-!
# Ordinals of notations; a notation for `2·δ+1`

General foundations. This file imports only Mathlib,
RecTheBasics and `ETR.lean`; it says nothing about abelian groups.

Contents.
* `ordO a`, the ordinal `|a|` denoted by a notation `a ∈ O`: the rank of `a` in the well-founded
  relation `<_O` (Mathlib's `WellFounded.rank`). Its equations: `|1| = 0`, `|2^a| = |a| + 1`,
  `|3·5^e| = sup_n |φ_e(n)|` (a limit ordinal); `b <_O a ⇒ |b| < |a|`; every ordinal below `|a|` is
  `|b|` for some `b <_O a`; `|n| = n` on the notations of the natural numbers.
* `exists_notation_two_mul_add_one`: by effective transfinite recursion (`etr`), one index `t`
  computes, for every `a ∈ O`, a notation `t(a) ∈ O` with `|t(a)| = 2·|a| + 1`, monotone along
  `<_O`, and of a fixed shape:
  `t(1) = 2`, `t(2^c) = 2^(2^(t c))`, and `t(3·5^e) = 2^(3·5^e')` where `φ_{e'}(n) = t(φ_e(n))`. The
  shape is what the proof of `prop:bfcat` uses: `X^(t(a))` is literally two jumps above
  `X^(t(c))` at a successor `a = 2^c`, and at a limit it is the jump of the `H`-set whose lower
  levels are the `X^(t(φ_e(n)))`.
* `exists_notation_add_omega`: from a notation for `β`, a notation for `β + ω` above it (for
  `γ = β + ω + 1` in `thm:bounded-length` and `cor:bounded-length`).
-/

namespace Foundations

open Nat.Partrec CETheory KPComplete

/-- `ordO a`: the ordinal `|a|` denoted by the notation `a`, i.e. the rank of `a` in `<_O`. It is
`0` for `a ∉ O` (such `a` have no `<_O`-predecessors). -/
noncomputable def ordO (a : ℕ) : Ordinal.{0} :=
  @WellFounded.rank ℕ LtO ltO_wellFounded a

/-- The defining equation of the rank: `|a| = sup_{b <_O a} (|b| + 1)`. -/
theorem ordO_eq (a : ℕ) : ordO a = ⨆ b : {b // LtO b a}, Order.succ (ordO b.1) :=
  @WellFounded.rank_eq ℕ LtO ltO_wellFounded a

/-- `δ < |a|` iff `δ ≤ |b|` for some `b <_O a`. -/
theorem lt_ordO_iff {a : ℕ} {δ : Ordinal.{0}} : δ < ordO a ↔ ∃ b, LtO b a ∧ δ ≤ ordO b := by
  rw [ordO_eq, Ordinal.lt_iSup_iff]
  constructor
  · rintro ⟨⟨b, hb⟩, h⟩
    exact ⟨b, hb, Order.lt_succ_iff.mp h⟩
  · rintro ⟨b, hb, h⟩
    exact ⟨⟨b, hb⟩, Order.lt_succ_iff.mpr h⟩

theorem ordO_lt_of_ltO {a b : ℕ} (h : LtO b a) : ordO b < ordO a :=
  WellFounded.rank_lt_of_rel (r := LtO) (hwf := ltO_wellFounded) h

theorem ordO_one : ordO 1 = 0 := by
  rw [ordO_eq]
  have : IsEmpty {b // LtO b 1} := ⟨fun b => not_ltO_one _ b.2⟩
  simp

theorem ordO_two_pow {a : ℕ} (ha : InO a) : ordO (2 ^ a) = ordO a + 1 := by
  apply le_antisymm
  · rw [ordO_eq]
    refine Ordinal.iSup_le fun ⟨b, hb⟩ => ?_
    rw [← Order.succ_eq_add_one]
    refine Order.succ_le_succ ?_
    rcases (ltO_two_pow_iff ha).1 hb with rfl | hb
    · exact le_rfl
    · exact (ordO_lt_of_ltO hb).le
  · rw [← Order.succ_eq_add_one]
    exact Order.succ_le_of_lt (ordO_lt_of_ltO (LtO.succ ha))

/-- At a limit notation, `|3·5^e| = sup_n |φ_e(n)|`. -/
theorem ordO_lim {e : ℕ} (f : ℕ → ℕ) (hf : ∀ n, f n ∈ phi e n)
    (hmono : ∀ n, LtO (f n) (f (n + 1))) : ordO (3 * 5 ^ e) = ⨆ n, ordO (f n) := by
  apply le_antisymm
  · refine le_of_forall_lt fun δ hδ => ?_
    obtain ⟨b, hb, hδb⟩ := lt_ordO_iff.1 hδ
    obtain ⟨n, hn⟩ := (ltO_lim_iff f hf hmono).1 hb
    exact lt_of_le_of_lt hδb
      ((ordO_lt_of_ltO hn).trans_le (Ordinal.le_iSup (fun n => ordO (f n)) n))
  · exact Ordinal.iSup_le fun n => (ordO_lt_of_ltO (LtO.lim f hf hmono n)).le

/-- If `3·5^e ∈ O`, then `φ_e` has a total, `<_O`-increasing choice of values. -/
theorem inO_lim_inv {e : ℕ} (h : InO (3 * 5 ^ e)) :
    ∃ f : ℕ → ℕ, (∀ n, f n ∈ phi e n) ∧ ∀ n, LtO (f n) (f (n + 1)) := by
  rcases inO_inv h with h1 | ⟨c, hc, -⟩ | ⟨e', f, he, hf, hm⟩
  · exfalso
    have : 0 < 5 ^ e := by positivity
    omega
  · exfalso
    have h3 : 3 ∣ 2 ^ c := ⟨5 ^ e, hc.symm⟩
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
    omega
  · have h5 : 5 ^ e' = 5 ^ e := by omega
    have : e' = e := Nat.pow_right_injective (by norm_num : 2 ≤ 5) h5
    subst this
    exact ⟨f, hf, hm⟩

/-- A limit notation denotes a limit ordinal. -/
theorem isSuccLimit_ordO_lim {e : ℕ} (h : InO (3 * 5 ^ e)) :
    Order.IsSuccLimit (ordO (3 * 5 ^ e)) := by
  obtain ⟨f, hf, hm⟩ := inO_lim_inv h
  rw [Ordinal.isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_lt]
  refine ⟨?_, fun δ hδ => ?_⟩
  · intro h0
    have := ordO_lt_of_ltO (LtO.lim f hf hm 0)
    rw [h0] at this
    exact absurd this (not_lt_bot)
  · obtain ⟨b, hb, hδb⟩ := lt_ordO_iff.1 hδ
    obtain ⟨n, hn⟩ := (ltO_lim_iff f hf hm).1 hb
    have h1 : δ < ordO (f n) := lt_of_le_of_lt hδb (ordO_lt_of_ltO hn)
    exact lt_of_le_of_lt (Order.succ_le_of_lt h1) (ordO_lt_of_ltO (LtO.lim f hf hm n))

/-- The notation of the natural number `n` denotes `n`. -/
theorem ordO_natNotation (n : ℕ) : ordO (natNotation n) = n := by
  induction n with
  | zero => simpa [natNotation] using ordO_one
  | succ n ih =>
    rw [natNotation, ordO_two_pow (inO_natNotation n), ih]
    simp

/-- Every ordinal below `|a|` is denoted by a notation below `a`. -/
theorem exists_ltO_ordO_eq {a : ℕ} (ha : InO a) {δ : Ordinal.{0}} (hδ : δ < ordO a) :
    ∃ b, LtO b a ∧ ordO b = δ := by
  have _ := ha
  have key : ∀ (a : ℕ) {δ : Ordinal.{0}}, δ < ordO a → ∃ b, LtO b a ∧ ordO b = δ := by
    intro a
    induction a using ltO_wellFounded.induction with
    | _ a ih =>
      intro δ hδ
      obtain ⟨b, hb, hδb⟩ := lt_ordO_iff.1 hδ
      rcases hδb.eq_or_lt with h | h
      · exact ⟨b, hb, h.symm⟩
      · obtain ⟨c, hc, hcδ⟩ := ih b hb h
        exact ⟨c, LtO.trans hc hb, hcδ⟩
  exact key a hδ

/-! ### Helpers for `exists_notation_two_mul_add_one` -/

/-- The index of the program `φ_i ∘ φ_e`. -/
def compIdx (i e : ℕ) : ℕ := Encodable.encode (Code.comp (Code.ofNatCode i) (Code.ofNatCode e))

theorem primrec_compIdx : Primrec₂ compIdx :=
  Primrec.encode.comp (Code.primrec₂_comp.comp (primrec_ofNatCode.comp Primrec.fst)
    (primrec_ofNatCode.comp Primrec.snd))

theorem phi_compIdx (i e n : ℕ) : phi (compIdx i e) n = (phi e n).bind (phi i) := by
  unfold phi compIdx
  rw [code_roundtrip]
  rfl

/-- The step function of the recursion for `t`. -/
noncomputable def twoStepFn (i a : ℕ) : Part ℕ :=
  if a = 1 then Part.some 2
  else if 2 ^ dec2 a = a then (phi i (dec2 a)).map (fun w => 2 ^ 2 ^ w)
  else if 3 * 5 ^ dec5 a = a then Part.some (2 ^ (3 * 5 ^ compIdx i (dec5 a)))
  else Part.none

theorem partrec_twoStepFn : Partrec₂ twoStepFn := by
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
  have hmap : Partrec (fun p : ℕ × ℕ => (phi p.1 (dec2 p.2)).map (fun w => 2 ^ 2 ^ w)) :=
    Partrec.map hphi (hpow.comp (Primrec.const 2)
      (hpow.comp (Primrec.const 2) Primrec.snd)).to_comp.to₂
  have hlim : Computable (fun p : ℕ × ℕ => 2 ^ (3 * 5 ^ compIdx p.1 (dec5 p.2))) :=
    (hpow.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 3)
      (hpow.comp (Primrec.const 5)
        (primrec_compIdx.comp Primrec.fst (primrec_dec5.comp Primrec.snd))))).to_comp
  have := Partrec.cond h1 (Partrec.const' (Part.some 2))
    (Partrec.cond h2 hmap (Partrec.cond h3 hlim.partrec Partrec.none))
  refine this.of_eq fun p => ?_
  simp only [twoStepFn, Bool.cond_decide]
  rfl

/-- `⨆ (2·d_n + 1) = 2 · ⨆ d_n` for a strictly increasing sequence with limit supremum. -/
theorem iSup_two_mul_add_one (d : ℕ → Ordinal.{0}) (hd : ∀ n, d n < d (n + 1))
    (hL : Order.IsSuccLimit (⨆ n, d n)) : ⨆ n, (2 * d n + 1) = 2 * ⨆ n, d n := by
  apply le_antisymm
  · refine Ordinal.iSup_le fun n => ?_
    calc 2 * d n + 1 ≤ 2 * d n + 2 := by gcongr; norm_num
      _ = 2 * (d n + 1) := by rw [mul_add_one]
      _ ≤ 2 * d (n + 1) := by gcongr; exact Order.succ_le_of_lt (hd n)
      _ ≤ 2 * ⨆ n, d n := by gcongr; exact Ordinal.le_iSup d (n + 1)
  · rw [Ordinal.mul_le_iff_of_isSuccLimit hL]
    intro b hb
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hb
    calc 2 * b ≤ 2 * d n := by gcongr
      _ ≤ 2 * d n + 1 := le_self_add
      _ ≤ ⨆ n, (2 * d n + 1) := Ordinal.le_iSup (fun n => 2 * d n + 1) n

/-- The correctness predicate of the recursion for `t`. -/
def twoP (t a v : ℕ) : Prop :=
  InO v ∧ ordO v = 2 * ordO a + 1 ∧ (∀ b, LtO b a → ∀ w ∈ phi t b, LtO w v) ∧
    (a = 1 → v = 2) ∧
    (∀ c, a = 2 ^ c → InO c → ∃ w ∈ phi t c, v = 2 ^ 2 ^ w) ∧
    (∀ e, a = 3 * 5 ^ e → ∃ e', v = 2 ^ (3 * 5 ^ e') ∧ InO (3 * 5 ^ e') ∧
      ∀ n, ∃ w ∈ phi e n, phi e' n = phi t w)

theorem twoP_step (i a : ℕ) (ha : InO a) (IH : ∀ b, LtO b a → ∃ v ∈ phi i b, twoP i b v) :
    ∃ v ∈ twoStepFn i a, twoP i a v := by
  have hdiv : ∀ c e : ℕ, 3 * 5 ^ e ≠ 2 ^ c := by
    intro c e h
    have h3 : 3 ∣ 2 ^ c := ⟨5 ^ e, h.symm⟩
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
    omega
  by_cases ha1 : a = 1
  · subst ha1
    have h2 : InO 2 := by simpa using InO.succ InO.one
    have e2 : ordO 2 = 1 := by
      have := ordO_two_pow InO.one
      rw [pow_one, ordO_one] at this
      simpa using this
    refine ⟨2, by simp [twoStepFn], h2, ?_, fun b hb => absurd hb (not_ltO_one b), fun _ => rfl, ?_,
        ?_⟩
    · rw [e2, ordO_one]; simp
    · intro c hc hcO
      have : c = 0 := by simpa using hc.symm
      subst this
      exact absurd hcO not_inO_zero
    · intro e he
      have : 0 < 5 ^ e := by positivity
      omega
  rcases inO_inv ha with h | ⟨c, rfl, hc⟩ | ⟨e, f, rfl, hf, hm⟩
  · exact absurd h ha1
  · obtain ⟨w, hw, hwO, hwo, hwmono, -⟩ := IH c (LtO.succ hc)
    have hlt : LtO w (2 ^ 2 ^ w) := LtO.trans (LtO.succ hwO) (LtO.succ (InO.succ hwO))
    refine ⟨2 ^ 2 ^ w, ?_, InO.succ (InO.succ hwO), ?_, ?_, fun h => absurd h ha1, ?_, ?_⟩
    · simp only [twoStepFn, ha1, ↓reduceIte, dec2_two_pow]
      exact Part.mem_map_iff _ |>.mpr ⟨w, hw, rfl⟩
    · rw [ordO_two_pow (InO.succ hwO), ordO_two_pow hwO, hwo, ordO_two_pow hc]
      have h11 : 2 * ordO c + 1 + 1 = 2 * ordO c + 2 := by rw [add_assoc, one_add_one_eq_two]
      rw [mul_add_one, h11]
    · intro b hb w' hw'
      rcases (ltO_two_pow_iff hc).1 hb with rfl | hb'
      · rw [Part.mem_unique hw' hw]; exact hlt
      · exact LtO.trans (hwmono b hb' w' hw') hlt
    · intro c' hc' _
      have : c = c' := Nat.pow_right_injective (le_refl 2) hc'
      subst this
      exact ⟨w, hw, rfl⟩
    · intro e he
      exact absurd he.symm (hdiv c e)
  · choose w hw hPw using fun n => IH (f n) (LtO.lim f hf hm n)
    have hwmono : ∀ n, LtO (w n) (w (n + 1)) := fun n =>
        (hPw (n + 1)).2.2.1 (f n) (hm n) (w n) (hw n)
    have hphi : ∀ n, phi (compIdx i e) n = phi i (f n) := by
      intro n
      rw [phi_compIdx, Part.eq_some_iff.2 (hf n)]
      exact Part.bind_some _ _
    have hwe : ∀ n, w n ∈ phi (compIdx i e) n := fun n => by rw [hphi]; exact hw n
    have hlimO : InO (3 * 5 ^ compIdx i e) := InO.lim w hwe hwmono
    have hlim : LtO (f 0) (3 * 5 ^ e) := LtO.lim f hf hm 0
    refine ⟨2 ^ (3 * 5 ^ compIdx i e), ?_, InO.succ hlimO, ?_, ?_, ?_, ?_, ?_⟩
    · have h2 : 2 ^ dec2 (3 * 5 ^ e) ≠ 3 * 5 ^ e := fun h => hdiv _ e h.symm
      simp [twoStepFn, ha1, h2, dec5_form]
    · rw [ordO_two_pow hlimO, ordO_lim w hwe hwmono, ordO_lim f hf hm]
      have h1 : ∀ n, ordO (w n) = 2 * ordO (f n) + 1 := fun n => (hPw n).2.1
      simp_rw [h1]
      rw [iSup_two_mul_add_one (fun n => ordO (f n)) (fun n => ordO_lt_of_ltO (hm n))]
      rw [← ordO_lim f hf hm]
      exact isSuccLimit_ordO_lim ha
    · intro b hb w' hw'
      obtain ⟨n, hn⟩ := (ltO_lim_iff f hf hm).1 hb
      exact LtO.trans (LtO.trans ((hPw n).2.2.1 b hn w' hw') (LtO.lim w hwe hwmono n))
        (LtO.succ hlimO)
    · intro h; exact absurd h ha1
    · intro c hc _
      exact absurd hc (hdiv c e)
    · intro e' he'
      have h5 : 5 ^ e' = 5 ^ e := by omega
      have : e' = e := Nat.pow_right_injective (by norm_num : 2 ≤ 5) h5
      subst this
      exact ⟨compIdx i e', rfl, hlimO, fun n => ⟨f n, hf n, hphi n⟩⟩

/-- **A notation for `2·δ+1`, uniformly.** One index `t` computes, for every `a ∈ O`, a notation
`v = t(a) ∈ O` with `|v| = 2·|a| + 1`; it is monotone (`b <_O a ⇒ t(b) <_O t(a)`) and has the shape
`t(1) = 2`, `t(2^c) = 2^(2^(t c))`, `t(3·5^e) = 2^(3·5^e')` with `3·5^e' ∈ O` and
`φ_{e'}(n) = t(φ_e(n))` for every `n`.

Proof: `etr` with `G i a` = `2` if `a = 1`; `2^(2^(φ_i c))` if `a = 2^c` (`c ≠ 0`); `2^(3·5^e')`
with `e'` the index of `φ_i ∘ φ_e` (`Code.comp`) if `a = 3·5^e`. Ordinal arithmetic:
`2·(δ+1) = 2·δ + 2`, and `sup_n (2·δ_n + 1) = 2·λ` for `δ_n` strictly increasing with supremum `λ`
(`Ordinal.mul_iSup`-type continuity of `2 · _`). -/
theorem exists_notation_two_mul_add_one :
    ∃ t : ℕ, ∀ a, InO a → ∃ v ∈ phi t a,
      InO v ∧ ordO v = 2 * ordO a + 1 ∧ (∀ b, LtO b a → ∀ w ∈ phi t b, LtO w v) ∧
      (a = 1 → v = 2) ∧
      (∀ c, a = 2 ^ c → InO c → ∃ w ∈ phi t c, v = 2 ^ 2 ^ w) ∧
      (∀ e, a = 3 * 5 ^ e → ∃ e', v = 2 ^ (3 * 5 ^ e') ∧ InO (3 * 5 ^ e') ∧
        ∀ n, ∃ w ∈ phi e n, phi e' n = phi t w) := by
  obtain ⟨t, -, ht⟩ := etr (P := twoP) partrec_twoStepFn twoP_step
  exact ⟨t, ht⟩

/-- The fundamental sequence `2^b, 2^(2^b), …` above `b`. -/
def powSeq (b n : ℕ) : ℕ := (fun x : ℕ => 2 ^ x)^[n + 1] b

theorem primrec_powSeq (b : ℕ) : Primrec (powSeq b) := by
  have hpow : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact Primrec.nat_iterate (Primrec.succ) (Primrec.const b)
    (hpow.comp (Primrec.const 2) Primrec.snd).to₂

theorem inO_powSeq {b : ℕ} (hb : InO b) (n : ℕ) : InO (powSeq b n) := by
  induction n with
  | zero => exact InO.succ hb
  | succ n ih =>
    unfold powSeq at *
    rw [Function.iterate_succ_apply']
    exact InO.succ ih

theorem ordO_powSeq {b : ℕ} (hb : InO b) (n : ℕ) : ordO (powSeq b n) = ordO b + (n + 1 : ℕ) := by
  induction n with
  | zero => simp [powSeq, ordO_two_pow hb]
  | succ n ih =>
    have : powSeq b (n + 1) = 2 ^ powSeq b n := by
      unfold powSeq
      rw [Function.iterate_succ_apply']
    rw [this, ordO_two_pow (inO_powSeq hb n), ih]
    push_cast
    rw [add_assoc]

theorem ltO_powSeq {b : ℕ} (hb : InO b) (n : ℕ) : LtO (powSeq b n) (powSeq b (n + 1)) := by
  have : powSeq b (n + 1) = 2 ^ powSeq b n := by
    unfold powSeq
    rw [Function.iterate_succ_apply']
  rw [this]
  exact LtO.succ (inO_powSeq hb n)

/-- From a notation for `β`, a notation for `β + ω` above it (fundamental sequence
`b, 2^b, 2^(2^b), …`). -/
theorem exists_notation_add_omega {b : ℕ} (hb : InO b) :
    ∃ w, InO w ∧ LtO b w ∧ ordO w = ordO b + Ordinal.omega0 := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp
    (Partrec.nat_iff.mp (Primrec.to_comp (primrec_powSeq b)).partrec)
  have hf : ∀ n, powSeq b n ∈ phi (Encodable.encode c) n := by
    intro n
    have : phi (Encodable.encode c) = fun n => (powSeq b n : Part ℕ) := by
      unfold phi
      rw [← Code.ofNatCode_eq, Denumerable.ofNat_encode, hc]
      rfl
    rw [this]
    exact Part.mem_some _
  have hm := ltO_powSeq hb
  have hw : InO (3 * 5 ^ Encodable.encode c) := InO.lim _ hf hm
  refine ⟨_, hw, ?_, ?_⟩
  · have h0 : LtO b (powSeq b 0) := by
      have : powSeq b 0 = 2 ^ b := rfl
      rw [this]; exact LtO.succ hb
    exact LtO.trans h0 (LtO.lim _ hf hm 0)
  · rw [ordO_lim _ hf hm]
    apply le_antisymm
    · refine Ordinal.iSup_le fun n => ?_
      rw [ordO_powSeq hb]
      have := (Ordinal.natCast_lt_omega0 (n + 1)).le
      gcongr
    · rw [Ordinal.add_le_iff_of_isSuccLimit Ordinal.isSuccLimit_omega0]
      intro x hx
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hx
      refine le_trans ?_ (Ordinal.le_iSup (fun n => ordO (powSeq b n)) n)
      rw [ordO_powSeq hb]
      have : ((n : ℕ) : Ordinal) ≤ ((n + 1 : ℕ) : Ordinal) := by exact_mod_cast Nat.le_succ n
      gcongr

end Foundations
