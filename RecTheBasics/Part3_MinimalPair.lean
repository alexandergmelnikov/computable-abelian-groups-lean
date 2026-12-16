import RecTheBasics.Part2c_KleenePost

/-! # Part III. Minimal pairs -/

/-!
## Part III. Minimal pairs (Kleene-Post)

**Theorem** (`MinimalPair.minimal_pair`). For every noncomputable set A there is a
noncomputable set B such that every set computable from both A and B is computable;
deg(A) and deg(B) form a minimal pair.

Proof: finite extension. At stage 2<e,i> either force Φ_e^A ≠ Φ_i^B at some input (if some
extension of the current string "splits" from Φ_e^A), or, if no extension splits, any total
common value of Φ_e^A and Φ_i^B is computable by searching extensions of the current string.
At stage 2k+1, diagonalise against the k-th computable function so that B is noncomputable.

The additional P requirements rule out a computable B, which would otherwise satisfy the
common-lower-bound condition trivially. The noncomputability hypothesis on A is not used:
`minimal_pair_all` proves the stronger statement for every A. The search ranges without a
bound over extensions and computation fuel using `candidateSearch`, rather than the bounded
search in the textbook sketch. The construction is classical; no bound B ≤_T A' is claimed.
-/

namespace MinimalPair

open Nat.Partrec
open KleenePost (Str Oracle Prefix Agrees prefix_refl prefix_trans prefix_agrees
  prefix_of_agrees prefix_append)

theorem bitNat_same (b : Bool) : KPComplete.bitNat b = KleenePost.bitNat b := rfl

/-- `Split A e i σ`: some extension τ of σ makes Φ_i^τ disagree with Φ_e^A at some input. -/
def Split (A : Oracle) (e i : ℕ) (σ : Str) : Prop :=
  ∃ τ, Prefix σ τ ∧ ∃ x y z, KPComplete.concrete.finite i τ x y ∧
    KPComplete.concrete.total e A x z ∧ y ≠ z

/-- Stage for requirement R_{e,i}: take a splitting extension if one exists, then add a 0. -/
noncomputable def rStep (A : Oracle) (e i : ℕ) (σ : Str) : Str := by
  classical
  exact if h : Split A e i σ then Classical.choose h ++ [false] else σ ++ [false]

/-- Stage for requirement P_k: make B differ from φ_k at the next position. -/
noncomputable def pStep (k : ℕ) (σ : Str) : Str := by
  classical
  exact σ ++ [if h : ((Code.ofNatCode k).eval σ.length).Dom then
    KleenePost.flip (((Code.ofNatCode k).eval σ.length).get h) else false]

/-- Stage `n`: even stages attend R_{unpair (n/2)}, odd stages attend P_{n/2}. -/
noncomputable def step (A : Oracle) (n : ℕ) (σ : Str) : Str :=
  if n % 2 = 0 then rStep A (Nat.unpair (n / 2)).1 (Nat.unpair (n / 2)).2 σ
  else pStep (n / 2) σ

noncomputable def stage (A : Oracle) : ℕ → Str
  | 0 => []
  | n + 1 => step A n (stage A n)

/-- The constructed set B (as a 0/1 function). -/
noncomputable def Bset (A : Oracle) (k : ℕ) : Bool := (stage A (k + 1)).getD k false

theorem rStep_prefix (A : Oracle) (e i : ℕ) (σ : Str) :
    Prefix σ (rStep A e i σ) ∧ σ.length < (rStep A e i σ).length := by
  classical
  by_cases h : Split A e i σ
  · have hτ := (Classical.choose_spec h).1
    have heq : rStep A e i σ = Classical.choose h ++ [false] := by
      simp only [rStep, dite_eq_left h]
    rw [heq]
    refine ⟨prefix_trans hτ (prefix_append _ _), ?_⟩
    have := hτ.1
    simp only [List.length_append, List.length_singleton]
    omega
  · have heq : rStep A e i σ = σ ++ [false] := by simp only [rStep, dite_eq_right h]
    rw [heq]
    exact ⟨prefix_append _ _, by simp⟩

theorem pStep_prefix (k : ℕ) (σ : Str) :
    Prefix σ (pStep k σ) ∧ σ.length < (pStep k σ).length := by
  unfold pStep
  exact ⟨prefix_append _ _, by simp⟩

theorem step_prefix (A : Oracle) (n : ℕ) (σ : Str) :
    Prefix σ (step A n σ) ∧ σ.length < (step A n σ).length := by
  unfold step
  split_ifs
  · exact rStep_prefix _ _ _ _
  · exact pStep_prefix _ _

theorem stage_len (A : Oracle) (s : ℕ) : s ≤ (stage A s).length := by
  induction s with
  | zero => simp
  | succ s ih =>
    have := (step_prefix A s (stage A s)).2
    show s + 1 ≤ (step A s (stage A s)).length
    omega

theorem stage_mono (A : Oracle) {s t : ℕ} (h : s ≤ t) : Prefix (stage A s) (stage A t) := by
  induction t with
  | zero =>
    have : s = 0 := by omega
    subst this; exact prefix_refl _
  | succ t ih =>
    by_cases hst : s ≤ t
    · exact prefix_trans (ih hst) (step_prefix A t (stage A t)).1
    · have : s = t + 1 := by omega
      subst this; exact prefix_refl _

/-- Every stage agrees with the limit. Proof: copy `KleenePost.stage_agrees_left`, using
`stage_mono` and `stage_len` instead of the KleenePost versions. -/
theorem stage_agrees (A : Oracle) (s : ℕ) : Agrees (stage A s) (Bset A) := by
  intro k hk
  have hg : k + 1 ≤ (stage A (k + 1)).length := stage_len A (k + 1)
  have hD := stage_mono A (Nat.le_max_left s (k + 1))
  have hD' := stage_mono A (Nat.le_max_right s (k + 1))
  have hs_eq : (stage A s)[k]? = (stage A (max s (k + 1)))[k]? := hD.2 k hk
  have hk' : k < (stage A (k + 1)).length := by omega
  have hk_eq : (stage A (k + 1))[k]? = (stage A (max s (k + 1)))[k]? := hD'.2 k hk'
  unfold Bset
  rw [hs_eq, ← hk_eq, List.getElem?_eq_getElem hk',
    List.getD_eq_getElem (l := stage A (k + 1)) (n := k) (d := false) hk']

theorem stage_even (A : Oracle) (n : ℕ) :
    stage A (2 * n + 1) = rStep A (Nat.unpair n).1 (Nat.unpair n).2 (stage A (2 * n)) := by
  have hm : (2 * n) % 2 = 0 := by omega
  have hd : (2 * n) / 2 = n := by omega
  show step A (2 * n) (stage A (2 * n)) = _
  simp [step, hm, hd]

theorem stage_odd (A : Oracle) (k : ℕ) :
    stage A (2 * k + 2) = pStep k (stage A (2 * k + 1)) := by
  have hd : (2 * k + 1) / 2 = k := by omega
  show step A (2 * k + 1) (stage A (2 * k + 1)) = _
  simp [step, hd]

open Classical in
/-- The bit B places at position |B_{2k+1}| is the diagonal bit of pStep. -/
theorem pStep_bit (A : Oracle) (k : ℕ) :
    Bset A (stage A (2 * k + 1)).length =
      (if h : ((Code.ofNatCode k).eval (stage A (2 * k + 1)).length).Dom then
        KleenePost.flip (((Code.ofNatCode k).eval (stage A (2 * k + 1)).length).get h)
      else false) := by
  classical
  set σ := stage A (2 * k + 1) with hσ
  have hlen : σ.length < (stage A (2 * k + 2)).length := by
    rw [stage_odd]; exact (pStep_prefix k σ).2
  have hag := stage_agrees A (2 * k + 2) σ.length hlen
  rw [stage_odd] at hag
  unfold pStep at hag
  rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hag
  -- hag : [b][0]? = some (Bset A σ.length)
  simpa using hag.symm

theorem Bset_not_computable (A : Oracle) : ¬ Computable (Bset A) := by
  intro hc
  have hbit : Computable (fun x => KPComplete.bitNat (Bset A x)) :=
    KPComplete.bitNat_primrec.to_comp.comp hc
  obtain ⟨c, hcode⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hbit.partrec)
  -- hcode : c.eval = fun x => Part.some (KPComplete.bitNat (Bset A x))   (up to PFun coercion)
  set k := Encodable.encode c
  set σ := stage A (2 * k + 1)
  have hk : Code.ofNatCode k = c := KPComplete.code_roundtrip c
  have hev : (Code.ofNatCode k).eval σ.length =
      Part.some (KPComplete.bitNat (Bset A σ.length)) := by
    rw [hk, hcode]; rfl
  have hdom : ((Code.ofNatCode k).eval σ.length).Dom := by rw [hev]; trivial
  have hget : ((Code.ofNatCode k).eval σ.length).get hdom =
      KPComplete.bitNat (Bset A σ.length) := by simp [hev]
  have hb := pStep_bit A k
  change Bset A σ.length = _ at hb
  rw [dite_eq_left hdom, hget] at hb
  -- hb : Bset A σ.length = flip (bitNat (Bset A σ.length)); impossible for a Bool
  cases h : Bset A σ.length <;>
    simp [h, KleenePost.flip, KPComplete.bitNat] at hb

theorem rStep_split (A : Oracle) (e i : ℕ) (σ : Str) (h : Split A e i σ) :
    ∃ τ x y z, Prefix τ (rStep A e i σ) ∧ KPComplete.concrete.finite i τ x y ∧
      KPComplete.concrete.total e A x z ∧ y ≠ z := by
  classical
  obtain ⟨_, x, y, z, hfin, htot, hne⟩ := Classical.choose_spec h
  refine ⟨Classical.choose h, x, y, z, ?_, hfin, htot, hne⟩
  have heq : rStep A e i σ = Classical.choose h ++ [false] := by
    simp only [rStep, dite_eq_left h]
  rw [heq]; exact prefix_append _ _

/-- If σ agrees with B, no extension of σ splits, and Φ_e^A = Φ_i^B = χ_C, then C is computable:
search for an extension τ of σ and fuel with Φ_i^τ(x)↓ (the existing `candidateSearch`) and
output the value. -/
theorem computable_of_noSplit {A B C : Oracle} {e i : ℕ} {σ : Str}
    (hσ : Agrees σ B) (hno : ¬ Split A e i σ)
    (hA : ∀ x, KPComplete.concrete.total e A x (KleenePost.bitNat (C x)))
    (hB : ∀ x, KPComplete.concrete.total i B x (KleenePost.bitNat (C x))) :
    Computable C := by
  obtain ⟨reader, hreader⟩ := KPComplete.reader_exists
  let D : ℕ → Part ℕ := fun x => KPComplete.candidateSearch reader (i, σ, x)
  -- the search halts: a long enough prefix of B is a good extension of σ
  have hgood : ∀ x, ∃ tau y, KleenePost.Good KPComplete.concrete i σ x (tau, y) := by
    intro x
    obtain ⟨p, hlen, hpB, hfin⟩ := KPComplete.concrete.complete (hB x) σ.length
    exact ⟨p, _, prefix_of_agrees hσ hpB hlen, hfin⟩
  have hdom : ∀ x, (D x).Dom := fun x =>
    (KPComplete.candidateSearch_dom_iff_good reader hreader i x σ).mpr (hgood x)
  -- every good extension gives the right value (here ¬ Split is used)
  have hright : ∀ x tau y, KleenePost.Good KPComplete.concrete i σ x (tau, y) →
      y = KleenePost.bitNat (C x) := by
    intro x tau y hg
    by_contra hne
    exact hno ⟨tau, hg.1, x, y, _, hg.2, hA x, hne⟩
  -- the algorithm
  let h : ℕ → Part ℕ := fun x =>
    (D x).bind fun k => ((KPComplete.candidate reader (i, σ, x) k).map Prod.snd : Part ℕ)
  have hval : ∀ x, h x = Part.some (KPComplete.bitNat (C x)) := by
    intro x
    apply Part.eq_some_iff.mpr
    let k := (D x).get (hdom x)
    have hk : k ∈ D x := Part.get_mem _
    have htest : KPComplete.candidateTest reader (i, σ, x) k = true := by
      have := (Nat.mem_rfind.mp hk).1
      simpa using this
    obtain ⟨⟨tau, y⟩, hc⟩ := Option.isSome_iff_exists.mp htest
    have hg := KPComplete.candidate_sound reader hreader i x k σ tau y hc
    have hy := hright x tau y hg
    refine Part.mem_bind_iff.mpr ⟨k, hk, ?_⟩
    rw [hc]
    simp [hy, bitNat_same]
  have hpart : Partrec h := by
    have hD : Partrec D := (KPComplete.candidateSearch_partrec reader).comp
      ((Computable.const i).pair ((Computable.const σ).pair Computable.id))
    have hcont : Computable (fun p : ℕ × ℕ =>
        (KPComplete.candidate reader (i, σ, p.1) p.2).map Prod.snd) :=
      Computable.option_map
        ((KPComplete.candidate_computable reader).comp
          ((Computable.const i).pair ((Computable.const σ).pair Computable.fst))
          Computable.snd)
        (Computable.snd.comp Computable.snd).to₂
    exact hD.bind (Computable.ofOption hcont).to₂
  have hbit : Computable (fun x => KPComplete.bitNat (C x)) := hpart.of_eq hval
  have hdec : Computable (fun n : ℕ => decide (n = 1)) :=
    (Primrec.eq.comp Primrec.id (Primrec.const 1)).decide.to_comp
  exact (hdec.comp hbit).of_eq (by intro x; cases C x <;> rfl)

/-- Requirement R_{e,i}: if Φ_e^A = χ_C and Φ_i^B = χ_C, then C is computable. -/
theorem meetR (A C : Oracle) (e i : ℕ)
    (hA : ∀ x, KPComplete.concrete.total e A x (KleenePost.bitNat (C x)))
    (hB : ∀ x, KPComplete.concrete.total i (Bset A) x (KleenePost.bitNat (C x))) :
    Computable C := by
  set n := Nat.pair e i
  have hun : Nat.unpair n = (e, i) := Nat.unpair_pair e i
  by_cases hS : Split A e i (stage A (2 * n))
  · exfalso
    obtain ⟨τ, x, y, z, hτ, hfin, htot, hne⟩ := rStep_split A e i _ hS
    have hst : stage A (2 * n + 1) = rStep A e i (stage A (2 * n)) := by
      rw [stage_even, hun]
    have hτB : Agrees τ (Bset A) := by
      have := stage_agrees A (2 * n + 1)
      rw [hst] at this
      exact prefix_agrees hτ this
    have hyB := KPComplete.concrete.sound hfin hτB
    have hy : y = KleenePost.bitNat (C x) := KPComplete.concrete.unique hyB (hB x)
    have hz : z = KleenePost.bitNat (C x) := KPComplete.concrete.unique htot (hA x)
    exact hne (hy.trans hz.symm)
  · exact computable_of_noSplit (stage_agrees A (2 * n)) hS hA hB

/-- Minimal pair, without the (unused) hypothesis that A is noncomputable. -/
theorem minimal_pair_all (A : ℕ → Bool) :
    ∃ B : ℕ → Bool, ¬ Computable B ∧
      ∀ C : ℕ → Bool, TuringReducible (KPComplete.chi C) (KPComplete.chi A) →
        TuringReducible (KPComplete.chi C) (KPComplete.chi B) → Computable C := by
  refine ⟨Bset A, Bset_not_computable A, fun C hCA hCB => ?_⟩
  obtain ⟨e, he⟩ := KPComplete.transfer hCA
  obtain ⟨i, hi⟩ := KPComplete.transfer hCB
  exact meetR A C e i he hi

/-- **Minimal pair theorem** (Kleene-Post). For every noncomputable A there is a noncomputable B
such that every set computable from both A and B is computable. -/
theorem minimal_pair (A : ℕ → Bool) (_hA : ¬ Computable A) :
    ∃ B : ℕ → Bool, ¬ Computable B ∧
      ∀ C : ℕ → Bool, TuringReducible (KPComplete.chi C) (KPComplete.chi A) →
        TuringReducible (KPComplete.chi C) (KPComplete.chi B) → Computable C :=
  minimal_pair_all A

end MinimalPair


