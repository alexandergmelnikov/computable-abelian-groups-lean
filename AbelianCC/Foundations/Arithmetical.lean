import AbelianCC.Foundations.KleeneO
import RecTheBasics.Part5_RelativeCE

/-!
# Decidability relative to an oracle, and arithmetical complexity (the part used in §5)

General foundations: this file imports only Mathlib,
RecTheBasics and `Foundations/`, and does not mention abelian groups.

`DecIn X P`: the predicate `P` on a `Primcodable` type is decidable relative to the set `X ⊆ ℕ`,
i.e. some Boolean function computable in `X` decides it (sets are `ℕ → Bool` and oracles are
`chi X`, as in RecTheBasics). The closure properties below are the bookkeeping behind complexity
claims such as `prop:Dp` (a) of the paper (§5):
*"`a ∈ p^ω T_p` is `Π⁰₂`, and `φ_k` is an isomorphism ... is `Π⁰₂` uniformly in `a, ē, i, k`, so the
second conjunct is `Σ⁰₃`. Consequently the set `{(p, a) : a ∈ D_p(G)}` is `Δ⁰₄`."*

* Decidable predicates are closed under the Boolean connectives, substitution of computable
  functions and bounded number quantifiers (`DecIn.not`, `DecIn.and`, `DecIn.or`, `DecIn.imp`,
  `DecIn.comp`, `DecIn.comp_computableIn`, `DecIn.exists_lt`, `DecIn.forall_lt`).
* One existential or universal quantifier over a `Primcodable` type in front of a predicate
  decidable in `X` gives a predicate decidable in the jump `X'` (`DecIn.exists_jump`,
  `DecIn.forall_jump`): the easy half of Post's theorem, from RecTheBasics (`CETheory.jump_reIn`,
  `CETheory.reIn_iff_le1_jump`: c.e. in `X` iff `≤₁ X'`).
* Computable predicates are decidable in every `X`, c.e. predicates in every `X'`
  (`DecIn.of_computablePred`, `DecIn.of_rePred`); decidability passes upwards along `≤_T` and along
  iterated jumps (`DecIn.mono`, `DecIn.to_jump`, `DecIn.iterate_mono`).
* The halting relation `φ_e(x)↓` and the graph `y ∈ φ_e(x)` of the universal partial computable
  function (`phi e = (Code.ofNatCode e).eval`, `KleeneO.lean`) are decidable in `X'`
  (`decIn_phi_dom`, `decIn_phi_mem`).

So a `Σ⁰ₙ` or `Π⁰ₙ` predicate (a computable matrix under `n` alternating number quantifiers) is
decidable in `∅⁽ⁿ⁾ = jump^[n] ∅`; a set is `Δ⁰_{n+1}` in the paper's sense when it is decidable in
`∅⁽ⁿ⁾`.
-/

namespace Foundations

open CETheory KPComplete

variable {α β : Type*} [Primcodable α] [Primcodable β]

/-- `P` is decidable relative to the set `X ⊆ ℕ`: some Boolean function computable in `X` decides
it. -/
def DecIn (X : ℕ → Bool) (P : α → Prop) : Prop :=
  ∃ f : α → Bool, ComputableIn {chi X} f ∧ ∀ a, f a = true ↔ P a

variable {X Y : ℕ → Bool} {P Q : α → Prop}

namespace ArithmeticalAux

section
variable {γ σ : Type*} [Primcodable γ] [Primcodable σ] {O : Set PF}

theorem ci_comp {f : β → γ} {g : α → β} (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun a => f (g a)) := by
  have hf' : Nat.RecursiveIn O (fun n => Part.bind (Encodable.decode (α := β) n)
      fun b => (Part.some (f b)).map Encodable.encode) := hf
  have hg' : Nat.RecursiveIn O (fun n => Part.bind (Encodable.decode (α := α) n)
      fun a => (Part.some (g a)).map Encodable.encode) := hg
  have h := Nat.RecursiveIn.comp hf' hg'
  refine Nat.RecursiveIn.of_eq h fun n => ?_
  rcases e : Encodable.decode (α := α) n with - | a <;> simp [Encodable.encodek]

theorem ci_pair {f : α → β} {g : α → γ} (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun a => (f a, g a)) := by
  have hf' : Nat.RecursiveIn O (fun n => Part.bind (Encodable.decode (α := α) n)
      fun a => (Part.some (f a)).map Encodable.encode) := hf
  have hg' : Nat.RecursiveIn O (fun n => Part.bind (Encodable.decode (α := α) n)
      fun a => (Part.some (g a)).map Encodable.encode) := hg
  have h := Nat.RecursiveIn.pair hf' hg'
  refine Nat.RecursiveIn.of_eq h fun n => ?_
  rcases e : Encodable.decode (α := α) n with - | a <;> simp [Seq.seq]

theorem ci_natRec {g : α → σ} {h : α × ℕ × σ → σ} (hg : ComputableIn O g) (hh : ComputableIn O h) :
    ComputableIn O
    (fun p : α × ℕ => Nat.rec (motive := fun _ => σ) (g p.1) (fun y IH => h (p.1, y, IH)) p.2) := by
  have hg' : Nat.RecursiveIn O (fun n => Part.bind (Encodable.decode (α := α) n)
      fun a => (Part.some (g a)).map Encodable.encode) := hg
  have hh' : Nat.RecursiveIn O (fun n => Part.bind (Encodable.decode (α := α × ℕ × σ) n)
      fun a => (Part.some (h a)).map Encodable.encode) := hh
  have H := Nat.RecursiveIn.prec hg' hh'
  refine Nat.RecursiveIn.of_eq H fun n => ?_
  simp only
  have hdec : Encodable.decode (α := α × ℕ) n =
      (Encodable.decode (α := α) (Nat.unpair n).1).map fun a => (a, (Nat.unpair n).2) := by
    simp [Encodable.decode_prod_val]
    cases Encodable.decode (α := α) (Nat.unpair n).1 <;> simp
  rw [hdec]
  generalize (Nat.unpair n).2 = m
  generalize (Nat.unpair n).1 = k
  rcases e : Encodable.decode (α := α) k with - | a
  · induction m with
    | zero => simp
    | succ y ih => simp at *; simp [ih]
  · simp only [Option.map_some, Part.coe_some, Part.bind_some]
    induction m with
    | zero => simp
    | succ y ih =>
      refine (congrArg (fun z => Part.bind z _) ih).trans ?_
      simp [Encodable.decode_prod_val, e, Encodable.encodek]

theorem ci_mono {f : α → β} {X Y : ℕ → Bool} (hXY : TuringReducible (chi X) (chi Y))
    (hf : ComputableIn {chi X} f) : ComputableIn {chi Y} f :=
  RecursiveIn.subst hf fun g hg => by
    have hg' : g = chi X := hg
    subst hg'
    exact hXY

theorem ci_query (Y : ℕ → Bool) : ComputableIn {chi Y} Y := by
  have h : Nat.RecursiveIn {chi Y} (fun n => Part.some (bitNat (Y n))) := oracle_totIn Y
  refine Nat.RecursiveIn.of_eq h fun n => ?_
  cases hY : Y n <;> simp [bitNat, hY]

theorem ci_of_totIn_bool {f : ℕ → Bool} (h : TotIn O (fun n => bitNat (f n))) :
    ComputableIn O f := by
  refine Nat.RecursiveIn.of_eq h fun n => ?_
  cases hY : f n <;> simp [bitNat, hY]

/-- Unbounded search: if `r (a, ·)` is `O`-computable then "`∃ m, r (a, m) = false`" is the domain
of an `O`-recursive partial function evaluated at the code of `a`. -/
theorem ci_search {r : α × ℕ → Bool} (hr : ComputableIn O r) :
    ∃ F : PF, Nat.RecursiveIn O F ∧ ∀ a : α, (F (Encodable.encode a)).Dom ↔ ∃ m, r (a, m) =
    false := by
  have hr' : Nat.RecursiveIn O (fun n => Part.bind (Encodable.decode (α := α × ℕ) n)
      fun x => (Part.some (r x)).map Encodable.encode) := hr
  refine ⟨_, Nat.RecursiveIn.rfind hr', fun a => ?_⟩
  have hF : ∀ m, (Part.bind (Encodable.decode (α := α × ℕ) (Nat.pair (Encodable.encode a) m))
      fun x => (Part.some (r x)).map Encodable.encode) =
          Part.some (Encodable.encode (r (a, m))) := by
    intro m
    simp [Encodable.decode_prod_val, Nat.unpair_pair, Encodable.encodek]
  simp only [hF]
  refine Nat.rfind_dom.trans ?_
  constructor
  · rintro ⟨n, hn, -⟩
    refine ⟨n, ?_⟩
    simp at hn
    cases hr : r (a, n)
    · rfl
    · rw [hr] at hn; exact absurd hn (by decide)
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_, fun _ => by simp⟩
    simp [hn]

omit [Primcodable α] in
theorem recOr_spec (f : α × ℕ → Bool) (a : α) (m : ℕ) :
    (Nat.rec (motive := fun _ => Bool) false (fun y IH => IH || f (a, y)) m = true) ↔
      ∃ n < m, f (a, n) = true := by
  induction m with
  | zero => simp
  | succ y ih =>
    show ((Nat.rec (motive := fun _ => Bool) false (fun y IH => IH || f (a, y)) y) || f (a, y)) =
        true ↔ _
    rw [Bool.or_eq_true, ih]
    constructor
    · rintro (⟨n, hn, h⟩ | h)
      · exact ⟨n, Nat.lt_succ_of_lt hn, h⟩
      · exact ⟨y, Nat.lt_succ_self y, h⟩
    · rintro ⟨n, hn, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
      · exact Or.inl ⟨n, hn, h⟩
      · exact Or.inr h

theorem ci_boundedExists {f : α × ℕ → Bool} (hf : ComputableIn O f) :
    ComputableIn O (fun p : α × ℕ =>
      Nat.rec (motive := fun _ => Bool) false (fun y IH => IH || f (p.1, y)) p.2) := by
  have hstep : ComputableIn O (fun t : α × ℕ × Bool => t.2.2 || f (t.1, t.2.1)) :=
    ci_comp (Primrec₂.computableIn₂ Primrec.or)
      (ci_pair (ci_comp ComputableIn.snd ComputableIn.snd)
        (ci_comp hf (ci_pair ComputableIn.fst (ci_comp ComputableIn.fst ComputableIn.snd))))
  exact ci_natRec (g := fun _ : α => false) (ComputableIn.const false) hstep

end

end ArithmeticalAux

/-- Equivalent predicates. -/
theorem DecIn.of_iff (h : DecIn X P) (hPQ : ∀ a, P a ↔ Q a) : DecIn X Q := by
  obtain ⟨f, hf, hfP⟩ := h
  exact ⟨f, hf, fun a => (hfP a).trans (hPQ a)⟩

/-- A computable predicate is decidable in every `X`. -/
theorem DecIn.of_computablePred (h : ComputablePred P) : DecIn X P := by
  obtain ⟨inst, hc⟩ := h
  exact ⟨fun a => decide (P a), hc.computableIn, fun a => by simp⟩

/-- Decidability passes upwards along Turing reducibility. -/
theorem DecIn.mono (hXY : TuringReducible (chi X) (chi Y)) (h : DecIn X P) : DecIn Y P := by
  obtain ⟨f, hf, hfP⟩ := h
  exact ⟨f, ArithmeticalAux.ci_mono hXY hf, hfP⟩

/-- Decidable in `X` implies decidable in `X'`. -/
theorem DecIn.to_jump (h : DecIn X P) : DecIn (jump X) P := by
  exact h.mono (le_jump X)

/-- Decidable in `X⁽ᵐ⁾` implies decidable in `X⁽ⁿ⁾` for `m ≤ n`. -/
theorem DecIn.iterate_mono {m n : ℕ} (hmn : m ≤ n) (h : DecIn (jump^[m] X) P) :
    DecIn (jump^[n] X) P := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.to_jump

/-- Substitution of a computable function. -/
theorem DecIn.comp {g : β → α} (hg : Computable g) (h : DecIn X P) :
    DecIn X (fun b => P (g b)) := by
  obtain ⟨f, hf, hfP⟩ := h
  exact ⟨fun b => f (g b), ArithmeticalAux.ci_comp hf hg.computableIn, fun b => hfP (g b)⟩

/-- Substitution of a function computable in `X`. -/
theorem DecIn.comp_computableIn {g : β → α} (hg : ComputableIn {chi X} g) (h : DecIn X P) :
    DecIn X (fun b => P (g b)) := by
  obtain ⟨f, hf, hfP⟩ := h
  exact ⟨fun b => f (g b), ArithmeticalAux.ci_comp hf hg, fun b => hfP (g b)⟩

theorem DecIn.not (h : DecIn X P) : DecIn X (fun a => ¬ P a) := by
  obtain ⟨f, hf, hfP⟩ := h
  refine ⟨fun a => !f a, ArithmeticalAux.ci_comp Primrec.not.computableIn hf, fun a => ?_⟩
  show _ = true ↔ ¬ P a
  rw [Bool.not_eq_true', ← hfP a]
  simp

theorem DecIn.and (h₁ : DecIn X P) (h₂ : DecIn X Q) : DecIn X (fun a => P a ∧ Q a) := by
  obtain ⟨f, hf, hfP⟩ := h₁
  obtain ⟨g, hg, hgQ⟩ := h₂
  refine ⟨fun a => f a && g a, ArithmeticalAux.ci_comp (Primrec₂.computableIn₂ Primrec.and)
    (ArithmeticalAux.ci_pair hf hg), fun a => ?_⟩
  rw [Bool.and_eq_true, hfP a, hgQ a]

theorem DecIn.or (h₁ : DecIn X P) (h₂ : DecIn X Q) : DecIn X (fun a => P a ∨ Q a) := by
  obtain ⟨f, hf, hfP⟩ := h₁
  obtain ⟨g, hg, hgQ⟩ := h₂
  refine ⟨fun a => f a || g a, ArithmeticalAux.ci_comp (Primrec₂.computableIn₂ Primrec.or)
    (ArithmeticalAux.ci_pair hf hg), fun a => ?_⟩
  rw [Bool.or_eq_true, hfP a, hgQ a]

theorem DecIn.imp (h₁ : DecIn X P) (h₂ : DecIn X Q) : DecIn X (fun a => P a → Q a) := by
  exact (h₁.not.or h₂).of_iff fun a => by simp [imp_iff_not_or]

/-- Bounded existential quantifier (the bound is the second coordinate). -/
theorem DecIn.exists_lt {P : α → ℕ → Prop} (h : DecIn X (fun x : α × ℕ => P x.1 x.2)) :
    DecIn X (fun x : α × ℕ => ∃ n < x.2, P x.1 n) := by
  obtain ⟨f, hf, hfP⟩ := h
  refine ⟨_, ArithmeticalAux.ci_boundedExists hf, fun x => ?_⟩
  rw [ArithmeticalAux.recOr_spec f x.1 x.2]
  constructor
  · rintro ⟨n, hn, h⟩; exact ⟨n, hn, (hfP (x.1, n)).1 h⟩
  · rintro ⟨n, hn, h⟩; exact ⟨n, hn, (hfP (x.1, n)).2 h⟩

/-- Bounded universal quantifier (the bound is the second coordinate). -/
theorem DecIn.forall_lt {P : α → ℕ → Prop} (h : DecIn X (fun x : α × ℕ => P x.1 x.2)) :
    DecIn X (fun x : α × ℕ => ∀ n < x.2, P x.1 n) := by
  have h' : DecIn X (fun x : α × ℕ => ¬ P x.1 x.2) := h.not
  exact (DecIn.exists_lt (P := fun a n => ¬ P a n) h').not.of_iff fun x => by simp

/-- **Post** (easy half): an existential quantifier in front of a predicate decidable in `X` gives a
predicate decidable in `X'`. -/
theorem DecIn.exists_jump {P : α → β → Prop} (h : DecIn X (fun x : α × β => P x.1 x.2)) :
    DecIn (jump X) (fun a => ∃ b, P a b) := by
  obtain ⟨f, hf, hfP⟩ := h
  rcases isEmpty_or_nonempty β with hβ | ⟨⟨b₀⟩⟩
  · exact ⟨fun _ => false, ComputableIn.const false, fun a => by simp⟩
  · have hgb : Computable (fun m : ℕ => (Encodable.decode (α := β) m).getD b₀) :=
      (Primrec.option_getD.comp Primrec.decode (Primrec.const b₀)).to_comp
    have hr : ComputableIn {chi X}
        (fun x : α × ℕ => !(f (x.1, (Encodable.decode (α := β) x.2).getD b₀))) :=
      ArithmeticalAux.ci_comp Primrec.not.computableIn
        (ArithmeticalAux.ci_comp hf (ArithmeticalAux.ci_pair ComputableIn.fst
          (ArithmeticalAux.ci_comp hgb.computableIn ComputableIn.snd)))
    obtain ⟨F, hF, hFd⟩ := ArithmeticalAux.ci_search hr
    obtain ⟨g, hg, -, hgp⟩ := (reIn_iff_le1_jump X (fun n => (F n).Dom)).1 ⟨F, hF, fun _ => Iff.rfl⟩
    refine ⟨fun a => jump X (g (Encodable.encode a)),
      ArithmeticalAux.ci_comp (ArithmeticalAux.ci_query _)
        (hg.comp Computable.encode).computableIn, fun a => ?_⟩
    show jump X (g (Encodable.encode a)) = true ↔ _
    refine (hgp (Encodable.encode a)).symm.trans ((hFd a).trans ?_)
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨_, (hfP _).1 (by simpa using hm)⟩
    · rintro ⟨b, hb⟩
      exact ⟨Encodable.encode b, by simp [(hfP (a, b)).2 hb]⟩

/-- **Post** (easy half): a universal quantifier in front of a predicate decidable in `X` gives a
predicate decidable in `X'`. -/
theorem DecIn.forall_jump {P : α → β → Prop} (h : DecIn X (fun x : α × β => P x.1 x.2)) :
    DecIn (jump X) (fun a => ∀ b, P a b) := by
  have h' : DecIn X (fun x : α × β => ¬ P x.1 x.2) := h.not
  exact (DecIn.exists_jump (P := fun a b => ¬ P a b) h').not.of_iff fun a => by simp

/-- A c.e. predicate is decidable in `X'` for every `X`. -/
theorem DecIn.of_rePred (h : REPred P) : DecIn (jump X) P := by
  classical
  let P' : ℕ → Prop := fun n =>
    ((↑(Encodable.decode (α := α) n) : Part α).bind fun a => Part.assert (P a) fun _ =>
        Part.some ()).Dom
  have hP' : REPred P' :=
    Partrec.dom_re (Partrec.bind (Computable.ofOption Computable.decode) (h.comp Computable.snd))
  let Xb : ℕ → Bool := fun n => decide (P' n)
  have hXb : REPred (fun n => Xb n = true) := hP'.of_eq fun n => by simp [Xb]
  have hle := re_le_jump_empty hXb
  have hci : ComputableIn {chi (jump fun _ => false)} Xb :=
    ArithmeticalAux.ci_of_totIn_bool (totIn_of_turing hle)
  have hX0 : TuringReducible (chi fun _ => false) (chi X) :=
    (Computable.const 0).partrec.recursiveIn
  have hdec : DecIn (jump fun _ => false) P :=
    ⟨fun a => Xb (Encodable.encode a), ArithmeticalAux.ci_comp hci Computable.encode.computableIn,
      fun a => by
        have e : (↑(Encodable.decode (α := α) (Encodable.encode a)) : Part α) = Part.some a := by
          simp [Encodable.encodek]
        simp only [Xb, P', e, Part.bind_some]
        simpa using ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩⟩
  exact hdec.mono (jump_mono hX0)

/-- The halting relation of the universal partial computable function is decidable in `X'`. -/
theorem decIn_phi_dom : DecIn (jump X) (fun x : ℕ × ℕ => (phi x.1 x.2).Dom) := by
  refine DecIn.of_rePred (Partrec.dom_re ?_)
  exact Nat.Partrec.Code.eval_part.comp (primrec_ofNatCode.to_comp.comp Computable.fst)
      Computable.snd

/-- The graph of the universal partial computable function is decidable in `X'`. -/
theorem decIn_phi_mem : DecIn (jump X) (fun x : ℕ × ℕ × ℕ => x.2.2 ∈ phi x.1 x.2.1) := by
  refine DecIn.of_rePred ?_
  have hf : Partrec fun x : ℕ × ℕ × ℕ => phi x.1 x.2.1 :=
    Nat.Partrec.Code.eval_part.comp (primrec_ofNatCode.to_comp.comp Computable.fst)
      (Computable.fst.comp Computable.snd)
  have hg : Partrec₂ fun (x : ℕ × ℕ × ℕ) (v : ℕ) => Part.assert (v = x.2.2) fun _ => Part.some () :=
    (ComputablePred.to_re (p := fun q : (ℕ × ℕ × ℕ) × ℕ => q.2 = q.1.2.2)
      (PrimrecPred.computablePred
        (Primrec.eq.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))) 
  have := Partrec.dom_re (hf.bind hg)
  refine this.of_eq fun x => ?_
  exact ⟨fun ⟨hd, hp, _⟩ => ⟨hd, hp⟩, fun ⟨hd, hp⟩ => ⟨hd, hp, trivial⟩⟩

/-- A binary relation decidable in `X`, as an `X`-computable Boolean function of two arguments (the
form in which quoted facts about relations computable in `X`, such as the rank bound used for
`prop:Dp` (b), are stated). -/
theorem DecIn.exists_computableIn₂ {R : α → β → Prop} (h : DecIn X (fun x : α × β => R x.1 x.2)) :
    ∃ r : α → β → Bool, ComputableIn₂ {chi X} r ∧ ∀ a b, r a b = true ↔ R a b := by
  obtain ⟨f, hf, hfP⟩ := h
  exact ⟨fun a b => f (a, b), hf, fun a b => hfP (a, b)⟩

end Foundations
