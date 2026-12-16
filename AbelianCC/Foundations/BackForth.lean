import AbelianCC.Foundations.Notations
import AbelianCC.Foundations.Structures
import AbelianCC.Foundations.ETR
import AbelianCC.Foundations.CopyInvariance

/-!
# Back-and-forth relations and `prop:bfcat`

General foundations. This file imports only Mathlib,
RecTheBasics and `Foundations/` (`Notations.lean`, `Structures.lean`); it says nothing about abelian
groups.
Source: the paper, §2.2 ("Computability and back-and-forth relations") and
Proposition `prop:bfcat`.

**The relations (§2.2).** For structures `𝒜, ℬ` in the same language and tuples `ā ∈ 𝒜`, `b̄ ∈ ℬ` of
the same length:
`(𝒜, ā) ∼_0 (ℬ, b̄)` iff `ā` and `b̄` satisfy the same atomic formulas; for `γ > 0`,
`(𝒜, ā) ∼_γ (ℬ, b̄)` iff `(𝒜, ā) ∼_0 (ℬ, b̄)` and for every `δ < γ`: for every tuple `c̄` in `𝒜`
there is `d̄` in `ℬ` with `(𝒜, ā c̄) ∼_δ (ℬ, b̄ d̄)`, and for every `d̄` in `ℬ` there is such a
`c̄`. "These relations decrease with `γ`, are equivalence relations, and are preserved by
isomorphisms."

Formalisation. Structures are `RelStr A = ℕ → Set (List A)` (`Structures.lean`): symbol `i` is the
set `S i` of tuples that satisfy it; tuples are lists.
* `AtomEq S T l m`: `l` (in `(A, S)`) and `m` (in `(B, T)`) satisfy the same atomic formulas in the
  variables `x₀, x₁, …` (`xⱼ` = the `j`-th entry): they have the same length, the same equalities
  `xⱼ = x_k`, and every `R_i(x_{j₁}, …, x_{j_n})` (a list `js` of positions) holds for both or for
  neither. Positions past the end make an atomic formula false on both sides (the lengths are
  equal).
* `BFRel S T γ l m` is `(A, S, l) ∼_γ (B, T, m)`, by well-founded recursion on `γ : Ordinal.{0}`
  (the ordinals of notations, `ordO`, live in `Ordinal.{0}`). Its defining equation is `bfRel_iff`;
  the extensions `c̄`, `d̄` are arbitrary finite tuples, as in the paper. Then: `bfRel_zero_iff`,
  `BFRel.mono` (decreasing), `bfRel_succ_iff`, `bfRel_limit_iff`, `bfRel_refl`, `BFRel.symm`,
  `BFRel.trans` (equivalence relations), `bfRel_map_of_isRelIso` and `bfRel_congr` (preserved by
  isomorphisms).

**Proposition `prop:bfcat`.** *Let `𝒜` be a computable structure and `γ` a computable ordinal such
that any two tuples `ā, ā'` of `𝒜` with `ā ∼_γ ā'` are automorphic. Then for every copy `ℬ` of `𝒜`
there is an isomorphism `𝒜 → ℬ` computable in `D(ℬ)^(2·γ+2)`. In particular, `𝒜` is relatively
hyperarithmetically categorical, at a level that depends only on `γ`.*

Formalisation (`bfcat`): `γ = |a|` for a notation `a ∈ O` (`ordO a`); the level is a notation
`b ∈ O` with `|b| = 2·|a| + 2` that depends only on `a` (it is chosen before the structure). As in
`Structures.lean`, the computable structure `𝒜` is a computable copy `e₀ : ℕ ≃ A` of `(A, S)`, a
copy `ℬ` is any `e : ℕ ≃ A`, and an isomorphism from the copy `e₀` onto the copy `e` is a map
`e.symm ∘ σ ∘ e₀` with `σ` an automorphism of `(A, S)`; `D(ℬ)^(b)` is `hjump (diag S e) b`.
Corollaries: `isRelCatAt_of_bf` (`IsRelCatAt S b` with `|b| = 2·|a| + 2`) and `isRelHypCat_of_bf`.

The complexity bound in the proof is a lemma of its own (`exists_bfCompl_code`): for copies `e₁, e₂`
whose atomic diagrams are computable in `X`, the complement of `∼_|a|` between them is c.e. in
`X^(t(a))`, uniformly in `a ∈ O`, where `t` is the index of `exists_notation_two_mul_add_one`
(`twoMulAddOneIdx`): `|t(a)| = 2·|a| + 1`. Pairs of tuples of the copies are coded by
`k = ⟨⌜l⌝, ⌜m⌝⟩` (`tupFst k = l`, `tupSnd k = m`).

**Proof plan.**
* Basic lemmas: from `bfRel_iff` by induction on `γ` (`WellFoundedLT.induction`). For
  `bfRel_succ_iff` use `BFRel.mono` (a forth/back step for `δ` gives one for every `δ' ≤ δ`); for
  `bfRel_limit_iff` use that `δ < γ` gives `Order.succ δ < γ` at a successor-limit `γ`. `AtomEq` of
  an extension gives `AtomEq` of the prefix, and tuples of different lengths are never `AtomEq`.
  Preservation by isomorphisms: for `f` an isomorphism, `(l, l.map f)` is in `∼_γ` for every `γ`
  (forth with `d = c.map f`, back with `c = d.map f.symm`); then `bfRel_congr` by `trans`/`symm`.
* `exists_bfCompl_code`: effective transfinite recursion (`etr`, `ETR.lean`) with
  `P i a c` = "for every `v ∈ φ_t(a)`, the oracle program `c` halts on `k` relative to `X^(v)` iff
  `k` codes a pair not in `∼_|a|`". Base `a = 1` (`t(1) = 2`, `X^(2) = X'`): `¬∼_0` is `¬AtomEq`,
  c.e. in `X` (search for a mismatched equality or atomic formula, using the reductions of the two
  diagrams to `X`), hence c.e. in `X'` (`exists_le_jump_code`). Successor `a = 2^b`
  (`t(a) = 2^(2^(t b))`, so `X^(t a) = Y''` for `Y = X^(t b)`, `hjump_succ`): `¬AtomEq(l, m)`
  implies `¬∼_δ(l c̄, m d̄)` for all `c̄, d̄`, so by `bfRel_succ_iff`
  `¬∼_{δ+1}(l, m) ⟺ (∃ c̄ ∀ d̄ ¬∼_δ(l c̄, m d̄)) ∨ (∃ d̄ ∀ c̄ ¬∼_δ(l c̄, m d̄))`. Membership in a
  set c.e. in `Y` is decided by `Y'` (`dom_oeval_iff_jump`); `∃ d̄ ∼_δ(…)` is then c.e. in `Y'`,
  decided by `Y''`; and the outer `∃ c̄` is a search relative to `Y''`. All codes are built
  primitive recursively from the code for `b` (`plug`, `Code.comp`, `query`, `rfind'`; compare
  `exists_jump_mono_code`, `limCode`). Limit `a = 3·5^e` (`t(a) = 2^(3·5^e')` with
  `φ_{e'}(n) = t(φ_e(n))`): `¬∼_λ = ⋃_n ¬∼_{|φ_e(n)|}` (`bfRel_limit_iff`, `BFRel.mono`,
  `ordO_lim`); the `n`-th set is c.e. in the column `X^(φ_{e'}(n))` of `X^(3·5^e')` (query
  `⟨φ_{e'}(n), x⟩`, which is `<_O 3·5^e'`; `hjump_eq`), so each membership is decided by
  `(X^(3·5^e'))' = X^(t a)`, and the union is a search over `n` relative to `X^(t a)`.
* `bfcat`: take `b = 2^v` with `v ∈ φ_t(a)`, so `|b| = (2·|a| + 1) + 1` (`ordO_two_pow`). With
  `X = D(e)` and `e₁ = e₀` (computable), `e₂ = e`, the set `I` of pairs `(l, m)` of tuples of the
  copies with `BFRel S S |a| (l.map e₀) (m.map e)` is decidable in `X^(b) = (X^(v))'`. `I` has the
  one-point back-and-forth property (paper's proof: if `(l, m) ∈ I`, then `l.map e₀ ∼ m.map e` in
  `(A, S)`, an automorphism `σ` maps one to the other, and `d = e.symm (σ (e₀ c))` extends;
  symmetrically; uses `bfRel_refl`/`bfRel_map_of_isRelIso`), and `(∅, ∅) ∈ I` (`bfRel_refl`). Build
  pairs `(l_s, m_s) ∈ I` by alternately adding the least new element on each side (search with the
  oracle `I`; `TotIn`, `totIn_comp`, `iterate_totIn` from RecTheBasics, as in
  `AbelianCC/ForthCriterion.lean`); their union is a bijection `f : ℕ → ℕ` computable in `X^(b)`
  which preserves every relation (`AtomEq` at each stage), and `σ = e ∘ f ∘ e₀.symm` is the
  automorphism.
-/

namespace Foundations

open Nat.Partrec CETheory KPComplete

universe u v w

section Relations

variable {A : Type u} {B : Type v} {C : Type w}

/-- `l` (a tuple of `(A, S)`) and `m` (a tuple of `(B, T)`) satisfy the same atomic formulas: the
same length, the same equalities between entries, and for every relation symbol `i` and list of
positions `js`, `R_i` holds of the entries of `l` at `js` iff it holds of the entries of `m` at `js`
(false on both sides if a position is past the end). -/
def AtomEq (S : RelStr A) (T : RelStr B) (l : List A) (m : List B) : Prop :=
  l.length = m.length ∧ (∀ j k : ℕ, l[j]? = l[k]? ↔ m[j]? = m[k]?) ∧
    ∀ (i : ℕ) (js : List ℕ), (∃ xs ∈ S i, js.map (fun j => l[j]?) = xs.map some) ↔
      (∃ ys ∈ T i, js.map (fun j => m[j]?) = ys.map some)

/-- The back-and-forth relation `(A, S, l) ∼_γ (B, T, m)` of §2.2: `AtomEq S T l m`, and for every
`δ < γ`, every tuple `c` of `A` has a tuple `d` of `B` with `(l ++ c) ∼_δ (m ++ d)`, and every `d`
has such a `c`. -/
def BFRel (S : RelStr A) (T : RelStr B) (γ : Ordinal.{0}) (l : List A) (m : List B) : Prop :=
  AtomEq S T l m ∧ ∀ δ < γ, (∀ c : List A, ∃ d : List B, BFRel S T δ (l ++ c) (m ++ d)) ∧
    ∀ d : List B, ∃ c : List A, BFRel S T δ (l ++ c) (m ++ d)
termination_by γ

/-- The defining equation of `∼_γ`. -/
theorem bfRel_iff (S : RelStr A) (T : RelStr B) (γ : Ordinal.{0}) (l : List A) (m : List B) :
    BFRel S T γ l m ↔ AtomEq S T l m ∧ ∀ δ < γ,
      (∀ c : List A, ∃ d : List B, BFRel S T δ (l ++ c) (m ++ d)) ∧
        ∀ d : List B, ∃ c : List A, BFRel S T δ (l ++ c) (m ++ d) := by
  rw [BFRel]

theorem BFRel.atomEq {S : RelStr A} {T : RelStr B} {γ : Ordinal.{0}} {l : List A} {m : List B}
    (h : BFRel S T γ l m) : AtomEq S T l m :=
  ((bfRel_iff S T γ l m).1 h).1

/-- `∼_0` is "same atomic formulas". -/
theorem bfRel_zero_iff (S : RelStr A) (T : RelStr B) (l : List A) (m : List B) :
    BFRel S T 0 l m ↔ AtomEq S T l m := by
  rw [bfRel_iff]
  simp

/-- The relations decrease with `γ`. -/
theorem BFRel.mono {S : RelStr A} {T : RelStr B} {δ γ : Ordinal.{0}} (hδγ : δ ≤ γ) {l : List A}
    {m : List B} (h : BFRel S T γ l m) : BFRel S T δ l m := by
  rw [bfRel_iff] at h ⊢
  exact ⟨h.1, fun ε hε => h.2 ε (lt_of_lt_of_le hε hδγ)⟩

/-- The successor step: `∼_{γ+1}` is `∼_0` together with forth and back for `∼_γ`. -/
theorem bfRel_succ_iff (S : RelStr A) (T : RelStr B) (γ : Ordinal.{0}) (l : List A) (m : List B) :
    BFRel S T (Order.succ γ) l m ↔ AtomEq S T l m ∧
      (∀ c : List A, ∃ d : List B, BFRel S T γ (l ++ c) (m ++ d)) ∧
        ∀ d : List B, ∃ c : List A, BFRel S T γ (l ++ c) (m ++ d) := by
  constructor
  · intro h
    exact ⟨h.atomEq, ((bfRel_iff S T _ l m).1 h).2 γ (Order.lt_succ γ)⟩
  · rintro ⟨hat, hf, hb⟩
    rw [bfRel_iff]
    refine ⟨hat, fun δ hδ => ?_⟩
    have hδ' : δ ≤ γ := Order.lt_succ_iff.1 hδ
    refine ⟨fun c => ?_, fun d => ?_⟩
    · obtain ⟨d, hd⟩ := hf c
      exact ⟨d, BFRel.mono hδ' hd⟩
    · obtain ⟨c, hc⟩ := hb d
      exact ⟨c, BFRel.mono hδ' hc⟩

/-- The limit step: at a limit ordinal `λ`, `∼_λ` is the intersection of the `∼_δ`, `δ < λ`. -/
theorem bfRel_limit_iff (S : RelStr A) (T : RelStr B) {γ : Ordinal.{0}} (hγ : Order.IsSuccLimit γ)
    (l : List A) (m : List B) : BFRel S T γ l m ↔ ∀ δ < γ, BFRel S T δ l m := by
  constructor
  · intro h δ hδ
    exact BFRel.mono hδ.le h
  · intro h
    rw [bfRel_iff]
    have hpos : (0 : Ordinal.{0}) < γ := (bot_le : (⊥ : Ordinal.{0}) ≤ γ).lt_of_ne
        (fun h0 => hγ.not_isMin (h0 ▸ isMin_bot))
    refine ⟨((bfRel_zero_iff S T l m).1 (h 0 hpos)), fun δ hδ => ?_⟩
    have := (bfRel_succ_iff S T δ l m).1 (h _ (hγ.succ_lt hδ))
    exact this.2

theorem atomEq_refl (S : RelStr A) (l : List A) : AtomEq S S l l :=
  ⟨rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

theorem AtomEq.symm {S : RelStr A} {T : RelStr B} {l : List A} {m : List B} (h : AtomEq S T l m) :
    AtomEq T S m l :=
  ⟨h.1.symm, fun j k => (h.2.1 j k).symm, fun i js => (h.2.2 i js).symm⟩

theorem AtomEq.trans {S : RelStr A} {T : RelStr B} {U : RelStr C} {l : List A} {m : List B}
    {n : List C} (h₁ : AtomEq S T l m) (h₂ : AtomEq T U m n) : AtomEq S U l n :=
  ⟨h₁.1.trans h₂.1, fun j k => (h₁.2.1 j k).trans (h₂.2.1 j k), fun i js =>
      (h₁.2.2 i js).trans (h₂.2.2 i js)⟩

theorem atomEq_map_of_isRelIso {S : RelStr A} {T : RelStr B} {f : A ≃ B} (hf : IsRelIso S T f)
    (l : List A) : AtomEq S T l (l.map f) := by
  refine ⟨by simp, fun j k => ?_, fun i js => ?_⟩
  · simp only [List.getElem?_map]
    constructor
    · intro h; rw [h]
    · intro h
      have := congrArg (Option.map f.symm) h
      simpa using this
  · have key : js.map (fun j => (l.map f)[j]?) = (js.map (fun j => l[j]?)).map (Option.map f) := by
      simp [List.map_map, Function.comp_def]
    rw [key]
    constructor
    · rintro ⟨xs, hxs, h⟩
      refine ⟨xs.map f, (hf i xs).1 hxs, ?_⟩
      rw [h]; simp [List.map_map, Function.comp_def]
    · rintro ⟨ys, hys, h⟩
      refine ⟨ys.map f.symm, ?_, ?_⟩
      · rw [hf i]; simpa [List.map_map, Function.comp_def] using hys
      · generalize js.map (fun j => l[j]?) = P at h ⊢
        have e1 : (Option.map f.symm ∘ Option.map f : Option A → Option A) = id := by
          funext x; cases x <;> simp
        have hP : P = (P.map (Option.map f)).map (Option.map f.symm) := by
          rw [List.map_map, e1, List.map_id]
        rw [hP, h]
        simp [List.map_map, Function.comp_def]

/-- Reflexivity. -/
theorem bfRel_refl (S : RelStr A) (γ : Ordinal.{0}) (l : List A) : BFRel S S γ l l := by
  induction γ using WellFoundedLT.induction generalizing l with
  | _ γ ih =>
    rw [bfRel_iff]
    refine ⟨atomEq_refl S l, fun δ hδ => ⟨fun c => ⟨c, ih δ hδ _⟩, fun d => ⟨d, ih δ hδ _⟩⟩⟩

/-- Symmetry. -/
theorem BFRel.symm {S : RelStr A} {T : RelStr B} {γ : Ordinal.{0}} {l : List A} {m : List B}
    (h : BFRel S T γ l m) : BFRel T S γ m l := by
  induction γ using WellFoundedLT.induction generalizing l m with
  | _ γ ih =>
    rw [bfRel_iff] at h ⊢
    refine ⟨h.1.symm, fun δ hδ => ⟨fun d => ?_, fun c => ?_⟩⟩
    · obtain ⟨c, hc⟩ := (h.2 δ hδ).2 d
      exact ⟨c, ih δ hδ hc⟩
    · obtain ⟨d, hd⟩ := (h.2 δ hδ).1 c
      exact ⟨d, ih δ hδ hd⟩

/-- Transitivity. -/
theorem BFRel.trans {S : RelStr A} {T : RelStr B} {U : RelStr C} {γ : Ordinal.{0}} {l : List A}
    {m : List B} {n : List C} (h₁ : BFRel S T γ l m) (h₂ : BFRel T U γ m n) : BFRel S U γ l n := by
  induction γ using WellFoundedLT.induction generalizing l m n with
  | _ γ ih =>
    rw [bfRel_iff] at h₁ h₂ ⊢
    refine ⟨h₁.1.trans h₂.1, fun δ hδ => ⟨fun c => ?_, fun d => ?_⟩⟩
    · obtain ⟨d, hd⟩ := (h₁.2 δ hδ).1 c
      obtain ⟨d', hd'⟩ := (h₂.2 δ hδ).1 d
      exact ⟨d', ih δ hδ hd hd'⟩
    · obtain ⟨c, hc⟩ := (h₂.2 δ hδ).2 d
      obtain ⟨c', hc'⟩ := (h₁.2 δ hδ).2 c
      exact ⟨c', ih δ hδ hc' hc⟩

/-- Preservation by isomorphisms: an isomorphism maps every tuple to a `∼_γ`-equivalent one, for
every `γ`. -/
theorem bfRel_map_of_isRelIso {S : RelStr A} {T : RelStr B} {f : A ≃ B} (hf : IsRelIso S T f)
    (γ : Ordinal.{0}) (l : List A) : BFRel S T γ l (l.map f) := by
  induction γ using WellFoundedLT.induction generalizing l with
  | _ γ ih =>
    rw [bfRel_iff]
    refine ⟨atomEq_map_of_isRelIso hf l, fun δ hδ =>
        ⟨fun c => ⟨c.map f, ?_⟩, fun d => ⟨d.map f.symm, ?_⟩⟩⟩
    · have := ih δ hδ (l ++ c)
      simpa [List.map_append] using this
    · have := ih δ hδ (l ++ d.map f.symm)
      simpa [List.map_append, List.map_map, Function.comp_def] using this

/-- Preservation by isomorphisms, both sides at once. -/
theorem bfRel_congr {A' : Type u} {B' : Type v} {S : RelStr A} {S' : RelStr A'} {T : RelStr B}
    {T' : RelStr B'} {f : A ≃ A'} {g : B ≃ B'} (hf : IsRelIso S S' f) (hg : IsRelIso T T' g)
    (γ : Ordinal.{0}) (l : List A) (m : List B) : BFRel S T γ l m ↔
    BFRel S' T' γ (l.map f) (m.map g) := by
  have h1 : BFRel S S' γ l (l.map f) := bfRel_map_of_isRelIso hf γ l
  have h2 : BFRel T T' γ m (m.map g) := bfRel_map_of_isRelIso hg γ m
  constructor
  · intro h
    exact (h1.symm.trans h).trans h2
  · intro h
    exact (h1.trans h).trans h2.symm

theorem getElem?_append_eq_of_lt {α : Type*} {l : List α} (c : List α) {i : ℕ} (h : i < l.length) :
    (l ++ c)[i]? = l[i]? := by
  rw [List.getElem?_append_left h]

theorem not_exists_atom_of_oob {α : Type*} {js : List ℕ} {j : ℕ} (n : List α) (R : Set (List α))
    (hn : n.length ≤ j) (hjm : j ∈ js) : ¬ ∃ xs ∈ R, js.map (fun j => n[j]?) = xs.map some := by
  rintro ⟨xs, -, hx⟩
  have : (Option.none : Option α) ∈ js.map (fun j => n[j]?) :=
    List.mem_map.2 ⟨j, hjm, List.getElem?_eq_none hn⟩
  rw [hx] at this
  simp at this

theorem atomEq_of_append {S : RelStr A} {T : RelStr B} {l c : List A} {m d : List B}
    (hlen : l.length = m.length) (h : AtomEq S T (l ++ c) (m ++ d)) : AtomEq S T l m := by
  obtain ⟨-, h2, h3⟩ := h
  refine ⟨hlen, fun j k => ?_, fun i js => ?_⟩
  · have key := h2 j k
    by_cases hj : j < l.length <;> by_cases hk : k < l.length
    · rw [getElem?_append_eq_of_lt c hj, getElem?_append_eq_of_lt c hk,
        getElem?_append_eq_of_lt d (hlen ▸ hj), getElem?_append_eq_of_lt d (hlen ▸ hk)] at key
      exact key
    · have h1 : l[k]? = Option.none := List.getElem?_eq_none (by omega)
      have h2' : m[k]? = Option.none := List.getElem?_eq_none (by omega)
      have h3 : l[j]? ≠ Option.none := by simpa [List.getElem?_eq_none_iff] using hj
      have h4 : m[j]? ≠ Option.none := by simpa [List.getElem?_eq_none_iff, ← hlen] using hj
      rw [h1, h2']
      constructor
      · intro h; exact absurd h h3
      · intro h; exact absurd h h4
    · have h1 : l[j]? = Option.none := List.getElem?_eq_none (by omega)
      have h2' : m[j]? = Option.none := List.getElem?_eq_none (by omega)
      have h3 : l[k]? ≠ Option.none := by simpa [List.getElem?_eq_none_iff] using hk
      have h4 : m[k]? ≠ Option.none := by simpa [List.getElem?_eq_none_iff, ← hlen] using hk
      rw [h1, h2']
      constructor
      · intro h; exact absurd h.symm h3
      · intro h; exact absurd h.symm h4
    · have h1 : l[j]? = Option.none := List.getElem?_eq_none (by omega)
      have h2' : m[j]? = Option.none := List.getElem?_eq_none (by omega)
      have h3 : l[k]? = Option.none := List.getElem?_eq_none (by omega)
      have h4 : m[k]? = Option.none := List.getElem?_eq_none (by omega)
      rw [h1, h2', h3, h4]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
  · have key := h3 i js
    by_cases hjs : ∀ j ∈ js, j < l.length
    · have e1 : js.map (fun j => (l ++ c)[j]?) = js.map (fun j => l[j]?) :=
        List.map_congr_left fun j hj => getElem?_append_eq_of_lt c (hjs j hj)
      have e2 : js.map (fun j => (m ++ d)[j]?) = js.map (fun j => m[j]?) :=
        List.map_congr_left fun j hj => getElem?_append_eq_of_lt d (hlen ▸ hjs j hj)
      rw [e1, e2] at key
      exact key
    · push Not at hjs
      obtain ⟨j, hj, hjl⟩ := hjs
      constructor
      · intro h; exact absurd h (not_exists_atom_of_oob l _ hjl hj)
      · intro h; exact absurd h (not_exists_atom_of_oob m _ (by omega) hj)

/-- The failure of `∼_{γ+1}` as a `Σ₂`-type combination of failures of `∼_γ`. -/
theorem bfRel_not_succ_iff (S : RelStr A) (T : RelStr B) (γ : Ordinal.{0}) (l : List A)
    (m : List B) : ¬ BFRel S T (Order.succ γ) l m ↔
      (∃ c : List A, ∀ d : List B, ¬ BFRel S T γ (l ++ c) (m ++ d)) ∨
        ∃ d : List B, ∀ c : List A, ¬ BFRel S T γ (l ++ c) (m ++ d) := by
  rw [bfRel_succ_iff]
  constructor
  · intro h
    by_cases hA : AtomEq S T l m
    · by_cases hF : ∀ c : List A, ∃ d : List B, BFRel S T γ (l ++ c) (m ++ d)
      · have hB : ¬ ∀ d : List B, ∃ c : List A, BFRel S T γ (l ++ c) (m ++ d) := fun hB =>
          h ⟨hA, hF, hB⟩
        push Not at hB
        exact Or.inr hB
      · push Not at hF
        exact Or.inl hF
    · rcases lt_trichotomy l.length m.length with hlt | heq | hgt
      · refine Or.inl ⟨[], fun d hd => ?_⟩
        have := hd.atomEq.1
        simp at this
        omega
      · refine Or.inl ⟨[], fun d hd => hA (atomEq_of_append heq hd.atomEq)⟩
      · refine Or.inr ⟨[], fun c hc => ?_⟩
        have := hc.atomEq.1
        simp at this
        omega
  · rintro (⟨c, hc⟩ | ⟨d, hd⟩) ⟨-, hF, hB⟩
    · obtain ⟨d, hd⟩ := hF c
      exact hc d hd
    · obtain ⟨c, hc⟩ := hB d
      exact hd c hc

end Relations

section Complexity

/-- The first tuple coded by `k = ⟨⌜l⌝, ⌜m⌝⟩`. -/
def tupFst (k : ℕ) : List ℕ := Denumerable.ofNat (List ℕ) k.unpair.1

/-- The second tuple coded by `k = ⟨⌜l⌝, ⌜m⌝⟩`. -/
def tupSnd (k : ℕ) : List ℕ := Denumerable.ofNat (List ℕ) k.unpair.2

theorem tupFst_pair (l m : List ℕ) : tupFst (Nat.pair (Encodable.encode l) (Encodable.encode m)) =
    l := by
  simp [tupFst]

theorem tupSnd_pair (l m : List ℕ) : tupSnd (Nat.pair (Encodable.encode l) (Encodable.encode m)) =
    m := by
  simp [tupSnd]

/-- The index `t` of `exists_notation_two_mul_add_one`: `t(a)` is a notation for `2·|a| + 1`, of the
shape stated there. -/
noncomputable def twoMulAddOneIdx : ℕ := exists_notation_two_mul_add_one.choose

theorem twoMulAddOneIdx_spec : ∀ a, InO a → ∃ v ∈ phi twoMulAddOneIdx a,
    InO v ∧ ordO v = 2 * ordO a + 1 ∧ (∀ b, LtO b a → ∀ w ∈ phi twoMulAddOneIdx b, LtO w v) ∧
    (a = 1 → v = 2) ∧
    (∀ c, a = 2 ^ c → InO c → ∃ w ∈ phi twoMulAddOneIdx c, v = 2 ^ 2 ^ w) ∧
    (∀ e, a = 3 * 5 ^ e → ∃ e', v = 2 ^ (3 * 5 ^ e') ∧ InO (3 * 5 ^ e') ∧
      ∀ n, ∃ w ∈ phi e n, phi e' n = phi twoMulAddOneIdx w) :=
  exists_notation_two_mul_add_one.choose_spec

section CodeAux

namespace BFAux

/-- An ordinary function `g r x` depending on a code `r` is computed by a lifted code obtained
primitive recursively from `r`. -/
theorem exists_param_code {g : Code → ℕ → ℕ} (hg : Primrec₂ g) :
    ∃ P : Code → Code, Primrec P ∧ ∀ (Q : PF) (r : Code) (x : ℕ), oeval Q (P r) x =
    Part.some (g r x) := by
  let gz : ℕ → ℕ := fun z => g (Code.ofNatCode (Nat.unpair z).1) (Nat.unpair z).2
  have hgz : Primrec gz :=
    hg.comp (primrec_ofNatCode.comp (Primrec.fst.comp Primrec.unpair))
        (Primrec.snd.comp Primrec.unpair)
  obtain ⟨gc, hgc⟩ := exists_code_of_primrec hgz
  refine ⟨fun r => Code.comp (lift gc) (Code.pair (Code.const (Encodable.encode r)) Code.id), ?_,
      ?_⟩
  · exact Code.primrec₂_comp.comp (Primrec.const (lift gc))
      (Code.primrec₂_pair.comp (Code.primrec_const.comp Primrec.encode) (Primrec.const Code.id))
  · intro Q r x
    rw [oeval_comp_lift Q hgc _ x _ (oeval_pair_const_id Q _ x)]
    simp [gz, code_roundtrip]

open Classical in
/-- The halting test: with the jump as oracle, `H r` answers `1` on `x` iff the program `r` halts on
`x`. -/
theorem exists_haltTest : ∃ H : Code → Code, Primrec H ∧ ∀ (Y : ℕ → Bool) (r : Code) (x : ℕ),
    oeval (chi (jump Y)) (H r) x = Part.some (if (oeval (chi Y) r x).Dom then 1 else 0) := by
  have hg : Primrec₂ (fun (r : Code) (x : ℕ) => Encodable.encode (Code.comp r (Code.const x))) :=
    Primrec.encode.comp (Code.primrec₂_comp.comp Primrec.fst (Code.primrec_const.comp Primrec.snd))
  obtain ⟨P, hP, hPe⟩ := exists_param_code hg
  refine ⟨fun r => Code.comp query (P r), Code.primrec₂_comp.comp (Primrec.const query) hP,
      fun Y r x => ?_⟩
  rw [oeval_query_comp _ _ x _ (hPe _ r x)]
  by_cases h : (oeval (chi Y) r x).Dom
  · have := (dom_oeval_iff_jump Y r x).1 h
    simp [h, this, bitNat]
  · have : jump Y (Encodable.encode (Code.comp r (Code.const x))) ≠ true := fun h' =>
      h ((dom_oeval_iff_jump Y r x).2 h')
    simp [h, bitNat, Bool.eq_false_iff.mpr this]

theorem primrec_mu : Primrec mu := by
  unfold mu
  exact Code.primrec₂_comp.comp
    (Code.primrec_rfind'.comp (Code.primrec₂_comp.comp (Primrec.const Code.id) Primrec.id))
    (Primrec.const _)

theorem dom_mu_iff (Q : PF) (f : Code) (a : ℕ) (htot : ∀ n, ∃ y, oeval Q f (Nat.pair a n) =
    Part.some y) : (oeval Q (mu f) a).Dom ↔ ∃ n, oeval Q f (Nat.pair a n) = Part.some 0 := by
  rw [oeval_mu]
  refine Nat.rfind_dom'.trans ?_
  constructor
  · rintro ⟨n, hn, -⟩
    refine ⟨n, ?_⟩
    obtain ⟨y, hy⟩ := htot n
    rw [hy] at hn
    have : y = 0 := by simpa using hn
    rw [hy, this]
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_, fun {m} _ => ?_⟩
    · rw [hn]; simp
    · obtain ⟨y, hy⟩ := htot m
      rw [hy]; simp

open Classical in
/-- The program `⟨z, m⟩ ↦ ρ z m` and the doubly-nested test: with the oracle `Y''`, `E r` answers
`0` on `z` iff `r` halts (relative to `Y`) on `ρ z m` for every `m`. -/
theorem exists_forallCode (ρ : ℕ → ℕ → ℕ) (hρ : Primrec₂ ρ) :
    ∃ E : Code → Code, Primrec E ∧ ∀ (Y : ℕ → Bool) (r : Code) (z : ℕ),
      oeval (chi (jump (jump Y))) (E r) z =
        Part.some (if ∀ m, (oeval (chi Y) r (ρ z m)).Dom then 0 else 1) := by
  obtain ⟨H, hHp, hH⟩ := exists_haltTest
  obtain ⟨ρc, hρc⟩ := exists_code_of_primrec (f := fun w => ρ (Nat.unpair w).1 (Nat.unpair w).2)
    (hρ.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))
  refine ⟨fun r => H (mu (Code.comp (H r) (lift ρc))), ?_, fun Y r z => ?_⟩
  · exact hHp.comp (primrec_mu.comp (Code.primrec₂_comp.comp hHp (Primrec.const _)))
  · rw [hH]
    have hf : ∀ m, oeval (chi (jump Y)) (Code.comp (H r) (lift ρc)) (Nat.pair z m) =
        Part.some (if (oeval (chi Y) r (ρ z m)).Dom then 1 else 0) := by
      intro m
      rw [oeval_comp, oeval_lift, hρc]
      simp [hH]
    have hdom : (oeval (chi (jump Y)) (mu (Code.comp (H r) (lift ρc))) z).Dom ↔
        ∃ m, ¬ (oeval (chi Y) r (ρ z m)).Dom := by
      rw [dom_mu_iff _ _ _ (fun m => ⟨_, hf m⟩)]
      refine exists_congr fun m => ?_
      rw [hf m]
      by_cases h : (oeval (chi Y) r (ρ z m)).Dom <;> simp [h]
    by_cases h : ∀ m, (oeval (chi Y) r (ρ z m)).Dom
    · have : ¬ (oeval (chi (jump Y)) (mu (Code.comp (H r) (lift ρc))) z).Dom := by
        rw [hdom, not_exists]; exact fun m hm => hm (h m)
      simp [this, h]
    · have h' : (oeval (chi (jump Y)) (mu (Code.comp (H r) (lift ρc))) z).Dom := by
        rw [hdom]; push Not at h; exact h
      simp [h', h]

/-- The question asked in the forth direction: the pair `(l ++ c, m ++ d)` with
`z = ⟨⌜(l, m)⌝, ⌜c⌝⟩`, `d = ⌜m'⌝`. -/
def extL (z m : ℕ) : ℕ :=
  Nat.pair (Encodable.encode (tupFst z.unpair.1 ++ Denumerable.ofNat (List ℕ) z.unpair.2))
    (Encodable.encode (tupSnd z.unpair.1 ++ Denumerable.ofNat (List ℕ) m))

/-- The question asked in the back direction. -/
def extR (z m : ℕ) : ℕ :=
  Nat.pair (Encodable.encode (tupFst z.unpair.1 ++ Denumerable.ofNat (List ℕ) m))
    (Encodable.encode (tupSnd z.unpair.1 ++ Denumerable.ofNat (List ℕ) z.unpair.2))

theorem primrec_tupFst : Primrec tupFst :=
  (Primrec.ofNat (List ℕ)).comp (Primrec.fst.comp Primrec.unpair)

theorem primrec_tupSnd : Primrec tupSnd :=
  (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp Primrec.unpair)

theorem primrec_extL : Primrec₂ extL := by
  have h1 : Primrec₂ (fun (z _ : ℕ) => tupFst z.unpair.1) :=
    (primrec_tupFst.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)))
  have h2 : Primrec₂ (fun (z _ : ℕ) => Denumerable.ofNat (List ℕ) z.unpair.2) :=
    (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
  have h3 : Primrec₂ (fun (z _ : ℕ) => tupSnd z.unpair.1) :=
    (primrec_tupSnd.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)))
  have h4 : Primrec₂ (fun (_ m : ℕ) => Denumerable.ofNat (List ℕ) m) :=
    (Primrec.ofNat (List ℕ)).comp Primrec.snd
  exact Primrec₂.natPair.comp (Primrec.encode.comp (Primrec.list_append.comp h1 h2))
    (Primrec.encode.comp (Primrec.list_append.comp h3 h4))

theorem primrec_extR : Primrec₂ extR := by
  have h1 : Primrec₂ (fun (z _ : ℕ) => tupFst z.unpair.1) :=
    (primrec_tupFst.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)))
  have h2 : Primrec₂ (fun (z _ : ℕ) => Denumerable.ofNat (List ℕ) z.unpair.2) :=
    (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
  have h3 : Primrec₂ (fun (z _ : ℕ) => tupSnd z.unpair.1) :=
    (primrec_tupSnd.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)))
  have h4 : Primrec₂ (fun (_ m : ℕ) => Denumerable.ofNat (List ℕ) m) :=
    (Primrec.ofNat (List ℕ)).comp Primrec.snd
  exact Primrec₂.natPair.comp (Primrec.encode.comp (Primrec.list_append.comp h1 h4))
    (Primrec.encode.comp (Primrec.list_append.comp h3 h2))

/-- Pair of tuples coded by `k`. -/
theorem oeval_pair_vals (Q : PF) (f g : Code) (z a b : ℕ) (hf : oeval Q f z = Part.some a)
    (hg : oeval Q g z = Part.some b) : oeval Q (Code.pair f g) z = Part.some (Nat.pair a b) := by
  change (oeval Q f z).bind (fun u => (oeval Q g z).bind fun v => Part.some (Nat.pair u v)) = _
  rw [hf, hg]; simp

open Classical in
/-- The successor step at the level of codes. -/
theorem exists_succCode : ∃ F : Code → Code, Primrec F ∧ ∀ (Y : ℕ → Bool) (r : Code) (k : ℕ),
    (oeval (chi (jump (jump Y))) (F r) k).Dom ↔
      ((∃ n, ∀ m, (oeval (chi Y) r (extL (Nat.pair k n) m)).Dom) ∨
        ∃ n, ∀ m, (oeval (chi Y) r (extR (Nat.pair k n) m)).Dom) := by
  obtain ⟨E1, hE1p, hE1⟩ := exists_forallCode extL primrec_extL
  obtain ⟨E2, hE2p, hE2⟩ := exists_forallCode extR primrec_extR
  obtain ⟨mc, hmc⟩ := exists_code_of_primrec (f := fun w => (Nat.unpair w).1 * (Nat.unpair w).2)
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))
  refine ⟨fun r => mu (Code.comp (lift mc) (Code.pair (E1 r) (E2 r))), ?_, fun Y r k => ?_⟩
  · exact primrec_mu.comp (Code.primrec₂_comp.comp (Primrec.const _)
      (Code.primrec₂_pair.comp hE1p hE2p))
  · have hv : ∀ n, oeval (chi (jump (jump Y))) (Code.comp (lift mc) (Code.pair (E1 r) (E2 r)))
      (Nat.pair k n) =
        Part.some ((if ∀ m, (oeval (chi Y) r (extL (Nat.pair k n) m)).Dom then 0 else 1) *
          (if ∀ m, (oeval (chi Y) r (extR (Nat.pair k n) m)).Dom then 0 else 1)) := by
      intro n
      rw [oeval_comp_lift _ hmc _ _ _ (oeval_pair_vals _ _ _ _ _ _ (hE1 Y r _) (hE2 Y r _))]
      simp
    rw [dom_mu_iff _ _ _ (fun n => ⟨_, hv n⟩)]
    simp only [hv, Part.some_inj]
    constructor
    · rintro ⟨n, hn⟩
      by_cases h1 : ∀ m, (oeval (chi Y) r (extL (Nat.pair k n) m)).Dom
      · exact Or.inl ⟨n, h1⟩
      · by_cases h2 : ∀ m, (oeval (chi Y) r (extR (Nat.pair k n) m)).Dom
        · exact Or.inr ⟨n, h2⟩
        · simp [h1, h2] at hn
    · rintro (⟨n, h⟩ | ⟨n, h⟩)
      · exact ⟨n, by simp [h]⟩
      · exact ⟨n, by simp [h]⟩

end BFAux

end CodeAux

variable {A : Type u} {B : Type v}

namespace BFAux

theorem exists_ofNat_map {α : Type*} (e : ℕ ≃ α) (P : List α → Prop) :
    (∃ n : ℕ, P ((Denumerable.ofNat (List ℕ) n).map e)) ↔ ∃ c : List α, P c := by
  constructor
  · rintro ⟨n, hn⟩; exact ⟨_, hn⟩
  · rintro ⟨c, hc⟩
    refine ⟨Encodable.encode (c.map e.symm), ?_⟩
    simpa [Denumerable.ofNat_encode, List.map_map, Function.comp_def] using hc

theorem forall_ofNat_map {α : Type*} (e : ℕ ≃ α) (P : List α → Prop) :
    (∀ n : ℕ, P ((Denumerable.ofNat (List ℕ) n).map e)) ↔ ∀ c : List α, P c := by
  constructor
  · intro h c
    have := h (Encodable.encode (c.map e.symm))
    simpa [Denumerable.ofNat_encode, List.map_map, Function.comp_def] using this
  · intro h n; exact h _

theorem tupFst_extL (k n m : ℕ) :
    tupFst (extL (Nat.pair k n) m) = tupFst k ++ Denumerable.ofNat (List ℕ) n := by
  simp only [extL, Nat.unpair_pair]; exact tupFst_pair _ _

theorem tupSnd_extL (k n m : ℕ) :
    tupSnd (extL (Nat.pair k n) m) = tupSnd k ++ Denumerable.ofNat (List ℕ) m := by
  simp only [extL, Nat.unpair_pair]; exact tupSnd_pair _ _

theorem tupFst_extR (k n m : ℕ) :
    tupFst (extR (Nat.pair k n) m) = tupFst k ++ Denumerable.ofNat (List ℕ) m := by
  simp only [extR, Nat.unpair_pair]; exact tupFst_pair _ _

theorem tupSnd_extR (k n m : ℕ) :
    tupSnd (extR (Nat.pair k n) m) = tupSnd k ++ Denumerable.ofNat (List ℕ) n := by
  simp only [extR, Nat.unpair_pair]; exact tupSnd_pair _ _

/-- Semantics of the successor step: if the set of pairs accepted by `r` is the complement of `∼_γ`,
then the one accepted by the successor code is the complement of `∼_{γ+1}`. -/
theorem succ_sem (S : RelStr A) (T : RelStr B) (e₁ : ℕ ≃ A) (e₂ : ℕ ≃ B) (γ : Ordinal.{0})
    (D : ℕ → Prop) (hD : ∀ x, D x ↔ ¬ BFRel S T γ ((tupFst x).map e₁) ((tupSnd x).map e₂)) (k : ℕ) :
    ((∃ n, ∀ m, D (extL (Nat.pair k n) m)) ∨ ∃ n, ∀ m, D (extR (Nat.pair k n) m)) ↔
      ¬ BFRel S T (Order.succ γ) ((tupFst k).map e₁) ((tupSnd k).map e₂) := by
  rw [bfRel_not_succ_iff]
  have h1 : ∀ n m, D (extL (Nat.pair k n) m) ↔ ¬ BFRel S T γ
      ((tupFst k).map e₁ ++ (Denumerable.ofNat (List ℕ) n).map e₁)
      ((tupSnd k).map e₂ ++ (Denumerable.ofNat (List ℕ) m).map e₂) := by
    intro n m
    rw [hD, tupFst_extL, tupSnd_extL, List.map_append, List.map_append]
  have h2 : ∀ n m, D (extR (Nat.pair k n) m) ↔ ¬ BFRel S T γ
      ((tupFst k).map e₁ ++ (Denumerable.ofNat (List ℕ) m).map e₁)
      ((tupSnd k).map e₂ ++ (Denumerable.ofNat (List ℕ) n).map e₂) := by
    intro n m
    rw [hD, tupFst_extR, tupSnd_extR, List.map_append, List.map_append]
  simp only [h1, h2]
  have e1 : (∃ n, ∀ m, ¬ BFRel S T γ ((tupFst k).map e₁ ++ (Denumerable.ofNat (List ℕ) n).map e₁)
      ((tupSnd k).map e₂ ++ (Denumerable.ofNat (List ℕ) m).map e₂)) ↔
      ∃ c : List A, ∀ d : List B, ¬ BFRel S T γ ((tupFst k).map e₁ ++ c) ((tupSnd k).map e₂ ++ d) :=
    (exists_congr fun n => forall_ofNat_map e₂
      (fun d => ¬ BFRel S T γ ((tupFst k).map e₁ ++ (Denumerable.ofNat (List ℕ) n).map e₁)
        ((tupSnd k).map e₂ ++ d))).trans
      (exists_ofNat_map e₁
          (fun c => ∀ d : List B, ¬ BFRel S T γ ((tupFst k).map e₁ ++ c) ((tupSnd k).map e₂ ++ d)))
  have e2 : (∃ n, ∀ m, ¬ BFRel S T γ ((tupFst k).map e₁ ++ (Denumerable.ofNat (List ℕ) m).map e₁)
      ((tupSnd k).map e₂ ++ (Denumerable.ofNat (List ℕ) n).map e₂)) ↔
      ∃ d : List B, ∀ c : List A, ¬ BFRel S T γ ((tupFst k).map e₁ ++ c) ((tupSnd k).map e₂ ++ d) :=
    (exists_congr fun n => forall_ofNat_map e₁
      (fun c => ¬ BFRel S T γ ((tupFst k).map e₁ ++ c)
        ((tupSnd k).map e₂ ++ (Denumerable.ofNat (List ℕ) n).map e₂))).trans
      (exists_ofNat_map e₂
          (fun d => ∀ c : List A, ¬ BFRel S T γ ((tupFst k).map e₁ ++ c) ((tupSnd k).map e₂ ++ d)))
  rw [e1, e2]

end BFAux

namespace BFAux

/-! ### The atomic part: `¬AtomEq` is c.e. in the diagrams -/

/-- The witness of a failed equality clause. -/
def misEq (l m : List ℕ) (j j' : ℕ) : Prop := ¬ (l[j]? = l[j']? ↔ m[j]? = m[j']?)

/-- The witness of a failed atomic clause (`dS`, `dT` are the two diagrams). -/
def misAt (dS dT : ℕ → Bool) (l m : List ℕ) (i : ℕ) (js : List ℕ) : Prop :=
  (∀ x ∈ js, x < l.length) ∧
    dS (Nat.pair i (Encodable.encode (js.map (fun x => l.getD x 0)))) ≠
      dT (Nat.pair i (Encodable.encode (js.map (fun x => m.getD x 0))))

theorem map_getElem?_map {α : Type*} (e : ℕ ≃ α) (l js : List ℕ) (hjs : ∀ x ∈ js, x < l.length) :
    js.map (fun j => (l.map e)[j]?) = ((js.map (fun x => l.getD x 0)).map e).map some := by
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  have := hjs j hj
  simp [List.getElem?_map, List.getElem?_eq_getElem this]

theorem atom_iff_diag (S : RelStr A) (e : ℕ ≃ A) (l js : List ℕ) (hjs : ∀ x ∈ js, x < l.length)
    (i : ℕ) : (∃ xs ∈ S i, js.map (fun j => (l.map e)[j]?) = xs.map some) ↔
      diag S e (Nat.pair i (Encodable.encode (js.map (fun x => l.getD x 0)))) = true := by
  rw [diag_pair, map_getElem?_map e l js hjs]
  constructor
  · rintro ⟨xs, hxs, h⟩
    have : ((js.map (fun x => l.getD x 0)).map e) = xs :=
      (List.map_injective_iff.2 (Option.some_injective _)) h
    rwa [this]
  · intro h; exact ⟨_, h, rfl⟩

theorem getElem?_map_eq_iff {α : Type*} (e : ℕ ≃ α) (l : List ℕ) (j j' : ℕ) :
    (l.map e)[j]? = (l.map e)[j']? ↔ l[j]? = l[j']? := by
  simp only [List.getElem?_map]
  constructor
  · intro h
    have := congrArg (Option.map e.symm) h
    simpa using this
  · intro h; rw [h]

theorem not_atomEq_iff (S : RelStr A) (T : RelStr B) (e₁ : ℕ ≃ A) (e₂ : ℕ ≃ B) (l m : List ℕ) :
    ¬ AtomEq S T (l.map e₁) (m.map e₂) ↔
      l.length ≠ m.length ∨ (∃ j j', misEq l m j j') ∨
        ∃ i js, misAt (diag S e₁) (diag T e₂) l m i js := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨hlen, hEq, hAt⟩ := hcon
    apply h
    refine ⟨by simpa using hlen, fun j j' => ?_, fun i js => ?_⟩
    · rw [getElem?_map_eq_iff e₁ l, getElem?_map_eq_iff e₂ m]
      by_contra hn
      exact hEq j j' hn
    · by_cases hjs : ∀ x ∈ js, x < l.length
      · have hjs' : ∀ x ∈ js, x < m.length := fun x hx => hlen ▸ hjs x hx
        rw [atom_iff_diag S e₁ l js hjs i, atom_iff_diag T e₂ m js hjs' i]
        have hd : diag S e₁ (Nat.pair i (Encodable.encode (js.map (fun x => l.getD x 0)))) =
            diag T e₂ (Nat.pair i (Encodable.encode (js.map (fun x => m.getD x 0)))) := by
          by_contra hne
          exact hAt i js ⟨hjs, hne⟩
        rw [hd]
      · push Not at hjs
        obtain ⟨x, hx, hxl⟩ := hjs
        constructor
        · intro h'; exact absurd h' (not_exists_atom_of_oob _ _ (by simpa using hxl) hx)
        · intro h'; exact absurd h' (not_exists_atom_of_oob _ _ (by simpa [← hlen] using hxl) hx)
  · rintro (h | ⟨j, j', h⟩ | ⟨i, js, hjs, hne⟩) hA
    · exact h (by simpa using hA.1)
    · exact h (by rw [← getElem?_map_eq_iff e₁ l, ← getElem?_map_eq_iff e₂ m]; exact hA.2.1 j j')
    · have hlen : l.length = m.length := by simpa using hA.1
      have hjs' : ∀ x ∈ js, x < m.length := fun x hx => hlen ▸ hjs x hx
      have := hA.2.2 i js
      rw [atom_iff_diag S e₁ l js hjs i, atom_iff_diag T e₂ m js hjs' i] at this
      apply hne
      cases h1 : diag S e₁ (Nat.pair i (Encodable.encode (js.map (fun x => l.getD x 0)))) <;>
        cases h2 : diag T e₂ (Nat.pair i (Encodable.encode (js.map (fun x => m.getD x 0)))) <;>
        simp_all

end BFAux

namespace BFAux

/-- Projections of the argument `⟨⟨k, n⟩, ⟨a, b⟩⟩` of the witness test. -/
def wk (u : ℕ) : ℕ := (Nat.unpair (Nat.unpair u).1).1
def wn (u : ℕ) : ℕ := (Nat.unpair (Nat.unpair u).1).2
def wa (u : ℕ) : ℕ := (Nat.unpair (Nat.unpair u).2).1
def wb (u : ℕ) : ℕ := (Nat.unpair (Nat.unpair u).2).2

/-- The witness test: `n` witnesses a failure of `AtomEq` between the tuples coded by `k`, given the
answers `a`, `b` of the two diagrams on the atomic question determined by `k` and `n`. -/
def witB (u : ℕ) : Bool :=
  decide ((tupFst (wk u)).length ≠ (tupSnd (wk u)).length) ||
  ((decide ((tupFst (wk u))[(Nat.unpair (wn u)).1]? = (tupFst (wk u))[(Nat.unpair (wn u)).2]?) &&
      !decide ((tupSnd (wk u))[(Nat.unpair (wn u)).1]? =
          (tupSnd (wk u))[(Nat.unpair (wn u)).2]?)) ||
    (!decide ((tupFst (wk u))[(Nat.unpair (wn u)).1]? = (tupFst (wk u))[(Nat.unpair (wn u)).2]?) &&
      decide ((tupSnd (wk u))[(Nat.unpair (wn u)).1]? =
          (tupSnd (wk u))[(Nat.unpair (wn u)).2]?))) ||
  (((Denumerable.ofNat (List ℕ) (Nat.unpair (wn u)).2).all
      (fun x => decide (x < (tupFst (wk u)).length))) && decide (wa u ≠ wb u))

/-- The atomic question about the first tuple, at the witness `n` of `z = ⟨k, n⟩`. -/
def qS (z : ℕ) : ℕ :=
  Nat.pair (Nat.unpair (Nat.unpair z).2).1
    (Encodable.encode ((Denumerable.ofNat (List ℕ) (Nat.unpair (Nat.unpair z).2).2).map
      (fun x => (tupFst (Nat.unpair z).1).getD x 0)))

/-- The atomic question about the second tuple. -/
def qT (z : ℕ) : ℕ :=
  Nat.pair (Nat.unpair (Nat.unpair z).2).1
    (Encodable.encode ((Denumerable.ofNat (List ℕ) (Nat.unpair (Nat.unpair z).2).2).map
      (fun x => (tupSnd (Nat.unpair z).1).getD x 0)))

theorem primrec_wk : Primrec wk :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
theorem primrec_wn : Primrec wn :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
theorem primrec_wa : Primrec wa :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
theorem primrec_wb : Primrec wb :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))

theorem primrec_witB : Primrec witB := by
  have hl : Primrec (fun u => tupFst (wk u)) := primrec_tupFst.comp primrec_wk
  have hm : Primrec (fun u => tupSnd (wk u)) := primrec_tupSnd.comp primrec_wk
  have hj : Primrec (fun u => (Nat.unpair (wn u)).1) :=
      Primrec.fst.comp (Primrec.unpair.comp primrec_wn)
  have hj' : Primrec (fun u => (Nat.unpair (wn u)).2) :=
      Primrec.snd.comp (Primrec.unpair.comp primrec_wn)
  have hA : Primrec (fun u => decide ((tupFst (wk u))[(Nat.unpair (wn u)).1]? =
      (tupFst (wk u))[(Nat.unpair (wn u)).2]?)) :=
    (Primrec.eq.comp (Primrec.list_getElem?.comp hl hj) (Primrec.list_getElem?.comp hl hj')).decide
  have hB : Primrec (fun u => decide ((tupSnd (wk u))[(Nat.unpair (wn u)).1]? =
      (tupSnd (wk u))[(Nat.unpair (wn u)).2]?)) :=
    (Primrec.eq.comp (Primrec.list_getElem?.comp hm hj) (Primrec.list_getElem?.comp hm hj')).decide
  have hlen : Primrec (fun u => decide ((tupFst (wk u)).length ≠ (tupSnd (wk u)).length)) :=
    (PrimrecPred.not
        (Primrec.eq.comp (Primrec.list_length.comp hl) (Primrec.list_length.comp hm))).decide
  have hjs : Primrec (fun u => Denumerable.ofNat (List ℕ) (Nat.unpair (wn u)).2) :=
    (Primrec.ofNat (List ℕ)).comp hj'
  have hall : Primrec (fun u => (Denumerable.ofNat (List ℕ) (Nat.unpair (wn u)).2).all
      (fun x => decide (x < (tupFst (wk u)).length))) :=
    Primrec.list_all hjs
      (p := fun u x => decide (x < (tupFst (wk u)).length))
      ((Primrec.nat_lt.comp Primrec.snd (Primrec.list_length.comp (hl.comp Primrec.fst))).decide)
  have hab : Primrec (fun u => decide (wa u ≠ wb u)) :=
    (PrimrecPred.not (Primrec.eq.comp primrec_wa primrec_wb)).decide
  unfold witB
  exact Primrec.or.comp
    (Primrec.or.comp hlen
      (Primrec.or.comp (Primrec.and.comp hA (Primrec.not.comp hB))
        (Primrec.and.comp (Primrec.not.comp hA) hB)))
    (Primrec.and.comp hall hab)

theorem primrec_qS : Primrec qS := by
  have h1 : Primrec (fun z : ℕ => Nat.unpair (Nat.unpair z).2) :=
      Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
  have hl : Primrec (fun z : ℕ => tupFst (Nat.unpair z).1) :=
      primrec_tupFst.comp (Primrec.fst.comp Primrec.unpair)
  have hjs : Primrec (fun z : ℕ => Denumerable.ofNat (List ℕ) (Nat.unpair (Nat.unpair z).2).2) :=
    (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp h1)
  exact Primrec₂.natPair.comp (Primrec.fst.comp h1)
    (Primrec.encode.comp (Primrec.list_map hjs
      (Primrec.option_getD.comp (Primrec.list_getElem?.comp (hl.comp Primrec.fst) Primrec.snd)
        (Primrec.const 0))))

theorem primrec_qT : Primrec qT := by
  have h1 : Primrec (fun z : ℕ => Nat.unpair (Nat.unpair z).2) :=
      Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
  have hl : Primrec (fun z : ℕ => tupSnd (Nat.unpair z).1) :=
      primrec_tupSnd.comp (Primrec.fst.comp Primrec.unpair)
  have hjs : Primrec (fun z : ℕ => Denumerable.ofNat (List ℕ) (Nat.unpair (Nat.unpair z).2).2) :=
    (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp h1)
  exact Primrec₂.natPair.comp (Primrec.fst.comp h1)
    (Primrec.encode.comp (Primrec.list_map hjs
      (Primrec.option_getD.comp (Primrec.list_getElem?.comp (hl.comp Primrec.fst) Primrec.snd)
        (Primrec.const 0))))

end BFAux

namespace BFAux

theorem bitNat_ne_iff (a b : Bool) : bitNat a ≠ bitNat b ↔ a ≠ b := by
  cases a <;> cases b <;> simp [bitNat]

theorem witB_spec (dS dT : ℕ → Bool) (k n : ℕ) :
    witB (Nat.pair (Nat.pair k n)
    (Nat.pair (bitNat (dS (qS (Nat.pair k n)))) (bitNat (dT (qT (Nat.pair k n)))))) =
        true ↔
      (tupFst k).length ≠ (tupSnd k).length ∨ misEq (tupFst k) (tupSnd k) (Nat.unpair n).1
      (Nat.unpair n).2 ∨
        misAt dS dT (tupFst k) (tupSnd k) (Nat.unpair n).1
        (Denumerable.ofNat (List ℕ) (Nat.unpair n).2) := by
  simp only [witB, wk, wn, wa, wb, qS, qT, Nat.unpair_pair, misEq, misAt, bitNat_ne_iff,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not, List.all_eq_true]
  constructor
  · rintro ((h | (⟨h1, h2⟩ | ⟨h1, h2⟩)) | ⟨h1, h2⟩)
    · exact Or.inl h
    · right; left; intro hh; exact h2 (hh.1 h1)
    · right; left; intro hh; exact h1 (hh.2 h2)
    · right; right; exact ⟨fun x hx => by simpa using h1 x hx, h2⟩
  · rintro (h | h | ⟨h1, h2⟩)
    · exact Or.inl (Or.inl h)
    · left; right
      by_cases hA : (tupFst k)[(Nat.unpair n).1]? = (tupFst k)[(Nat.unpair n).2]?
      · left; refine ⟨hA, fun hB => h ⟨fun _ => hB, fun _ => hA⟩⟩
      · right; refine ⟨hA, ?_⟩
        by_contra hB; exact h ⟨fun h' => absurd h' hA, fun h' => absurd h' hB⟩
    · exact Or.inr ⟨fun x hx => by simpa using h1 x hx, h2⟩

theorem totIn_of_computableIn_bool {O : Set PF} {f : ℕ → Bool} (h : ComputableIn O f) :
    TotIn O (fun n => bitNat (f n)) := by
  unfold ComputableIn RecursiveIn at h
  refine Nat.RecursiveIn.of_eq h fun n => ?_
  cases hn : f n <;> simp [bitNat, hn]

/-- The complement of `AtomEq` between two copies is c.e. in an oracle computing both diagrams. -/
theorem exists_atomCode (S : RelStr A) (T : RelStr B) (e₁ : ℕ ≃ A) (e₂ : ℕ ≃ B) (X : ℕ → Bool)
    (h₁ : ComputableIn {chi X} (diag S e₁)) (h₂ : ComputableIn {chi X} (diag T e₂)) :
    ∃ c : Code, ∀ k, (oeval (chi X) c k).Dom ↔ ¬ AtomEq S T ((tupFst k).map e₁)
    ((tupSnd k).map e₂) := by
  have hd₁ := totIn_of_computableIn_bool h₁
  have hd₂ := totIn_of_computableIn_bool h₂
  let wz : ℕ → ℕ := fun z =>
    Nat.pair z (Nat.pair (bitNat (diag S e₁ (qS z))) (bitNat (diag T e₂ (qT z))))
  have hwz : TotIn {chi X} wz :=
    totIn_pair (computable_totIn Computable.id)
      (totIn_pair (totIn_comp hd₁ (computable_totIn primrec_qS.to_comp))
        (totIn_comp hd₂ (computable_totIn primrec_qT.to_comp)))
  have hC : Computable (fun u : ℕ => if witB u then 0 else 1) :=
    Computable.of_eq (Primrec.cond primrec_witB (Primrec.const 0) (Primrec.const 1)).to_comp
      (fun u => by cases witB u <;> simp)
  have hF : TotIn {chi X} (fun z => if witB (wz z) then 0 else 1) :=
    totIn_comp (computable_totIn hC) hwz
  have hsearch := Nat.RecursiveIn.rfind (O := {chi X}) hF
  obtain ⟨c, hc⟩ := (recursiveIn_iff_oeval (chi X) _).1 hsearch
  refine ⟨c, fun k => ?_⟩
  rw [hc]
  have hq : (fun n => (fun m => decide (m = 0)) <$>
      (Part.some (if witB (wz (Nat.pair k n)) then 0 else 1) : Part ℕ)) =
      fun n => (Part.some (witB (wz (Nat.pair k n))) : Part Bool) := by
    funext n
    rw [map_decide_some]
    cases witB (wz (Nat.pair k n)) <;> simp
  change (Nat.rfind fun n => (fun m => decide (m = 0)) <$>
      (Part.some (if witB (wz (Nat.pair k n)) then 0 else 1) : Part ℕ)).Dom ↔ _
  rw [hq, rfind_some_dom]
  rw [not_atomEq_iff S T e₁ e₂]
  simp only [wz, witB_spec]
  constructor
  · rintro ⟨n, hn | hn | hn⟩
    · exact Or.inl hn
    · exact Or.inr (Or.inl ⟨_, _, hn⟩)
    · exact Or.inr (Or.inr ⟨_, _, hn⟩)
  · rintro (hn | ⟨j, j', hn⟩ | ⟨i, js, hn⟩)
    · exact ⟨0, Or.inl hn⟩
    · exact ⟨Nat.pair j j', Or.inr (Or.inl (by simpa using hn))⟩
    · exact ⟨Nat.pair i (Encodable.encode js), Or.inr (Or.inr (by simpa using hn))⟩

end BFAux

namespace BFAux

/-! ### The limit step -/

/-- The oracle program "ask the oracle at `⟨w, x⟩`" (a column reader). -/
def colReader (w : ℕ) : Code := Code.comp query (Code.pair (Code.const w) Code.id)

theorem colReader_encode_ne (w : ℕ) : (colReader w).encodeCode ≠ 0 := by
  simp [colReader, Code.encodeCode]

/-- The index asked at the stage `n` of the limit step, as a function of `⟨k, ⟨w, ρ⟩⟩`: the program
`ρ` (relative to the column `w`) read through the column reader and run on `k`. -/
def limK (p : ℕ) : ℕ :=
  Encodable.encode (Code.comp (plug (colReader (Nat.unpair (Nat.unpair p).2).1)
    (Code.ofNatCode (Nat.unpair (Nat.unpair p).2).2)) (Code.const (Nat.unpair p).1))

theorem primrec_limK : Primrec limK := by
  have hk : Primrec (fun p : ℕ => (Nat.unpair p).1) := Primrec.fst.comp Primrec.unpair
  have hw : Primrec (fun p : ℕ => (Nat.unpair (Nat.unpair p).2).1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hρ : Primrec (fun p : ℕ => (Nat.unpair (Nat.unpair p).2).2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hrw : Primrec (fun p : ℕ => colReader (Nat.unpair (Nat.unpair p).2).1) :=
    Code.primrec₂_comp.comp (Primrec.const query)
      (Code.primrec₂_pair.comp (Code.primrec_const.comp hw) (Primrec.const Code.id))
  exact Primrec.encode.comp (Code.primrec₂_comp.comp
    (primrec_plug.comp (hrw.pair (primrec_ofNatCode.comp hρ))) (Code.primrec_const.comp hk))

theorem limK_spec (X : ℕ → Bool) {e' : ℕ} (hL : InO (3 * 5 ^ e')) {w ρ : ℕ}
    (hw : LtO w (3 * 5 ^ e')) (k : ℕ) : jump (hjump X (3 * 5 ^ e'))
    (limK (Nat.pair k (Nat.pair w ρ))) = true ↔
      (oeval (chi (hjump X w)) (Code.ofNatCode ρ) k).Dom := by
  have hcol : oeval (chi (hjump X (3 * 5 ^ e'))) (colReader w) = chi (hjump X w) := by
    funext x
    unfold colReader
    rw [oeval_query_comp _ _ x _ (oeval_pair_const_id _ w x)]
    congr 2
    apply Bool.eq_iff_iff.mpr
    rw [hjump_lim X hL]
    simp [hw]
  have := dom_oeval_iff_jump (hjump X (3 * 5 ^ e')) (plug (colReader w) (Code.ofNatCode ρ)) k
  simp only [limK, Nat.unpair_pair]
  rw [← this, oeval_plug _ (colReader_encode_ne w), hcol]

end BFAux

namespace BFAux

/-- An ordinary code for `limK`. -/
noncomputable def limKCode : Code := (exists_code_of_primrec primrec_limK).choose

theorem limKCode_eval : limKCode.eval = fun n => Part.some (limK n) :=
  (exists_code_of_primrec primrec_limK).choose_spec

/-- An ordinary code for `v ↦ 1 - v`. -/
noncomputable def subOneCode : Code :=
  (exists_code_of_primrec (f := fun v => 1 - v)
      (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id)).choose

theorem subOneCode_eval : subOneCode.eval = fun v => Part.some (1 - v) :=
  (exists_code_of_primrec (f := fun v => 1 - v)
      (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id)).choose_spec

/-- On `⟨k, n⟩`: compute `φ_e(n)`. -/
noncomputable def limU (e : ℕ) : Code :=
    Code.comp (lift univCode) (Code.pair (Code.const e) Code.right)

/-- The code of the limit step (the search over `n` of `mu`). -/
noncomputable def limC (i e : ℕ) : Code :=
  mu (Code.comp (lift subOneCode) (Code.comp query (Code.comp (lift limKCode)
    (Code.pair Code.left (Code.pair
      (Code.comp (lift univCode) (Code.pair (Code.const twoMulAddOneIdx) (limU e)))
      (Code.comp (lift univCode) (Code.pair (Code.const i) (limU e))))))))

theorem primrec_limC : Primrec₂ limC := by
  have he : Primrec (fun p : ℕ × ℕ => Code.const p.2) := Code.primrec_const.comp Primrec.snd
  have hi : Primrec (fun p : ℕ × ℕ => Code.const p.1) := Code.primrec_const.comp Primrec.fst
  have hU : Primrec (fun p : ℕ × ℕ => limU p.2) :=
    Code.primrec₂_comp.comp (Primrec.const _) (Code.primrec₂_pair.comp he (Primrec.const _))
  have hW : Primrec (fun p : ℕ × ℕ =>
      Code.comp (lift univCode) (Code.pair (Code.const twoMulAddOneIdx) (limU p.2))) :=
    Code.primrec₂_comp.comp (Primrec.const _) (Code.primrec₂_pair.comp (Primrec.const _) hU)
  have hR : Primrec
      (fun p : ℕ × ℕ => Code.comp (lift univCode) (Code.pair (Code.const p.1) (limU p.2))) :=
    Code.primrec₂_comp.comp (Primrec.const _) (Code.primrec₂_pair.comp hi hU)
  exact primrec_mu.comp (Code.primrec₂_comp.comp (Primrec.const _)
    (Code.primrec₂_comp.comp (Primrec.const _) (Code.primrec₂_comp.comp (Primrec.const _)
      (Code.primrec₂_pair.comp (Primrec.const _) (Code.primrec₂_pair.comp hW hR)))))

theorem oeval_limU (Q : PF) (e k n u : ℕ) (hu : u ∈ phi e n) :
    oeval Q (limU e) (Nat.pair k n) = Part.some u := by
  have h1 : oeval Q (Code.pair (Code.const e) Code.right) (Nat.pair k n) =
      Part.some (Nat.pair e n) :=
    oeval_pair_vals Q _ _ _ _ _ (oeval_const Q e _) (by simp [oeval])
  rw [limU, oeval_comp, h1, Part.bind_some, oeval_lift, univCode_eval]
  exact Part.eq_some_iff.mpr hu

theorem oeval_univ_pair (Q : PF) (c : ℕ) (D : Code) (z u v : ℕ) (hD : oeval Q D z = Part.some u)
    (hv : v ∈ phi c u) :
    oeval Q (Code.comp (lift univCode) (Code.pair (Code.const c) D)) z = Part.some v := by
  have h1 : oeval Q (Code.pair (Code.const c) D) z = Part.some (Nat.pair c u) :=
    oeval_pair_vals Q _ _ _ _ _ (oeval_const Q c _) hD
  rw [oeval_comp, h1, Part.bind_some, oeval_lift, univCode_eval]
  exact Part.eq_some_iff.mpr hv

theorem limC_dom (X : ℕ → Bool) {i e e' : ℕ} (f : ℕ → ℕ) (hf : ∀ n, f n ∈ phi e n)
    (hL' : InO (3 * 5 ^ e')) (W ρs : ℕ → ℕ) (hW : ∀ n, W n ∈ phi twoMulAddOneIdx (f n))
    (hlt : ∀ n, LtO (W n) (3 * 5 ^ e')) (hρ : ∀ n, ρs n ∈ phi i (f n)) (k : ℕ) :
    (oeval (chi (jump (hjump X (3 * 5 ^ e')))) (limC i e) k).Dom ↔
      ∃ n, (oeval (chi (hjump X (W n))) (Code.ofNatCode (ρs n)) k).Dom := by
  set Z := hjump X (3 * 5 ^ e') with hZ
  have hv : ∀ n,
      oeval (chi (jump Z)) (Code.comp (lift subOneCode) (Code.comp query (Code.comp (lift limKCode)
      (Code.pair Code.left (Code.pair
        (Code.comp (lift univCode) (Code.pair (Code.const twoMulAddOneIdx) (limU e)))
        (Code.comp (lift univCode) (Code.pair (Code.const i) (limU e)))))))) (Nat.pair k n) =
      Part.some (1 - bitNat (jump Z (limK (Nat.pair k (Nat.pair (W n) (ρs n)))))) := by
    intro n
    have hu := oeval_limU (chi (jump Z)) e k n (f n) (hf n)
    have hWv := oeval_univ_pair (chi (jump Z)) twoMulAddOneIdx (limU e) _ _ _ hu (hW n)
    have hRv := oeval_univ_pair (chi (jump Z)) i (limU e) _ _ _ hu (hρ n)
    have hpp := oeval_pair_vals (chi (jump Z)) _ _ (Nat.pair k n) _ _ hWv hRv
    have hl : oeval (chi (jump Z)) Code.left (Nat.pair k n) = Part.some k := by simp [oeval]
    have hp2 := oeval_pair_vals (chi (jump Z)) _ _ (Nat.pair k n) _ _ hl hpp
    have hK := oeval_comp_lift (chi (jump Z)) (c := limKCode) (f := limK) limKCode_eval _ _ _ hp2
    rw [oeval_comp_lift _ (c := subOneCode) (f := fun v => 1 - v) subOneCode_eval _ _ _
      (oeval_query_comp (jump Z) _ _ _ hK)]
  unfold limC
  rw [dom_mu_iff _ _ _ (fun n => ⟨_, hv n⟩)]
  refine exists_congr fun n => ?_
  rw [hv n, Part.some_inj, ← limK_spec X hL' (hlt n) k]
  cases jump Z (limK (Nat.pair k (Nat.pair (W n) (ρs n)))) <;> simp [bitNat]

end BFAux

namespace BFAux

theorem not_bfRel_lim (S : RelStr A) (T : RelStr B) {e : ℕ} (hL : InO (3 * 5 ^ e)) (f : ℕ → ℕ)
    (hf : ∀ n, f n ∈ phi e n) (hm : ∀ n, LtO (f n) (f (n + 1))) (l : List A) (m : List B) :
    ¬ BFRel S T (ordO (3 * 5 ^ e)) l m ↔ ∃ n, ¬ BFRel S T (ordO (f n)) l m := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    apply h
    rw [bfRel_limit_iff S T (isSuccLimit_ordO_lim hL)]
    intro δ hδ
    obtain ⟨b, hb, hδb⟩ := lt_ordO_iff.1 hδ
    obtain ⟨n, hn⟩ := (ltO_lim_iff f hf hm).1 hb
    exact BFRel.mono (hδb.trans (ordO_lt_of_ltO hn).le) (hcon n)
  · rintro ⟨n, hn⟩ h
    exact hn (BFRel.mono (ordO_lt_of_ltO (LtO.lim f hf hm n)).le h)

theorem exists_haltDom : ∃ Hd : Code → Code, ∀ (Y : ℕ → Bool) (c : Code) (k : ℕ),
    (oeval (chi (jump Y)) (Hd c) k).Dom ↔ (oeval (chi Y) c k).Dom := by
  obtain ⟨H, -, hH⟩ := exists_haltTest
  refine ⟨fun c => Code.comp (lift haltOneCode) (H c), fun Y c k => ?_⟩
  rw [oeval_comp, hH, Part.bind_some, oeval_lift, haltOneCode_eval]
  by_cases h : (oeval (chi Y) c k).Dom <;> simp [h, haltOne]

/-- The step function of the effective transfinite recursion in `exists_bfCompl_code`. -/
noncomputable def bfStepFn (base : ℕ) (F : Code → Code) (i a : ℕ) : Part ℕ :=
  if a = 1 then Part.some base
  else if 2 ^ dec2 a = a then
    (phi i (dec2 a)).map (fun d => Encodable.encode (F (Code.ofNatCode d)))
  else if 3 * 5 ^ dec5 a = a then Part.some (Encodable.encode (limC i (dec5 a)))
  else Part.none

theorem partrec_bfStepFn (base : ℕ) {F : Code → Code} (hF : Primrec F) :
    Partrec₂ (bfStepFn base F) := by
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
  have hlim : Computable (fun p : ℕ × ℕ => Encodable.encode (limC p.1 (dec5 p.2))) :=
    (Primrec.encode.comp (primrec_limC.comp Primrec.fst (primrec_dec5.comp Primrec.snd))).to_comp
  have := Partrec.cond h1 (Partrec.const' (Part.some base))
    (Partrec.cond h2 hmap (Partrec.cond h3 hlim.partrec Partrec.none))
  refine this.of_eq fun p => ?_
  simp only [bfStepFn, Bool.cond_decide]
  rfl

end BFAux

/-- **The complexity of `∼_δ`** (in the proof of `prop:bfcat`: "`∼_δ` is `Π⁰_{2·δ+1}(X)` uniformly
in `δ ≤ γ`").
Let `e₁, e₂` be copies of `(A, S)` and `(B, T)` whose atomic diagrams are computable in `X`. Then
one index `i` computes, for every `a ∈ O`, an oracle program `c` that halts on `k` relative to
`X^(t(a))` (`t = twoMulAddOneIdx`, `|t(a)| = 2·|a| + 1`) exactly when `k` codes a pair of tuples of
the two copies that is *not* in `∼_|a|`. -/
theorem exists_bfCompl_code (S : RelStr A) (T : RelStr B) (e₁ : ℕ ≃ A) (e₂ : ℕ ≃ B) (X : ℕ → Bool)
    (h₁ : ComputableIn {chi X} (diag S e₁)) (h₂ : ComputableIn {chi X} (diag T e₂)) :
    ∃ i : ℕ, ∀ a, InO a → ∀ v ∈ phi twoMulAddOneIdx a, ∃ c ∈ phi i a, ∀ k,
      (oeval (chi (hjump X v)) (Code.ofNatCode c) k).Dom ↔
        ¬ BFRel S T (ordO a) ((tupFst k).map e₁) ((tupSnd k).map e₂) := by
  obtain ⟨c₀, hc₀⟩ := BFAux.exists_atomCode S T e₁ e₂ X h₁ h₂
  obtain ⟨Hd, hHd⟩ := BFAux.exists_haltDom
  obtain ⟨F, hFp, hF⟩ := BFAux.exists_succCode
  let c₁ : Code := Hd c₀
  let P : ℕ → ℕ → ℕ → Prop := fun _ a c => ∀ v ∈ phi twoMulAddOneIdx a, ∀ k,
    (oeval (chi (hjump X v)) (Code.ofNatCode c) k).Dom ↔
      ¬ BFRel S T (ordO a) ((tupFst k).map e₁) ((tupSnd k).map e₂)
  have hstep : ∀ i a, InO a → (∀ b, LtO b a → ∃ v ∈ phi i b, P i b v) →
      ∃ v ∈ BFAux.bfStepFn (Encodable.encode c₁) F i a, P i a v := by
    intro i a ha IH
    by_cases ha1 : a = 1
    · subst ha1
      refine ⟨Encodable.encode c₁, by simp [BFAux.bfStepFn], ?_⟩
      intro v hv k
      obtain ⟨v', hv', -, -, -, h1, -, -⟩ := twoMulAddOneIdx_spec 1 InO.one
      have hvv : v = 2 := (Part.mem_unique hv hv').trans (h1 rfl)
      have h2 : hjump X 2 = jump X := by
        have := hjump_succ X InO.one
        rw [hjump_one] at this
        simpa using this
      rw [hvv, h2, code_roundtrip, ordO_one, bfRel_zero_iff]
      simp only [c₁]
      rw [hHd, hc₀]
    rcases inO_inv ha with h | ⟨c, rfl, hc⟩ | ⟨e, f, rfl, hf, hm⟩
    · exact absurd h ha1
    · obtain ⟨cb, hcb, hPb⟩ := IH c (LtO.succ hc)
      have hc0 : c ≠ 0 := by
        rintro rfl
        exact ha1 rfl
      refine ⟨Encodable.encode (F (Code.ofNatCode cb)), ?_, ?_⟩
      · simp only [BFAux.bfStepFn, ha1, ↓reduceIte, dec2_two_pow]
        exact Part.mem_map_iff _ |>.mpr ⟨cb, hcb, rfl⟩
      · intro v hv k
        obtain ⟨v', hv', -, -, -, -, hsucc, -⟩ := twoMulAddOneIdx_spec (2 ^ c) ha
        obtain ⟨w, hw, hvw⟩ := hsucc c rfl hc
        have hvv : v = 2 ^ 2 ^ w := (Part.mem_unique hv hv').trans hvw
        obtain ⟨w', hw', hw'O, -⟩ := twoMulAddOneIdx_spec c hc
        have hww : w = w' := Part.mem_unique hw hw'
        subst hww
        rw [hvv, hjump_succ X (InO.succ hw'O), hjump_succ X hw'O, code_roundtrip]
        rw [hF (hjump X w) (Code.ofNatCode cb) k]
        have := BFAux.succ_sem S T e₁ e₂ (ordO c) _ (fun x => hPb w hw x) k
        rw [this, ordO_two_pow hc, Order.succ_eq_add_one]
    · obtain ⟨v', hv', hv'O, -, -, -, -, hlimsp⟩ := twoMulAddOneIdx_spec (3 * 5 ^ e) ha
      obtain ⟨e', hv'e, hL', hseq⟩ := hlimsp e rfl
      have h2 : 2 ^ dec2 (3 * 5 ^ e) ≠ 3 * 5 ^ e := by
        intro h
        have h3 : 3 ∣ 2 ^ dec2 (3 * 5 ^ e) := ⟨5 ^ e, h⟩
        have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
        omega
      choose ρs hρs hPs using fun n => IH (f n) (LtO.lim f hf hm n)
      obtain ⟨g, hg, hgm⟩ := inO_lim_inv hL'
      have hW : ∀ n, g n ∈ phi twoMulAddOneIdx (f n) := by
        intro n
        obtain ⟨w, hw, hw'⟩ := hseq n
        have : w = f n := Part.mem_unique hw (hf n)
        subst this
        rw [← hw']
        exact hg n
      refine ⟨Encodable.encode (BFAux.limC i e), ?_, ?_⟩
      · simp [BFAux.bfStepFn, ha1, h2, dec5_form]
      · intro v hv k
        have hvv : v = 2 ^ (3 * 5 ^ e') := (Part.mem_unique hv hv').trans hv'e
        rw [hvv, hjump_succ X hL', code_roundtrip,
          BFAux.limC_dom X f hf hL' g ρs hW (fun n => LtO.lim g hg hgm n) hρs k,
          BFAux.not_bfRel_lim S T ha f hf hm]
        exact exists_congr fun n => hPs n (g n) (hW n) k
  obtain ⟨i, -, hi⟩ := etr (P := P) (BFAux.partrec_bfStepFn _ hFp) hstep
  exact ⟨i, fun a ha v hv => by
    obtain ⟨c, hc, hP⟩ := hi a ha
    exact ⟨c, hc, hP v hv⟩⟩

end Complexity

section Chain

namespace BFAux

variable {A : Type u}

theorem getElem?_range_map {α : Type*} (g : ℕ → α) (N r : ℕ) (h : r < N) :
    ((List.range N).map g)[r]? = some (g r) := by
  simp [h]

/-- From a chain of finite partial isomorphisms (as atomic equivalences) exhausting both sides one
gets an automorphism extending them. -/
theorem exists_aut_of_chain (S : RelStr A) (e₀ e : ℕ ≃ A) (lx my : ℕ → ℕ)
    (hat : ∀ s, AtomEq S S ((List.range s).map (fun r => e₀ (lx r)))
    ((List.range s).map (fun r => e (my r)))) (hl : ∀ j, ∃ s, lx s = j) (hr : ∀ j, ∃ s, my s = j) :
    ∃ f : ℕ → ℕ, (∀ s, f (lx s) = my s) ∧ ∃ σ : A ≃ A, IsAut S σ ∧ ∀ n, e.symm (σ (e₀ n)) =
    f n := by
  have hinj : ∀ s s', lx s = lx s' ↔ my s = my s' := by
    intro s s'
    have key := (hat (max s s' + 1)).2.1 s s'
    rw [getElem?_range_map _ _ _ (by omega), getElem?_range_map _ _ _ (by omega),
      getElem?_range_map _ _ _ (by omega), getElem?_range_map _ _ _ (by omega)] at key
    simpa using key
  choose sel hsel using hl
  let f : ℕ → ℕ := fun x => my (sel x)
  have hf : ∀ s, f (lx s) = my s := fun s => (hinj (sel (lx s)) s).1 (hsel (lx s))
  have hfinj : Function.Injective f := by
    intro x x' h
    have := (hinj (sel x) (sel x')).2 h
    rwa [hsel, hsel] at this
  have hfsurj : Function.Surjective f := by
    intro y
    obtain ⟨s, hs⟩ := hr y
    exact ⟨lx s, by rw [hf, hs]⟩
  let F : ℕ ≃ ℕ := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
  let σ : A ≃ A := e₀.symm.trans (F.trans e)
  have hσ : ∀ a, σ a = e (f (e₀.symm a)) := fun a => rfl
  refine ⟨f, hf, σ, ?_, fun n => by simp [hσ]⟩
  intro i l
  let js : List ℕ := l.map (fun a => sel (e₀.symm a))
  let N : ℕ := js.sum + 1
  have hjsN : ∀ a ∈ l, sel (e₀.symm a) < N := fun a ha =>
    Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_map.2 ⟨a, ha, rfl⟩))
  have hL : js.map (fun j => ((List.range N).map (fun r => e₀ (lx r)))[j]?) = l.map some := by
    simp only [js, List.map_map]
    refine List.map_congr_left fun a ha => ?_
    have h1 : ((List.range N).map (fun r => e₀ (lx r)))[sel (e₀.symm a)]? = some a := by
      rw [getElem?_range_map _ _ _ (hjsN a ha), hsel]; simp
    exact h1
  have hM : js.map (fun j => ((List.range N).map (fun r => e (my r)))[j]?) =
      (l.map σ).map some := by
    simp only [js, List.map_map]
    refine List.map_congr_left fun a ha => ?_
    have h1 : ((List.range N).map (fun r => e (my r)))[sel (e₀.symm a)]? = some (σ a) := by
      rw [getElem?_range_map _ _ _ (hjsN a ha), hσ]
    exact h1
  have key := (hat N).2.2 i js
  rw [hL, hM] at key
  have hmapinj : ∀ (l₁ : List A) (R : Set (List A)),
      (∃ xs ∈ R, l₁.map some = xs.map some) ↔ l₁ ∈ R := by
    intro l₁ R
    constructor
    · rintro ⟨xs, hxs, h⟩
      have : l₁ = xs := (List.map_injective_iff.2 (Option.some_injective _)) h
      rwa [this]
    · intro h; exact ⟨l₁, h, rfl⟩
  rw [hmapinj, hmapinj] at key
  exact key

theorem computableIn_of_totIn_bool {O : Set PF} {f : ℕ → Bool}
    (h : TotIn O (fun n => bitNat (f n))) : ComputableIn O f := by
  unfold ComputableIn RecursiveIn
  refine Nat.RecursiveIn.of_eq h fun n => ?_
  cases hn : f n <;> simp [bitNat, hn]

theorem totIn_search {O : Set PF} {q : ℕ → ℕ → Bool}
    (hq : TotIn O (fun u => if q (Nat.unpair u).1 (Nat.unpair u).2 then 0 else 1))
    (hex : ∀ w, ∃ t, q w t = true) : ∃ tf : ℕ → ℕ, TotIn O tf ∧ ∀ w, q w (tf w) = true := by
  classical
  have hs := Nat.RecursiveIn.rfind hq
  refine ⟨fun w => Nat.find (hex w), ?_, fun w => Nat.find_spec (hex w)⟩
  refine Nat.RecursiveIn.of_eq_tot hs fun w => ?_
  refine Nat.mem_rfind.mpr ⟨?_, fun {m} hm => ?_⟩
  · have := Nat.find_spec (hex w)
    simp [Nat.unpair_pair, this]
  · have := Nat.find_min (hex w) hm
    have h2 : q w m = false := by simpa using this
    simp [Nat.unpair_pair, h2]

/-! ### The stages of the construction -/

/-- Projections of the argument `⟨⟨j, z⟩, t⟩` of the search at stage `j` from the state `z`. -/
def sj (u : ℕ) : ℕ := (Nat.unpair (Nat.unpair u).1).1
def sz (u : ℕ) : ℕ := (Nat.unpair (Nat.unpair u).1).2
def st (u : ℕ) : ℕ := (Nat.unpair u).2

/-- The point added on the left at stage `j` (searching with `t` at odd stages). -/
def sx (u : ℕ) : ℕ := if sj u % 2 = 0 then sj u / 2 else st u
/-- The point added on the right at stage `j` (searching with `t` at even stages). -/
def sy (u : ℕ) : ℕ := if sj u % 2 = 0 then st u else sj u / 2

/-- The state after the stage: the pair of tuples extended by `sx` and `sy`. -/
def appXY (u : ℕ) : ℕ :=
  Nat.pair (Encodable.encode (tupFst (sz u) ++ [sx u])) (Encodable.encode (tupSnd (sz u) ++ [sy u]))

theorem primrec_sj : Primrec sj :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
theorem primrec_sz : Primrec sz :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
theorem primrec_st : Primrec st := Primrec.snd.comp Primrec.unpair

theorem primrec_sx : Primrec sx := by
  have h2 : PrimrecPred (fun u : ℕ => sj u % 2 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp primrec_sj (Primrec.const 2)) (Primrec.const 0)
  exact Primrec.ite h2 (Primrec.nat_div.comp primrec_sj (Primrec.const 2)) primrec_st

theorem primrec_sy : Primrec sy := by
  have h2 : PrimrecPred (fun u : ℕ => sj u % 2 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp primrec_sj (Primrec.const 2)) (Primrec.const 0)
  exact Primrec.ite h2 primrec_st (Primrec.nat_div.comp primrec_sj (Primrec.const 2))

theorem primrec_appXY : Primrec appXY := by
  have hL : Primrec (fun u => tupFst (sz u) ++ [sx u]) :=
    Primrec.list_append.comp (primrec_tupFst.comp primrec_sz)
      (Primrec.list_cons.comp primrec_sx (Primrec.const []))
  have hM : Primrec (fun u => tupSnd (sz u) ++ [sy u]) :=
    Primrec.list_append.comp (primrec_tupSnd.comp primrec_sz)
      (Primrec.list_cons.comp primrec_sy (Primrec.const []))
  exact Primrec₂.natPair.comp (Primrec.encode.comp hL) (Primrec.encode.comp hM)

theorem chain_exists {O : Set PF} (Itest : ℕ → Bool) (hI : TotIn O (fun k => bitNat (Itest k)))
    (hI0 : Itest (Nat.pair (Encodable.encode ([] : List ℕ)) (Encodable.encode ([] : List ℕ))) =
    true) (hforth : ∀ L M : List ℕ, Itest (Nat.pair (Encodable.encode L) (Encodable.encode M)) =
    true →
      (∀ j, ∃ y, Itest (Nat.pair (Encodable.encode (L ++ [j])) (Encodable.encode (M ++ [y]))) =
      true) ∧ ∀ j, ∃ x,
      Itest (Nat.pair (Encodable.encode (L ++ [x])) (Encodable.encode (M ++ [j]))) = true) :
    ∃ lx my : ℕ → ℕ, TotIn O lx ∧ TotIn O my ∧ (∀ j, ∃ s, lx s = j) ∧ (∀ j, ∃ s, my s = j) ∧
      ∀ s, Itest (Nat.pair (Encodable.encode ((List.range s).map lx))
        (Encodable.encode ((List.range s).map my))) = true := by
  -- the search predicate
  let q : ℕ → ℕ → Bool := fun w t => !(Itest (Nat.unpair w).2) || Itest (appXY (Nat.pair w t))
  have hex : ∀ w, ∃ t, q w t = true := by
    intro w
    by_cases hw : Itest (Nat.unpair w).2 = true
    · have hz : (Nat.unpair w).2 = Nat.pair (Encodable.encode (tupFst (Nat.unpair w).2))
          (Encodable.encode (tupSnd (Nat.unpair w).2)) := by
        simp only [tupFst, tupSnd, Denumerable.encode_ofNat]
        exact (Nat.pair_unpair _).symm
      obtain ⟨hfw, hbk⟩ := hforth (tupFst (Nat.unpair w).2) (tupSnd (Nat.unpair w).2) (hz ▸ hw)
      by_cases hj : (Nat.unpair w).1 % 2 = 0
      · obtain ⟨y, hy⟩ := hfw ((Nat.unpair w).1 / 2)
        refine ⟨y, ?_⟩
        simp [q, appXY, sx, sy, sj, sz, st, Nat.unpair_pair, hj, hy]
      · obtain ⟨x, hx⟩ := hbk ((Nat.unpair w).1 / 2)
        refine ⟨x, ?_⟩
        simp [q, appXY, sx, sy, sj, sz, st, Nat.unpair_pair, hj, hx]
    · exact ⟨0, by simp [q, hw]⟩
  -- the search is computable in `O`
  have hΦ : Computable (fun v : ℕ => if (Nat.unpair v).1 = 0 then 0 else
      (if (Nat.unpair v).2 = 1 then 0 else 1)) := by
    refine (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 0))
      (Primrec.const 0)
          (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const 1))
        (Primrec.const 0) (Primrec.const 1))).to_comp
  have h1 : TotIn O (fun u => bitNat (Itest (sz u))) :=
    totIn_comp hI (computable_totIn primrec_sz.to_comp)
  have h2 : TotIn O (fun u => bitNat (Itest (appXY u))) :=
    totIn_comp hI (computable_totIn primrec_appXY.to_comp)
  have hq : TotIn O (fun u => if q (Nat.unpair u).1 (Nat.unpair u).2 then 0 else 1) := by
    have := totIn_comp (computable_totIn hΦ) (totIn_pair h1 h2)
    refine Nat.RecursiveIn.of_eq this fun u => ?_
    simp only [q, Nat.pair_unpair, Nat.unpair_pair, sz]
    cases Itest (Nat.unpair (Nat.unpair u).1).2 <;> cases Itest (appXY u) <;> simp [bitNat]
  obtain ⟨tf, htfT, htf⟩ := totIn_search hq hex
  let update : ℕ → ℕ := fun w => appXY (Nat.pair w (tf w))
  have hupT : TotIn O update :=
    totIn_comp (computable_totIn primrec_appXY.to_comp)
      (totIn_pair (computable_totIn Computable.id) htfT)
  let seed : ℕ := Nat.pair (Encodable.encode ([] : List ℕ)) (Encodable.encode ([] : List ℕ))
  let stz : ℕ → ℕ := iterateNat seed update
  have hstzT : TotIn O stz := iterate_totIn seed hupT
  have hstz_succ : ∀ s, stz (s + 1) = update (Nat.pair s (stz s)) := fun s => rfl
  let lx : ℕ → ℕ := fun s => (tupFst (stz (s + 1))).getD s 0
  let my : ℕ → ℕ := fun s => (tupSnd (stz (s + 1))).getD s 0
  have hlxT : TotIn O lx := by
    have hP : Primrec (fun u : ℕ => (tupFst (Nat.unpair u).2).getD (Nat.unpair u).1 0) :=
      (Primrec.list_getD 0).comp (primrec_tupFst.comp (Primrec.snd.comp Primrec.unpair))
        (Primrec.fst.comp Primrec.unpair)
    have := totIn_comp (computable_totIn hP.to_comp)
      (totIn_pair (computable_totIn Computable.id)
          (totIn_comp hstzT (computable_totIn Primrec.succ.to_comp)))
    exact Nat.RecursiveIn.of_eq this fun s => by simp [lx, Nat.unpair_pair]
  have hmyT : TotIn O my := by
    have hP : Primrec (fun u : ℕ => (tupSnd (Nat.unpair u).2).getD (Nat.unpair u).1 0) :=
      (Primrec.list_getD 0).comp (primrec_tupSnd.comp (Primrec.snd.comp Primrec.unpair))
        (Primrec.fst.comp Primrec.unpair)
    have := totIn_comp (computable_totIn hP.to_comp)
      (totIn_pair (computable_totIn Computable.id)
          (totIn_comp hstzT (computable_totIn Primrec.succ.to_comp)))
    exact Nat.RecursiveIn.of_eq this fun s => by simp [my, Nat.unpair_pair]
  -- the values added at stage `s`
  have hxy : ∀ s, stz s = Nat.pair (Encodable.encode ((List.range s).map lx))
      (Encodable.encode ((List.range s).map my)) →
      lx s = sx (Nat.pair (Nat.pair s (stz s)) (tf (Nat.pair s (stz s)))) ∧
      my s = sy (Nat.pair (Nat.pair s (stz s)) (tf (Nat.pair s (stz s)))) ∧
      tupFst (stz (s + 1)) = (List.range s).map lx ++
          [sx (Nat.pair (Nat.pair s (stz s)) (tf (Nat.pair s (stz s))))] ∧
      tupSnd (stz (s + 1)) = (List.range s).map my ++
          [sy (Nat.pair (Nat.pair s (stz s)) (tf (Nat.pair s (stz s))))] := by
    intro s hz
    have hnew : stz (s + 1) = appXY (Nat.pair (Nat.pair s (stz s)) (tf (Nat.pair s (stz s)))) := rfl
    have hfst : tupFst (stz (s + 1)) = (List.range s).map lx ++
        [sx (Nat.pair (Nat.pair s (stz s)) (tf (Nat.pair s (stz s))))] := by
      rw [hnew]; simp [appXY, tupFst_pair, sz, Nat.unpair_pair, hz]
    have hsnd : tupSnd (stz (s + 1)) = (List.range s).map my ++
        [sy (Nat.pair (Nat.pair s (stz s)) (tf (Nat.pair s (stz s))))] := by
      rw [hnew]; simp [appXY, tupSnd_pair, sz, Nat.unpair_pair, hz]
    refine ⟨?_, ?_, hfst, hsnd⟩
    · simp [lx, hfst, List.getD_eq_getElem?_getD]
    · simp [my, hsnd, List.getD_eq_getElem?_getD]
  -- the invariant
  have hinv : ∀ s, stz s = Nat.pair (Encodable.encode ((List.range s).map lx))
      (Encodable.encode ((List.range s).map my)) ∧ Itest (stz s) = true := by
    intro s
    induction s with
    | zero => exact ⟨rfl, hI0⟩
    | succ s ih =>
      obtain ⟨hz, hit⟩ := ih
      have hqs := htf (Nat.pair s (stz s))
      simp only [q, Nat.unpair_pair, hit, Bool.not_true, Bool.false_or] at hqs
      have hnew : stz (s + 1) = appXY (Nat.pair (Nat.pair s (stz s)) (tf (Nat.pair s (stz s)))) :=
          rfl
      obtain ⟨hlx, hmy, -, -⟩ := hxy s hz
      refine ⟨?_, ?_⟩
      · rw [hnew, List.range_succ, List.map_append, List.map_append]
        simp only [appXY, sz, Nat.unpair_pair, hz, tupFst_pair, tupSnd_pair, List.map_cons,
            List.map_nil, hlx, hmy]
      · rw [hnew]; exact hqs
  refine ⟨lx, my, hlxT, hmyT, fun j => ⟨2 * j, ?_⟩, fun j => ⟨2 * j + 1, ?_⟩, fun s => ?_⟩
  · rw [(hxy _ (hinv (2 * j)).1).1]
    simp only [sx, sj, Nat.unpair_pair]
    split_ifs <;> omega
  · rw [(hxy _ (hinv (2 * j + 1)).1).2.1]
    simp only [sy, sj, Nat.unpair_pair]
    split_ifs <;> omega
  · rw [← (hinv s).1]; exact (hinv s).2

end BFAux

end Chain

section BFCat

/-- **Proposition `prop:bfcat`.** For every notation `a ∈ O` there is a notation `b ∈ O` for
`2·|a| + 2` such that:
for every structure `(A, S)` in which any two tuples with `l ∼_|a| l'` are automorphic, every
computable copy `e₀` and every copy `e`, some isomorphism from the copy `e₀` onto the copy `e`
(`e.symm ∘ σ ∘ e₀`, `σ` an automorphism) is computable in `D(e)^(b)`. The level `b` depends only on
`a`. -/
theorem bfcat (a : ℕ) (ha : InO a) :
    ∃ b, InO b ∧ ordO b = 2 * ordO a + 2 ∧
      ∀ {A : Type u} (S : RelStr A),
        (∀ l l' : List A, BFRel S S (ordO a) l l' → ∃ σ : A ≃ A, IsAut S σ ∧ l.map σ = l') →
        ∀ e₀ : ℕ ≃ A, IsComputableCopy S e₀ → ∀ e : ℕ ≃ A, ∃ σ : A ≃ A, IsAut S σ ∧
          ComputableIn {chi (hjump (diag S e) b)} (fun n => e.symm (σ (e₀ n))) := by
  obtain ⟨v, hv, hvO, hvord, -⟩ := twoMulAddOneIdx_spec a ha
  refine ⟨2 ^ v, InO.succ hvO, ?_, ?_⟩
  · rw [ordO_two_pow hvO, hvord, add_assoc, one_add_one_eq_two]
  · intro A S hbf e₀ he₀ e
    rw [hjump_succ (diag S e) hvO]
    -- the oracle and the code of the complement of `∼_|a|`
    have h₁ : ComputableIn {chi (diag S e)} (diag S e₀) := Computable.computableIn he₀
    have h₂ : ComputableIn {chi (diag S e)} (diag S e) :=
      BFAux.computableIn_of_totIn_bool (oracle_totIn (diag S e))
    obtain ⟨i, hi⟩ := exists_bfCompl_code S S e₀ e (diag S e) h₁ h₂
    obtain ⟨c, -, hdom⟩ := hi a ha v hv
    classical
    let Y := hjump (diag S e) v
    let Itest : ℕ → Bool := fun k =>
      !(jump Y (Encodable.encode (Code.comp (Code.ofNatCode c) (Code.const k))))
    have hItest : ∀ k, Itest k = true ↔
        BFRel S S (ordO a) ((tupFst k).map e₀) ((tupSnd k).map e) := by
      intro k
      have := (dom_oeval_iff_jump Y (Code.ofNatCode c) k)
      rw [hdom k] at this
      simp only [Itest, Bool.not_eq_true']
      constructor
      · intro h
        by_contra hn
        have := this.1 hn
        simp_all
      · intro h
        by_contra hn
        have hn' : jump Y (Encodable.encode (Code.comp (Code.ofNatCode c) (Code.const k))) =
            true := by
          simpa using hn
        exact (this.2 hn') h
    have hI : TotIn {chi (jump Y)} (fun k => bitNat (Itest k)) := by
      have h1 : TotIn {chi (jump Y)} (fun k => bitNat
          (jump Y (Encodable.encode (Code.comp (Code.ofNatCode c) (Code.const k))))) :=
        totIn_comp (oracle_totIn (jump Y)) (computable_totIn (Primrec.encode.comp
          (Code.primrec₂_comp.comp (Primrec.const _) Code.primrec_const)).to_comp)
      have h2 := totIn_comp
          (computable_totIn (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id).to_comp) h1
      refine Nat.RecursiveIn.of_eq h2 fun k => ?_
      simp only [Itest]
      cases jump Y
          (Encodable.encode (Code.comp (Code.ofNatCode c) (Code.const k))) <;> simp [bitNat]
    have hI0 : Itest (Nat.pair (Encodable.encode ([] : List ℕ)) (Encodable.encode ([] : List ℕ))) =
        true := by
      rw [hItest, tupFst_pair, tupSnd_pair]
      exact bfRel_refl S _ _
    have hforth : ∀ L M : List ℕ, Itest (Nat.pair (Encodable.encode L) (Encodable.encode M)) =
        true →
        (∀ j, ∃ y, Itest (Nat.pair (Encodable.encode (L ++ [j])) (Encodable.encode (M ++ [y]))) =
            true) ∧
        ∀ j, ∃ x, Itest (Nat.pair (Encodable.encode (L ++ [x])) (Encodable.encode (M ++ [j]))) =
            true := by
      intro L M hLM
      rw [hItest, tupFst_pair, tupSnd_pair] at hLM
      obtain ⟨σ, hσ, hσL⟩ := hbf _ _ hLM
      constructor
      · intro j
        refine ⟨e.symm (σ (e₀ j)), ?_⟩
        rw [hItest, tupFst_pair, tupSnd_pair]
        have := bfRel_map_of_isRelIso hσ (ordO a) ((L ++ [j]).map e₀)
        convert this using 2
        simp [List.map_append, ← hσL]
      · intro j
        refine ⟨e₀.symm (σ.symm (e j)), ?_⟩
        rw [hItest, tupFst_pair, tupSnd_pair]
        have := bfRel_map_of_isRelIso hσ (ordO a) ((L ++ [e₀.symm (σ.symm (e j))]).map e₀)
        convert this using 2
        simp [List.map_append, ← hσL]
    obtain ⟨lx, my, hlxT, hmyT, hl, hr, hat⟩ := BFAux.chain_exists Itest hI hI0 hforth
    have hat' : ∀ s, AtomEq S S ((List.range s).map (fun r => e₀ (lx r)))
        ((List.range s).map (fun r => e (my r))) := by
      intro s
      have := ((hItest _).1 (hat s)).atomEq
      rw [tupFst_pair, tupSnd_pair, List.map_map, List.map_map] at this
      exact this
    obtain ⟨f, hf, σ, hσ, hσf⟩ := BFAux.exists_aut_of_chain S e₀ e lx my hat' hl hr
    -- the search for the stage at which `x` is added on the left
    have hq : TotIn {chi (jump Y)}
        (fun u => if (fun x s => decide (lx s = x)) (Nat.unpair u).1
            (Nat.unpair u).2 then 0 else 1) := by
      have hd : Computable (fun p : ℕ => if (Nat.unpair p).1 = (Nat.unpair p).2 then 0 else 1) :=
        (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair)
          (Primrec.snd.comp Primrec.unpair)) (Primrec.const 0) (Primrec.const 1)).to_comp
      have h1 : TotIn {chi (jump Y)} (fun z => (Nat.unpair z).2) :=
        computable_totIn (Primrec.snd.comp Primrec.unpair).to_comp
      have h2 : TotIn {chi (jump Y)} (fun z => (Nat.unpair z).1) :=
        computable_totIn (Primrec.fst.comp Primrec.unpair).to_comp
      have := totIn_comp (computable_totIn hd) (totIn_pair (totIn_comp hlxT h1) h2)
      refine Nat.RecursiveIn.of_eq this fun u => ?_
      simp only [Nat.unpair_pair]
      by_cases h : lx (Nat.unpair u).2 = (Nat.unpair u).1 <;> simp [h]
    obtain ⟨sf, hsfT, hsf⟩ := BFAux.totIn_search (q := fun x s => decide (lx s = x)) hq
      (fun x => (hl x).imp fun s hs => by simp [hs])
    have hfx : ∀ x, f x = my (sf x) := by
      intro x
      have hx : lx (sf x) = x := by simpa using hsf x
      rw [← hf (sf x), hx]
    have hfT : TotIn {chi (jump Y)} f := by
      have := totIn_comp hmyT hsfT
      exact Nat.RecursiveIn.of_eq this fun x => by rw [hfx]
    refine ⟨σ, hσ, ?_⟩
    have hres : TotIn {chi (jump Y)} (fun n => e.symm (σ (e₀ n))) := by
      refine Nat.RecursiveIn.of_eq hfT fun n => ?_
      simp only [hσf]
    exact RecursiveIn.iff_nat.mpr hres

variable {A : Type u}

/-- `prop:bfcat`, as relative categoricity at the level `2·|a| + 2` (`Structures.lean`). -/
theorem isRelCatAt_of_bf {S : RelStr A} (hS : IsComputableStr S) {a : ℕ} (ha : InO a)
    (hbf : ∀ l l' : List A, BFRel S S (ordO a) l l' → ∃ σ : A ≃ A, IsAut S σ ∧ l.map σ = l') :
    ∃ b, InO b ∧ ordO b = 2 * ordO a + 2 ∧ IsRelCatAt S b := by
  obtain ⟨b, hbO, hbord, hb⟩ := bfcat a ha
  obtain ⟨e₀, he₀⟩ := hS
  exact ⟨b, hbO, hbord, e₀, he₀, fun e => hb S hbf e₀ he₀ e⟩

/-- `prop:bfcat`, "in particular": relatively hyperarithmetically categorical. -/
theorem isRelHypCat_of_bf {S : RelStr A} (hS : IsComputableStr S) {a : ℕ} (ha : InO a)
    (hbf : ∀ l l' : List A, BFRel S S (ordO a) l l' → ∃ σ : A ≃ A, IsAut S σ ∧ l.map σ = l') :
    IsRelHypCat S := by
  obtain ⟨b, hbO, -, hb⟩ := isRelCatAt_of_bf hS ha hbf
  exact ⟨b, hbO, hb⟩

end BFCat

end Foundations
