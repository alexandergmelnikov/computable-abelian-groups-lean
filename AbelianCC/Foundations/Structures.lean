import AbelianCC.Foundations.HJump

/-!
# Computable structures, computable categoricity and relative `Δ⁰_α`-categoricity

General foundations (no abelian groups; imports only Mathlib and RecTheBasics through
`HJump.lean`). Source: the paper, §2.2, for arbitrary
structures (Theorem C and `prop:bfcat` are about arbitrary computable structures):

* *A computable structure `𝒜` is computably categorical (c.c.) if any two computable copies of `𝒜`
  are computably isomorphic; its computable dimension is the number of computable copies up to
  computable isomorphism.*
* *`𝒜` is relatively `Δ⁰_α`-categorical if for every copy `ℬ` of `𝒜` (with domain `ω`) there is an
  isomorphism `𝒜 → ℬ` which is `Δ⁰_α` relative to the atomic diagram `D(ℬ)`; relatively
  hyperarithmetically categorical if this holds for some computable ordinal `α`.*

Formalisation.
* A *structure* on a type `A` is `S : RelStr A = ℕ → Set (List A)`: the relation symbol `i` is
  interpreted as the set `S i` of tuples (lists) that satisfy it. This covers every countable
  language: a symbol of arity `n` is a set of lists of length `n`, a function symbol is given by its
  graph, a constant by a unary relation (see `withConsts`, which names a finite tuple of constants).
  Isomorphisms are bijections that preserve and reflect every relation (`IsRelIso`, `IsAut`).
* A *copy with domain `ℕ`* is an equivalence `e : ℕ ≃ A`, as in `AbelianCC/CompStructure.lean`: the
  copy is `ℕ` with the structure transported along `e`. Every structure with domain `ℕ` isomorphic
  to `(A, S)` arises this way, and the isomorphisms from the copy `e₁` onto the copy `e₂` are
  exactly the maps `e₂.symm ∘ σ ∘ e₁` for automorphisms `σ` of `(A, S)`.
* The *atomic diagram* `diag S e` of the copy `e` is the set of codes `⟨i, ⌜l⌝⟩` (`Nat.pair` and
  `Encodable.encode` of the list `l : List ℕ`) of the true atomic sentences `R_i(l)` of the copy
  (`diag_pair`). Equality on `ℕ` is decidable, so it needs no entry. The copy is *computable* if
  its diagram is (`IsComputableCopy`), and the structure is computable if it has a computable copy.
* *Computably isomorphic copies* (`CompIso`), *c.c.* (`IsCompCat`), *computable dimension at most
  `n`* (`HasCompDimLE`), *finite computable dimension* (`HasFiniteCompDim`).
* *Relative categoricity at the level of a notation `a ∈ O`* (`IsRelCatAt`): there is a computable
  copy `e₀` such that for every copy `e` some isomorphism from `e₀` onto `e` is computable in
  `D(e)^(a)` (`hjump (diag S e) a`, `Foundations/HJump.lean`). As in `AbelianCC/HypCat.lean`, this
  is relative `Δ⁰_α`-categoricity for `α = |a|` infinite and relative `Δ⁰_(n+1)`-categoricity for
  `n = |a|` finite; level `1` (the notation of `0`) is relative computable categoricity.
  *Relatively hyperarithmetically categorical* (`IsRelHypCat`): `IsRelCatAt S a` for some `a ∈ O`.
* Named constants (the paper's "`(G, c̄)`") are handled by expanding the language
  (`withConsts S cs`): its automorphisms are those of `S` that fix every constant
  (`isAut_withConsts_iff`), its copies place the constants at `e⁻¹(cs)`.

The bridge to the abelian-group definitions of Stages 2–4 is `AbelianCC/GroupStr.lean`.
-/

namespace Foundations

open KPComplete

universe u v w

section Helpers

/-- Computability in the characteristic function of a computable set is computability. -/
theorem computable_of_computableIn_chi {X : ℕ → Bool} (hX : Computable X) {α β : Type*}
    [Primcodable α] [Primcodable β] {f : α → β} (hf : ComputableIn {chi X} f) : Computable f := by
  refine RecursiveIn.partrec_of_oracle (O := {chi X}) ?_ hf
  intro g hg
  have hg' : g = chi X := hg
  subst hg'
  have hb : Computable (fun b : Bool => bitNat b) :=
    (Primrec.dom_bool (fun b : Bool => bitNat b)).to_comp
  have : Computable (fun n => bitNat (X n)) := hb.comp hX
  exact this

/-- The inverse of a computable bijection of `ℕ` is computable (unbounded search). -/
theorem computable_inverse {f g : ℕ → ℕ} (hf : Computable f) (hfg : ∀ m, f (g m) = m)
    (hgf : ∀ n, g (f n) = n) : Computable g := by
  have hp : Partrec₂ (fun m n : ℕ => (Part.some (decide (f n = m)) : Part Bool)) := by
    refine Computable.partrec (f := fun x : ℕ × ℕ => decide (f x.2 = x.1)) ?_
    have h2 : Computable₂ (fun a b : ℕ => decide (a = b)) :=
      (Primrec.eq.decide : Primrec₂ (fun a b : ℕ => decide (a = b))).to_comp
    exact h2.comp (hf.comp Computable.snd) Computable.fst
  have := Partrec.rfind hp
  refine Partrec.of_eq this fun m => ?_
  refine Part.eq_some_iff.mpr (Nat.mem_rfind.mpr ⟨by simp [hfg], fun {k} hk => ?_⟩)
  have : f k ≠ m := fun h => by
    have := hgf k; rw [h] at this; omega
  simp [this]

/-- Mapping a computable function over lists of numbers is computable. -/
theorem computable_list_map {f : ℕ → ℕ} (hf : Computable f) :
    Computable (fun l : List ℕ => l.map f) := by
  have h1 : Computable (fun l : List ℕ =>
      (Nat.rec ([] : List ℕ) (fun y IH => f (l.getD y 0) :: IH) l.length : List ℕ)) := by
    refine Computable.nat_rec (f := fun l : List ℕ => l.length) (g := fun _ => ([] : List ℕ))
      (h := fun (l : List ℕ) (p : ℕ × List ℕ) => f (l.getD p.1 0) :: p.2) Computable.list_length
      (Computable.const []) ?_
    refine Computable.list_cons.comp (hf.comp ?_) (Computable.snd.comp Computable.snd)
    have :=
        Computable.option_getD
        (Computable.list_getElem?.comp (Computable.fst : Computable fun p : List ℕ × (ℕ × List ℕ) =>
        p.1) (Computable.fst.comp Computable.snd)) (Computable.const (0 : ℕ))
    exact this.of_eq fun p => by simp [List.getD_eq_getElem?_getD]
  have h2 := Computable.list_reverse.comp h1
  refine h2.of_eq fun l => ?_
  have key : ∀ k, k ≤ l.length →
      (Nat.rec ([] : List ℕ) (fun y IH => f (l.getD y 0) :: IH) k : List ℕ) =
        ((l.take k).map f).reverse := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : k < l.length := hk
      simp only [ih (by omega), List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some,
        List.map_append, List.reverse_append, List.map_cons, List.map_nil, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.getD_eq_getElem _ _ hk']
      simp
  rw [key _ le_rfl]
  simp

end Helpers

/-- A structure on `A` in the relational language with symbols `0, 1, 2, …`: symbol `i` is
interpreted as the set of tuples (lists) `S i`. -/
abbrev RelStr (A : Type u) : Type u := ℕ → Set (List A)

section Iso

variable {A : Type u} {B : Type v} {C : Type w}

/-- `f` is an isomorphism from `(A, S)` onto `(B, T)`: it preserves and reflects every relation. -/
def IsRelIso (S : RelStr A) (T : RelStr B) (f : A ≃ B) : Prop :=
  ∀ (i : ℕ) (l : List A), l ∈ S i ↔ l.map f ∈ T i

/-- `σ` is an automorphism of `(A, S)`. -/
abbrev IsAut (S : RelStr A) (σ : A ≃ A) : Prop := IsRelIso S S σ

theorem isRelIso_refl (S : RelStr A) : IsRelIso S S (Equiv.refl A) := by
  intro i l
  simp

theorem IsRelIso.symm {S : RelStr A} {T : RelStr B} {f : A ≃ B} (h : IsRelIso S T f) :
    IsRelIso T S f.symm := by
  intro i l
  rw [h i (l.map f.symm)]
  simp

theorem IsRelIso.trans {S : RelStr A} {T : RelStr B} {U : RelStr C} {f : A ≃ B} {g : B ≃ C}
    (hf : IsRelIso S T f) (hg : IsRelIso T U g) : IsRelIso S U (f.trans g) := by
  intro i l
  rw [hf i l, hg i (l.map f)]
  simp [List.map_map, Function.comp_def]

/-- The expansion of `(A, S)` by the constants `cs = [c₀, c₁, …]`: symbol `2i` is `S i` and symbol
`2j + 1` is the unary relation `{c_j}` (empty if `j ≥ cs.length`). -/
def withConsts (S : RelStr A) (cs : List A) : RelStr A := fun i =>
  if i % 2 = 0 then S (i / 2) else {l | ∃ x, cs[i / 2]? = some x ∧ l = [x]}

theorem mem_withConsts_even (S : RelStr A) (cs : List A) (k : ℕ) (l : List A) :
    l ∈ withConsts S cs (2 * k) ↔ l ∈ S k := by
  simp [withConsts]

theorem mem_withConsts_odd (S : RelStr A) (cs : List A) (k : ℕ) (l : List A) :
    l ∈ withConsts S cs (2 * k + 1) ↔ ∃ x, cs[k]? = some x ∧ l = [x] := by
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [withConsts, h2]

/-- The automorphisms of `(A, S, cs)` are the automorphisms of `(A, S)` that fix each constant. -/
theorem isAut_withConsts_iff (S : RelStr A) (cs : List A) (σ : A ≃ A) :
    IsAut (withConsts S cs) σ ↔ IsAut S σ ∧ ∀ x ∈ cs, σ x = x := by
  constructor
  · intro h
    refine ⟨fun i l => ?_, fun x hx => ?_⟩
    · have := h (2 * i) l
      rwa [mem_withConsts_even, mem_withConsts_even] at this
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
      have := h (2 * j + 1) [x]
      rw [mem_withConsts_odd, mem_withConsts_odd] at this
      obtain ⟨y, hy, hxy⟩ := this.1 ⟨x, hj, rfl⟩
      rw [hj] at hy
      obtain rfl : x = y := Option.some.inj hy
      simpa using hxy
  · rintro ⟨hS, hc⟩ i l
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · rw [mem_withConsts_even, mem_withConsts_even]
      exact hS k l
    · rw [mem_withConsts_odd, mem_withConsts_odd]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, by simp [hc x (List.mem_of_getElem? hx)]⟩
      · rintro ⟨y, hy, hl⟩
        match l, hl with
        | [z], hl =>
          have hz : σ z = y := by simpa using hl
          have hyc : σ y = y := hc y (List.mem_of_getElem? hy)
          have : z = y := σ.injective (hz.trans hyc.symm)
          exact ⟨y, hy, by simp [this]⟩
        | [], hl => simp at hl
        | _ :: _ :: _, hl => simp at hl

end Iso

section Copies

variable {A : Type u}

open Classical in
/-- The atomic diagram of the copy of `(A, S)` with domain `ℕ` given by `e : ℕ ≃ A`: the code
`⟨i, ⌜l⌝⟩` of the atomic sentence `R_i(l)` is in it iff `R_i(l)` holds in the copy, i.e. iff
`l.map e ∈ S i`; numbers that do not code a list are not in it. -/
noncomputable def diag (S : RelStr A) (e : ℕ ≃ A) (k : ℕ) : Bool :=
  (Encodable.decode (α := List ℕ) k.unpair.2).elim false fun l => decide (l.map e ∈ S k.unpair.1)

theorem diag_pair (S : RelStr A) (e : ℕ ≃ A) (i : ℕ) (l : List ℕ) :
    diag S e (Nat.pair i (Encodable.encode l)) = true ↔ l.map e ∈ S i := by
  simp [diag, Nat.unpair_pair]

/-- The copy `e` of `(A, S)` is computable: its atomic diagram is computable. -/
def IsComputableCopy (S : RelStr A) (e : ℕ ≃ A) : Prop := Computable (diag S e)

/-- `(A, S)` is a computable structure: it has a computable copy with domain `ℕ`. -/
def IsComputableStr (S : RelStr A) : Prop := ∃ e : ℕ ≃ A, IsComputableCopy S e

/-- The copies `e₁` and `e₂` of `(A, S)` are computably isomorphic: some isomorphism from the copy
`e₁` onto the copy `e₂` (a map `e₂.symm ∘ σ ∘ e₁`, `σ` an automorphism) is computable. -/
def CompIso (S : RelStr A) (e₁ e₂ : ℕ ≃ A) : Prop :=
  ∃ σ : A ≃ A, IsAut S σ ∧ Computable (fun n => e₂.symm (σ (e₁ n)))

theorem CompIso.refl (S : RelStr A) (e : ℕ ≃ A) : CompIso S e e :=
  ⟨Equiv.refl A, isRelIso_refl S, Computable.id.of_eq fun n => by simp⟩

theorem CompIso.symm {S : RelStr A} {e₁ e₂ : ℕ ≃ A} (h : CompIso S e₁ e₂) : CompIso S e₂ e₁ := by
  obtain ⟨σ, hσ, hc⟩ := h
  refine ⟨σ.symm, IsRelIso.symm hσ, ?_⟩
  exact computable_inverse hc (g := fun n => e₁.symm (σ.symm (e₂ n))) (by simp) (by simp)

theorem CompIso.trans {S : RelStr A} {e₁ e₂ e₃ : ℕ ≃ A} (h₁₂ : CompIso S e₁ e₂)
    (h₂₃ : CompIso S e₂ e₃) : CompIso S e₁ e₃ := by
  obtain ⟨σ₁, hσ₁, hc₁⟩ := h₁₂
  obtain ⟨σ₂, hσ₂, hc₂⟩ := h₂₃
  refine ⟨σ₁.trans σ₂, IsRelIso.trans hσ₁ hσ₂, ?_⟩
  refine (hc₂.comp hc₁).of_eq fun n => ?_
  simp

/-- Computably isomorphic copies are computable together. -/
theorem CompIso.isComputableCopy {S : RelStr A} {e₁ e₂ : ℕ ≃ A} (h : CompIso S e₁ e₂)
    (h₁ : IsComputableCopy S e₁) : IsComputableCopy S e₂ := by
  obtain ⟨σ, hσ, hc⟩ := h
  set f' : ℕ → ℕ := fun n => e₁.symm (σ.symm (e₂ n)) with hf'
  have hf'c : Computable f' := by
    have := computable_inverse hc (g := f') (by simp [hf']) (by simp [hf'])
    exact this
  have he : ∀ n, e₂ n = σ (e₁ (f' n)) := fun n => by simp [hf']
  let g : ℕ → ℕ := fun k => Nat.pair k.unpair.1
    (((Encodable.decode (α := List ℕ) k.unpair.2).map fun l => Encodable.encode (l.map f')).getD
      k.unpair.2)
  have hg : Computable g := by
    refine (Primrec₂.natPair.to_comp).comp (Computable.fst.comp Computable.unpair) ?_
    refine Computable.option_getD ?_ (Computable.snd.comp Computable.unpair)
    refine Computable.option_map (Computable.decode.comp (Computable.snd.comp Computable.unpair)) ?_
    refine Computable.encode.comp ?_
    exact (computable_list_map hf'c).comp Computable.snd
  have key : ∀ k, diag S e₂ k = diag S e₁ (g k) := by
    intro k
    cases hd : Encodable.decode (α := List ℕ) k.unpair.2 with
    | none => simp only [diag, g, hd, Option.elim_none, Option.map_none, Option.getD_none,
        Nat.unpair_pair]
    | some l =>
      simp only [diag, g, hd, Option.elim_some, Option.map_some, Option.getD_some,
        Nat.unpair_pair, Encodable.encodek]
      rw [decide_eq_decide]
      simp only [Nat.unpair_pair]
      have h1 := hσ k.unpair.1 ((l.map f').map e₁)
      have h2 : ((l.map f').map e₁).map σ = l.map e₂ := by
        simp [List.map_map, Function.comp_def, he]
      rw [h2] at h1
      exact h1.symm
  have : diag S e₂ = diag S e₁ ∘ g := funext key
  rw [IsComputableCopy, this]
  exact h₁.comp hg

/-- `(A, S)` is computably categorical: it is computable and any two computable copies are
computably isomorphic. -/
def IsCompCat (S : RelStr A) : Prop :=
  IsComputableStr S ∧
    ∀ e₁ e₂ : ℕ ≃ A, IsComputableCopy S e₁ → IsComputableCopy S e₂ → CompIso S e₁ e₂

/-- The computable dimension of `(A, S)` is at most `n`: some `n` computable copies represent
every computable copy up to computable isomorphism. -/
def HasCompDimLE (S : RelStr A) (n : ℕ) : Prop :=
  ∃ L : List (ℕ ≃ A), L.length ≤ n ∧ (∀ e ∈ L, IsComputableCopy S e) ∧
    ∀ e : ℕ ≃ A, IsComputableCopy S e → ∃ e' ∈ L, CompIso S e' e

/-- `(A, S)` is a computable structure of finite computable dimension. -/
def HasFiniteCompDim (S : RelStr A) : Prop := IsComputableStr S ∧ ∃ n, HasCompDimLE S n

/-- Computably categorical means computable of computable dimension `1`. -/
theorem isCompCat_iff (S : RelStr A) : IsCompCat S ↔ IsComputableStr S ∧ HasCompDimLE S 1 := by
  constructor
  · rintro ⟨⟨e, he⟩, h⟩
    refine ⟨⟨e, he⟩, [e], by simp, by simpa using he, fun e' he' => ⟨e, by simp, h e e' he he'⟩⟩
  · rintro ⟨hS, L, hL, hL1, hL2⟩
    refine ⟨hS, fun e₁ e₂ h₁ h₂ => ?_⟩
    obtain ⟨a, ha, hc₁⟩ := hL2 e₁ h₁
    obtain ⟨b, hb, hc₂⟩ := hL2 e₂ h₂
    have hab : a = b := by
      match L, hL, ha, hb with
      | [x], _, ha, hb => simp at ha hb; rw [ha, hb]
      | [], _, ha, _ => simp at ha
      | _ :: _ :: _, hL, _, _ => simp at hL
    subst hab
    exact hc₁.symm.trans hc₂

theorem IsCompCat.hasFiniteCompDim {S : RelStr A} (h : IsCompCat S) : HasFiniteCompDim S :=
  ⟨((isCompCat_iff S).1 h).1, 1, ((isCompCat_iff S).1 h).2⟩

end Copies

section Relative

variable {A : Type u}

/-- `(A, S)` is relatively categorical at the level of the notation `a`: there is a computable copy
`e₀` such that for every copy `e` some isomorphism from `e₀` onto `e` is computable in
`D(e)^(a)`. -/
def IsRelCatAt (S : RelStr A) (a : ℕ) : Prop :=
  ∃ e₀ : ℕ ≃ A, IsComputableCopy S e₀ ∧
    ∀ e : ℕ ≃ A, ∃ σ : A ≃ A, IsAut S σ ∧
      ComputableIn {chi (hjump (diag S e) a)} (fun n => e.symm (σ (e₀ n)))

/-- `(A, S)` is relatively hyperarithmetically categorical: relatively `Δ⁰_α`-categorical for some
computable ordinal `α`. -/
def IsRelHypCat (S : RelStr A) : Prop := ∃ a, InO a ∧ IsRelCatAt S a

theorem computableIn_of_turingReducible' {α σ : Type*} [Primcodable α] [Primcodable σ]
    {g h : ℕ →. ℕ} (hgh : TuringReducible g h) {f : α → σ} (hf : ComputableIn {g} f) :
    ComputableIn {h} f :=
  RecursiveIn.subst hf fun g' hg' => by
    rw [Set.mem_singleton_iff] at hg'
    subst hg'
    exact hgh

/-- Higher levels are weaker. -/
theorem IsRelCatAt.mono {S : RelStr A} {a b : ℕ} (hab : LtO a b) (h : IsRelCatAt S a) :
    IsRelCatAt S b := by
  obtain ⟨e₀, he₀, h⟩ := h
  refine ⟨e₀, he₀, fun e => ?_⟩
  obtain ⟨σ, hσ, hc⟩ := h e
  exact ⟨σ, hσ, computableIn_of_turingReducible' (hjump_le_of_ltO (diag S e) hab) hc⟩

/-- Relatively computably categorical (level `1`, the notation of `0`) implies computably
categorical. -/
theorem IsRelCatAt.isCompCat {S : RelStr A} (h : IsRelCatAt S 1) : IsCompCat S := by
  obtain ⟨e₀, he₀, h⟩ := h
  have key : ∀ e, IsComputableCopy S e → CompIso S e₀ e := by
    intro e he
    obtain ⟨σ, hσ, hc⟩ := h e
    rw [hjump_one] at hc
    exact ⟨σ, hσ, computable_of_computableIn_chi he hc⟩
  exact ⟨⟨e₀, he₀⟩, fun e₁ e₂ h₁ h₂ => (key e₁ h₁).symm.trans (key e₂ h₂)⟩

/-- Relatively computably categorical implies relatively hyperarithmetically categorical. -/
theorem IsRelCatAt.isRelHypCat_of_one {S : RelStr A} (h : IsRelCatAt S 1) : IsRelHypCat S :=
  ⟨1, InO.one, h⟩

end Relative

end Foundations
