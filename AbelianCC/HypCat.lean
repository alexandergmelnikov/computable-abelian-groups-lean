import AbelianCC.RelCompCat
import AbelianCC.Foundations.HJump

/-!
# Relative `Δ⁰_α`-categoricity of abelian groups

Source: the paper, §2.2: `A` is *relatively
`Δ⁰_α`-categorical* if for every copy `B` of `A` with domain `ω` there is an isomorphism `A → B`
that is `Δ⁰_α` relative to the atomic diagram `D(B)`; *relatively hyperarithmetically categorical*
if this holds for some computable ordinal `α`.

Formalisation (on top of `CompStructure.lean` and `Foundations/HJump.lean`):
* `diagram e`: the atomic diagram of the copy `e : ℕ ≃ G`, as the set of codes
  `⟨⟨m, n⟩, k⟩` with `e m + e n = e k` (the graph of addition; Turing equivalent to the addition
  table `addOracle e`, see `diagram_equiv`, and to the atomic diagram in the language of groups).
* `IsRelCatAt G params a` for a notation `a ∈ O`: there is a computable copy `e₀` such that for
  every copy `e` and every placement `τ` of the parameters, some isomorphism from `e₀` onto `e`
  sending the parameters to their images is computable in `D(e)^(a)` (`hjump (diagram e) a`).
  This is relative `Δ⁰_α`-categoricity for `α = |a|` when `α` is infinite, and relative
  `Δ⁰_(n+1)`-categoricity when `α = n` is finite (Ash–Knight's convention: `Δ⁰_(n+1)(X)` is
  computable in `X^(n)`). Level `1` (the notation of `0`) is relative computable categoricity
  (`isRelCatAt_one_iff`).
* `IsRelHypCatOver G params`: `IsRelCatAt G params a` for some `a ∈ O`, i.e. relatively
  hyperarithmetically categorical (relatively `Δ⁰_α`-categorical for some computable ordinal `α`).
-/

namespace AbelianCC

open Foundations KPComplete

section General

variable {G : Type*} [AddCommGroup G]

/-- The atomic diagram of the copy `e`: the graph `{⟨⟨m, n⟩, k⟩ : e m + e n = e k}` of addition. -/
noncomputable def diagram (e : ℕ ≃ G) : ℕ → Bool := fun x =>
  decide (addTable e x.unpair.1.unpair.1 x.unpair.1.unpair.2 = x.unpair.2)

/-- Computability in an oracle transfers along Turing reducibility of the oracles. -/
theorem computableIn_of_turingReducible {α σ : Type*} [Primcodable α] [Primcodable σ]
    {g h : ℕ →. ℕ} (hgh : TuringReducible g h) {f : α → σ} (hf : ComputableIn {g} f) :
    ComputableIn {h} f :=
  RecursiveIn.subst hf fun g' hg' => by
    rw [Set.mem_singleton_iff] at hg'
    subst hg'
    exact hgh

theorem turingReducible_iterate_jump (X : ℕ → Bool) {k l : ℕ} (h : k ≤ l) :
    TuringReducible (chi (CETheory.jump^[k] X)) (chi (CETheory.jump^[l] X)) := by
  induction l, h using Nat.le_induction with
  | base => exact TuringReducible.refl _
  | succ l _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (CETheory.le_jump _)

theorem diagram_apply (e : ℕ ≃ G) (a k : ℕ) :
    diagram e (Nat.pair a k) = true ↔ addTable e a.unpair.1 a.unpair.2 = k := by
  simp [diagram]

/-- The graph of addition and the addition table compute each other. -/
theorem diagram_equiv (e : ℕ ≃ G) :
    TuringReducible (addOracle e) (chi (diagram e)) ∧
      TuringReducible (chi (diagram e)) (addOracle e) := by
  constructor
  · -- search for the least `k` with `⟨⟨m, n⟩, k⟩` in the diagram
    have hflip : Nat.RecursiveIn {chi (diagram e)}
        (fun b => (Part.some (1 - b) : Part ℕ)) :=
      Nat.Primrec.recursiveIn (O := {chi (diagram e)}) (f := fun b => 1 - b)
        (Primrec.nat_iff.mp (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id))
    have hg : Nat.RecursiveIn {chi (diagram e)}
        (fun x => (chi (diagram e) x) >>= fun b => (Part.some (1 - b) : Part ℕ)) :=
      Nat.RecursiveIn.comp hflip (Nat.RecursiveIn.oracle _ (Set.mem_singleton _))
    have hr := Nat.RecursiveIn.rfind hg
    refine RecursiveIn.iff_nat.mpr (hr.of_eq fun a => ?_)
    simp only [addOracle]
    refine Part.eq_some_iff.mpr ?_
    refine Nat.mem_rfind.mpr ⟨?_, ?_⟩
    · simp [chi, bitNat, diagram_apply]
    · intro m hm
      have : ¬ addTable e a.unpair.1 a.unpair.2 = m := by omega
      simp [chi, bitNat, diagram_apply, this]
  · set O : Set (ℕ →. ℕ) := {addOracle e} with hO
    have hor : Nat.RecursiveIn O (addOracle e) := .oracle _ (Set.mem_singleton _)
    have ht : Nat.RecursiveIn O
        (fun x => (Part.some (addTable e x.unpair.1.unpair.1 x.unpair.1.unpair.2) : Part ℕ)) := by
      have := Nat.RecursiveIn.comp hor (Nat.RecursiveIn.left (O := O))
      refine this.of_eq fun x => ?_
      simp only [Part.coe_some]
      exact Part.bind_some _ (addOracle e)
    have hp := Nat.RecursiveIn.pair ht (Nat.RecursiveIn.right (O := O))
    have hpred : PrimrecPred (fun z : ℕ => z.unpair.1 = z.unpair.2) :=
      Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
    have hprim : Primrec (fun z : ℕ => bitNat (decide (z.unpair.1 = z.unpair.2))) := by
      have := Primrec.ite hpred (Primrec.const 1) (Primrec.const 0)
      refine this.of_eq fun z => ?_
      by_cases h : z.unpair.1 = z.unpair.2 <;> simp [bitNat, h]
    have hd : Nat.RecursiveIn O
        (fun z => (Part.some (bitNat (decide (z.unpair.1 = z.unpair.2))) : Part ℕ)) :=
      Nat.Primrec.recursiveIn (O := O) (f := fun z => bitNat (decide (z.unpair.1 = z.unpair.2)))
        (Primrec.nat_iff.mp hprim)
    have hc := Nat.RecursiveIn.comp hd hp
    refine RecursiveIn.iff_nat.mpr (hc.of_eq fun x => ?_)
    simp [chi, diagram, Seq.seq, Part.bind_some]

variable (G) in
/-- `(G, params)` is relatively categorical at the level of the notation `a`: isomorphisms
computable in `D(B)^(a)`. -/
def IsRelCatAt (params : List G) (a : ℕ) : Prop :=
  ∃ e₀ : ℕ ≃ G, IsComputableCopy e₀ ∧
    ∀ (e : ℕ ≃ G) (τ : G ≃+ G), ∃ σ : G ≃+ G, (∀ g ∈ params, σ g = τ g) ∧
      ComputableIn {chi (hjump (diagram e) a)} (fun n => e.symm (σ (e₀ n)))

variable (G) in
/-- `(G, params)` is relatively hyperarithmetically categorical: relatively `Δ⁰_α`-categorical
for some computable ordinal `α`. -/
def IsRelHypCatOver (params : List G) : Prop :=
  ∃ a, InO a ∧ IsRelCatAt G params a

variable (G) in
/-- `G` is relatively hyperarithmetically categorical. -/
def IsRelHypCat : Prop := IsRelHypCatOver G []

variable (G) in
/-- Relative `Δ⁰_n`-categoricity of `(G, params)` for a finite level `n ≥ 1`: isomorphisms
computable in `D(B)^(n-1)`, the `(n-1)`-st Turing jump of the diagram (Post's theorem: the sets
`Δ⁰_n` relative to `X` are those computable in `X^(n-1)`). At `n = 0` it is the same as at
`n = 1`. -/
def IsRelDeltaCat (params : List G) (n : ℕ) : Prop :=
  ∃ e₀ : ℕ ≃ G, IsComputableCopy e₀ ∧
    ∀ (e : ℕ ≃ G) (τ : G ≃+ G), ∃ σ : G ≃+ G, (∀ g ∈ params, σ g = τ g) ∧
      ComputableIn {chi (CETheory.jump^[n - 1] (diagram e))} (fun k => e.symm (σ (e₀ k)))

/-- Level `1` (the notation of the ordinal `0`) is relative computable categoricity. -/
theorem isRelCatAt_one_iff (params : List G) :
    IsRelCatAt G params 1 ↔ IsRelCompCatOver G params := by
  have h1 : ∀ e : ℕ ≃ G, ∀ f : ℕ → ℕ, (ComputableIn {chi (hjump (diagram e) 1)} f ↔
      ComputableIn {addOracle e} f) := fun e f => by
    rw [hjump_one]
    exact ⟨computableIn_of_turingReducible (diagram_equiv e).2,
      computableIn_of_turingReducible (diagram_equiv e).1⟩
  unfold IsRelCatAt IsRelCompCatOver
  refine exists_congr fun e₀ => and_congr_right fun _ => forall_congr' fun e =>
    forall_congr' fun τ => exists_congr fun σ => and_congr_right fun _ => h1 e _

/-- Higher levels are weaker. -/
theorem IsRelCatAt.mono {params : List G} {a b : ℕ} (hab : LtO a b)
    (h : IsRelCatAt G params a) : IsRelCatAt G params b := by
  obtain ⟨e₀, he₀, h⟩ := h
  refine ⟨e₀, he₀, fun e τ => ?_⟩
  obtain ⟨σ, hσ, hc⟩ := h e τ
  exact ⟨σ, hσ, computableIn_of_turingReducible (hjump_le_of_ltO (diagram e) hab) hc⟩

theorem IsRelCompCatOver.isRelHypCatOver {params : List G} (h : IsRelCompCatOver G params) :
    IsRelHypCatOver G params := by
  exact ⟨1, InO.one, (isRelCatAt_one_iff params).2 h⟩

/-- Forgetting the parameters. -/
theorem IsRelHypCatOver.isRelHypCat {params : List G} (h : IsRelHypCatOver G params) :
    IsRelHypCat G := by
  obtain ⟨a, ha, e₀, he₀, h⟩ := h
  refine ⟨a, ha, e₀, he₀, fun e τ => ?_⟩
  obtain ⟨σ, -, hσ⟩ := h e τ
  exact ⟨σ, by simp, hσ⟩

/-- The finite levels are the levels of the finite notations: relatively `Δ⁰_(n+1)` is
`D(B)^(n)`, the level of the notation of `n`. -/
theorem isRelDeltaCat_succ_iff (params : List G) (n : ℕ) :
    IsRelDeltaCat G params (n + 1) ↔ IsRelCatAt G params (natNotation n) := by
  unfold IsRelDeltaCat IsRelCatAt
  simp only [Nat.add_sub_cancel, hjump_natNotation]

/-- Relatively `Δ⁰_1`-categorical is relatively computably categorical. -/
theorem isRelDeltaCat_one_iff (params : List G) :
    IsRelDeltaCat G params 1 ↔ IsRelCompCatOver G params := by
  rw [isRelDeltaCat_succ_iff params 0]
  exact isRelCatAt_one_iff params

theorem IsRelDeltaCat.mono {params : List G} {m n : ℕ} (hmn : m ≤ n)
    (h : IsRelDeltaCat G params m) : IsRelDeltaCat G params n := by
  obtain ⟨e₀, he₀, h⟩ := h
  refine ⟨e₀, he₀, fun e τ => ?_⟩
  obtain ⟨σ, hσ, hc⟩ := h e τ
  exact ⟨σ, hσ, computableIn_of_turingReducible
    (turingReducible_iterate_jump (diagram e) (by omega)) hc⟩

theorem IsRelDeltaCat.isRelHypCatOver {params : List G} {n : ℕ} (h : IsRelDeltaCat G params n) :
    IsRelHypCatOver G params := by
  cases n with
  | zero => exact (IsRelDeltaCat.mono (Nat.zero_le 1) h |>
      (isRelDeltaCat_one_iff params).1).isRelHypCatOver
  | succ n => exact ⟨natNotation n, inO_natNotation n, (isRelDeltaCat_succ_iff params n).1 h⟩

end General

/-- `W` is relatively hyperarithmetically categorical, with `b` as parameter and without. -/
theorem GroupW.isRelHypCatOver (p : ℕ) [Fact p.Prime] :
    IsRelHypCatOver (GroupW.W p) [GroupW.b p] ∧ IsRelHypCat (GroupW.W p) := by
  exact ⟨(GroupW.isRelCompCatOver p).isRelHypCatOver, (GroupW.isRelCompCat p).isRelHypCatOver⟩

/-- `G_ω` is relatively hyperarithmetically categorical, with parameters `b, a` and without. -/
theorem GroupGOmega.isRelHypCatOver (p : ℕ) [Fact p.Prime] :
    IsRelHypCatOver (GroupGOmega.Gω p) [GroupGOmega.b p, GroupGOmega.a p] ∧
      IsRelHypCat (GroupGOmega.Gω p) := by
  exact ⟨(GroupGOmega.isRelCompCatOver p).isRelHypCatOver,
    (GroupGOmega.isRelCompCat p).isRelHypCatOver⟩

end AbelianCC
