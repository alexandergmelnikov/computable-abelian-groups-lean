import Mathlib

/-!
# Computable copies of groups and relative computable categoricity

Shared definitions. They follow the paper, §2.2:

* *A group is computable if its domain is `ω` and its operation is computable.* A copy of a group
  `G` with domain `ℕ` is given here by an equivalence `e : ℕ ≃ G`: the copy is `ℕ` with the
  addition `m ⊕ n = e⁻¹(e m + e n)` (`addTable e`), and every group with domain `ℕ` isomorphic to
  `G` arises this way. The copy is computable when `addTable e` is a computable function
  (`IsComputableCopy`), and `G` is a computable group when it has a computable copy
  (`IsComputableGroup`).
* *A computable structure `A` is relatively computably categorical if for every copy `B` of `A`
  with domain `ω` there is an isomorphism `A → B` computable relative to the atomic diagram
  `D(B)`.* The oracle used here is the addition table of `B` (`addOracle e`, on codes
  `Nat.pair m n`). It is Turing equivalent to `D(B)` in the language of groups: `D(B)` decides
  `m ⊕ n = k`, and conversely every atomic sentence of `B` (an equation between terms built
  from `+`, `-`, `0` and the elements of `ℕ`) can be evaluated with the table, since `0` and
  inverses are found by search. Relative computability is Mathlib's `ComputableIn`.
* *With parameters `ā`.* The paper says `W` is relatively computably categorical "with `b` as
  the only parameter" and `G_ω` "with parameters `b` and `a`". This is formalised as relative
  computable categoricity of the expanded structure `(G, ā)` (`IsRelCompCatOver G ā`): a copy of
  `(G, ā)` is a copy `e` of `G` together with the images `τ ā` of the parameters under some
  automorphism `τ` of `G`, and the isomorphism from the computable copy must send `ā` to them.
  With no parameters this is `IsRelCompCat G`.

An isomorphism from the copy `e₀` onto the copy `e` is a bijection `f : ℕ → ℕ` with
`f (m ⊕₀ n) = f m ⊕ f n`; these are exactly the maps `e.symm ∘ σ ∘ e₀` for automorphisms `σ`
of `G`, which is how the definitions below quantify over them.
-/

namespace AbelianCC

section Copies

variable {G : Type*} [AddCommGroup G]

/-- The addition of the copy of `G` given by `e : ℕ ≃ G`: `m ⊕ n = e⁻¹(e m + e n)`. -/
def addTable (e : ℕ ≃ G) (m n : ℕ) : ℕ := e.symm (e m + e n)

/-- The addition table of the copy `e`, as an oracle: `Nat.pair m n ↦ m ⊕ n`. -/
def addOracle (e : ℕ ≃ G) : ℕ →. ℕ := fun k => Part.some (addTable e k.unpair.1 k.unpair.2)

/-- The copy `e` of `G` is computable: its addition is a computable function `ℕ → ℕ → ℕ`. -/
def IsComputableCopy (e : ℕ ≃ G) : Prop := Computable₂ (addTable e)

variable (G) in
/-- `G` is a computable group: it has a computable copy with domain `ℕ`. -/
def IsComputableGroup : Prop := ∃ e : ℕ ≃ G, IsComputableCopy e

variable (G) in
/-- The expanded structure `(G, params)` is relatively computably categorical: there is a
computable copy `e₀` such that for every copy `e` of `G` and every automorphism `τ` (the images
of the parameters in the copy are those of `τ params`), some automorphism `σ` agrees with `τ` on
the parameters and the isomorphism `e.symm ∘ σ ∘ e₀` from the copy `e₀` onto the copy `e` is
computable relative to the addition table of `e`. -/
def IsRelCompCatOver (params : List G) : Prop :=
  ∃ e₀ : ℕ ≃ G, IsComputableCopy e₀ ∧
    ∀ (e : ℕ ≃ G) (τ : G ≃+ G), ∃ σ : G ≃+ G, (∀ g ∈ params, σ g = τ g) ∧
      ComputableIn {addOracle e} (fun n => e.symm (σ (e₀ n)))

variable (G) in
/-- `G` is relatively computably categorical (no parameters). -/
def IsRelCompCat : Prop := IsRelCompCatOver G []

theorem addTable_spec (e : ℕ ≃ G) (m n : ℕ) : e (addTable e m n) = e m + e n := by
  simp [addTable]

/-- The addition table is computable relative to its own oracle. -/
theorem computableIn₂_addTable (e : ℕ ≃ G) : ComputableIn₂ {addOracle e} (addTable e) := by
  have h : Nat.RecursiveIn {addOracle e} (addOracle e) := .oracle _ (Set.mem_singleton _)
  unfold ComputableIn₂ ComputableIn RecursiveIn
  refine Nat.RecursiveIn.of_eq h fun k => ?_
  simp [addOracle]

theorem IsRelCompCatOver.isComputableGroup {params : List G} (h : IsRelCompCatOver G params) :
    IsComputableGroup G :=
  ⟨h.choose, h.choose_spec.1⟩

/-- Relative computable categoricity over parameters implies it without parameters. -/
theorem IsRelCompCatOver.isRelCompCat {params : List G} (h : IsRelCompCatOver G params) :
    IsRelCompCat G := by
  obtain ⟨e₀, he₀, h⟩ := h
  refine ⟨e₀, he₀, fun e τ => ?_⟩
  obtain ⟨σ, -, hσ⟩ := h e τ
  exact ⟨σ, by simp, hσ⟩

/-- Moving a copy by an automorphism of `G` does not change its addition table. -/
theorem addTable_trans (e : ℕ ≃ G) (τ : G ≃+ G) :
    addTable (e.trans τ.toEquiv) = addTable e := by
  funext m n
  simp only [addTable, Equiv.trans_apply, Equiv.symm_trans_apply, AddEquiv.toEquiv_eq_coe,
    AddEquiv.coe_toEquiv, AddEquiv.coe_toEquiv_symm]
  rw [← map_add, AddEquiv.symm_apply_apply]

/-- To prove `IsRelCompCatOver G params` it suffices to treat copies in which the parameters
sit where `e` puts them (`τ = 1`): every copy of `(G, params)` is of this form after moving `e`
by an automorphism, which does not change the addition table. -/
theorem isRelCompCatOver_of_forall_copy {params : List G} (e₀ : ℕ ≃ G)
    (he₀ : IsComputableCopy e₀)
    (h : ∀ e : ℕ ≃ G, ∃ σ : G ≃+ G, (∀ g ∈ params, σ g = g) ∧
      ComputableIn {addOracle e} (fun n => e.symm (σ (e₀ n)))) :
    IsRelCompCatOver G params := by
  refine ⟨e₀, he₀, fun e τ => ?_⟩
  obtain ⟨σ, hσp, hσ⟩ := h (e.trans τ.symm.toEquiv)
  have hor : addOracle (e.trans τ.symm.toEquiv) = addOracle e := by
    unfold addOracle
    rw [addTable_trans]
  refine ⟨σ.trans τ, fun g hg => by simp [hσp g hg], ?_⟩
  rw [hor] at hσ
  convert hσ using 2 with n
  simp

end Copies

section LinearCombinations

variable {G : Type*} [AddCommGroup G]

/-- The linear combination `Σ_k cs_k • gs_k` with natural coefficients; entries beyond the
length of the shorter list are ignored. -/
def linN (cs : List ℕ) (gs : List G) : G :=
  (List.zipWith (fun c g => c • g) cs gs).sum

@[simp] theorem linN_nil_left (gs : List G) : linN [] gs = 0 := by simp [linN]

@[simp] theorem linN_nil_right (cs : List ℕ) : linN cs ([] : List G) = 0 := by simp [linN]

@[simp] theorem linN_cons_cons (c : ℕ) (cs : List ℕ) (g : G) (gs : List G) :
    linN (c :: cs) (g :: gs) = c • g + linN cs gs := by
  simp [linN]

/-- Additive maps commute with linear combinations. -/
theorem map_linN {H : Type*} [AddCommGroup H] (f : G →+ H) (cs : List ℕ) (gs : List G) :
    f (linN cs gs) = linN cs (gs.map f) := by
  induction cs generalizing gs with
  | nil => simp
  | cons c cs ih =>
    cases gs with
    | nil => simp
    | cons g gs => simp [ih]

end LinearCombinations

end AbelianCC
