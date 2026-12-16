import AbelianCC.CompStructure

/-!
# Tools for computable copies of abelian groups

General facts about copies
`e : ℕ ≃ G` of an abelian group with computable addition (`IsComputableCopy`, `CompStructure.lean`),
used for the computability parts of the diagonalization (§4 of the paper, `DiagComp.lean`) and of
`lem:pullback` (c); they do not depend on the paper's groups and are meant for reuse.

* Arithmetic in a computable copy: `computable_neg` (by search, `-x` is the `y` with `x + y = 0`),
  `computable_nsmul`, `computable_sub`, `computable_sum_nsmul` (natural linear combinations of a
  fixed finite family).
* Transport: `addTable_trans_addEquiv`, `isComputableCopy_trans` (moving a copy along a group
  isomorphism keeps its addition table).
* Decidable subgroups: `computablePred_mem_of_finite` (a finite subgroup is decidable in every copy,
  being a finite set of codes).
* Quotients: `exists_computable_quotient` (a quotient by a decidable subgroup, if infinite, has a
  computable copy with computable quotient map and a computable section) and
  `exists_computable_selfQuot` (for the maps `q_i` of §4.1: if `G/A ≅ G` with `A` finite, the
  surjection `G → G/A ≅ G` is computable from any computable copy to some computable copy).

Relativization (computability in an oracle `X`) is not needed for §4 and is not done here.
-/

namespace AbelianCC

universe u

namespace CompGroupsAux

/-- Unbounded search: the least `n` with `p a n = true` is computable. -/
theorem exists_computable_least {α : Type*} [Primcodable α] {p : α → ℕ → Bool} (hp : Computable₂ p)
    (h : ∀ a, ∃ n, p a n = true) :
    ∃ s : α → ℕ, Computable s ∧ ∀ a, p a (s a) = true ∧ ∀ m < s a, p a m = false := by
  classical
  have hP : ComputablePred (fun q : α × ℕ => p q.1 q.2 = true) :=
    Computable.computablePred ((hp : Computable fun q : α × ℕ => p q.1 q.2).of_eq fun q => by simp)
  refine ⟨fun a => Nat.find (h a), Computable.find (P := fun a n => p a n = true) hP h, fun a =>
      ⟨Nat.find_spec (h a), fun m hm => ?_⟩⟩
  simpa using Nat.find_min (h a) hm

/-- search in a Primcodable type -/
theorem exists_computable_choice {α β : Type*} [Primcodable α] [Primcodable β] [Inhabited β]
    {P : α → β → Bool} (hP : Computable₂ P) (h : ∀ a, ∃ b, P a b = true) :
    ∃ s : α → β, Computable s ∧ ∀ a, P a (s a) = true := by
  let q : α → ℕ → Bool := fun a k => (Encodable.decode (α := β) k).elim false (P a)
  have hq : Computable₂ q := by
    have h1 : Computable (fun x : α × ℕ => (Encodable.decode (α := β) x.2)) :=
      Computable.decode.comp Computable.snd
    have := Computable.option_casesOn (σ := Bool) h1 (Computable.const false)
      (g := fun (x : α × ℕ) (b : β) => P x.1 b)
      (hP.comp (Computable.fst.comp Computable.fst) Computable.snd)
    exact this.of_eq fun x => by simp only [q]; cases (Encodable.decode (α := β) x.2) <;> rfl
  obtain ⟨t, ht, hts⟩ := exists_computable_least hq (fun a => by
    obtain ⟨b, hb⟩ := h a
    exact ⟨Encodable.encode b, by simp [q, hb]⟩)
  refine ⟨fun a => (Encodable.decode (α := β) (t a)).getD default, ?_, fun a => ?_⟩
  · exact Computable.option_getD (Computable.decode.comp ht) (Computable.const _)
  · have := (hts a).1
    simp only [q] at this
    cases hd : Encodable.decode (α := β) (t a) with
    | none => simp [hd] at this
    | some b => simpa [hd] using this


theorem computable_decide_eq {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f g : α → β} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => decide (f a = g a)) :=
  (Primrec.eq.decide.to_comp : Computable₂ fun a b : β => decide (a = b)).comp hf hg

/-- A function into `Fin r → σ` is computable iff all its coordinates are. -/
theorem computable_fin_curry {α σ : Type*} [Primcodable α] [Primcodable σ] {r : ℕ}
    {f : α → Fin r → σ} (h : ∀ i, Computable (fun a => f a i)) : Computable f := by
  have := (Primrec.vector_get' : Primrec (@List.Vector.get σ r)).to_comp.comp
      (Computable.vector_ofFn h)
  exact this.of_eq fun a => by funext i; simp

theorem computable_fin_apply {α σ : Type*} [Primcodable α] [Primcodable σ] {r : ℕ}
    {f : α → Fin r → σ} (hf : Computable f) (i : Fin r) : Computable (fun a => f a i) :=
  (Computable.fin_app (σ := σ) (n := r)).comp hf (Computable.const i)


/-- membership in a fixed finite list is computable -/
theorem computable_mem_list (l : List ℕ) : ComputablePred (fun n : ℕ => n ∈ l) := by
  classical
  refine Computable.computablePred ?_
  have : Primrec fun n : ℕ => decide (l.idxOf n < l.length) :=
    (Primrec.nat_lt.decide).comp (Primrec.list_idxOf₁ l) (Primrec.const _)
  exact this.to_comp.of_eq fun n => by simp [List.idxOf_lt_length_iff]

/-- Bounded universal quantifier over a computable predicate. -/
theorem computable_forall_lt {α : Type*} [Primcodable α] {p : α → ℕ → Bool} (hp : Computable₂ p) :
    Computable₂ (fun (a : α) (n : ℕ) => decide (∀ m < n, p a m = true)) := by
  have h := Computable.nat_rec (f := fun x : α × ℕ => x.2) (g := fun _ : α × ℕ => true)
    (h := fun (x : α × ℕ) (y : ℕ × Bool) => y.2 && p x.1 y.1) Computable.snd (Computable.const _)
    ((Primrec.and.to_comp : Computable₂ and).comp (Computable.snd.comp Computable.snd)
      (hp.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)))
  refine h.of_eq fun ⟨a, n⟩ => ?_
  show Nat.rec (motive := fun _ => Bool) true (fun y IH => IH && p a y) n = _
  induction n with
  | zero => simp
  | succ n ih =>
    show (Nat.rec (motive := fun _ => Bool) true (fun y IH => IH && p a y) n && p a n) = _
    rw [ih]
    simp only [Nat.forall_lt_succ_right]
    by_cases h1 : ∀ m < n, p a m = true <;> by_cases h2 : p a n = true <;> simp [h1, h2]


/-- A decidable infinite set of numbers has a computable increasing enumeration with computable
inverse. -/
theorem exists_enum {R : ℕ → Bool} (hR : Computable R) (hinf : ∀ a, ∃ n, a ≤ n ∧ R n = true) :
    ∃ r idx : ℕ → ℕ, Computable r ∧ Computable idx ∧ StrictMono r ∧ (∀ k, R (r k) = true) ∧
      ∀ n, R n = true → r (idx n) = n := by
  have hp : Computable₂ (fun (a n : ℕ) => decide (a ≤ n) && R n) := by
    have h1 : Computable₂ (fun a n : ℕ => decide (a ≤ n)) := (Primrec.nat_le.decide).to_comp
    exact (Primrec.and.to_comp : Computable₂ and).comp h1 (hR.comp Computable.snd)
  obtain ⟨nx, hnx, hnx'⟩ := exists_computable_least hp (fun a => by
    obtain ⟨n, h1, h2⟩ := hinf a
    exact ⟨n, by simp [h1, h2]⟩)
  -- nx a = least n ≥ a with R n
  have hnxs : ∀ a, a ≤ nx a ∧ R (nx a) = true := fun a => by
    have := (hnx' a).1
    simpa using this
  have hnxm : ∀ a n, a ≤ n → R n = true → nx a ≤ n := fun a n h1 h2 => by
    by_contra hlt
    push Not at hlt
    have := (hnx' a).2 n hlt
    simp [h1, h2] at this
  let r : ℕ → ℕ := fun k => Nat.rec (motive := fun _ => ℕ) (nx 0) (fun _ a => nx (a + 1)) k
  have hr : Computable r := by
    have := Computable.nat_rec (f := fun k : ℕ => k) (g := fun _ : ℕ => nx 0)
      (h := fun (_ : ℕ) (y : ℕ × ℕ) => nx (y.2 + 1)) Computable.id (Computable.const _)
      (hnx.comp (Primrec.succ.to_comp.comp (Computable.snd.comp Computable.snd)))
    exact this
  have hr0 : r 0 = nx 0 := rfl
  have hrs : ∀ k, r (k + 1) = nx (r k + 1) := fun k => rfl
  have hmono : StrictMono r := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    rw [hrs]
    exact Nat.lt_of_succ_le (hnxs _).1
  have hRr : ∀ k, R (r k) = true := fun k => by
    cases k with
    | zero => rw [hr0]; exact (hnxs 0).2
    | succ k => rw [hrs]; exact (hnxs _).2
  have hcov : ∀ n, R n = true → ∃ k, r k = n := by
    intro n hn
    obtain ⟨k, hk, hkmin⟩ : ∃ k, n ≤ r k ∧ ∀ j < k, r j < n := by
      have hex : ∃ k, n ≤ r k := ⟨n, hmono.id_le n⟩
      refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj => ?_⟩
      have := Nat.find_min hex hj
      omega
    cases k with
    | zero =>
      refine ⟨0, le_antisymm ?_ hk⟩
      rw [hr0]; exact hnxm 0 n (Nat.zero_le _) hn
    | succ k =>
      refine ⟨k + 1, le_antisymm ?_ hk⟩
      rw [hrs]; exact hnxm _ n (hkmin k (Nat.lt_succ_self k)) hn
  have hq : Computable₂ (fun (n k : ℕ) => @decide (n ≤ r k) (Nat.decLe n (r k))) := by
    have h1 : Computable₂ (fun a n : ℕ => decide (a ≤ n)) := (Primrec.nat_le.decide).to_comp
    exact h1.comp Computable.fst (hr.comp Computable.snd)
  obtain ⟨ix, hix, hix'⟩ := exists_computable_least hq (fun n => ⟨n, by simpa using hmono.id_le n⟩)
  refine ⟨r, ix, hr, hix, hmono, hRr, fun n hn => ?_⟩
  obtain ⟨k, hk⟩ := hcov n hn
  have h1 : n ≤ r (ix n) := by simpa using (hix' n).1
  have h2 : ix n ≤ k := by
    by_contra hlt
    push Not at hlt
    have := (hix' n).2 k hlt
    simp [← hk] at this
  have h3 := hmono.monotone h2
  omega


end CompGroupsAux

section Arithmetic

variable {G : Type u} [AddCommGroup G]

/-- The code of `0` in a copy. -/
theorem exists_code_zero (e : ℕ ≃ G) : ∃ z : ℕ, e z = 0 :=
  ⟨e.symm 0, e.apply_symm_apply 0⟩

/-- Negation is computable in a computable copy. -/
theorem computable_neg {e : ℕ ≃ G} (he : IsComputableCopy e) :
    Computable (fun n => e.symm (-e n)) := by
  have hp : Computable₂ (fun n y => decide (addTable e n y = e.symm 0)) :=
    CompGroupsAux.computable_decide_eq (he.comp Computable.fst Computable.snd) (Computable.const _)
  obtain ⟨s, hs, hs'⟩ := CompGroupsAux.exists_computable_least hp
      (fun n => ⟨e.symm (-e n), by simp [addTable]⟩)
  refine hs.of_eq fun n => ?_
  have := of_decide_eq_true (hs' n).1
  simp only [addTable] at this
  have h2 := congrArg e this
  simp only [Equiv.apply_symm_apply] at h2
  have : e (s n) = -e n := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact h2
  rw [← this]; simp

/-- Natural multiples are computable in a computable copy. -/
theorem computable_nsmul {e : ℕ ≃ G} (he : IsComputableCopy e) :
    Computable₂ (fun (k n : ℕ) => e.symm (k • e n)) := by
  have h := Computable.nat_rec (f := fun x : ℕ × ℕ => x.1) (g := fun x : ℕ × ℕ => e.symm 0)
    (h := fun (x : ℕ × ℕ) (y : ℕ × ℕ) => addTable e x.2 y.2) Computable.fst (Computable.const _)
    (he.comp (Computable.snd.comp Computable.fst) (Computable.snd.comp Computable.snd))
  refine h.of_eq fun ⟨k, n⟩ => ?_
  show Nat.rec (motive := fun _ => ℕ) (e.symm 0) (fun _ IH => addTable e n IH) k = e.symm (k • e n)
  induction k with
  | zero => simp
  | succ k ih =>
    show addTable e n (Nat.rec (motive := fun _ => ℕ) (e.symm 0) (fun _ IH => addTable e n IH) k) =
        _
    rw [ih, addTable, Equiv.apply_symm_apply, succ_nsmul']

/-- Subtraction is computable in a computable copy. -/
theorem computable_sub {e : ℕ ≃ G} (he : IsComputableCopy e) :
    Computable₂ (fun (m n : ℕ) => e.symm (e m - e n)) := by
  have h := he.comp Computable.fst ((computable_neg he).comp Computable.snd)
  refine h.of_eq fun ⟨m, n⟩ => ?_
  simp [addTable, sub_eq_add_neg]

/-- Natural linear combinations `Σᵢ kᵢ • bᵢ` of a fixed finite family are computable in a computable
copy. -/
theorem computable_sum_nsmul {e : ℕ ≃ G} (he : IsComputableCopy e) {r : ℕ} (b : Fin r → G) :
    Computable (fun k : Fin r → ℕ => e.symm (∑ i, k i • b i)) := by
  induction r with
  | zero => simpa using (Computable.const (e.symm 0) : Computable fun _ : Fin 0 → ℕ => e.symm 0)
  | succ r ih =>
    have h1 : Computable fun k : Fin (r + 1) → ℕ => e.symm (k 0 • b 0) := by
      have := (computable_nsmul he).comp
          (CompGroupsAux.computable_fin_apply (Computable.id) (0 : Fin (r + 1)))
        (Computable.const (e.symm (b 0)))
      exact this.of_eq fun k => by simp
    have h2 : Computable fun k : Fin (r + 1) → ℕ => e.symm (∑ i : Fin r, k i.succ • b i.succ) :=
      (ih (fun i => b i.succ)).comp
        (CompGroupsAux.computable_fin_curry fun i =>
            CompGroupsAux.computable_fin_apply Computable.id i.succ)
    refine (he.comp h1 h2).of_eq fun k => ?_
    simp only [addTable, Equiv.apply_symm_apply, Fin.sum_univ_succ]

end Arithmetic

section Transport

variable {G G' : Type u} [AddCommGroup G] [AddCommGroup G']

/-- Moving a copy along a group isomorphism does not change its addition table. -/
theorem addTable_trans_addEquiv (e : ℕ ≃ G) (φ : G ≃+ G') : addTable (e.trans φ.toEquiv) =
    addTable e := by
  funext m n
  simp only [addTable, Equiv.trans_apply, Equiv.symm_trans_apply, AddEquiv.toEquiv_eq_coe,
    AddEquiv.coe_toEquiv, AddEquiv.coe_toEquiv_symm]
  rw [← map_add, AddEquiv.symm_apply_apply]

/-- Moving a computable copy along a group isomorphism gives a computable copy. -/
theorem isComputableCopy_trans {e : ℕ ≃ G} (he : IsComputableCopy e) (φ : G ≃+ G') :
    IsComputableCopy (e.trans φ.toEquiv) := by
  unfold IsComputableCopy
  rw [addTable_trans_addEquiv]
  exact he

end Transport

section Quotients

variable {G : Type u} [AddCommGroup G]

/-- A finite subgroup is decidable in every copy. -/
theorem computablePred_mem_of_finite (e : ℕ ≃ G) {H : AddSubgroup G} (hH : (H : Set G).Finite) :
    ComputablePred (fun n => e n ∈ H) := by
  classical
  have hS : {n | e n ∈ H}.Finite := hH.preimage e.injective.injOn
  exact (CompGroupsAux.computable_mem_list hS.toFinset.toList).of_eq fun n => by simp

/-- **Quotients.** If `H` is decidable in the computable copy `e` and `G ⧸ H` is infinite, then
`G ⧸ H` has a computable copy `eQ` in which the quotient map is computable from `e`, with a
computable section `s`. -/
theorem exists_computable_quotient {e : ℕ ≃ G} (he : IsComputableCopy e) {H : AddSubgroup G}
    (hH : ComputablePred (fun n => e n ∈ H)) (hinf : Infinite (G ⧸ H)) :
    ∃ eQ : ℕ ≃ G ⧸ H, IsComputableCopy eQ ∧ Computable (fun n => eQ.symm (e n : G ⧸ H)) ∧
      ∃ s : ℕ → ℕ, Computable s ∧ ∀ k, ((e (s k) : G) : G ⧸ H) = eQ k := by
  classical
  -- coset test
  have hcs : Computable₂ (fun m n : ℕ => decide (e m - e n ∈ H)) := by
    have := hH.decide.comp ((computable_sub he))
    exact this.of_eq fun ⟨m, n⟩ => by simp
  have hp : Computable₂ (fun n m : ℕ => !decide (e m - e n ∈ H)) := by
    have := (Primrec.not.to_comp).comp (hcs.comp Computable.snd Computable.fst)
    exact this
  let Rb : ℕ → Bool := fun n => decide (∀ m < n, (!decide (e m - e n ∈ H)) = true)
  have hRb : Computable Rb := by
    have := (CompGroupsAux.computable_forall_lt hp).comp Computable.id Computable.id
    exact this
  have hRb_iff : ∀ n, Rb n = true ↔ ∀ m < n, e m - e n ∉ H := fun n => by simp [Rb]
  -- least representatives
  have hleast : ∀ n, ∃ m, m ≤ n ∧ Rb m = true ∧ ((e m : G) : G ⧸ H) = (e n : G ⧸ H) := by
    intro n
    have hex : ∃ m, e m - e n ∈ H := ⟨n, by simp [sub_self]⟩
    refine ⟨Nat.find hex, Nat.find_min' hex (by simp), (hRb_iff _).2 fun m' hm' hmem => ?_, ?_⟩
    · apply Nat.find_min hex hm'
      have := H.add_mem hmem (Nat.find_spec hex)
      simpa using this
    · rw [QuotientAddGroup.eq_iff_sub_mem]; exact Nat.find_spec hex
  have hinf' : ∀ a, ∃ n, a ≤ n ∧ Rb n = true := by
    intro a
    by_contra hcon
    push Not at hcon
    have hfin : Finite (G ⧸ H) := by
      refine Finite.of_surjective (fun i : Fin a => ((e i : G) : G ⧸ H)) fun q => ?_
      obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨m, hm1, hm2, hm3⟩ := hleast (e.symm g)
      have : m < a := by
        by_contra hma
        push Not at hma
        simpa [hm2] using hcon m hma
      exact ⟨⟨m, this⟩, by simpa using hm3⟩
    exact (not_finite (G ⧸ H)) 
  obtain ⟨r, idx, hr, hidx, hmono, hRr, hidx'⟩ := CompGroupsAux.exists_enum hRb hinf'
  have hinj : Function.Injective (fun k => ((e (r k) : G) : G ⧸ H)) := by
    have key : ∀ k k', r k < r k' → ((e (r k) : G) : G ⧸ H) ≠ (e (r k') : G ⧸ H) := by
      intro k k' hlt heq
      rw [QuotientAddGroup.eq_iff_sub_mem] at heq
      exact ((hRb_iff _).1 (hRr k') (r k) hlt) heq
    intro k k' heq
    rcases lt_trichotomy (r k) (r k') with h | h | h
    · exact absurd heq (key k k' h)
    · exact hmono.injective h
    · exact absurd heq.symm (key k' k h)
  have hsurj : Function.Surjective (fun k => ((e (r k) : G) : G ⧸ H)) := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨m, -, hm2, hm3⟩ := hleast (e.symm g)
    refine ⟨idx m, ?_⟩
    simp only [hidx' m hm2, hm3, Equiv.apply_symm_apply]
  let eQ : ℕ ≃ G ⧸ H := Equiv.ofBijective _ ⟨hinj, hsurj⟩
  have heQ : ∀ k, eQ k = ((e (r k) : G) : G ⧸ H) := fun k => rfl
  -- the quotient map
  have hQ : Computable (fun n => eQ.symm (e n : G ⧸ H)) := by
    have hp2 : Computable₂ (fun n k : ℕ => decide (e (r k) - e n ∈ H)) :=
      hcs.comp (hr.comp Computable.snd) Computable.fst
    obtain ⟨s, hs, hs'⟩ := CompGroupsAux.exists_computable_least hp2 (fun n => by
      obtain ⟨k, hk⟩ := hsurj (e n : G ⧸ H)
      refine ⟨k, ?_⟩
      simp only [decide_eq_true_eq]
      exact (QuotientAddGroup.eq_iff_sub_mem).1 hk)
    refine hs.of_eq fun n => ?_
    have h1 := of_decide_eq_true (hs' n).1
    rw [Equiv.eq_symm_apply, heQ]
    exact (QuotientAddGroup.eq_iff_sub_mem).2 h1
  refine ⟨eQ, ?_, hQ, r, hr, fun k => rfl⟩
  have := hQ.comp (he.comp (hr.comp Computable.fst) (hr.comp Computable.snd))
  refine this.of_eq fun ⟨k, l⟩ => ?_
  simp [addTable, heQ, QuotientAddGroup.mk_add]

/-- **Self-quotients** (the maps `q_i` of §4.1). Let `e` be a computable copy of the infinite group
`G`, `A` a finite subgroup and `φ : G ⧸ A ≃+ G`. Then the surjection `x ↦ φ (x + A)` of `G` onto
`G`, whose kernel is `A`, is computable from `e` to some computable copy `e'` of `G`. -/
theorem exists_computable_selfQuot {e : ℕ ≃ G} (he : IsComputableCopy e) {A : AddSubgroup G}
    (hA : (A : Set G).Finite) (hinf : Infinite G) (φ : G ⧸ A ≃+ G) :
    ∃ e' : ℕ ≃ G, IsComputableCopy e' ∧ Computable (fun n => e'.symm (φ (e n : G ⧸ A))) := by
  have hinfQ : Infinite (G ⧸ A) := Infinite.of_injective φ.symm φ.symm.injective
  obtain ⟨eQ, heQ, hQ, -⟩ := exists_computable_quotient he (computablePred_mem_of_finite e hA) hinfQ
  refine ⟨eQ.trans φ.toEquiv, isComputableCopy_trans heQ φ, hQ.of_eq fun n => ?_⟩
  simp

end Quotients

end AbelianCC
