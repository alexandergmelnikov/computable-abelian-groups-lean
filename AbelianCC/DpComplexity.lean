import AbelianCC.Foundations.Arithmetical
import AbelianCC.Algebra.SelfSim
import AbelianCC.CompGroups
import AbelianCC.GroupStr

/-!
# `prop:Dp` (a): the divisible part of `T_p` is `Δ⁰₄`

Source: the paper, §5, Proposition `prop:Dp` (a):

*Throughout this section `G` is a computable abelian group and `c̄` is a finite tuple of `G`,
possibly empty, such that the structure `(G, c̄)` has finite computable dimension `d`. ... Let
`(G_i, c̄_i)_{i<d}` be a complete list of its computable copies up to computable isomorphism, with
`(G_0, c̄_0) = (G, c̄)`.*

*(a) For every prime `p` and `a ∈ T_p(G)`:
`a ∈ D_p ⟺ a ∈ p^ω T_p and ∃ i < d ∃ ē [(G/⟨a⟩, ē + ⟨a⟩) is computably isomorphic to (G_i, c̄_i)]`.
Consequently the set `{(p, a) : a ∈ D_p(G)}` is `Δ⁰₄`.*

*Proof. By Theorem `thm:finmult`, Lemma `lem:greatest` applies at every prime. If the right-hand
side holds, then `G/⟨a⟩ ≅ G` and `a ∈ p^ω T_p`, so `a ∈ D_p`. Conversely let `a ∈ D_p`. Then
`a ∈ p^ω T_p` and there is an isomorphism `σ : G/⟨a⟩ → G`; choose `ē` with `σ(ē + ⟨a⟩) = c̄`. As
`⟨a⟩` is finite, `(G/⟨a⟩, ē + ⟨a⟩)` is a computable copy of `(G, c̄)`, so it is computably
isomorphic to some `(G_i, c̄_i)`. Complexity: "`a ∈ p^ω T_p`" is `Π⁰₂`, and "`φ_k` is an isomorphism
of the computable structure `(G/⟨a⟩, ē + ⟨a⟩)` onto `(G_i, c̄_i)`" is `Π⁰₂` uniformly in
`a, ē, i, k`, so the second conjunct is `Σ⁰₃`.*

Formalisation.
* Copies are codings `e : ℕ ≃ G` (`G_i` is `G` coded by `L.get i`; its constants are the elements
  `cs`); `hL`, `hcomp` say that `L` is a complete list of the computable copies of `(G, cs)` (as in
  `HasCompDimLE`). The paper's `thm:finmult` (`TheoremAB.lean`) enters as the hypothesis `hfin`:
  all `u_γ(T_p)`, `γ ≥ ω`, are finite.
* "`(G/⟨a⟩, ē + ⟨a⟩)` is computably isomorphic to `(G_i, c̄_i)`" is stated without choosing a
  presentation of `G/⟨a⟩`: there is a surjective endomorphism `h` of `G` with kernel `⟨a⟩`, with
  `h(ē) = c̄` (`es.map h = cs`), that is computable from the copy `e₀` of `G` to the copy `G_i`
  (composing with the computable quotient map of `CompGroups.exists_computable_quotient`, this is
  the same as a computable isomorphism from a computable presentation of `G/⟨a⟩`). `e₀` is any
  computable copy of `G` (the paper's `G_0`). The characterization holds for every `a ∈ G` (both
  sides imply `a ∈ T_p`).
* "`Δ⁰₄`" is "decidable in `∅''' = jump^[3] ∅`" (`Foundations.DecIn`,
  `Foundations/Arithmetical.lean`), for the set of pairs `(p, n)` with `p` prime and
  `e₀ n ∈ D_p(G)`.
-/

namespace AbelianCC

open Foundations CETheory

variable {G : Type} [AddCommGroup G] {cs : List G} {L : List (ℕ ≃ G)}

/-- `prop:Dp` (a), the characterization of `D_p` (with `thm:finmult` as the hypothesis `hfin`):
`a ∈ D_p` iff `a ∈ p^ω T_p` and, for some `i` and some tuple `ē`, a surjective endomorphism of `G`
with kernel `⟨a⟩` sending `ē` to `c̄` is computable from the copy `e₀` to the copy `G_i`. -/
theorem mem_Dp_iff_exists_compHom {p : ℕ} [Fact p.Prime]
    (hcomp : ∀ e : ℕ ≃ G, Foundations.IsComputableCopy (withConsts (groupStr G) cs) e →
      ∃ e' ∈ L, CompIso (withConsts (groupStr G) cs) e' e)
    (hfin : ∀ γ : Ordinal.{0}, Ordinal.omega0 ≤ γ → ulmInv (primary G p) p γ < Cardinal.aleph0)
    {e₀ : ℕ ≃ G} (he₀ : AbelianCC.IsComputableCopy e₀) (a : G) :
    a ∈ Dp G p ↔ a ∈ pAlphaTorsion G p Ordinal.omega0 ∧
      ∃ i : Fin L.length, ∃ es : List G, ∃ h : G →+ G, Function.Surjective h ∧
        h.ker = AddSubgroup.zmultiples a ∧ es.map h = cs ∧
          Computable (fun n => (L.get i).symm (h (e₀ n))) := by
  constructor
  · intro ha
    refine ⟨Dp_le_pAlphaTorsion Ordinal.omega0 ha, ?_⟩
    obtain ⟨σ⟩ := nonempty_quotientEquiv_of_mem_Dp ha
    have hA : ((AddSubgroup.zmultiples a : AddSubgroup G) : Set G).Finite := by
      obtain ⟨k, hk⟩ := mem_primary.1 (Dp_le_primary p ha)
      have hp : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
      have hord : IsOfFinAddOrder a := isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨p ^ k, hp, hk⟩
      have := hord.finite_zmultiples
      exact Set.toFinite _
    have hinf : Infinite G := Infinite.of_injective e₀ e₀.injective
    obtain ⟨e₁, he₁, hc₁⟩ := exists_computable_selfQuot he₀ hA hinf σ
    obtain ⟨e', he'L, hiso⟩ := hcomp e₁ ((isComputableCopy_withConsts_groupStr_iff cs e₁).2 he₁)
    obtain ⟨τ, hτ, hcτ⟩ := hiso.symm
    rw [isAut_withConsts_iff, isAut_groupStr_iff] at hτ
    obtain ⟨hτadd, hτcs⟩ := hτ
    let τa : G ≃+ G := AddEquiv.mk' τ hτadd
    let h : G →+ G := τa.toAddMonoidHom.comp (σ.toAddMonoidHom.comp (QuotientAddGroup.mk' _))
    have hh : ∀ x, h x = τ (σ (x : G ⧸ AddSubgroup.zmultiples a)) := fun x => rfl
    have hsurj : Function.Surjective h := by
      intro y
      obtain ⟨q, hq⟩ := σ.surjective (τa.symm y)
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      exact ⟨x, by rw [hh, hq]; exact τa.apply_symm_apply y⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 he'L
    refine ⟨i, cs.map (fun c => (hsurj c).choose), h, hsurj, ?_, ?_, ?_⟩
    · ext x
      rw [AddMonoidHom.mem_ker, hh, ← QuotientAddGroup.eq_zero_iff]
      constructor
      · intro h0
        have h1 : σ (x : G ⧸ AddSubgroup.zmultiples a) = 0 :=
          τa.injective (h0.trans (map_zero τa).symm)
        exact σ.injective (h1.trans (map_zero σ).symm)
      · intro h0
        rw [h0, map_zero σ]
        exact map_zero τa
    · rw [List.map_map]
      conv_rhs => rw [← List.map_id cs]
      refine List.map_congr_left fun c _ => ?_
      exact (hsurj c).choose_spec
    · rw [hi]
      refine (hcτ.comp hc₁).of_eq fun n => ?_
      simp [hh]
  · rintro ⟨ha, i, es, h, hsurj, hker, -, -⟩
    let e : (G ⧸ AddSubgroup.zmultiples a) ≃+ G :=
      (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective h hsurj)
    exact mem_Dp_of_quotientEquiv hfin ha e

namespace DpComplexityAux

/-- `Good e₀ eL n k`: `φ_k` is (the code of) a surjective additive map from the copy `e₀` onto the
copy `eL` whose kernel is `⟨e₀ n⟩`, written without any quantifier over elements outside `ℕ`,
`Π⁰₂`-style. -/
def Good (e₀ eL : ℕ ≃ G) (n k : ℕ) : Prop :=
  (∀ x, (phi k x).Dom) ∧
  (∀ x y u v w, u ∈ phi k x → v ∈ phi k y → w ∈ phi k (addTable e₀ x y) → w = addTable eL u v) ∧
  (∀ y, ∃ x, y ∈ phi k x) ∧
  (∀ x, eL.symm 0 ∈ phi k x ↔ ∃ j : ℕ, e₀.symm (j • e₀ n) = x)

theorem mem_zmultiples_iff_exists_nsmul {a b : G} (ha : IsOfFinAddOrder a) :
    b ∈ AddSubgroup.zmultiples a ↔ ∃ j : ℕ, j • a = b := by
  constructor
  · rintro ⟨z, rfl⟩
    have hN : 0 < addOrderOf a := ha.addOrderOf_pos
    refine ⟨(z % (addOrderOf a : ℤ)).toNat, ?_⟩
    have h0 : 0 ≤ z % (addOrderOf a : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hN.ne')
    rw [← natCast_zsmul, Int.toNat_of_nonneg h0]
    exact mod_addOrderOf_zsmul a z
  · rintro ⟨j, rfl⟩
    exact ⟨j, by simp⟩

theorem exists_good_iff {e₀ eL : ℕ ≃ G} {n : ℕ} (ha : IsOfFinAddOrder (e₀ n)) :
    (∃ k, Good e₀ eL n k) ↔ ∃ h : G →+ G, Function.Surjective h ∧
      h.ker = AddSubgroup.zmultiples (e₀ n) ∧ Computable (fun m => eL.symm (h (e₀ m))) := by
  constructor
  · rintro ⟨k, hdom, hadd, honto, hker⟩
    let F : ℕ → ℕ := fun x => (phi k x).get (hdom x)
    have hF : ∀ x, F x ∈ phi k x := fun x => Part.get_mem _
    have hFu : ∀ x y, y ∈ phi k x → F x = y := fun x y hy => Part.mem_unique (hF x) hy
    have hFadd : ∀ x y, F (addTable e₀ x y) = addTable eL (F x) (F y) := fun x y =>
      hadd x y (F x) (F y) _ (hF x) (hF y) (hF _)
    let h : G →+ G := AddMonoidHom.mk' (fun g => eL (F (e₀.symm g))) (fun g₁ g₂ => by
      have := congrArg eL (hFadd (e₀.symm g₁) (e₀.symm g₂))
      simp only [addTable, Equiv.apply_symm_apply] at this ⊢
      rw [this])
    have hh : ∀ x, h (e₀ x) = eL (F x) := fun x => by simp [h]
    refine ⟨h, ?_, ?_, ?_⟩
    · intro g
      obtain ⟨x, hx⟩ := honto (eL.symm g)
      exact ⟨e₀ x, by rw [hh, hFu x _ hx]; simp⟩
    · ext g
      obtain ⟨x, rfl⟩ := e₀.surjective g
      rw [AddMonoidHom.mem_ker, hh, mem_zmultiples_iff_exists_nsmul ha]
      have h1 : eL (F x) = 0 ↔ eL.symm 0 ∈ phi k x := by
        rw [← Equiv.eq_symm_apply]
        exact ⟨fun h => h ▸ hF x, fun h => hFu _ _ h⟩
      rw [h1, hker x]
      simp only [Equiv.symm_apply_eq]
    · have hp : Partrec (phi k) := Nat.Partrec.Code.eval_part.comp (Computable.const _)
        Computable.id
      refine hp.of_eq fun x => ?_
      show phi k x = Part.some (eL.symm (h (e₀ x)))
      rw [hh, Equiv.symm_apply_apply]
      exact Part.eq_some_iff.2 (hF x)
  · rintro ⟨h, hsurj, hker, hc⟩
    have hp : Nat.Partrec (fun m => Part.some (eL.symm (h (e₀ m)))) := Partrec.nat_iff.1 hc
    obtain ⟨c, hc'⟩ := Nat.Partrec.Code.exists_code.1 hp
    have hphi : ∀ m, phi (Encodable.encode c) m = Part.some (eL.symm (h (e₀ m))) := fun m => by
      unfold phi
      rw [← Nat.Partrec.Code.ofNatCode_eq, Denumerable.ofNat_encode, hc']
    refine ⟨Encodable.encode c, fun x => by rw [hphi]; trivial, ?_, ?_, ?_⟩
    · intro x y u v w hu hv hw
      rw [hphi] at hu hv hw
      rw [Part.mem_some_iff] at hu hv hw
      subst hu hv hw
      simp [addTable]
    · intro y
      obtain ⟨g, hg⟩ := hsurj (eL y)
      refine ⟨e₀.symm g, ?_⟩
      rw [hphi]
      simp [hg]
    · intro x
      rw [hphi, Part.mem_some_iff]
      have h1 : eL.symm 0 = eL.symm (h (e₀ x)) ↔ e₀ x ∈ AddSubgroup.zmultiples (e₀ n) := by
        rw [← hker, AddMonoidHom.mem_ker, Equiv.apply_eq_iff_eq, eq_comm]
      rw [h1, mem_zmultiples_iff_exists_nsmul ha]
      simp only [Equiv.symm_apply_eq]

theorem decIn_of_computable_decide {α : Type} [Primcodable α] {X : ℕ → Bool} {P : α → Prop}
    [DecidablePred P] (h : Computable fun a => decide (P a)) : DecIn X P :=
  DecIn.of_computablePred ⟨inferInstance, h⟩

theorem decIn_eq {α : Type} [Primcodable α] {X : ℕ → Bool} {f g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : DecIn X (fun a => f a = g a) :=
  decIn_of_computable_decide (CompGroupsAux.computable_decide_eq hf hg)

theorem decIn_phi_mem' {α : Type} [Primcodable α] {X : ℕ → Bool} {k x y : α → ℕ} (hk : Computable k)
    (hx : Computable x) (hy : Computable y) : DecIn (jump X) (fun a => y a ∈ phi (k a) (x a)) :=
  (decIn_phi_mem (X := X)).comp (g := fun a => (k a, x a, y a)) (hk.pair (hx.pair hy))

theorem decIn_phi_dom' {α : Type} [Primcodable α] {X : ℕ → Bool} {k x : α → ℕ} (hk : Computable k)
    (hx : Computable x) : DecIn (jump X) (fun a => (phi (k a) (x a)).Dom) :=
  (decIn_phi_dom (X := X)).comp (g := fun a => (k a, x a)) (hk.pair hx)

section good

variable {e₀ eL : ℕ ≃ G}

/-- totality of `φ_k` -/
theorem decIn_good_dom :
    DecIn (jump^[2] (fun _ => false)) (fun q : ℕ × ℕ => ∀ x, (phi q.2 x).Dom) :=
  DecIn.forall_jump (X := jump (fun _ => false)) (P := fun (q : ℕ × ℕ) (x : ℕ) => (phi q.2 x).Dom)
    (decIn_phi_dom' (k := fun r : (ℕ × ℕ) × ℕ => r.1.2) (x := fun r => r.2)
      (Computable.snd.comp Computable.fst) Computable.snd)

/-- additivity of `φ_k` -/
theorem decIn_good_add (he₀ : IsComputableCopy e₀) (heL : IsComputableCopy eL) :
    DecIn (jump^[2] (fun _ => false))
      (fun q : ℕ × ℕ => ∀ x y u v w, u ∈ phi q.2 x → v ∈ phi q.2 y → w ∈ phi q.2 (addTable e₀ x y) →
        w = addTable eL u v) := by
  let S := (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ
  have hk : Computable (fun r : S => r.1.2) := Computable.snd.comp Computable.fst
  have hx : Computable (fun r : S => r.2.1) := Computable.fst.comp Computable.snd
  have hy : Computable (fun r : S => r.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hu : Computable (fun r : S => r.2.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hv : Computable (fun r : S => r.2.2.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp
        (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have hw : Computable (fun r : S => r.2.2.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp
        (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have h1 := decIn_phi_mem' (X := fun _ => false) hk hx hu
  have h2 := decIn_phi_mem' (X := fun _ => false) hk hy hv
  have h3 := decIn_phi_mem' (X := fun _ => false) hk (he₀.comp hx hy) hw
  have h4 : DecIn (jump (fun _ => false))
      (fun r : S => r.2.2.2.2.2 = addTable eL r.2.2.2.1 r.2.2.2.2.1) :=
    decIn_eq hw (heL.comp hu hv)
  exact (DecIn.forall_jump (X := jump (fun _ => false))
    (P := fun (q : ℕ × ℕ) (r : ℕ × ℕ × ℕ × ℕ × ℕ) =>
      r.2.2.1 ∈ phi q.2 r.1 → r.2.2.2.1 ∈ phi q.2 r.2.1 → r.2.2.2.2 ∈
          phi q.2 (addTable e₀ r.1 r.2.1) →
        r.2.2.2.2 = addTable eL r.2.2.1 r.2.2.2.1)
    (h1.imp (h2.imp (h3.imp h4)))).of_iff fun q =>
        ⟨fun h x y u v w => h (x, y, u, v, w), fun h b => h b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2⟩

theorem decIn_iff' {α : Type} [Primcodable α] {X : ℕ → Bool} {P Q : α → Prop} (hP : DecIn X P)
    (hQ : DecIn X Q) : DecIn X (fun a => P a ↔ Q a) :=
  ((hP.imp hQ).and (hQ.imp hP)).of_iff fun _ => iff_iff_implies_and_implies.symm

theorem computable_evaln_mem :
    Computable (fun r : ℕ × ℕ × ℕ × ℕ =>
      decide (Nat.Partrec.Code.evaln r.2.2.2 (Nat.Partrec.Code.ofNatCode r.1) r.2.1 =
      some r.2.2.1)) := by
  have h1 : Primrec (fun r : ℕ × ℕ × ℕ × ℕ => r.1) := Primrec.fst
  have h2 : Primrec (fun r : ℕ × ℕ × ℕ × ℕ => r.2.1) := Primrec.fst.comp Primrec.snd
  have h3 : Primrec (fun r : ℕ × ℕ × ℕ × ℕ => r.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have h4 : Primrec (fun r : ℕ × ℕ × ℕ × ℕ => r.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have := (Primrec.eq.comp (Nat.Partrec.Code.primrec_evaln.comp
    ((h4.pair (primrec_ofNatCode.comp h1)).pair h2)) (Primrec.option_some.comp h3)).decide
  exact this.to_comp

theorem decIn_evaln {α : Type} [Primcodable α] {X : ℕ → Bool} {k x y s : α → ℕ} (hk : Computable k)
    (hx : Computable x) (hy : Computable y) (hs : Computable s) :
    DecIn X (fun a => Nat.Partrec.Code.evaln (s a) (Nat.Partrec.Code.ofNatCode (k a)) (x a) =
    some (y a)) :=
  decIn_of_computable_decide (computable_evaln_mem.comp (hk.pair (hx.pair (hy.pair hs))))

/-- surjectivity of `φ_k` -/
theorem decIn_good_onto :
    DecIn (jump^[2] (fun _ => false)) (fun q : ℕ × ℕ => ∀ y, ∃ x, y ∈ phi q.2 x) := by
  have key : DecIn (jump (fun _ => false)) (fun a : (ℕ × ℕ) × ℕ => ∃ x, a.2 ∈ phi a.1.2 x) := by
    have := DecIn.exists_jump (X := fun _ => false)
      (P := fun (a : (ℕ × ℕ) × ℕ) (b : ℕ × ℕ) =>
        Nat.Partrec.Code.evaln b.2 (Nat.Partrec.Code.ofNatCode a.1.2) b.1 = some a.2)
      (decIn_evaln (k := fun r : ((ℕ × ℕ) × ℕ) × ℕ × ℕ => r.1.1.2) (x := fun r => r.2.1)
          (y := fun r => r.1.2)
        (s := fun r => r.2.2)
        (Computable.snd.comp (Computable.fst.comp Computable.fst))
            (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.fst) (Computable.snd.comp Computable.snd))
    refine this.of_iff fun a =>
        ⟨fun ⟨b, hb⟩ => ⟨b.1, Nat.Partrec.Code.evaln_sound hb⟩, fun ⟨x, hx⟩ => ?_⟩
    obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.1 hx
    exact ⟨(x, t), ht⟩
  exact DecIn.forall_jump (X := jump (fun _ => false)) (P := fun (q : ℕ × ℕ) (y : ℕ) => ∃ x,
      y ∈ phi q.2 x) key

/-- the kernel of `φ_k` -/
theorem decIn_good_ker (he₀ : IsComputableCopy e₀) :
    DecIn (jump^[2] (fun _ => false))
      (fun q : ℕ × ℕ => ∀ x, eL.symm 0 ∈ phi q.2 x ↔ ∃ j : ℕ, e₀.symm (j • e₀ q.1) = x) := by
  have h1 : DecIn (jump (fun _ => false)) (fun a : (ℕ × ℕ) × ℕ => eL.symm 0 ∈ phi a.1.2 a.2) :=
    decIn_phi_mem' (k := fun a : (ℕ × ℕ) × ℕ => a.1.2) (x := fun a => a.2) (y := fun _ => eL.symm 0)
      (Computable.snd.comp Computable.fst) Computable.snd (Computable.const _)
  have h2 : DecIn (jump (fun _ => false)) (fun a : (ℕ × ℕ) × ℕ => ∃ j : ℕ, e₀.symm (j • e₀ a.1.1) =
      a.2) :=
    DecIn.exists_jump (X := fun _ => false)
      (P := fun (a : (ℕ × ℕ) × ℕ) (j : ℕ) => e₀.symm (j • e₀ a.1.1) = a.2)
      (decIn_eq (f := fun r : ((ℕ × ℕ) × ℕ) × ℕ => e₀.symm (r.2 • e₀ r.1.1.1)) (g := fun r => r.1.2)
        ((computable_nsmul he₀).comp Computable.snd
            (Computable.fst.comp (Computable.fst.comp Computable.fst)))
        (Computable.snd.comp Computable.fst))
  exact DecIn.forall_jump (X := jump (fun _ => false))
    (P := fun (q : ℕ × ℕ) (x : ℕ) => eL.symm 0 ∈ phi q.2 x ↔ ∃ j : ℕ, e₀.symm (j • e₀ q.1) = x)
    (decIn_iff' h1 h2)

theorem decIn_good (he₀ : IsComputableCopy e₀) (heL : IsComputableCopy eL) :
    DecIn (jump^[2] (fun _ => false)) (fun q : ℕ × ℕ => Good e₀ eL q.1 q.2) :=
  (decIn_good_dom.and
      ((decIn_good_add he₀ heL).and (decIn_good_onto.and (decIn_good_ker he₀)))).of_iff
    fun _ => Iff.rfl

/-- `a ∈ p^ω T_p`, in terms of codes: `Π⁰₂ ∧ Σ⁰₁`. -/
def PwT (e₀ : ℕ ≃ G) (p n : ℕ) : Prop :=
  (∀ m : ℕ, ∃ w : ℕ, e₀.symm (p ^ m • e₀ w) = n) ∧ ∃ j : ℕ, e₀.symm (p ^ j • e₀ n) = e₀.symm 0

theorem pwT_iff (e₀ : ℕ ≃ G) (p n : ℕ) :
    PwT e₀ p n ↔ e₀ n ∈ pAlphaTorsion G p Ordinal.omega0 := by
  unfold PwT pAlphaTorsion
  rw [AddSubgroup.mem_inf, pUlm_omega0, mem_pOmega, mem_primary]
  simp only [mem_pPow, Equiv.symm_apply_eq, EmbeddingLike.apply_eq_iff_eq]
  constructor
  · rintro ⟨h1, j, hj⟩
    exact ⟨fun m => by
      obtain ⟨w, hw⟩ := h1 m
      exact ⟨e₀ w, hw⟩, j, hj⟩
  · rintro ⟨h1, j, hj⟩
    exact ⟨fun m => by
      obtain ⟨w, hw⟩ := h1 m
      exact ⟨e₀.symm w, by simpa using hw⟩, j, hj⟩

theorem decIn_pwT (he₀ : IsComputableCopy e₀) :
    DecIn (jump^[2] (fun _ => false)) (fun x : ℕ × ℕ => PwT e₀ x.1 x.2) := by
  have hpow : Computable₂ (fun p m : ℕ => p ^ m) :=
      (Primrec₂.unpaired.1 (Primrec.nat_iff.2 Nat.Primrec.pow)).to_comp
  have h1 : DecIn (jump (fun _ => false))
      (fun a : (ℕ × ℕ) × ℕ => ∃ w : ℕ, e₀.symm (a.1.1 ^ a.2 • e₀ w) = a.1.2) :=
    DecIn.exists_jump (X := fun _ => false)
      (P := fun (a : (ℕ × ℕ) × ℕ) (w : ℕ) => e₀.symm (a.1.1 ^ a.2 • e₀ w) = a.1.2)
      (decIn_eq (f := fun r : ((ℕ × ℕ) × ℕ) × ℕ => e₀.symm (r.1.1.1 ^ r.1.2 • e₀ r.2))
          (g := fun r => r.1.1.2)
        ((computable_nsmul he₀).comp
          (hpow.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
            (Computable.snd.comp Computable.fst)) Computable.snd)
        (Computable.snd.comp (Computable.fst.comp Computable.fst)))
  have h2 : DecIn (jump (fun _ => false)) (fun x : ℕ × ℕ => ∃ j : ℕ, e₀.symm (x.1 ^ j • e₀ x.2) =
      e₀.symm 0) :=
    DecIn.exists_jump (X := fun _ => false)
      (P := fun (x : ℕ × ℕ) (j : ℕ) => e₀.symm (x.1 ^ j • e₀ x.2) = e₀.symm 0)
      (decIn_eq (f := fun r : (ℕ × ℕ) × ℕ => e₀.symm (r.1.1 ^ r.2 • e₀ r.1.2))
          (g := fun _ => e₀.symm 0)
        ((computable_nsmul he₀).comp
          (hpow.comp (Computable.fst.comp Computable.fst) Computable.snd)
          (Computable.snd.comp Computable.fst))
        (Computable.const _))
  exact (DecIn.forall_jump (X := jump (fun _ => false))
      (P := fun (x : ℕ × ℕ) (m : ℕ) => ∃ w : ℕ, e₀.symm (x.1 ^ m • e₀ w) = x.2) h1).and
    h2.to_jump

theorem decIn_prime {X : ℕ → Bool} : DecIn X (fun p : ℕ => p.Prime) := by
  have hmod : Computable₂ (fun a m : ℕ => a % m) := Primrec.nat_mod.to_comp
  have h : DecIn X (fun x : ℕ × ℕ => ∀ m < x.2, (x.1 % m = 0 → m = 1)) :=
    DecIn.forall_lt (P := fun (a m : ℕ) => a % m = 0 → m = 1)
      ((decIn_eq (f := fun r : ℕ × ℕ => r.1 % r.2) (g := fun _ => 0) hmod (Computable.const 0)).imp
        (decIn_eq (f := fun r : ℕ × ℕ => r.2) (g := fun _ => 1) Computable.snd
            (Computable.const 1)))
  have h2 : DecIn X (fun p : ℕ => 2 ≤ p) :=
    DecIn.of_computablePred (Primrec.nat_le.comp (Primrec.const 2) Primrec.id).computablePred
  refine (h2.and (h.comp (g := fun p : ℕ => (p, p)) (Computable.id.pair Computable.id))).of_iff
      fun p => ?_
  rw [Nat.prime_def_lt]
  simp only [Nat.dvd_iff_mod_eq_zero]

theorem decIn_exists_mem_list {ι α : Type} [Primcodable α] {X : ℕ → Bool} (l : List ι)
    {Q : ι → α → Prop} (h : ∀ i, DecIn X (Q i)) : DecIn X (fun a => ∃ i ∈ l, Q i a) := by
  induction l with
  | nil => exact ⟨fun _ => false, ComputableIn.const false, by simp⟩
  | cons i l ih => exact ((h i).or ih).of_iff fun a => by simp

theorem exists_preimage_list (cs : List G) {h : G →+ G} (hs : Function.Surjective h) :
    ∃ es : List G, es.map h = cs := by
  refine ⟨cs.map (fun c => (hs c).choose), ?_⟩
  rw [List.map_map]
  conv_rhs => rw [← List.map_id cs]
  exact List.map_congr_left fun c _ => (hs c).choose_spec

theorem mem_Dp_iff_good {p : ℕ} [Fact p.Prime]
    (hcomp : ∀ e : ℕ ≃ G, Foundations.IsComputableCopy (withConsts (groupStr G) cs) e →
      ∃ e' ∈ L, CompIso (withConsts (groupStr G) cs) e' e)
    (hfin : ∀ γ : Ordinal.{0}, Ordinal.omega0 ≤ γ → ulmInv (primary G p) p γ < Cardinal.aleph0)
    {e₀ : ℕ ≃ G} (he₀ : AbelianCC.IsComputableCopy e₀) (n : ℕ) :
    e₀ n ∈ Dp G p ↔ PwT e₀ p n ∧ ∃ i : Fin L.length, ∃ k, Good e₀ (L.get i) n k := by
  rw [mem_Dp_iff_exists_compHom hcomp hfin he₀ (e₀ n), pwT_iff]
  refine and_congr_right fun ha => ?_
  obtain ⟨j, hj⟩ := mem_primary.1 ha.2
  have hord : IsOfFinAddOrder (e₀ n) :=
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨p ^ j, pow_pos (Fact.out : p.Prime).pos j, hj⟩
  constructor
  · rintro ⟨i, es, h, hs, hk, -, hc⟩
    exact ⟨i, (exists_good_iff hord).2 ⟨h, hs, hk, hc⟩⟩
  · rintro ⟨i, hg⟩
    obtain ⟨h, hs, hk, hc⟩ := (exists_good_iff hord).1 hg
    obtain ⟨es, hes⟩ := exists_preimage_list cs hs
    exact ⟨i, es, h, hs, hk, hes, hc⟩

end good

end DpComplexityAux

/-- `prop:Dp` (a), complexity: the set `{(p, a) : a ∈ D_p(G)}` (with `a` coded in the computable
copy `e₀`) is `Δ⁰₄`, i.e. decidable in `∅'''`. -/
theorem decIn_mem_Dp
    (hL : ∀ e ∈ L, Foundations.IsComputableCopy (withConsts (groupStr G) cs) e)
    (hcomp : ∀ e : ℕ ≃ G, Foundations.IsComputableCopy (withConsts (groupStr G) cs) e →
      ∃ e' ∈ L, CompIso (withConsts (groupStr G) cs) e' e)
    (hfin : ∀ (p : ℕ) [Fact p.Prime], ∀ γ : Ordinal.{0}, Ordinal.omega0 ≤ γ →
      ulmInv (primary G p) p γ < Cardinal.aleph0)
    {e₀ : ℕ ≃ G} (he₀ : AbelianCC.IsComputableCopy e₀) :
    DecIn (jump^[3] (fun _ => false)) (fun x : ℕ × ℕ => x.1.Prime ∧ e₀ x.2 ∈ Dp G x.1) := by
  have hgood : ∀ i : Fin L.length, DecIn (jump^[3] (fun _ => false))
      (fun x : ℕ × ℕ => ∃ k, DpComplexityAux.Good e₀ (L.get i) x.2 k) := fun i => by
    have heL : AbelianCC.IsComputableCopy (L.get i) :=
      (isComputableCopy_withConsts_groupStr_iff cs _).1 (hL _ (List.get_mem L i))
    have h := (DpComplexityAux.decIn_good he₀ heL).comp (g := fun r : (ℕ × ℕ) × ℕ => (r.1.2, r.2))
      ((Computable.snd.comp Computable.fst).pair Computable.snd)
    exact DecIn.exists_jump (X := jump^[2] (fun _ => false))
      (P := fun (x : ℕ × ℕ) (k : ℕ) => DpComplexityAux.Good e₀ (L.get i) x.2 k) h
  have hex := DpComplexityAux.decIn_exists_mem_list (List.finRange L.length) hgood
  refine ((DpComplexityAux.decIn_prime.comp (g := fun x : ℕ × ℕ => x.1) Computable.fst).and
    (((DpComplexityAux.decIn_pwT he₀).iterate_mono (n := 3) (by norm_num)).and hex)).of_iff fun x =>
        ?_
  constructor
  · rintro ⟨hx, hw, hg⟩
    have : Fact x.1.Prime := ⟨hx⟩
    refine ⟨hx, (DpComplexityAux.mem_Dp_iff_good hcomp (hfin x.1) he₀ x.2).2 ⟨hw, ?_⟩⟩
    obtain ⟨i, -, hi⟩ := hg
    exact ⟨i, hi⟩
  · rintro ⟨hx, hm⟩
    have : Fact x.1.Prime := ⟨hx⟩
    obtain ⟨hw, i, hi⟩ := (DpComplexityAux.mem_Dp_iff_good hcomp (hfin x.1) he₀ x.2).1 hm
    exact ⟨hx, hw, i, List.mem_finRange i, hi⟩

end AbelianCC
