import AbelianCC.Statements
import AbelianCC.DpComplexity
import AbelianCC.BoundedLength

/-!
# Theorems A and B (conditional on `thm:selfquot`)

Source: the paper, §5 "Proofs of Theorems A and B": Theorem `thm:finmult`,
Proposition `prop:Dp` (b), Theorem `thm:main`, and the proof of Theorems A and B.

*Throughout this section `G` is a computable abelian group and `c̄` is a finite tuple of `G`,
possibly empty, such that the structure `(G, c̄)` has finite computable dimension `d`. By Theorem
`thm:infrank`, `G` has finite rank ...*

* `thm:finmult`: *for every prime `p` and every ordinal `γ ≥ ω`, the Ulm invariant `u_γ(T_p(G))` is
  finite.* (Proof:
  write `γ = α + n` with `α ≥ ω` a limit ordinal; if `u_γ(T_p)` were infinite, `prop:selfsim` would
  give `a ∈ T_p` of height exactly `α` and an isomorphism `G/⟨a⟩ → G` sending `c̄ + ⟨a⟩` to `c̄`; by
  `thm:selfquot` and `rem:constSQ`, `(G, c̄)` would have infinite computable dimension.)
* `prop:Dp` (b): *there is a computable ordinal `β` such that `p^β T_p(G) = D_p(G)` for every prime
  `p`.* (The paper uses a tree computable in `∅⁽³⁾`; here a well-founded
  relation on `G`: `y ≺ x` iff for some prime `p`, `x ∈ T_p ∖ D_p`, `y ∈ T_p` and `py − x ∈ D_p`. It
  is arithmetical by `prop:Dp` (a) (`decIn_mem_Dp`); an infinite descending chain would generate a
  nonzero divisible subgroup of the reduced group `T_p/D_p`; an element of `p^ξ T_p ∖ D_p` has rank
  at least `ξ`; so a computable ordinal bounding the ranks (`RankBoundStatement`) works as `β`.)
* `thm:main`: *let `G` be a computable abelian group and `c̄` a finite tuple of `G` such that
  `(G, c̄)` has finite computable dimension. Then `G` has finite rank, and `G` and `(G, c̄)` are
  relatively `Δ⁰_α`-categorical for some computable ordinal `α`.* (With `β` from `prop:Dp` (b),
  `thm:bounded-length` at level `β + ω + 1`, i.e.
  `isRelCatAt_of_bounded` for `cs` and for `[]`.)
* Theorems A and B: Theorem B is `thm:main`; Theorem A is the case of computable dimension `1` and
  no constants.

Formalisation. The quoted results enter as the hypotheses `GoncharovInfRank`, `RankBoundStatement`
(`Statements.lean`), and `thm:selfquot` with `rem:constSQ` as `SelfQuotStatement`, which
`SelfQuot.lean` proves.
`G` without constants is the structure `withConsts (groupStr G) []`, as in `GroupStr.lean`
(`IsCompCatOver G []`);
`Main.lean` restates Theorems A and B for `groupStr G` and without `SelfQuotStatement`.
"Relatively `Δ⁰_α`-categorical" is `IsRelCatAt` at a notation `a ∈ O` with `|a| = α`; in `main` the
notations for `G` and for `(G, c̄)` have the same ordinal.
-/

namespace AbelianCC

open Foundations CETheory

variable {G : Type} [AddCommGroup G]

/-- A group of finite (torsion-free) rank has a finite rational basis. -/
theorem exists_rationalBasis (h : rank G < Cardinal.aleph0) :
    ∃ (r : ℕ) (b : Fin r → G), IsRationalBasis b := by
  obtain ⟨s, hs, hmax⟩ := exists_maximal_linearIndepOn ℤ (id : G → G)
  have hli : LinearIndependent ℤ (fun x : s => (x : G)) := hs
  have hcard : Cardinal.mk s < Cardinal.aleph0 := lt_of_le_of_lt hli.cardinal_le_rank h
  have hfin : Finite s := Cardinal.lt_aleph0_iff_finite.1 hcard
  let e : s ≃ Fin (Nat.card s) := (Finite.equivFin s)
  refine ⟨Nat.card s, fun i => (e.symm i : G), ?_, ?_⟩
  · exact hli.comp _ e.symm.injective
  · intro x
    have hr : Set.range (fun i : Fin (Nat.card s) => (e.symm i : G)) = s := by
      ext y; constructor
      · rintro ⟨i, rfl⟩; exact (e.symm i).2
      · intro hy;
          exact ⟨e ⟨y, hy⟩, by show ((e.symm (e ⟨y, hy⟩) : s) : G) = y; rw [Equiv.symm_apply_apply]⟩
    rw [hr]
    by_cases hx : x ∈ s
    · exact ⟨1, one_ne_zero, by simpa using AddSubgroup.subset_closure hx⟩
    · obtain ⟨a, ha, hmem⟩ := hmax x hx
      have : a • x ∈ (AddSubgroup.closure s) := by
        rw [← Submodule.span_int_eq_addSubgroupClosure] 
        simpa using hmem
      refine ⟨a.natAbs, Int.natAbs_ne_zero.2 ha, ?_⟩
      rw [← natCast_zsmul]
      rcases (by omega : (a.natAbs : ℤ) = a ∨ (a.natAbs : ℤ) = -a) with h1 | h1
      · rw [h1]; exact this
      · have h2 := (AddSubgroup.closure s).neg_mem this
        rw [h1]; simpa using h2

/-- **`thm:finmult`** (from `thm:selfquot` with `rem:constSQ`, the hypothesis `hsq`): if `(G, c̄)`
has finite computable dimension and `G` has finite rank, every Ulm invariant `u_γ(T_p)` with `γ ≥ ω`
is finite. -/
theorem finmult (hsq : SelfQuotStatement) (cs : List G)
    (hfd : HasFiniteCompDim (withConsts (groupStr G) cs)) (hrk : rank G < Cardinal.aleph0) (p : ℕ)
    [Fact p.Prime] (γ : Ordinal.{0}) (hγ : Ordinal.omega0 ≤ γ) : ulmInv (primary G p) p γ <
    Cardinal.aleph0 := by
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨e, -⟩ := hfd.1
  have : Countable G := e.symm.injective.countable
  obtain ⟨r, b, hb⟩ := exists_rationalBasis hrk
  have hdm := Ordinal.div_add_mod γ Ordinal.omega0
  have hmod : γ % Ordinal.omega0 < Ordinal.omega0 := Ordinal.mod_lt _ Ordinal.omega0_ne_zero
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hmod
  set α := Ordinal.omega0 * (γ / Ordinal.omega0) with hα
  have hdiv : γ / Ordinal.omega0 ≠ 0 := by
    intro h0
    have := Ordinal.div_add_mod γ Ordinal.omega0
    rw [h0, mul_zero, zero_add] at this
    have h2 := Ordinal.mod_lt γ Ordinal.omega0_ne_zero
    rw [this] at h2
    exact absurd hγ (not_le.2 h2)
  have hαω : Ordinal.omega0 ≤ α := by
    calc Ordinal.omega0 = Ordinal.omega0 * 1 := (mul_one _).symm
      _ ≤ α := mul_le_mul_right ?_ _
    exact Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hdiv)
  have hlim : Order.IsSuccLimit α :=
    Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 (pos_iff_ne_zero.2 hdiv)
  have hu : Cardinal.aleph0 ≤ ulmInv (primary G p) p (α + n) := by
    rw [← hn, hα, hdm]; exact hcon
  obtain ⟨a, haU, ha, -, φ, hφ⟩ := exists_selfSim hb hαω hlim n hu (cs.get)
  apply hsq G cs hfd.1 hrk p α hαω a haU ha φ _ hfd
  intro c hc
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hc
  exact hφ j

namespace TheoremABAux

/-- A subgroup of `T_p` with `S ≤ pS` is divisible. -/
theorem isDivisible_of_le_pMul {p : ℕ} [hp : Fact p.Prime] {S : AddSubgroup G}
    (hS : S ≤ primary G p) (hpS : S ≤ pMul p S) : IsDivisible S := by
  have step1 : ∀ a : ℕ, ∀ x ∈ S, ∃ y ∈ S, p ^ a • y = x := by
    intro a
    induction a with
    | zero => intro x hx; exact ⟨x, hx, by simp⟩
    | succ a ih =>
      intro x hx
      obtain ⟨z, hz, rfl⟩ := mem_pMul.1 (hpS hx)
      obtain ⟨y, hy, rfl⟩ := ih z hz
      exact ⟨y, hy, by rw [pow_succ', mul_smul]⟩
  have step2 : ∀ m : ℕ, Nat.Coprime m p → ∀ x ∈ S, ∃ y ∈ S, m • y = x := by
    intro m hm x hx
    obtain ⟨k, hk⟩ := mem_primary.1 (hS hx)
    rcases Nat.lt_or_ge 1 (p ^ k) with hlt | hle
    · have hcop : Nat.Coprime m (p ^ k) := Nat.Coprime.pow_right k hm
      obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hlt
      refine ⟨u • x, S.nsmul_mem hx u, ?_⟩
      rw [← mul_smul]
      have h1 := Nat.mod_add_div (m * u) (p ^ k)
      rw [hu] at h1
      calc (m * u) • x = (1 + p ^ k * ((m * u) / p ^ k)) • x := by rw [h1]
        _ = x := by rw [add_smul, Nat.mul_comm (p ^ k), mul_smul, hk]; simp
    · have h0 : p ^ k = 1 ∨ p ^ k = 0 := by omega
      have hx0 : x = 0 := by
        rcases h0 with h0 | h0
        · rw [h0] at hk; simpa using hk
        · exact absurd h0 (pow_ne_zero _ hp.out.ne_zero)
      exact ⟨0, S.zero_mem, by simp [hx0]⟩
  intro x hx n hn
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.out.ne_one
  have hcop : Nat.Coprime m p := (Nat.Prime.coprime_iff_not_dvd hp.out).2 hm |>.symm
  obtain ⟨z, hz, hzx⟩ := step2 m hcop x hx
  obtain ⟨y, hy, hyz⟩ := step1 a z hz
  exact ⟨y, hy, by rw [mul_comm, mul_smul, hyz, hzx]⟩

/-- Distinct primary components meet in `0`. -/
theorem eq_zero_of_mem_primary_primary {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {x : G}
    (hx : x ∈ primary G p) (hx' : x ∈ primary G q) : x = 0 := by
  obtain ⟨k, hk⟩ := mem_primary.1 hx
  obtain ⟨l, hl⟩ := mem_primary.1 hx'
  have hcop : Nat.Coprime (p ^ k) (q ^ l) :=
    Nat.Coprime.pow k l ((Nat.coprime_primes hp hq).2 hpq)
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hcop
  calc x = ((u * (p ^ k : ℕ) + v * (q ^ l : ℕ) : ℤ)) • x := by rw [huv]; simp
    _ = 0 := by
      rw [add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, hk, hl]
      simp

/-- `y ≺ x`: for some prime `p`, `x ∈ T_p ∖ D_p`, `y ∈ T_p` and `py - x ∈ D_p`. -/
def Prec (G : Type) [AddCommGroup G] (y x : G) : Prop :=
  ∃ p : ℕ, p.Prime ∧ x ∈ primary G p ∧ x ∉ Dp G p ∧ y ∈ primary G p ∧ p • y - x ∈ Dp G p

theorem wellFounded_prec : WellFounded (Prec G) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ => ?_⟩
  choose p hp hfn hfnD hfn1 hdiff using hf
  have hne : ∀ n, f (n + 1) ≠ 0 := fun n h0 => hfnD (n + 1) (by rw [h0]; exact (Dp G _).zero_mem)
  have hpp : ∀ n, p n = p 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih]
      by_contra hneq
      exact hne n (eq_zero_of_mem_primary_primary (hp n) (hp (n + 1)) (Ne.symm hneq) (hfn1 n)
          (hfn (n + 1)))
  set q := p 0 with hq
  have hqp : q.Prime := hp 0
  have : Fact q.Prime := ⟨hqp⟩
  have hfn' : ∀ n, f n ∈ primary G q := fun n => hpp n ▸ hfn n
  have hfnD' : ∀ n, f n ∉ Dp G q := fun n => hpp n ▸ hfnD n
  have hdiff' : ∀ n, q • f (n + 1) - f n ∈ Dp G q := fun n => by
    have := hdiff n; rwa [hpp n] at this
  set S : AddSubgroup G := Dp G q ⊔ AddSubgroup.closure (Set.range f) with hS
  have hSp : S ≤ primary G q := by
    refine sup_le (Dp_le_primary q) ((AddSubgroup.closure_le _).2 ?_)
    rintro _ ⟨n, rfl⟩
    exact hfn' n
  have hDS : Dp G q ≤ S := le_sup_left
  have hfS : ∀ n, f n ∈ S := fun n =>
      AddSubgroup.mem_sup_right (AddSubgroup.subset_closure ⟨n, rfl⟩)
  have hSpS : S ≤ pMul q S := by
    refine sup_le ?_ ((AddSubgroup.closure_le _).2 ?_)
    · intro d hd
      obtain ⟨y, hy, hyd⟩ := isDivisible_divisiblePartIn (primary G q) d hd q hqp.ne_zero
      exact mem_pMul.2 ⟨y, hDS hy, hyd⟩
    · rintro _ ⟨n, rfl⟩
      obtain ⟨d', hd', hd'q⟩ := isDivisible_divisiblePartIn (primary G q) _ (hdiff' n) q hqp.ne_zero
      refine mem_pMul.2 ⟨f (n + 1) - d', S.sub_mem (hfS _) (hDS hd'), ?_⟩
      rw [smul_sub, hd'q]
      abel
  have hdiv := isDivisible_of_le_pMul hSp hSpS
  exact hfnD' 0 (le_divisiblePartIn hSp hdiv (hfS 0))
/-- An element of `p^ξ T_p ∖ D_p` has rank at least `ξ`. -/
theorem le_rank_of_mem_pAlphaTorsion (e₀ : ℕ ≃ G) {R : ℕ → ℕ → Prop} (hwf : WellFounded R)
    (hR : ∀ x y, Prec G (e₀ x) (e₀ y) → R x y) (p : ℕ) [hp : Fact p.Prime] (ξ : Ordinal.{0}) :
    ∀ x : G, x ∈ pAlphaTorsion G p ξ → x ∉ Dp G p → ξ ≤ (hwf.apply (e₀.symm x)).rank := by
  induction ξ using WellFoundedLT.induction with
  | _ ξ ih =>
    intro x hx hxD
    rcases Ordinal.zero_or_succ_or_isSuccLimit ξ with rfl | ⟨η, rfl⟩ | hlim
    · exact zero_le
    · obtain ⟨hxU, hxP⟩ := AddSubgroup.mem_inf.1 hx
      rw [pUlm_succ] at hxU
      obtain ⟨y, hyU, rfl⟩ := mem_pMul.1 hxU
      obtain ⟨k, hk⟩ := mem_primary.1 hxP
      have hyP : y ∈ primary G p := mem_primary.2 ⟨k + 1, by rw [pow_succ, mul_smul]; exact hk⟩
      have hyD : y ∉ Dp G p := fun h => hxD ((Dp G p).nsmul_mem h p)
      have hyη : y ∈ pAlphaTorsion G p η := AddSubgroup.mem_inf.2 ⟨hyU, hyP⟩
      have h1 := ih η (Order.lt_succ η) y hyη hyD
      have hrel : R (e₀.symm y) (e₀.symm (p • y)) := by
        refine hR _ _ ?_
        simp only [Equiv.apply_symm_apply]
        exact ⟨p, hp.out, hxP, hxD, hyP, by simp⟩
      have h2 := Acc.rank_lt_of_rel (hwf.apply (e₀.symm (p • y))) hrel
      exact Order.succ_le_of_lt (h1.trans_lt h2)
    · refine le_of_forall_lt fun η hη => ?_
      have hη' := hlim.succ_lt hη
      have hx' : x ∈ pAlphaTorsion G p (Order.succ η) :=
        AddSubgroup.mem_inf.2 ⟨pUlm_anti G p hη'.le (AddSubgroup.mem_inf.1 hx).1,
            (AddSubgroup.mem_inf.1 hx).2⟩
      exact (Order.lt_succ η).trans_le (ih _ hη' x hx' hxD)
section decidable

variable {e₀ : ℕ ≃ G}

theorem decIn_mem_primary (he₀ : IsComputableCopy e₀) :
    DecIn (jump^[1] (fun _ => false)) (fun x : ℕ × ℕ => e₀ x.2 ∈ primary G x.1) := by
  have hpow : Computable₂ (fun p m : ℕ => p ^ m) :=
      (Primrec₂.unpaired.1 (Primrec.nat_iff.2 Nat.Primrec.pow)).to_comp
  have h2 : DecIn (jump (fun _ => false)) (fun x : ℕ × ℕ => ∃ j : ℕ, e₀.symm (x.1 ^ j • e₀ x.2) =
      e₀.symm 0) :=
    DecIn.exists_jump (X := fun _ => false)
      (P := fun (x : ℕ × ℕ) (j : ℕ) => e₀.symm (x.1 ^ j • e₀ x.2) = e₀.symm 0)
      (DpComplexityAux.decIn_eq (f := fun r : (ℕ × ℕ) × ℕ => e₀.symm (r.1.1 ^ r.2 • e₀ r.1.2))
          (g := fun _ => e₀.symm 0)
        ((computable_nsmul he₀).comp
          (hpow.comp (Computable.fst.comp Computable.fst) Computable.snd)
          (Computable.snd.comp Computable.fst))
        (Computable.const _))
  refine h2.of_iff fun x => ?_
  rw [mem_primary]
  simp only [Equiv.apply_eq_iff_eq]

theorem decIn_prec (he₀ : IsComputableCopy e₀)
    (hDp : DecIn (jump^[3] (fun _ => false)) (fun x : ℕ × ℕ => x.1.Prime ∧ e₀ x.2 ∈ Dp G x.1)) :
    DecIn (jump^[4] (fun _ => false)) (fun z : ℕ × ℕ => Prec G (e₀ z.1) (e₀ z.2)) := by
  have hprim := (decIn_mem_primary he₀).iterate_mono (n := 3) (by norm_num)
  have hcode : Computable (fun r : (ℕ × ℕ) × ℕ => e₀.symm (r.2 • e₀ r.1.1 - e₀ r.1.2)) := by
    have := (computable_sub he₀).comp ((computable_nsmul he₀).comp Computable.snd
      (Computable.fst.comp Computable.fst)) (Computable.snd.comp Computable.fst)
    exact this.of_eq fun r => by simp
  have hQ : DecIn (jump^[3] (fun _ => false)) (fun r : (ℕ × ℕ) × ℕ =>
      r.2.Prime ∧ e₀ r.1.2 ∈ primary G r.2 ∧ e₀ r.1.2 ∉ Dp G r.2 ∧ e₀ r.1.1 ∈ primary G r.2 ∧
        r.2 • e₀ r.1.1 - e₀ r.1.2 ∈ Dp G r.2) := by
    have h1 : DecIn (jump^[3] (fun _ => false)) (fun r : (ℕ × ℕ) × ℕ => r.2.Prime) :=
      DpComplexityAux.decIn_prime.comp (g := fun r : (ℕ × ℕ) × ℕ => r.2) Computable.snd
    have h2 := hprim.comp (g := fun r : (ℕ × ℕ) × ℕ => (r.2, r.1.2))
        (Computable.snd.pair (Computable.snd.comp Computable.fst))
    have h3 := hDp.comp (g := fun r : (ℕ × ℕ) × ℕ => (r.2, r.1.2))
        (Computable.snd.pair (Computable.snd.comp Computable.fst))
    have h4 := hprim.comp (g := fun r : (ℕ × ℕ) × ℕ => (r.2, r.1.1))
        (Computable.snd.pair (Computable.fst.comp Computable.fst))
    have h5 := hDp.comp (g := fun r : (ℕ × ℕ) × ℕ => (r.2, e₀.symm (r.2 • e₀ r.1.1 - e₀ r.1.2)))
      (Computable.snd.pair hcode)
    refine (h1.and (h2.and (h3.not.and (h4.and h5)))).of_iff fun r => ?_
    simp only [Equiv.apply_symm_apply]
    constructor
    · rintro ⟨hp, h2, h3, h4, h5⟩
      exact ⟨hp, h2, fun h => h3 ⟨hp, h⟩, h4, h5.2⟩
    · rintro ⟨hp, h2, h3, h4, h5⟩
      exact ⟨hp, h2, fun h => h3 h.2, h4, hp, h5⟩
  have := DecIn.exists_jump (X := jump^[3] (fun _ => false))
    (P := fun (z : ℕ × ℕ) (p : ℕ) => p.Prime ∧ e₀ z.2 ∈ primary G p ∧ e₀ z.2 ∉ Dp G p ∧ e₀ z.1 ∈
        primary G p ∧
        p • e₀ z.1 - e₀ z.2 ∈ Dp G p) hQ
  exact this.of_iff fun z => Iff.rfl
end decidable

end TheoremABAux

/-- **`prop:Dp` (b)** (with `thm:finmult` as the hypothesis `hfin`, and the quoted rank bound
`hrb`): if `(G, c̄)` has finite computable dimension, a computable ordinal `β = |a|` satisfies
`p^β T_p(G) = D_p(G)` for every prime `p`. -/
theorem exists_notation_pAlphaTorsion_eq_Dp (hrb : RankBoundStatement) (cs : List G)
    (hfd : HasFiniteCompDim (withConsts (groupStr G) cs))
    (hfin : ∀ (p : ℕ) [Fact p.Prime], ∀ γ : Ordinal.{0}, Ordinal.omega0 ≤ γ →
      ulmInv (primary G p) p γ < Cardinal.aleph0) :
    ∃ a, InO a ∧ ∀ (p : ℕ) [Fact p.Prime], pAlphaTorsion G p (ordO a) = Dp G p := by
  obtain ⟨⟨e₀, he₀'⟩, n, L, -, hL, hcomp⟩ := hfd
  have he₀ : AbelianCC.IsComputableCopy e₀ := (isComputableCopy_withConsts_groupStr_iff cs e₀).1
      he₀'
  have hDp := decIn_mem_Dp hL hcomp hfin he₀
  have hprec := TheoremABAux.decIn_prec he₀ hDp
  obtain ⟨r, hr, hrr⟩ :=
      hprec.exists_computableIn₂ (R := fun y x => TheoremABAux.Prec G (e₀ y) (e₀ x))
  have hwf : WellFounded (fun x y => r x y = true) :=
    Subrelation.wf (fun {x y} h => (hrr x y).1 h) (InvImage.wf e₀ TheoremABAux.wellFounded_prec)
  obtain ⟨b, hb, hbd⟩ := hrb 4 r hr hwf
  refine ⟨b, hb, fun p _ => le_antisymm ?_ (Dp_le_pAlphaTorsion _)⟩
  intro x hx
  by_contra hxD
  have := TheoremABAux.le_rank_of_mem_pAlphaTorsion e₀ hwf (fun x y h => (hrr x y).2 h) p (ordO b) x
      hx hxD
  exact absurd (hbd (e₀.symm x)) (not_lt.2 this)

/-- **`thm:main`** (from Goncharov's `thm:infrank`, `thm:selfquot` and the rank bound): if `(G, c̄)`
has finite computable dimension, then `G` has finite rank, and `G` (as `(G, [])`) and `(G, c̄)` are
relatively `Δ⁰_α`-categorical for one computable ordinal `α`: at notations `a`, `c ∈ O` with
`|a| = |c| = α`. -/
theorem main (hinf : GoncharovInfRank) (hsq : SelfQuotStatement) (hrb : RankBoundStatement)
    (cs : List G) (hfd : HasFiniteCompDim (withConsts (groupStr G) cs)) :
    rank G < Cardinal.aleph0 ∧ ∃ a c, InO a ∧ InO c ∧ ordO a = ordO c ∧
      IsRelCatAt (withConsts (groupStr G) []) a ∧ IsRelCatAt (withConsts (groupStr G) cs) c := by
  have hrk : rank G < Cardinal.aleph0 := by
    by_contra h
    exact hinf G cs hfd.1 (not_lt.1 h) hfd
  refine ⟨hrk, ?_⟩
  obtain ⟨r, b, hb⟩ := exists_rationalBasis hrk
  obtain ⟨a₀, ha₀, hβ⟩ := exists_notation_pAlphaTorsion_eq_Dp hrb cs hfd
    (fun p _ γ hγ => finmult hsq cs hfd hrk p γ hγ)
  obtain ⟨e, he⟩ := hfd.1
  have hnil : IsComputableStr (withConsts (groupStr G) ([] : List G)) :=
    ⟨e, (isComputableCopy_withConsts_groupStr_iff _ e).2
      ((isComputableCopy_withConsts_groupStr_iff cs e).1 he)⟩
  obtain ⟨a, ha, hao, hrel⟩ := isRelCatAt_of_bounded [] hnil hb ha₀ hβ
  obtain ⟨c, hc, hco, hrel'⟩ := isRelCatAt_of_bounded cs hfd.1 hb ha₀ hβ
  exact ⟨a, c, ha, hc, hao.trans hco.symm, hrel, hrel'⟩

/-- Theorem B for structures with constants, in the form `TheoremBStatement` used by Theorem C. -/
theorem theoremBStatement_of (hinf : GoncharovInfRank) (hsq : SelfQuotStatement)
    (hrb : RankBoundStatement) : TheoremBStatement := by
  intro G _ cs h
  obtain ⟨-, -, c, -, hc, -, -, hrel⟩ := main hinf hsq hrb cs h
  exact ⟨c, hc, hrel⟩

/-- **Theorem B** (first sentence): every computable abelian group of finite computable dimension is
relatively `Δ⁰_α`-categorical for some computable ordinal `α`. -/
theorem theoremB (hinf : GoncharovInfRank) (hsq : SelfQuotStatement) (hrb : RankBoundStatement)
    (h : HasFiniteCompDim (withConsts (groupStr G) [])) :
    IsRelHypCat (withConsts (groupStr G) []) := by
  obtain ⟨-, a, -, ha, -, -, hrel, -⟩ := main hinf hsq hrb [] h
  exact ⟨a, ha, hrel⟩

/-- **Theorem A**: every computably categorical abelian group is relatively `Δ⁰_α`-categorical for
some computable ordinal `α`. -/
theorem theoremA (hinf : GoncharovInfRank) (hsq : SelfQuotStatement) (hrb : RankBoundStatement)
    (h : IsCompCat (withConsts (groupStr G) [])) : IsRelHypCat (withConsts (groupStr G) []) := by
  exact theoremB hinf hsq hrb h.hasFiniteCompDim

end AbelianCC
