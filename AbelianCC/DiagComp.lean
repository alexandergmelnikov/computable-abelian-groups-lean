import AbelianCC.CompGroups
import AbelianCC.Algebra.Pairs
import AbelianCC.Algebra.DiagAlgebra

/-!
# The computability parts of the diagonalization (§4) and of `lem:pullback` (c)

The algebra of §4 is in `Algebra/DiagAlgebra.lean`, the pairs and pullbacks of §3.1 in
`Algebra/Pairs.lean`, the general tools for computable copies in `CompGroups.lean`. Source: the
paper, `lem:pullback` (c) and §4.1–§4.3.

*`lem:pullback` (c). If `G` is computable in `X`, then `F` is decidable in `X` and the pair `(P, χ)`
is `X`-computable.
The pullback of an `X`-computable pair is an `X`-computable group, and the lift in (b) is computable
from `f`.*

From §4: the maps `q_i` are computable (`CompGroups.exists_computable_selfQuot`); *`W_i` is a c.e.
subgroup* (`lem:witness`); *`λ` is a well defined computable homomorphism* (`lem:cert` (a)); *the
torsion lift is a computable isomorphism `K → T_p(C)`* (§4.3).

Formalisation.
* Copies are equivalences `e : ℕ ≃ G` with computable addition (`IsComputableCopy`,
  `CompStructure.lean`); `X = ∅` (computable rather than `X`-computable): §4 needs only this case.
* The coordinate map `q` is computable in the sense of computable rational representatives
  (`exists_computable_coord`;
  numerators as positive and negative parts, so that no computable arithmetic on `ℤ` or `ℚ` is
  presupposed).
* `F = ⟨b̄⟩` is decidable: `computablePred_mem_basisSpan`.
* A computable copy of a pair `(P, χ)` (`IsComputablePair`) is a computable copy of `P` together
  with computable representatives `χ(x) = num/den + ℤ^r`, `0 ≤ num < den`. The pair of `(G, b̄)` has
  one, with computable quotient map and section, when `P` is infinite (`exists_isComputablePair`);
  the torsion lift is computable (`exists_computable_torsionLift`); `ker χ ∩ P[m]` is decidable
  (`computablePred_mem_ker_inf_torsionBy`; for `m = p` this is `K[p]` of §4.3).
* The pullback of a computable pair has a computable copy in which the first coordinate is
  computable and "the second coordinate is `0`" is decidable (`exists_computable_pullback`); this is
  what the requirements of §4.3 read off the elements `(y, v)` of `B`. The last sentence of (c) (the
  lift of a computable isomorphism of pairs is computable) is not used in §4 and is not formalised
  here.
* `W[m] = g⁻¹(H) ∩ G[m]` is c.e. (`rePred_mem_comap_iterKer_inf`; `W_i[p]` for `m = p`), given
  computable `f` and `g`.
* `λ(z) = 0` is decidable on `C[p]` (`exists_computable_certZero`), given `f` computable with finite
  kernel; the finite set `L ∩ pU` is the non-uniform parameter of the paper's proof.
-/

namespace AbelianCC

universe u

namespace DiagCompAux

section NatArith

variable {α : Type*} [Primcodable α] {f g : α → ℕ}

theorem c_add (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  (Primrec.nat_add.to_comp : Computable₂ (· + · : ℕ → ℕ → ℕ)).comp hf hg

theorem c_sub (hf : Computable f) (hg : Computable g) : Computable fun a => f a - g a :=
  (Primrec.nat_sub.to_comp : Computable₂ (· - · : ℕ → ℕ → ℕ)).comp hf hg

theorem c_mul (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  (Primrec.nat_mul.to_comp : Computable₂ (· * · : ℕ → ℕ → ℕ)).comp hf hg

theorem c_div (hf : Computable f) (hg : Computable g) : Computable fun a => f a / g a :=
  (Primrec.nat_div.to_comp : Computable₂ (· / · : ℕ → ℕ → ℕ)).comp hf hg

theorem c_mod (hf : Computable f) (hg : Computable g) : Computable fun a => f a % g a :=
  (Primrec.nat_mod.to_comp : Computable₂ (· % · : ℕ → ℕ → ℕ)).comp hf hg

theorem c_le (hf : Computable f) (hg : Computable g) : Computable fun a => decide (f a ≤ g a) :=
  ((Primrec.nat_le.decide).to_comp : Computable₂ fun a b : ℕ => decide (a ≤ b)).comp hf hg

theorem c_lt (hf : Computable f) (hg : Computable g) : Computable fun a => decide (f a < g a) :=
  ((Primrec.nat_lt.decide).to_comp : Computable₂ fun a b : ℕ => decide (a < b)).comp hf hg

theorem c_succ (hf : Computable f) : Computable fun a => f a + 1 :=
  Primrec.succ.to_comp.comp hf

end NatArith

section CoordAux

variable {G : Type u} [AddCommGroup G] {r : ℕ} {b : Fin r → G}

/-- Every element satisfies an equation `N • g + Σ negᵢ • bᵢ = Σ posᵢ • bᵢ` with `N > 0`. -/
theorem exists_pos_neg (hb : IsRationalBasis b) (g : G) :
    ∃ (N : ℕ) (pos neg : Fin r → ℕ), 0 < N ∧ N • g + ∑ i, neg i • b i = ∑ i, pos i • b i := by
  obtain ⟨n, m, hn, hg⟩ := exists_coord hb g
  refine ⟨n, fun i => (m i).toNat, fun i => (-m i).toNat, Nat.pos_of_ne_zero hn, ?_⟩
  rw [hg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← natCast_zsmul, ← natCast_zsmul, ← add_smul]
  congr 1
  dsimp only
  omega

/-- Any such equation determines the coordinates. -/
theorem coord_eq_of_eq (hb : IsRationalBasis b) {g : G} {N : ℕ} (hN : 0 < N) {pos neg : Fin r → ℕ}
    (h : N • g + ∑ i, neg i • b i = ∑ i, pos i • b i) :
    coord hb g = fun i => ((pos i : ℚ) - neg i) / N := by
  have h1 : N • g = ∑ i, ((pos i : ℤ) - neg i) • b i := by
    simp only [sub_smul, Finset.sum_sub_distrib, natCast_zsmul]
    rw [eq_sub_iff_add_eq]; exact h
  rw [coord_spec hb hN.ne' h1]
  funext i
  simp [div_eq_inv_mul]

/-- Equal modulo `ℤ^r`. -/
theorem modZ_eq_of_int {r : ℕ} {v w : Fin r → ℚ} (h : ∀ i, ∃ z : ℤ, v i - w i = z) : modZ r v =
    modZ r w := by
  rw [← sub_eq_zero, ← map_sub, modZ_eq_zero_iff]
  exact h

/-- The representative of `(pos − neg)/N` in `[0, 1)`: numerator `(pos + (N − neg % N)) % N`. -/
theorem int_rep {N : ℕ} (hN : 0 < N) (pos neg : ℕ) :
    ∃ z : ℤ, (((pos : ℚ) - neg) / N) - (((pos + (N - neg % N)) % N : ℕ) : ℚ) / N = z := by
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have l2 : neg % N < N := Nat.mod_lt _ hN
  set A := pos + (N - neg % N) with hA
  have e1 := Nat.div_add_mod A N
  have e2 := Nat.div_add_mod neg N
  refine ⟨((A / N : ℕ) : ℤ) - ((neg / N : ℕ) : ℤ) - 1, ?_⟩
  have e1q : (N : ℚ) * (A / N : ℕ) + (A % N : ℕ) = A := by exact_mod_cast e1
  have e2q : (N : ℚ) * (neg / N : ℕ) + (neg % N : ℕ) = neg := by exact_mod_cast e2
  have hAq : (A : ℚ) = pos + N - (neg % N : ℕ) := by
    rw [hA]; push_cast [Nat.cast_sub l2.le]; ring
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
  field_simp
  linear_combination (-1 : ℚ) * e1q + e2q - hAq

/-- If `N ∣ pos − neg` with quotient `m`, then `m = pos / N − neg / N`. -/
theorem eq_div_sub_div {N : ℕ} (hN : 0 < N) {pos neg : ℕ} {m : ℤ} (h2 : (pos : ℤ) - neg = N * m) :
    m = ((pos / N : ℕ) : ℤ) - ((neg / N : ℕ) : ℤ) := by
  have e1 := Nat.div_add_mod pos N
  have e2 := Nat.div_add_mod neg N
  have l1 : pos % N < N := Nat.mod_lt _ hN
  have l2 : neg % N < N := Nat.mod_lt _ hN
  have e1' : (pos : ℤ) = N * (pos / N : ℕ) + (pos % N : ℕ) := by exact_mod_cast e1.symm
  have e2' : (neg : ℤ) = N * (neg / N : ℕ) + (neg % N : ℕ) := by exact_mod_cast e2.symm
  have hd : (N : ℤ) ∣ ((pos % N : ℕ) : ℤ) - ((neg % N : ℕ) : ℤ) := by
    refine ⟨m - (pos / N : ℕ) + (neg / N : ℕ), ?_⟩
    linear_combination h2 - e1' + e2'
  have h0 := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
  have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have : (N : ℤ) * (m - ((pos / N : ℕ) - (neg / N : ℕ))) = 0 := by
    linear_combination (-1 : ℤ) * h2 + e1' - e2' + h0
  rcases mul_eq_zero.1 this with h3 | h3
  · exact absurd h3 hNz
  · linarith

/-- A representative in `[0, 1)^r` of an integral vector is `0`. -/
theorem modZ_rep_eq_zero_iff {r : ℕ} {N : ℕ} (hN : 0 < N) {num : Fin r → ℕ} (hlt : ∀ i, num i < N) :
    modZ r (fun i => (num i : ℚ) / N) = 0 ↔ num = 0 := by
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  rw [modZ_eq_zero_iff]
  constructor
  · intro h
    funext i
    obtain ⟨z, hz⟩ := h i
    have h1 : (num i : ℚ) = N * z := by
      field_simp at hz; linarith
    have h2 : (num i : ℚ) < N := by exact_mod_cast hlt i
    have h3 : (0 : ℚ) ≤ num i := Nat.cast_nonneg _
    have hz0 : (0 : ℚ) ≤ z := by
      by_contra hneg; push Not at hneg; nlinarith
    have hz1 : (z : ℚ) < 1 := by
      by_contra hge; push Not at hge; nlinarith
    have : z = 0 := by
      have a : (0 : ℤ) ≤ z := by exact_mod_cast hz0
      have b : z < 1 := by exact_mod_cast hz1
      omega
    rw [this] at h1
    simpa using h1
  · intro h i
    refine ⟨0, ?_⟩
    simp [h]

/-- `∃ k, q a k` is c.e. for a computable `q`. -/
theorem rePred_exists {α : Type*} [Primcodable α] {q : α → ℕ → Bool} (hq : Computable₂ q) :
    REPred (fun a => ∃ k, q a k = true) := by
  have h : Partrec (fun a => Nat.rfind fun k => Part.some (q a k)) :=
    Partrec.rfind (Computable.partrec (f := fun x : α × ℕ => q x.1 x.2) hq)
  refine (Partrec.dom_re h).of_eq fun a => ?_
  refine Nat.rfind_dom'.trans ?_
  simp

/-- `q (Σ mᵢ • bᵢ) = m`. -/
theorem coord_sum_basis (hb : IsRationalBasis b) (m : Fin r → ℤ) :
    coord hb (∑ i, m i • b i) = fun i => (m i : ℚ) := by
  rw [map_sum]
  simp only [map_zsmul, coord_basis]
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- The decidability criterion for `F`, in terms of the numerator and denominator of `q g`. -/
theorem mem_basisSpan_iff (hb : IsRationalBasis b) {g : G} {N : ℕ} (hN : 0 < N)
    {pos neg : Fin r → ℕ} (h : coord hb g = fun i => ((pos i : ℚ) - neg i) / N) :
    g ∈ basisSpan b ↔ g + ∑ i, (neg i / N) • b i = ∑ i, (pos i / N) • b i := by
  constructor
  · intro hg
    obtain ⟨m, hm⟩ : ∃ m : Fin r → ℤ, g = ∑ i, m i • b i := by
      have : g ∈ Submodule.span ℤ (Set.range b) := by
        rw [← Submodule.mem_toAddSubgroup, Submodule.span_int_eq_addSubgroupClosure]; exact hg
      obtain ⟨m, hm⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 this
      exact ⟨m, hm.symm⟩
    have hq := coord_sum_basis hb m
    rw [← hm, h] at hq
    have hmi : ∀ i, m i = ((pos i / N : ℕ) : ℤ) - ((neg i / N : ℕ) : ℤ) := by
      intro i
      have h1 := congrFun hq i
      have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
      field_simp at h1
      have h2 : (pos i : ℤ) - neg i = N * m i := by exact_mod_cast h1
      have e1 := Nat.div_add_mod (pos i) N
      have e2 := Nat.div_add_mod (neg i) N
      have l1 : pos i % N < N := Nat.mod_lt _ hN
      have l2 : neg i % N < N := Nat.mod_lt _ hN
      have hd : (N : ℤ) ∣ ((pos i % N : ℕ) : ℤ) - ((neg i % N : ℕ) : ℤ) := by
        refine ⟨m i - (pos i / N : ℕ) + (neg i / N : ℕ), ?_⟩
        have e1' : (pos i : ℤ) = N * (pos i / N : ℕ) + (pos i % N : ℕ) := by exact_mod_cast e1.symm
        have e2' : (neg i : ℤ) = N * (neg i / N : ℕ) + (neg i % N : ℕ) := by exact_mod_cast e2.symm
        linear_combination h2 - e1' + e2'
      have h0 := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
      have e1' : (pos i : ℤ) = N * (pos i / N : ℕ) + (pos i % N : ℕ) := by exact_mod_cast e1.symm
      have e2' : (neg i : ℤ) = N * (neg i / N : ℕ) + (neg i % N : ℕ) := by exact_mod_cast e2.symm
      have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
      have : (N : ℤ) * (m i - ((pos i / N : ℕ) - (neg i / N : ℕ))) = 0 := by
        linear_combination (-1 : ℤ) * h2 + e1' - e2' + h0
      rcases mul_eq_zero.1 this with h3 | h3
      · exact absurd h3 hNz
      · linarith
    rw [hm]
    have : ∑ i, m i • b i + ∑ i, (neg i / N) • b i = ∑ i, (pos i / N) • b i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hmi i, ← natCast_zsmul, ← natCast_zsmul, ← add_smul]
      congr 1
      ring
    exact this
  · intro h
    have : g = ∑ i, (pos i / N) • b i - ∑ i, (neg i / N) • b i := by
      rw [← h]; abel
    rw [this]
    refine AddSubgroup.sub_mem _ (AddSubgroup.sum_mem _ fun i _ => AddSubgroup.nsmul_mem _ ?_ _)
      (AddSubgroup.sum_mem _ fun i _ => AddSubgroup.nsmul_mem _ ?_ _) <;>
      exact AddSubgroup.subset_closure (Set.mem_range_self i)

end CoordAux

end DiagCompAux

section Coordinates

variable {G : Type u} [AddCommGroup G] {r : ℕ} {b : Fin r → G}

/-- The coordinate map `q` is computable: `q(e n) = (pos n − neg n) / den n` with computable `pos`,
`neg`, `den`. -/
theorem exists_computable_coord {e : ℕ ≃ G} (he : IsComputableCopy e) (hb : IsRationalBasis b) :
    ∃ (pos neg : ℕ → Fin r → ℕ) (den : ℕ → ℕ), Computable pos ∧ Computable neg ∧ Computable den ∧
      ∀ n, 0 < den n ∧ coord hb (e n) = fun i => ((pos n i : ℚ) - neg n i) / den n := by
  classical
  let P : ℕ → (ℕ × (Fin r → ℕ) × (Fin r → ℕ)) → Bool := fun n t =>
    decide (addTable e (e.symm ((t.1 + 1) • e n)) (e.symm (∑ i, t.2.2 i • b i)) =
      e.symm (∑ i, t.2.1 i • b i))
  have hP : Computable₂ P := by
    refine CompGroupsAux.computable_decide_eq (he.comp ?_ ?_) ?_
    · exact (computable_nsmul he).comp
        (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd))
        Computable.fst
    · exact (computable_sum_nsmul he b).comp
        (Computable.snd.comp (Computable.snd.comp Computable.snd))
    · exact (computable_sum_nsmul he b).comp
        (Computable.fst.comp (Computable.snd.comp Computable.snd))
  obtain ⟨s, hs, hs'⟩ := CompGroupsAux.exists_computable_choice hP (fun n => by
    obtain ⟨N, pos, neg, hN, h⟩ := DiagCompAux.exists_pos_neg hb (e n)
    refine ⟨(N - 1, pos, neg), ?_⟩
    simp only [P, decide_eq_true_eq, addTable, Equiv.apply_symm_apply, Nat.sub_add_cancel hN, h])
  have hN : ∀ n, 0 < (s n).1 + 1 := fun n => Nat.succ_pos _
  have hcoord : ∀ n, coord hb (e n) = fun i => (((s n).2.1 i : ℚ) - (s n).2.2 i) /
      ((s n).1 + 1 : ℕ) := by
    intro n
    refine DiagCompAux.coord_eq_of_eq hb (hN n) ?_
    have := of_decide_eq_true (hs' n)
    simp only [addTable] at this
    have h2 := congrArg e this
    simpa only [Equiv.apply_symm_apply] using h2
  refine ⟨fun n => (s n).2.1, fun n => (s n).2.2, fun n => (s n).1 + 1, ?_, ?_, ?_, fun n =>
      ⟨hN n, hcoord n⟩⟩
  · exact Computable.fst.comp (Computable.snd.comp hs)
  · exact Computable.snd.comp (Computable.snd.comp hs)
  · exact Primrec.succ.to_comp.comp (Computable.fst.comp hs)

/-- `lem:pullback` (c): `F = ⟨b̄⟩` is decidable in a computable copy. -/
theorem computablePred_mem_basisSpan {e : ℕ ≃ G} (he : IsComputableCopy e)
    (hb : IsRationalBasis b) : ComputablePred (fun n => e n ∈ basisSpan b) := by
  classical
  obtain ⟨pos, neg, den, hpos, hneg, hden, hspec⟩ := exists_computable_coord he hb
  have hq : ∀ k : ℕ → Fin r → ℕ, Computable k → Computable (fun n => fun i => k n i / den n) :=
      fun k hk => by
    refine CompGroupsAux.computable_fin_curry fun i => ?_
    exact (Primrec.nat_div.to_comp : Computable₂ (· / · : ℕ → ℕ → ℕ)).comp
      (CompGroupsAux.computable_fin_apply hk i) hden
  have hc : Computable (fun n => decide (addTable e n (e.symm (∑ i, (neg n i / den n) • b i)) =
      e.symm (∑ i, (pos n i / den n) • b i))) := by
    refine CompGroupsAux.computable_decide_eq (he.comp Computable.id ?_) ?_
    · exact (computable_sum_nsmul he b).comp (hq neg hneg)
    · exact (computable_sum_nsmul he b).comp (hq pos hpos)
  refine Computable.computablePred ?_
  refine hc.of_eq fun n => ?_
  rw [decide_eq_decide]
  rw [DiagCompAux.mem_basisSpan_iff hb (hspec n).1 (hspec n).2]
  simp [addTable]

end Coordinates

namespace DiagCompAux


/-- Zigzag enumeration of `ℤ`: `0, 1, 2, 3, 4 ↦ 0, -1, 1, -2, 2`. -/
def zig (a : ℕ) : ℤ := if a % 2 = 0 then ((a / 2 : ℕ) : ℤ) else -(((a + 1) / 2 : ℕ) : ℤ)

theorem zig_bijective : Function.Bijective zig := by
  constructor
  · intro a b h
    simp only [zig] at h
    split_ifs at h <;> omega
  · intro m
    by_cases hm : 0 ≤ m
    · refine ⟨2 * m.toNat, ?_⟩
      simp only [zig]
      split_ifs <;> omega
    · refine ⟨2 * (-m).toNat - 1, ?_⟩
      simp only [zig]
      split_ifs <;> omega

/-- `zig` as an equivalence `ℕ ≃ ℤ`. -/
noncomputable def zigE : ℕ ≃ ℤ := Equiv.ofBijective zig zig_bijective

@[simp] theorem zigE_apply (a : ℕ) : zigE a = zig a := rfl

theorem zig_zero : zig 0 = 0 := by simp [zig]

theorem zig_eq_zero {a : ℕ} : zig a = 0 ↔ a = 0 :=
  ⟨fun h => zig_bijective.1 (h.trans zig_zero.symm), fun h => h ▸ zig_zero⟩

/-- The positive part of `zig`. -/
def zp (a : ℕ) : ℕ := if a % 2 = 0 then a / 2 else 0

/-- The negative part of `zig`. -/
def zn (a : ℕ) : ℕ := if a % 2 = 0 then 0 else (a + 1) / 2

theorem zig_eq (a : ℕ) : zig a = (zp a : ℤ) - zn a := by
  unfold zig zp zn
  split_ifs <;> simp

theorem computable_zp : Computable zp := by
  have h := Primrec.ite (c := fun a : ℕ => a % 2 = 0)
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0))
    (Primrec.nat_div.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)
  exact h.to_comp

theorem computable_zn : Computable zn := by
  have h := Primrec.ite (c := fun a : ℕ => a % 2 = 0)
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0))
    (Primrec.const 0) (Primrec.nat_div.comp Primrec.succ (Primrec.const 2))
  exact h.to_comp

/-- The sum of zigzag-coded integers (and a natural number) is computable. -/
theorem computable_zigsum :
    Computable (fun x : ℕ × ℕ × ℕ => zigE.symm (zig x.1 + zig x.2.1 + x.2.2)) := by
  have hq : Computable₂ (fun (x : ℕ × ℕ × ℕ) (s : ℕ) =>
      decide (zp s + zn x.1 + zn x.2.1 = zp x.1 + zp x.2.1 + x.2.2 + zn s)) := by
    refine CompGroupsAux.computable_decide_eq ?_ ?_
    · exact c_add (c_add (computable_zp.comp Computable.snd)
        (computable_zn.comp (Computable.fst.comp Computable.fst)))
        (computable_zn.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)))
    · exact c_add (c_add (c_add (computable_zp.comp (Computable.fst.comp Computable.fst))
        (computable_zp.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))))
        (Computable.snd.comp (Computable.snd.comp Computable.fst)))
            (computable_zn.comp Computable.snd)
  obtain ⟨s, hs, hs'⟩ := CompGroupsAux.exists_computable_least hq (fun x => by
    obtain ⟨t, ht⟩ := zigE.surjective (zig x.1 + zig x.2.1 + x.2.2)
    refine ⟨t, ?_⟩
    simp only [decide_eq_true_eq]
    have : zig t = zig x.1 + zig x.2.1 + x.2.2 := ht
    rw [zig_eq, zig_eq, zig_eq] at this
    omega)
  refine hs.of_eq fun x => ?_
  have h1 := of_decide_eq_true (hs' x).1
  rw [Equiv.eq_symm_apply]
  show zig (s x) = _
  rw [zig_eq, zig_eq, zig_eq]
  omega




/-- An infinite `Primcodable` type has a computable bijection with `ℕ` with computable inverse. -/
theorem exists_computable_equiv_nat (W : Type*) [Primcodable W] [Inhabited W] [Infinite W] :
    ∃ en : ℕ ≃ W, Computable en ∧ Computable en.symm := by
  classical
  let dec : ℕ → W := fun n => (Encodable.decode (α := W) n).getD default
  have hdec : Computable dec :=
    Computable.option_getD Computable.decode (Computable.const _)
  let R : ℕ → Bool := fun n => decide (Encodable.encode (dec n) = n)
  have hR : Computable R :=
    CompGroupsAux.computable_decide_eq (Computable.encode.comp hdec) Computable.id
  have hRe : ∀ w : W, R (Encodable.encode w) = true := fun w => by simp [R, dec]
  have hinf : ∀ a, ∃ n, a ≤ n ∧ R n = true := by
    intro a
    by_contra hcon
    push Not at hcon
    have : Finite W := by
      refine Finite.of_injective (fun w : W => (⟨Encodable.encode w, ?_⟩ : Fin a)) ?_
      · by_contra hge
        push Not at hge
        have := hcon _ hge
        simp [hRe] at this
      · intro w w' h
        have := congrArg Fin.val h
        exact Encodable.encode_injective this
    exact not_finite W
  obtain ⟨r, idx, hr, hidx, hmono, hRr, hidx'⟩ := CompGroupsAux.exists_enum hR hinf
  have hrk : ∀ k, Encodable.encode (dec (r k)) = r k := fun k => by simpa [R] using hRr k
  have hl : ∀ k, idx (r k) = k := fun k => hmono.injective (hidx' _ (hRr k))
  refine ⟨⟨fun k => dec (r k), fun w => idx (Encodable.encode w), fun k => ?_, fun w => ?_⟩,
    hdec.comp hr, hidx.comp Computable.encode⟩
  · simp only [hrk, hl]
  · have := hidx' _ (hRe w)
    simp only [this]
    simp [dec]




theorem carry_aux {x y z : ℚ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1) (hz0 : 0 ≤ z)
    (hz1 : z < 1) {k : ℤ} (h : x + y - z = k) : (k : ℚ) = if 1 ≤ x + y then 1 else 0 := by
  have h1 : (-1 : ℚ) < k := by linarith
  have h2 : (k : ℚ) < 2 := by linarith
  have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
  have h2' : k < 2 := by exact_mod_cast h2
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl
  · have : ¬ (1 ≤ x + y) := by push_cast at h; linarith
    simp [this]
  · have : 1 ≤ x + y := by push_cast at h; linarith
    simp [this]

theorem one_le_iff {a a' d d' : ℕ} (hd : 0 < d) (hd' : 0 < d') :
    (1 : ℚ) ≤ (a : ℚ) / d + (a' : ℚ) / d' ↔ d * d' ≤ d' * a + d * a' := by
  have hd1 : (0 : ℚ) < d := by exact_mod_cast hd
  have hd2 : (0 : ℚ) < d' := by exact_mod_cast hd'
  rw [div_add_div _ _ hd1.ne' hd2.ne', le_div_iff₀ (by positivity)]
  norm_cast
  constructor <;> intro h <;> linarith

variable {P : Type u} [AddCommGroup P] {r : ℕ} {χ : P →+ (Fin r → QZ)} {eP : ℕ ≃ P}
  {num : ℕ → Fin r → ℕ} {den : ℕ → ℕ}

theorem carry_spec (hspec : ∀ n, 0 < den n ∧ (∀ i, num n i < den n) ∧
      χ (eP n) = modZ r (fun i => (num n i : ℚ) / den n)) (c c' : ℕ) (i : Fin r) :
    (num c i : ℚ) / den c + (num c' i : ℚ) / den c' - (num (addTable eP c c') i : ℚ) /
    den (addTable eP c c') =
      ((if den c * den c' ≤ den c' * num c i + den c * num c' i then 1 else 0 : ℕ) : ℚ) := by
  obtain ⟨hN, hlt, hχ⟩ := hspec c
  obtain ⟨hN', hlt', hχ'⟩ := hspec c'
  obtain ⟨hN'', hlt'', hχ''⟩ := hspec (addTable eP c c')
  have hmod : modZ r (fun j => (num c j : ℚ) / den c + (num c' j : ℚ) / den c' -
      (num (addTable eP c c') j : ℚ) / den (addTable eP c c')) = 0 := by
    have : (fun j => (num c j : ℚ) / den c + (num c' j : ℚ) / den c' -
      (num (addTable eP c c') j : ℚ) / den (addTable eP c c')) =
      (fun j => (num c j : ℚ) / den c) + (fun j => (num c' j : ℚ) / den c') -
        (fun j => (num (addTable eP c c') j : ℚ) / den (addTable eP c c')) := rfl
    rw [this, map_sub, map_add, ← hχ, ← hχ', ← hχ'', addTable_spec, map_add, sub_self]
  obtain ⟨k, hk⟩ := (modZ_eq_zero_iff _).1 hmod i
  have bnd : ∀ (n : ℕ), 0 ≤ (num n i : ℚ) / den n ∧ (num n i : ℚ) / den n < 1 := by
    intro n
    obtain ⟨hn, hl, -⟩ := hspec n
    have hn' : (0 : ℚ) < den n := by exact_mod_cast hn
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one hn']
    exact_mod_cast hl i
  have := carry_aux (bnd c).1 (bnd c).2 (bnd c').1 (bnd c').2 (bnd _).1 (bnd _).2 hk
  rw [hk, this]
  have hiff := one_le_iff (a := num c i) (a' := num c' i) hN hN'
  by_cases hc : den c * den c' ≤ den c' * num c i + den c * num c' i
  · simp [hc, hiff.2 hc]
  · have : ¬ ((1 : ℚ) ≤ (num c i : ℚ) / den c + (num c' i : ℚ) / den c') := fun h => hc (hiff.1 h)
    simp [hc, this]


section PullbackAuxWrap

section PullbackAux

variable {P : Type u} [AddCommGroup P] {r : ℕ} {χ : P →+ (Fin r → QZ)} {eP : ℕ ≃ P}
  {num : ℕ → Fin r → ℕ} {den : ℕ → ℕ}

/-- The carry of the sum of two representatives. -/
def carry (num : ℕ → Fin r → ℕ) (den : ℕ → ℕ) (c c' : ℕ) (i : Fin r) : ℕ :=
  if den c * den c' ≤ den c' * num c i + den c * num c' i then 1 else 0

/-- The sum in the coordinates `(c, u)` of the pullback. -/
noncomputable def addW (eP : ℕ ≃ P) (num : ℕ → Fin r → ℕ) (den : ℕ → ℕ) (w w' : ℕ × (Fin r → ℕ)) :
    ℕ × (Fin r → ℕ) :=
  (addTable eP w.1 w'.1, fun i => zigE.symm (zig (w.2 i) + zig (w'.2 i) + carry num den w.1 w'.1 i))

theorem mem_pullback_pbMap (hspec : ∀ n, 0 < den n ∧ (∀ i, num n i < den n) ∧
      χ (eP n) = modZ r (fun i => (num n i : ℚ) / den n)) (w : ℕ × (Fin r → ℕ)) :
    (eP w.1, fun i => (num w.1 i : ℚ) / den w.1 + (zig (w.2 i) : ℚ)) ∈ pullback χ := by
  rw [mem_pullback]
  simp only
  rw [(hspec w.1).2.2]
  refine modZ_eq_of_int fun i => ⟨-zig (w.2 i), ?_⟩
  push_cast; ring

/-- The map `(c, u) ↦ (x_c, rep c + zig u)` onto the pullback. -/
def pbMap (hspec : ∀ n, 0 < den n ∧ (∀ i, num n i < den n) ∧
      χ (eP n) = modZ r (fun i => (num n i : ℚ) / den n)) (w : ℕ × (Fin r → ℕ)) : pullback χ :=
  ⟨_, mem_pullback_pbMap hspec w⟩

theorem pbMap_bijective (hspec : ∀ n, 0 < den n ∧ (∀ i, num n i < den n) ∧
      χ (eP n) = modZ r (fun i => (num n i : ℚ) / den n)) : Function.Bijective (pbMap hspec) := by
  constructor
  · intro w w' h
    have h1 := congrArg (fun y : pullback χ => (y : P × (Fin r → ℚ)).1) h
    have h2 := congrArg (fun y : pullback χ => (y : P × (Fin r → ℚ)).2) h
    simp only [pbMap] at h1 h2
    have hc : w.1 = w'.1 := eP.injective h1
    refine Prod.ext hc (funext fun i => ?_)
    have := congrFun h2 i
    simp only [hc, add_right_inj, Int.cast_inj] at this
    exact zig_bijective.1 this
  · rintro ⟨⟨x, v⟩, hxv⟩
    rw [mem_pullback] at hxv
    simp only at hxv
    obtain ⟨c, rfl⟩ := eP.surjective x
    have hmod : modZ r (v - fun i => (num c i : ℚ) / den c) = 0 := by
      rw [map_sub, ← hxv, ← (hspec c).2.2, sub_self]
    obtain ⟨m, hm⟩ := PairsAux.exists_int_of_modZ_eq_zero hmod
    refine ⟨(c, fun i => zigE.symm (m i)), ?_⟩
    apply Subtype.ext
    refine Prod.ext rfl ?_
    funext i
    have := congrFun hm i
    simp only [Pi.sub_apply] at this
    have hz : zig (zigE.symm (m i)) = m i := zigE.apply_symm_apply (m i)
    show (num c i : ℚ) / den c + (zig (zigE.symm (m i)) : ℚ) = v i
    rw [hz]
    linarith

theorem pbMap_add (hspec : ∀ n, 0 < den n ∧ (∀ i, num n i < den n) ∧
      χ (eP n) = modZ r (fun i => (num n i : ℚ) / den n)) (w w' : ℕ × (Fin r → ℕ)) :
    pbMap hspec (addW eP num den w w') = pbMap hspec w + pbMap hspec w' := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · show eP (addTable eP w.1 w'.1) = eP w.1 + eP w'.1
    exact addTable_spec eP _ _
  · funext i
    have hc := carry_spec hspec w.1 w'.1 i
    have hz : zig (zigE.symm (zig (w.2 i) + zig (w'.2 i) + (carry num den w.1 w'.1 i : ℤ))) =
        zig (w.2 i) + zig (w'.2 i) + (carry num den w.1 w'.1 i : ℤ) := zigE.apply_symm_apply _
    show (num (addTable eP w.1 w'.1) i : ℚ) / den (addTable eP w.1 w'.1) +
        (zig (zigE.symm (zig (w.2 i) + zig (w'.2 i) + (carry num den w.1 w'.1 i : ℤ))) : ℚ) =
      ((num w.1 i : ℚ) / den w.1 + (zig (w.2 i) : ℚ)) +
          ((num w'.1 i : ℚ) / den w'.1 + (zig (w'.2 i) : ℚ))
    rw [hz]
    unfold carry
    push_cast at hc ⊢
    linarith

theorem pbMap_snd_eq_zero_iff (hspec : ∀ n, 0 < den n ∧ (∀ i, num n i < den n) ∧
      χ (eP n) = modZ r (fun i => (num n i : ℚ) / den n)) (w : ℕ × (Fin r → ℕ)) :
    ((pbMap hspec w : pullback χ) : P × (Fin r → ℚ)).2 = 0 ↔ num w.1 = 0 ∧ w.2 = 0 := by
  constructor
  · intro h
    have h1 : modZ r (fun i => (num w.1 i : ℚ) / den w.1) = 0 := by
      rw [modZ_eq_zero_iff]
      intro i
      have := congrFun h i
      simp only [pbMap, Pi.zero_apply] at this
      exact ⟨-zig (w.2 i), by push_cast; linarith⟩
    have hn := (modZ_rep_eq_zero_iff (hspec w.1).1 (hspec w.1).2.1).1 h1
    refine ⟨hn, funext fun i => ?_⟩
    have := congrFun h i
    simp only [pbMap, Pi.zero_apply, hn, Pi.zero_apply, Nat.cast_zero, zero_div, zero_add,
        Int.cast_eq_zero] at this
    exact zig_eq_zero.1 this
  · rintro ⟨h1, h2⟩
    funext i
    simp [pbMap, h1, h2, zig_zero]

end PullbackAux

end PullbackAuxWrap

end DiagCompAux

section Pairs

/-- A computable copy of the pair `(P, χ)`: `eP` is a computable copy of `P`, and `χ` has computable
representatives:
`χ (eP n) = num n / den n + ℤ^r` with `0 ≤ num n i < den n`. -/
def IsComputablePair {P : Type u} [AddCommGroup P] {r : ℕ} (χ : P →+ (Fin r → QZ)) (eP : ℕ ≃ P) :
    Prop :=
  IsComputableCopy eP ∧ ∃ (num : ℕ → Fin r → ℕ) (den : ℕ → ℕ), Computable num ∧ Computable den ∧
    ∀ n, 0 < den n ∧ (∀ i, num n i < den n) ∧ χ (eP n) = modZ r (fun i => (num n i : ℚ) / den n)

variable {G : Type u} [AddCommGroup G] {r : ℕ} {b : Fin r → G}

/-- `lem:pullback` (c): the pair of `(G, b̄)` is computable (when `P = G/F` is infinite, so that it
has a copy with domain `ℕ`), with computable quotient map `g ↦ g + F` and a computable section. -/
theorem exists_isComputablePair {e : ℕ ≃ G} (he : IsComputableCopy e) (hb : IsRationalBasis b)
    (hinf : Infinite (G ⧸ basisSpan b)) :
    ∃ eP : ℕ ≃ G ⧸ basisSpan b, IsComputablePair (pairChar hb) eP ∧
      Computable (fun n => eP.symm (e n : G ⧸ basisSpan b)) ∧
      ∃ s : ℕ → ℕ, Computable s ∧ ∀ k, ((e (s k) : G) : G ⧸ basisSpan b) = eP k := by
  classical
  obtain ⟨eP, heP, hQ, s, hs, hsk⟩ :=
    exists_computable_quotient he (computablePred_mem_basisSpan he hb) hinf
  obtain ⟨pos, neg, den, hpos, hneg, hden, hspec⟩ := exists_computable_coord he hb
  have hden' : Computable fun k => den (s k) := hden.comp hs
  refine ⟨eP, ⟨heP, fun k i => (pos (s k) i + (den (s k) - neg (s k) i % den (s k))) % den (s k),
    fun k => den (s k), ?_, hden', fun k => ⟨(hspec _).1, fun i => Nat.mod_lt _ (hspec _).1, ?_⟩⟩,
        hQ, s, hs, hsk⟩
  · refine CompGroupsAux.computable_fin_curry fun i => ?_
    have h1 : Computable fun k => pos (s k) i := CompGroupsAux.computable_fin_apply (hpos.comp hs) i
    have h2 : Computable fun k => neg (s k) i := CompGroupsAux.computable_fin_apply (hneg.comp hs) i
    exact DiagCompAux.c_mod
        (DiagCompAux.c_add h1 (DiagCompAux.c_sub hden' (DiagCompAux.c_mod h2 hden'))) hden'
  · rw [← hsk, pairChar_mk, (hspec (s k)).2]
    refine DiagCompAux.modZ_eq_of_int fun i => ?_
    exact DiagCompAux.int_rep (hspec (s k)).1 _ _

/-- The torsion lift `z ↦ z̃` (`lem:pullback` (a)) is computable, for any copy of `P` in which the
quotient map is computable. -/
theorem exists_computable_torsionLift {e : ℕ ≃ G} (he : IsComputableCopy e) (hb : IsRationalBasis b)
    {eP : ℕ ≃ G ⧸ basisSpan b} (hmk : Computable (fun n => eP.symm (e n : G ⧸ basisSpan b))) :
    ∃ tl : ℕ → ℕ, Computable tl ∧ ∀ z : (pairChar hb).ker, tl (eP.symm z) =
    e.symm (torsionLift hb z) := by
  classical
  obtain ⟨pos, neg, den, hpos, hneg, hden, hspec⟩ := exists_computable_coord he hb
  have hP : Computable₂ (fun (k n : ℕ) => decide (eP.symm (e n : G ⧸ basisSpan b) = k)) :=
    CompGroupsAux.computable_decide_eq (hmk.comp Computable.snd) Computable.fst
  obtain ⟨s, hs, hs'⟩ := CompGroupsAux.exists_computable_least hP (fun k => by
    obtain ⟨g, hg⟩ := QuotientAddGroup.mk_surjective (eP k)
    refine ⟨e.symm g, ?_⟩
    simp [hg])
  have hposs : Computable (fun k => fun i => pos (s k) i / den (s k) ) := by
    refine CompGroupsAux.computable_fin_curry fun i => ?_
    exact DiagCompAux.c_div (CompGroupsAux.computable_fin_apply (hpos.comp hs) i) (hden.comp hs)
  have hnegs : Computable (fun k => fun i => neg (s k) i / den (s k) ) := by
    refine CompGroupsAux.computable_fin_curry fun i => ?_
    exact DiagCompAux.c_div (CompGroupsAux.computable_fin_apply (hneg.comp hs) i) (hden.comp hs)
  have hu := (computable_sum_nsmul he b).comp hnegs
  have hw := (computable_sum_nsmul he b).comp hposs
  have htl : Computable
      (fun k => e.symm (e (addTable e (s k) (e.symm (∑ i, (neg (s k) i / den (s k)) • b i))) -
      e (e.symm (∑ i, (pos (s k) i / den (s k)) • b i)))) :=
    (computable_sub he).comp (he.comp hs hu) hw
  refine ⟨_, htl, fun z => ?_⟩
  have hk := of_decide_eq_true (hs' (eP.symm z)).1
  set n := s (eP.symm z) with hn
  have hzn : ((e n : G) : G ⧸ basisSpan b) = (z : G ⧸ basisSpan b) := by
    have := congrArg eP hk
    simpa using this
  -- the coordinates of `e n` are integers
  have hker : modZ r (coord hb (e n)) = 0 := by
    rw [← pairChar_mk, hzn]; exact z.2
  obtain ⟨m, hm⟩ := PairsAux.exists_int_of_modZ_eq_zero hker
  have hmi : ∀ i, m i = ((pos n i / den n : ℕ) : ℤ) - ((neg n i / den n : ℕ) : ℤ) := by
    intro i
    have h1 := congrFun hm i
    rw [(hspec n).2] at h1
    have hN' : (den n : ℚ) ≠ 0 := by exact_mod_cast (hspec n).1.ne'
    field_simp at h1
    exact DiagCompAux.eq_div_sub_div (hspec n).1 (by exact_mod_cast h1)
  set t : G := e n - ∑ i, (pos n i / den n) • b i + ∑ i, (neg n i / den n) • b i with ht
  have hsum : ∑ i, m i • b i = ∑ i, (pos n i / den n) • b i - ∑ i, (neg n i / den n) • b i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hmi i, sub_smul, natCast_zsmul, natCast_zsmul]
  have htt : t = e n - ∑ i, m i • b i := by rw [hsum, ht]; abel
  have htor : t ∈ torsion G := by
    rw [← coord_eq_zero_iff hb, htt, map_sub, DiagCompAux.coord_sum_basis hb, hm]
    simp
  have hF : (∑ i, m i • b i) ∈ basisSpan b :=
    AddSubgroup.sum_mem _ fun i _ =>
        AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _
  have htz : (t : G ⧸ basisSpan b) = z := by
    rw [htt, QuotientAddGroup.mk_sub, (QuotientAddGroup.eq_zero_iff _).2 hF, sub_zero, hzn]
  have := torsionLift_unique hb z htor htz
  rw [← this]
  simp only [addTable, Equiv.apply_symm_apply, ht]
  congr 1
  abel

variable {P : Type u} [AddCommGroup P] {χ : P →+ (Fin r → QZ)} {eP : ℕ ≃ P}

/-- In a computable pair, `ker χ ∩ P[m]` is decidable (for `m = p` this is the set `K[p]` of
§4.3). -/
theorem computablePred_mem_ker_inf_torsionBy (hP : IsComputablePair χ eP) (m : ℕ) :
    ComputablePred (fun n => eP n ∈ χ.ker ⊓ torsionBy P m) := by
  classical
  obtain ⟨hcopy, num, den, hnum, hden, hspec⟩ := hP
  have h1 : Computable (fun n => decide (num n = 0)) :=
    CompGroupsAux.computable_decide_eq hnum (Computable.const 0)
  have h2 : Computable (fun n => decide (eP.symm (m • eP n) = eP.symm 0)) :=
    CompGroupsAux.computable_decide_eq ((computable_nsmul hcopy).comp (Computable.const m)
        Computable.id)
      (Computable.const _)
  have h3 := (Primrec.and.to_comp : Computable₂ and).comp h1 h2
  refine Computable.computablePred (h3.of_eq fun n => ?_)
  obtain ⟨hN, hlt, hχ⟩ := hspec n
  rw [← Bool.decide_and]
  refine decide_eq_decide.2 ?_
  rw [AddSubgroup.mem_inf, AddMonoidHom.mem_ker, mem_torsionBy, hχ,
      DiagCompAux.modZ_rep_eq_zero_iff hN hlt]
  simp

/-- `lem:pullback` (c): the pullback of a computable pair is a computable group; in its copy the
first coordinate is computable and "the second coordinate is `0`" is decidable. -/
theorem exists_computable_pullback (hP : IsComputablePair χ eP) :
    ∃ eB : ℕ ≃ pullback χ, IsComputableCopy eB ∧
      Computable (fun n => eP.symm ((eB n : P × (Fin r → ℚ)).1)) ∧
      ComputablePred (fun n => (eB n : P × (Fin r → ℚ)).2 = 0) := by
  classical
  obtain ⟨heP, num, den, hnum, hden, hspec⟩ := hP
  obtain ⟨en, hen, hens⟩ := DiagCompAux.exists_computable_equiv_nat (ℕ × (Fin r → ℕ))
  let Φ : (ℕ × (Fin r → ℕ)) ≃ pullback χ :=
    Equiv.ofBijective (DiagCompAux.pbMap hspec) (DiagCompAux.pbMap_bijective hspec)
  have hΦ : ∀ w, Φ w = DiagCompAux.pbMap hspec w := fun w => rfl
  refine ⟨en.trans Φ, ?_, ?_, ?_⟩
  · -- addition
    have hadd : ∀ w w', Φ.symm (Φ w + Φ w') = DiagCompAux.addW eP num den w w' := by
      intro w w'
      rw [Equiv.symm_apply_eq, hΦ, hΦ, hΦ, DiagCompAux.pbMap_add]
    have hcarry : ∀ i : Fin r,
        Computable (fun x : ℕ × ℕ => DiagCompAux.carry num den (en x.1).1 (en x.2).1 i) := by
      intro i
      have hc1 : Computable fun x : ℕ × ℕ => (en x.1).1 :=
          Computable.fst.comp (hen.comp Computable.fst)
      have hc2 : Computable fun x : ℕ × ℕ => (en x.2).1 :=
          Computable.fst.comp (hen.comp Computable.snd)
      have hd1 := hden.comp hc1
      have hd2 := hden.comp hc2
      have hn1 : Computable fun x : ℕ × ℕ => num (en x.1).1 i :=
        CompGroupsAux.computable_fin_apply (hnum.comp hc1) i
      have hn2 : Computable fun x : ℕ × ℕ => num (en x.2).1 i :=
        CompGroupsAux.computable_fin_apply (hnum.comp hc2) i
      have := Computable.cond (DiagCompAux.c_le (DiagCompAux.c_mul hd1 hd2)
        (DiagCompAux.c_add (DiagCompAux.c_mul hd2 hn1) (DiagCompAux.c_mul hd1 hn2)))
        (Computable.const 1) (Computable.const 0)
      refine this.of_eq fun x => ?_
      simp only [DiagCompAux.carry]
      split_ifs <;> simp_all
    have hA : Computable (fun x : ℕ × ℕ => addTable eP (en x.1).1 (en x.2).1) :=
      heP.comp (Computable.fst.comp (hen.comp Computable.fst))
          (Computable.fst.comp (hen.comp Computable.snd))
    have hB : Computable (fun x : ℕ × ℕ => fun i : Fin r => DiagCompAux.zigE.symm
        (DiagCompAux.zig ((en x.1).2 i) + DiagCompAux.zig ((en x.2).2 i) +
          DiagCompAux.carry num den (en x.1).1 (en x.2).1 i)) := by
      refine CompGroupsAux.computable_fin_curry fun i => ?_
      have h1 : Computable fun x : ℕ × ℕ => (en x.1).2 i :=
        CompGroupsAux.computable_fin_apply (Computable.snd.comp (hen.comp Computable.fst)) i
      have h2 : Computable fun x : ℕ × ℕ => (en x.2).2 i :=
        CompGroupsAux.computable_fin_apply (Computable.snd.comp (hen.comp Computable.snd)) i
      have h3 : Computable fun x : ℕ × ℕ => DiagCompAux.carry num den (en x.1).1 (en x.2).1 i :=
          hcarry i
      have h4 := DiagCompAux.computable_zigsum.comp (h1.pair (h2.pair h3))
      exact h4
    have hW : Computable (fun x : ℕ × ℕ => DiagCompAux.addW eP num den (en x.1) (en x.2)) :=
      (hA.pair hB).of_eq fun x => rfl
    have := hens.comp hW
    refine this.of_eq fun x => ?_
    show en.symm (DiagCompAux.addW eP num den (en x.1) (en x.2)) =
        (en.trans Φ).symm ((en.trans Φ) x.1 + (en.trans Φ) x.2)
    rw [Equiv.symm_trans_apply, Equiv.trans_apply, Equiv.trans_apply, hadd]
  · have := Computable.fst.comp hen
    refine this.of_eq fun n => ?_
    show (en n).1 = eP.symm (eP (en n).1)
    simp
  · refine Computable.computablePred ?_
    have h1 : Computable (fun n => decide (num (en n).1 = 0)) :=
      CompGroupsAux.computable_decide_eq (hnum.comp (Computable.fst.comp hen)) (Computable.const 0)
    have h2 : Computable (fun n => decide ((en n).2 = 0)) :=
      CompGroupsAux.computable_decide_eq (Computable.snd.comp hen) (Computable.const 0)
    refine ((Primrec.and.to_comp : Computable₂ and).comp h1 h2).of_eq fun n => ?_
    rw [← Bool.decide_and]
    refine decide_eq_decide.2 ?_
    exact (DiagCompAux.pbMap_snd_eq_zero_iff hspec (en n)).symm

end Pairs

section Diag

variable {C G : Type u} [AddCommGroup C] [AddCommGroup G]

/-- `lem:witness`, computability: `W[m] = g⁻¹(H) ∩ G[m]`, `H = ⋃ₖ ker fᵏ`, is c.e. when `f` and `g`
are computable (from the copy `eC` to itself, and from `eG` to `eC`) and `eG` is a computable
copy. -/
theorem rePred_mem_comap_iterKer_inf {eC : ℕ ≃ C} {eG : ℕ ≃ G} (heG : IsComputableCopy eG)
    (f : C →+ C) (g : G →+ C) (hf : Computable (fun n => eC.symm (f (eC n))))
    (hg : Computable (fun n => eC.symm (g (eG n)))) (m : ℕ) :
    REPred (fun n => eG n ∈ (iterKer f).comap g ⊓ torsionBy G m) := by
  classical
  have hit : Computable (fun x : ℕ × ℕ => Nat.rec (motive := fun _ => ℕ) (eC.symm (g (eG x.1)))
      (fun _ y => eC.symm (f (eC y))) x.2) :=
    Computable.nat_rec (f := fun x : ℕ × ℕ => x.2) (g := fun x : ℕ × ℕ => eC.symm (g (eG x.1)))
      (h := fun (_ : ℕ × ℕ) (y : ℕ × ℕ) => eC.symm (f (eC y.2))) Computable.snd
          (hg.comp Computable.fst)
      (hf.comp (Computable.snd.comp Computable.snd))
  have hm : Computable (fun n => decide (eG.symm (m • eG n) = eG.symm 0)) :=
    CompGroupsAux.computable_decide_eq ((computable_nsmul heG).comp (Computable.const m)
        Computable.id)
      (Computable.const _)
  have hq :
      Computable₂ (fun (n k : ℕ) => decide (Nat.rec (motive := fun _ => ℕ) (eC.symm (g (eG n)))
      (fun _ y => eC.symm (f (eC y))) k =
          eC.symm 0) && decide (eG.symm (m • eG n) = eG.symm 0)) := by
    refine (Primrec.and.to_comp : Computable₂ and).comp ?_ (hm.comp Computable.fst)
    exact CompGroupsAux.computable_decide_eq hit (Computable.const _)
  refine (DiagCompAux.rePred_exists hq).of_eq fun n => ?_
  have key : ∀ k, Nat.rec (motive := fun _ => ℕ) (eC.symm (g (eG n)))
      (fun _ y => eC.symm (f (eC y))) k =
      eC.symm (f^[k] (g (eG n))) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      show eC.symm
          (f
          (eC (Nat.rec (motive := fun _ => ℕ) (eC.symm (g (eG n))) (fun _ y => eC.symm (f (eC y)))
          k))) = _
      rw [ih, Equiv.apply_symm_apply, Function.iterate_succ_apply']
  simp only [key, Bool.and_eq_true, decide_eq_true_eq, EmbeddingLike.apply_eq_iff_eq,
      AddSubgroup.mem_inf,
    AddSubgroup.mem_comap, mem_iterKer, mem_torsionBy]
  constructor
  · rintro ⟨k, h1, h2⟩; exact ⟨⟨k, h1⟩, h2⟩
  · rintro ⟨⟨k, h1⟩, h2⟩; exact ⟨k, h1, h2⟩

/-- `lem:cert` (a), computability: whether `λ(z) = 0` is decidable on `C[p]`, for `f` computable,
onto, with finite kernel inside `U = p^α T_p(C)`. -/
theorem exists_computable_certZero {p : ℕ} [Fact p.Prime] {α : Ordinal.{u}} {f : C →+ C}
    {eC : ℕ ≃ C} (heC : IsComputableCopy eC) (hf : Function.Surjective f)
    (hLU : f.ker ≤ pAlphaTorsion C p α) (hfin : (f.ker : Set C).Finite)
    (hfc : Computable (fun n => eC.symm (f (eC n)))) : ∃ c : ℕ → Bool, Computable c ∧
    ∀ z : torsionBy C p, (c (eC.symm z) = true ↔ certMap hf hLU z = 0) := by
  classical
  -- the finite set `L ∩ pU` of codes
  have hS : {n | eC n ∈ f.ker ∧ eC n ∈ pMul p (pAlphaTorsion C p α)}.Finite :=
    (hfin.preimage eC.injective.injOn).subset fun n hn => hn.1
  let lst : List ℕ := hS.toFinset.toList
  have hP : Computable₂ (fun (k m : ℕ) => decide (eC.symm (f (eC m)) = k)) :=
    CompGroupsAux.computable_decide_eq (hfc.comp Computable.snd) Computable.fst
  obtain ⟨s, hs, hs'⟩ := CompGroupsAux.exists_computable_least hP (fun k => by
    obtain ⟨y, hy⟩ := hf (eC k)
    exact ⟨eC.symm y, by simp [hy]⟩)
  have hcode : Computable (fun k => eC.symm (p • eC (s k))) :=
    (computable_nsmul heC).comp (Computable.const p) hs
  refine ⟨fun k => decide (eC.symm (p • eC (s k)) ∈ lst), ?_, fun z => ?_⟩
  · exact (CompGroupsAux.computable_mem_list lst).decide.comp hcode
  · have hk := of_decide_eq_true (hs' (eC.symm z)).1
    set y := eC (s (eC.symm z)) with hy
    have hfy : f y = z := by
      have := congrArg eC hk
      simpa [hy] using this
    have hpy : p • y ∈ f.ker := by
      rw [AddMonoidHom.mem_ker, map_nsmul, hfy]
      exact mem_torsionBy.1 z.2
    rw [certMap_spec hf hLU z y hfy hpy, decide_eq_true_iff, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf]
    simp only [lst, Finset.mem_toList, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        Equiv.apply_symm_apply, ← hy]
    exact and_iff_right hpy

end Diag

end AbelianCC
