import AbelianCC.Foundations.BackForth
import AbelianCC.Foundations.Arithmetical

/-!
# Effective back-and-forth along a relation decidable in an oracle

Used for Theorem `thm:bounded` (§8 of the paper). General foundations: this file imports only
`Foundations/` and says nothing about abelian groups.

`prop:bfcat` (`bfcat`, `BackForth.lean`) builds an isomorphism between two copies of a structure by
a back-and-forth along the relation `∼_γ`, with an oracle that decides `∼_γ` between tuples of the
two copies. The construction works for any relation `I` between finite tuples of codes of the two
copies (lists of numbers) that
* is decidable in the oracle `Y`,
* holds of the empty tuples,
* has the forth and back properties for one new element: if `I L M`, then every `j` has some `y`
  with `I (L ++ [j]) (M ++ [y])`, and every `j` has some `x` with `I (L ++ [x]) (M ++ [j])`,
* and implies that `L` (in the copy `e₀`) and `M` (in the copy `e`) satisfy the same atomic formulas
  (`AtomEq`).
Then some isomorphism from the copy `e₀` onto the copy `e` (a map `e.symm ∘ σ ∘ e₀` with `σ` an
automorphism) is computable in `Y`. This is the standard effective back-and-forth argument;
`thm:bounded` uses it with a relation decidable in `D(B)''`.

The copies `e₀` and `e` are arbitrary here (no computability is assumed of them): everything the
construction needs from them is in `I` and its decidability.

## Proof hints

The proof of `bfcat` after the definition of its `Itest` is this argument for `I = ∼_γ`; adapt it.
From `hI` take `f : List ℕ × List ℕ → Bool` computable in `Y` deciding `I`, and let
`Itest k = f (tupFst k, tupSnd k)` (`tupFst_pair`, `tupSnd_pair`); `totIn_of_computableIn_bool`
turns `ComputableIn {chi Y}` into the `TotIn` form that `BFAux.chain_exists` takes.
`BFAux.chain_exists` builds the chains `lx`, `my` (computable in `Y`, exhausting `ℕ`, with `I` at
every stage), `BFAux.exists_aut_of_chain` the automorphism from `hat`, and the stage at which a code
is added on the left is found by `BFAux.totIn_search`, as in `bfcat`.
-/

namespace Foundations

open Nat.Partrec CETheory KPComplete

universe u

variable {A : Type u}

/-- **Effective back-and-forth.** Let `e₀`, `e` be copies of the structure `(A, S)` and `I` a
relation between finite tuples of codes of the two copies such that `I` is decidable in `Y`, holds
of the empty tuples, has the forth and back properties for one new element, and implies that the two
tuples satisfy the same atomic formulas. Then some isomorphism from the copy `e₀` onto the copy `e`
(`e.symm ∘ σ ∘ e₀`, `σ` an automorphism of `(A, S)`) is computable in `Y`. -/
theorem exists_isAut_computableIn_of_bf (S : RelStr A) (e₀ e : ℕ ≃ A) (Y : ℕ → Bool)
    (I : List ℕ → List ℕ → Prop) (hI : DecIn Y (fun x : List ℕ × List ℕ => I x.1 x.2))
    (hI0 : I [] []) (hforth : ∀ L M, I L M → ∀ j, ∃ y, I (L ++ [j]) (M ++ [y]))
    (hback : ∀ L M, I L M → ∀ j, ∃ x, I (L ++ [x]) (M ++ [j]))
    (hat : ∀ L M, I L M → AtomEq S S (L.map e₀) (M.map e)) :
    ∃ σ : A ≃ A, IsAut S σ ∧ ComputableIn {chi Y} (fun n => e.symm (σ (e₀ n))) := by
  classical
  have hg : Computable (fun k : ℕ => (tupFst k, tupSnd k)) :=
    (Primrec.pair BFAux.primrec_tupFst BFAux.primrec_tupSnd).to_comp
  obtain ⟨f, hf, hfI⟩ := DecIn.comp hg hI
  let Itest : ℕ → Bool := fun k => f k
  have hItest : ∀ k, Itest k = true ↔ I (tupFst k) (tupSnd k) := hfI
  have hIT : TotIn {chi Y} (fun k => bitNat (Itest k)) := BFAux.totIn_of_computableIn_bool hf
  have hI0' : Itest (Nat.pair (Encodable.encode ([] : List ℕ)) (Encodable.encode ([] : List ℕ))) =
      true := by
    rw [hItest, tupFst_pair, tupSnd_pair]
    exact hI0
  have hforth' : ∀ L M : List ℕ, Itest (Nat.pair (Encodable.encode L) (Encodable.encode M)) = true →
      (∀ j, ∃ y, Itest (Nat.pair (Encodable.encode (L ++ [j])) (Encodable.encode (M ++ [y]))) =
          true) ∧
      ∀ j, ∃ x, Itest (Nat.pair (Encodable.encode (L ++ [x])) (Encodable.encode (M ++ [j]))) =
          true := by
    intro L M hLM
    rw [hItest, tupFst_pair, tupSnd_pair] at hLM
    refine ⟨fun j => ?_, fun j => ?_⟩
    · obtain ⟨y, hy⟩ := hforth L M hLM j
      exact ⟨y, by rw [hItest, tupFst_pair, tupSnd_pair]; exact hy⟩
    · obtain ⟨x, hx⟩ := hback L M hLM j
      exact ⟨x, by rw [hItest, tupFst_pair, tupSnd_pair]; exact hx⟩
  obtain ⟨lx, my, hlxT, hmyT, hl, hr, hatC⟩ := BFAux.chain_exists Itest hIT hI0' hforth'
  have hat' : ∀ s, AtomEq S S ((List.range s).map (fun r => e₀ (lx r)))
      ((List.range s).map (fun r => e (my r))) := by
    intro s
    have := hat _ _ ((hItest _).1 (hatC s))
    rw [tupFst_pair, tupSnd_pair, List.map_map, List.map_map] at this
    exact this
  obtain ⟨g, hg', σ, hσ, hσf⟩ := BFAux.exists_aut_of_chain S e₀ e lx my hat' hl hr
  have hq : TotIn {chi Y}
      (fun u => if (fun x s => decide (lx s = x)) (Nat.unpair u).1
          (Nat.unpair u).2 then 0 else 1) := by
    have hd : Computable (fun p : ℕ => if (Nat.unpair p).1 = (Nat.unpair p).2 then 0 else 1) :=
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair)
        (Primrec.snd.comp Primrec.unpair)) (Primrec.const 0) (Primrec.const 1)).to_comp
    have h1 : TotIn {chi Y} (fun z => (Nat.unpair z).2) :=
      computable_totIn (Primrec.snd.comp Primrec.unpair).to_comp
    have h2 : TotIn {chi Y} (fun z => (Nat.unpair z).1) :=
      computable_totIn (Primrec.fst.comp Primrec.unpair).to_comp
    have := totIn_comp (computable_totIn hd) (totIn_pair (totIn_comp hlxT h1) h2)
    refine Nat.RecursiveIn.of_eq this fun u => ?_
    simp only [Nat.unpair_pair]
    by_cases h : lx (Nat.unpair u).2 = (Nat.unpair u).1 <;> simp [h]
  obtain ⟨sf, hsfT, hsf⟩ := BFAux.totIn_search (q := fun x s => decide (lx s = x)) hq
    (fun x => (hl x).imp fun s hs => by simp [hs])
  have hgx : ∀ x, g x = my (sf x) := by
    intro x
    have hx : lx (sf x) = x := by simpa using hsf x
    rw [← hg' (sf x), hx]
  have hgT : TotIn {chi Y} g := by
    have := totIn_comp hmyT hsfT
    exact Nat.RecursiveIn.of_eq this fun x => by rw [hgx]
  refine ⟨σ, hσ, ?_⟩
  have hres : TotIn {chi Y} (fun n => e.symm (σ (e₀ n))) := by
    refine Nat.RecursiveIn.of_eq hgT fun n => ?_
    simp only [hσf]
  exact RecursiveIn.iff_nat.mpr hres

end Foundations
