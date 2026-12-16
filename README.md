# Computable abelian groups: a Lean formalisation

This repository contains a formalisation in [Lean 4](https://lean-lang.org) and
[Mathlib](https://github.com/leanprover-community/mathlib4) of the main results of

> Alexander G. Melnikov, *Categoricity and non-universality of computable abelian groups*, 2026.
> arXiv: to be added.

Every proof is checked by Lean's kernel. The results that the paper quotes from the literature are
explicit hypotheses of the formal theorems (never axioms), and apart from them the proofs use only
Lean's three standard axioms.

## Main results

All names below are in the namespace `AbelianCC`. The hypotheses `GoncharovInfRank`,
`RankBoundStatement` and `TuretskyStatement` are the quoted results listed further down.

| Paper | Lean | File |
|---|---|---|
| **Theorem A.** Every computably categorical abelian group is relatively Δ⁰_α-categorical for some computable ordinal α. | `Main.theoremA` | `AbelianCC/Main.lean` |
| **Theorem B.** Every computable abelian group of finite computable dimension is relatively Δ⁰_α-categorical for some computable ordinal α. | `Main.theoremB` | `AbelianCC/Main.lean` |
| **Theorem 5.3** (and the second part of Theorem B). If (G, c̄) has finite computable dimension, then G has finite rank, and G and (G, c̄) are relatively Δ⁰_α-categorical for one computable ordinal α. | `Main.main` | `AbelianCC/Main.lean` |
| **Theorem C.** No map Φ on a class of structures containing a computably categorical structure that is not relatively hyperarithmetically categorical satisfies (i)–(iii); also with "finite computable dimension" in (ii). With Turetsky's theorem: the paper's statement. | `Main.theoremC`, `Main.theoremC_finiteCompDim`, `Main.theoremC_turetsky` | `AbelianCC/Main.lean` |

## Everything that is formalised

Numbers refer to the arXiv version of the paper. Comments in the code cite results by the labels of
the paper's LaTeX source (for example `thm:selfquot`), given here in the second column.

| Paper | Label | Lean (main declarations) | Files |
|---|---|---|---|
| Lemma 2.1, except the uniqueness at the end of (d); Kulikov's theorem is proved, not quoted | `lem:std` | `pUlm_inf_primary`, `pUlm_quotient_of_finite`, `IsPureSubmodule.exists_isCompl_of_bounded` | `Algebra/StdFacts.lean`, `Algebra/Kulikov.lean` |
| Proposition 2.2, for arbitrary computable structures | `prop:bfcat` | `bfcat`, `isRelCatAt_of_bf` | `Foundations/BackForth.lean` |
| Lemma 3.1; (c) for computable groups and without its last sentence | `lem:pullback` | `exists_pullbackEquiv`, `exists_computable_pullback` | `Algebra/Pairs.lean`, `DiagComp.lean` |
| Lemma 3.2 | `lem:locglob` | `exists_unique_of_loc` | `Algebra/Pairs.lean` |
| Lemma 3.3, with (M2) and M_p(G/A) | `lem:scalar` | `ker_scalarIota`, `torsion_scalarExt`, `scalarCoord`, `exists_locEquiv`, `exists_quotientEquiv` | `Algebra/ScalarExt.lean` |
| Lemmas 3.4–3.7, Theorem 3.8 | `lem:Mheights`, `lem:nice`, `lem:ugf`, `lem:onepoint`, `thm:ext` | `exists_maxHeight_mem_coset`, `exists_extend_onePoint`, `exists_extend_linearEquiv` | `Algebra/PadicModules.lean`, `Algebra/UlmInvariants.lean`, `Algebra/ExtensionThm.lean` |
| Lemma 3.10, Theorem 3.11, Corollary 3.12 | `lem:types`, `thm:bounded-length`, `cor:bounded-length` | `relP_eq_of_bfRel`, `exists_isAut_of_bfRel`, `isRelCatAt_of_bounded` | `BoundedLength.lean` |
| Proposition 3.13, Lemma 3.14 | `prop:selfsim`, `lem:greatest` | `exists_selfSim`, `nonempty_quotientEquiv_iff_mem_Dp` | `Algebra/SelfSimModule.lean`, `Algebra/SelfSim.lean` |
| Theorem 4.1 with Remark 4.9 | `thm:selfquot`, `rem:constSQ` | `selfQuotStatement` | `SelfQuot.lean` |
| Lemmas 4.2–4.8 | `lem:pull` … `lem:met` | `comap_pAlphaTorsion`, `infinite_socle_iterKer`, `exists_certMap`, `exists_swap`, `req_eventually_const`, `frame_conv`, `met` | `Algebra/DiagAlgebra.lean`, `Diag*.lean` |
| Theorem 5.1, Proposition 5.2 | `thm:finmult`, `prop:Dp` | `finmult`, `decIn_mem_Dp`, `exists_notation_pAlphaTorsion_eq_Dp` | `TheoremAB.lean`, `DpComplexity.lean` |
| Theorem 7.1 | `thm:W` | `GroupW.isRelCompCatOver`, `GroupW.quotient_torsion_iso` | `W.lean`, `WQuotient.lean`, `WExtension.lean`, `WComputable.lean`, `RelCompCat.lean` |
| Corollary 7.2 | `cor:Wcons` | `corWcons` | `WCons.lean` |
| Theorem 7.3 | `thm:Gomega` | `GroupGOmega.isRelCompCatOver` | `GOmega.lean`, `GOmegaComp.lean`, `RelCompCat.lean` |
| Theorem 8.1 | `thm:bounded` | `thmBounded` | `ThmBounded.lean`, `BoundedHeights.lean` |
| Theorem 8.2 (without the examples in parentheses), Remark 8.3 | `thm:split`, `rem:split` | `thmSplit`, `thmSplit_finiteCompDim` | `ThmSplit.lean`, `SplitCopies.lean` |

**Quoted results**, stated as `Prop`s in `AbelianCC/Statements.lean` and taken as hypotheses:

| Quoted result | Lean |
|---|---|
| Goncharov: a computable abelian group of infinite rank (with finitely many constants) has no finite computable dimension (Theorem 2.3) | `GoncharovInfRank` |
| A well-founded relation computable in ∅⁽ⁿ⁾ has rank below ω₁^CK | `RankBoundStatement` |
| Turetsky: some computably categorical structure is not relatively hyperarithmetically categorical (Theorem 6.1 (a), (b)) | `TuretskyStatement` |
| Goncharov–Smith: the reduced part of a computable, computably categorical abelian p-group is bounded | `GoncharovSmithStatement` |
| Goncharov: a computable abelian p-group of finite computable dimension is computably categorical | `GoncharovFinDimStatement` |

**Not formalised:** Proposition 1.1, Corollary 6.2, Remark 7.4, Proposition B.1, the results of
Appendix A.3, the uniqueness assertion at the end of Lemma 2.1 (d), the last sentence of
Lemma 3.1 (c), and the examples in parentheses in Theorem 8.2.

**Differences from the paper, none of which matters:**
- A copy of a structure has domain ℕ, so the formal results are about infinite groups (for finite
  groups the statements are trivial).
- The language of groups is relational (the graph of addition), so Lemma 3.10 holds one
  back-and-forth level higher, which changes nothing at the infinite levels used afterwards.
- `M_p(G)` is defined as the tensor product `ℤ_p ⊗ G` (the paper defines it by coordinates and shows
  in Proposition B.1 that the two agree).
- Theorem 8.1 is proved by an effective back-and-forth argument, and Proposition 5.2 (b) with a
  well-founded relation computable in ∅⁽⁴⁾ instead of the paper's tree.
- In comments, `O` and `ℤ_p` denote the p-adic integers, written J_p in the paper.

## Axioms

    lake env lean scripts/CheckAxioms.lean

scans all constants of `AbelianCC` and `RecTheBasics` and prints the axioms they use: only
`propext`, `Classical.choice` and `Quot.sound`, and no constant uses any other axiom. There is no
`sorry` anywhere in the code.

## Building

Install Lean with [elan](https://github.com/leanprover/elan). Then, in this directory:

    lake exe cache get   # downloads the compiled Mathlib
    lake build

The toolchain (`lean-toolchain`) is Lean `v4.37.0-rc1`; Mathlib is pinned to `v4.37.0-rc1` in
`lake-manifest.json`.

## Layout

- `AbelianCC/Foundations/`: computable structures, Kleene's O and jumps along notations, effective
  transfinite recursion, back-and-forth relations, arithmetical complexity. No abelian groups.
- `AbelianCC/Algebra/`: abelian groups and modules over the p-adic integers, without computability.
- `AbelianCC/*.lean`: computable abelian groups, the diagonalization of Section 4, the examples of
  Section 7, the split case of Section 8, and the main theorems (`Main.lean`).
- `RecTheBasics/`: Parts I–V of the author's library of basic recursion theory (c.e. sets, the jump,
  oracle computations), which the formalisation imports.

## How it was made

The formalisation was developed with the assistance of AI tools (Anthropic's Claude), under the
author's direction. All proofs are checked by the Lean kernel.

## Licence

Apache License 2.0 (the licence of Mathlib); see `LICENSE`.
