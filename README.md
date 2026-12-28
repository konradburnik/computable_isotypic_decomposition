# Computable Isotypic Decomposition

A Lean 4 formalization of parts of Konrad Burnik’s *Uniform Computability of
Isotypic Block Diagonalization for Finite-Group Representations*. The development
follows the paper’s sequence from character formulas to projectors, from
projectors to image bases, and from those bases to simultaneous block
diagonalization and blockwise QR. [Article on arXiv](https://arxiv.org/abs/2610.02547)

## Build

The repository pins Lean **4.35.0** in `lean-toolchain` and Mathlib commit
`56a005855ea17e0b0958f73ec801ae140b0a1679` in
`lake-manifest.json`. With Elan installed, run these commands from the repository root.

```sh
lake exe cache get
lake build
```

Import the full development with `import ComputableLinearAlgebra`. The
declarations are in the `ComputableLinearAlgebra` namespace. Modules can also be
imported individually.

## From the article to Lean

| Part of the article | Lean development |
| --- | --- |
| §1, resolution of the identity | [Resolution.lean](ComputableLinearAlgebra/Resolution.lean) defines `IsResolution`. The equivalence `IsResolution.decompose` sends a vector to its projected components and reconstructs it by summing them. `concatBasis_toMatrix_offBlock` proves that concatenating range bases simultaneously block-diagonalizes the commutant. |
| §3, Cauchy names and exact rank recovery | [Cauchy.lean](ComputableLinearAlgebra/Cauchy.lean) defines `IsCauchyName` and `IsMatrixName`. `recoverInteger_eq` proves correctness of rational rounding at precision 2. `trace_eq_rank_of_idempotent` uses the range–kernel splitting, and `recoverRank_correct` combines it with exact integer recovery. |
| §3, finding an image basis at known rank | [Arithmetic.lean](ComputableLinearAlgebra/Arithmetic.lean) verifies arithmetic on names, including determinant names by Laplace expansion. [Minors.lean](ComputableLinearAlgebra/Minors.lean) enumerates every square submatrix of the specified order. `findMinor_terminates` and `findMinor_correct` prove termination and that the selected columns form an image basis. |
| §4, real character data | [Isotypic.lean](ComputableLinearAlgebra/Isotypic.lean) relates the real character pairing to the real dimension of the intertwiner space and proves the multiplicity formula after multiplication by the Schur factor. It defines an isotypic component as a supremum of intertwiner ranges. |
| §5, representing matrices from generators | [Generators.lean](ComputableLinearAlgebra/Generators.lean) enumerates positive words by length in the Cayley graph. It proves that a word for each element is found and that multiplying the named generator matrices gives a correct name of the resulting representing matrix. |
| §5, character projectors | [ComplexProjectors.lean](ComputableLinearAlgebra/ComplexProjectors.lean) proves that over an algebraically closed characteristic-zero field the character projector acts on an irreducible as identity or zero. [Projectors.lean](ComputableLinearAlgebra/Projectors.lean) implements the real coefficient \(d\chi(g^{-1})/(\kappa |G|)\), transports the group-algebra identities through the representation, and proves commutation and the transpose identity. `range_weightedAction_eq_isotypic` in [Isotypic.lean](ComputableLinearAlgebra/Isotypic.lean) identifies the range once the actions on the model irreducibles and the spanning property are supplied. [SchurTypes.lean](ComputableLinearAlgebra/SchurTypes.lean) checks the three coefficient calculations for the real, complex, and quaternionic types. |
| §5, universal block diagonalization | [Diagonalization.lean](ComputableLinearAlgebra/Diagonalization.lean) constructs and names the basis given the named resolution. [Main.lean](ComputableLinearAlgebra/Main.lean) composes the construction from generator names and certified real character data. |
| §5, orthogonal case | [Orthogonal.lean](ComputableLinearAlgebra/Orthogonal.lean) proves orthogonality of distinct ranges and uses Gram–Schmidt separately in each range to obtain an orthonormal block basis. [Normalization.lean](ComputableLinearAlgebra/Normalization.lean) verifies reciprocal and square-root searches on rational names. [NamedGramSchmidt.lean](ComputableLinearAlgebra/NamedGramSchmidt.lean) implements the corresponding oracle recurrence. |
| §6, blockwise QR and QX | [BlockQR.lean](ComputableLinearAlgebra/BlockQR.lean) proves ordinary positive-diagonal QR by Gram–Schmidt, shows that nonsingularity of the full block matrix implies nonsingularity of its blocks, and proves the change-of-coordinates identities for QX. [QRNames.lean](ComputableLinearAlgebra/QRNames.lean) implements and verifies the name procedures for the ordinary QR factors. |
| §5, order-four exchange-matrix example | [Examples.lean](ComputableLinearAlgebra/Examples.lean) proves that the projectors \( (I+J_4)/2 \) and \( (I-J_4)/2 \) are idempotents of rank 2. |

## How the construction works

A name is a stream `q : ℕ → ℚ` with the guarantee
\(\lvert q(k)-x\rvert\le 2^{-k}\). Matrix streams return a rational matrix at
each requested precision and guarantee that bound entrywise. Input
matrices and the real numbers they represent are related by hypotheses in
the correctness theorems.

For a named idempotent, the rank is its trace. The implementation asks for
enough precision on the diagonal entries to approximate the trace to within
\(1/4\), then rounds the resulting rational. The rank determines the size of
the minors to search. At stage `k` a determinant name certifies nonzero when
the absolute value of its rational answer exceeds \(2^{-k}\). Each stage
visits every candidate. A nonzero minor exists at the true rank and its
certificate eventually succeeds. The columns of the original projector
corresponding to that minor supply both the basis vectors and their names.

The index type of the concatenation is `Σ i, Fin (d i)`, with the first
component carrying the block label. A zero-dimensional block contributes
zero column indices. This preserves the paper’s block construction and avoids
a separate renumbering lemma for consecutive intervals of `Fin n`.

For orthogonal projections, the proof uses self-adjointness and pairwise
annihilation to show orthogonality of distinct ranges. Gram–Schmidt keeps
each basis inside its own range. In the blockwise QR theorem, the transformed
back factors are obtained by multiplying the block factors on the left by
the change of basis and on the right by its transpose. The ordinary QR
name procedures compute the columns of \(Q\) by normalized Gram–Schmidt
and compute \(R=Q^TA\) by rational matrix-name arithmetic.

## Scope of the formalization

The construction starts with certified real character data. Its inputs
include names for the real character values and proofs of the three
group-algebra identities for the supplied character idempotents. The
calculation of the complex character table from a Cayley table, the exact
cyclotomic arithmetic and Frobenius–Schur classification used to produce
the real table, and the complete derivation of the real idempotent
certificates are still open in this repository.

The oracle algorithms use rational streams directly. A uniform encoding
of the full input and output as Baire-space names and a proof in a
machine-code model of Type-2 computability remain to be formalized. The
article’s Wedderburn-adapted corollary, multiplicity-one proposition,
eigenbasis noncomputability results, and the remaining worked examples
are outside the current verified coverage. The complete orthogonal and
blockwise QX pipelines from the paper’s input representation are also
still to be assembled from the individual verified procedures.
