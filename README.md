# ethpq-compile-check

Manual GitHub Actions Lean compile checks for ethpq queue candidates,
replacing the suspended smol machines. Public repo, free minutes,
`workflow_dispatch` only, read-only token, no secrets.

Environment is the pinned Policy v7 stack: Lean 4.36.0,
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
LeanVM `b813e6792f81be77b6b6bef8baae539a0426fe48`
(formal/Statement). Candidates compile with `lean --trust=0` and
`#print axioms Contribution.result`.

Candidates: ssz-depth (pilot), l099-b512 (with pr-259/302/422
dependency chain), neg-2058-poseidon and neg-2090-ssz-empty-layers
(negative controls, expected Decidable synthesis failure),
go-ve-challengeof, go-keccak-rmfe, go-theory-affine, revisi-1593,
capacity-zero, wave2-ve-norm-one, wave2-keccak-monomial (priority: real slot space),
wave2-theory-noncollinear and wave2-pqevm-logstep
(drafts, still contain sorry/placeholder; compile only proves the
draft elaborates).

A green run here is not the hosted 6-checker verdict and not a
submission. It only proves independent recompile in the pinned
environment.
