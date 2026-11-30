/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

This file reproduces one definition and one theorem statement from grh-lean
(https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207),
Copyright 2026 Anthropic, PBC, Apache License 2.0:
  * `grh/src/Statements.lean` : the definition `DirichletLNonvanishingRightOfHalf`;
  * `grh/src/Main.lean`       : the name and type of the theorem `LFunction_ne_zero_of_half_lt_re`
                                (the same line is in `grh/Challenge.lean`).
Modified 2026-11-30 by Touko Ursin: the theorem is declared here as an axiom (its
upstream proof is not included).
-/
/-
Upstream.lean — the ONLY axiom of this project.

The definition and the statement are copied token for token from grh-lean, a Lean proof of GRH for
Dirichlet L-functions (github.com/lsernau/grh-lean @ 72fead1), and are stated over Mathlib definitions
only (`DirichletCharacter`, `DirichletCharacter.LFunction`). Upstream proves the statement at
Lean 4.35.0 / Mathlib 56a00585; here it is stated at Lean 4.36.0 / Mathlib fc4f59e5 and assumed: the
upstream proof is not rebuilt in this project. As in grh-lean, the two names are in the root namespace.

It says: for every modulus `N ≥ 1` and every Dirichlet character `χ` mod `N` (primitive or not),
`L(s, χ) ≠ 0` for `Re s > 1/2` (except at the pole `s = 1` of the trivial character's L-function).
This is GRH for Dirichlet L-functions; with `N = 1` it contains the Riemann Hypothesis.
-/
import Mathlib

def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

axiom LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf
