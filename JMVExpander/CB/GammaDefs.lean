/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

This file comes from the companion project chebyshev-bias (file ChebyshevBias/Race4/Defs.lean).
Modified 2026-11-30 by Touko Ursin: only the two definitions that
JMVExpander/CB/GammaTermB.lean uses are kept; import line renamed.
-/
/-
CB/GammaDefs.lean — the two definitions of chebyshev-bias' Race4/Defs.lean that CB/GammaTermB.lean uses.
-/
import Mathlib
import JMVExpander.CB.Defs

open MeasureTheory Filter Topology Real

noncomputable section
namespace ChebyshevBias.Race4
open Zeta23 Zeta23.ThmE

/-- W_κ(u) = e^{-(1/2+κ)u}/(1-e^{-2u}) = Σ_{j≥0} e^{-(2j+1/2+κ)u}: the trivial-zero kernel. -/
def Wgam (κ : ℕ) (u : ℝ) : ℝ := Real.exp (-((1 / 2 + κ) * u)) / (1 - Real.exp (-2 * u))

/-- (D3) the Γ-term of the Weil explicit formula for a test function supported in (0,∞). -/
def StmtGamma : Prop := ∀ (κ q : ℕ), κ ≤ 1 → 1 ≤ q → ∀ (k : ℝ → ℂ) (u₀ : ℝ), 0 < u₀ →
  ContDiff ℝ 2 k → HasCompactSupport k → (∀ u, u < u₀ → k u = 0) →
  (1 / (2 * π) : ℂ) * ∫ r : ℝ, paperFT k r
      * ((((Complex.digamma (1 / 4 + (κ : ℂ) / 2 + Complex.I * r / 2)).re + Real.log (q / π) : ℝ)) : ℂ)
    = -∫ u in Set.Ioi (0 : ℝ), k u * (Wgam κ u : ℂ)

end ChebyshevBias.Race4
