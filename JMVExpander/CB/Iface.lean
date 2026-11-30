/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

This file comes from the companion project chebyshev-bias (file ChebyshevBias/Iface.lean).
Modified 2026-11-30 by Touko Ursin: trimmed to the statements that the files in
JMVExpander/CB/ refer to; import line renamed.
-/
/-
CB/Iface.lean — the interface statements of chebyshev-bias that the files in CB/ refer to.
Each is a `def X : Prop` (a statement, not a proof).
-/
import JMVExpander.CB.Defs

open MeasureTheory Filter Topology

noncomputable section

namespace ChebyshevBias.Iface

def B_testK_smooth : Prop := ∀ y δ : ℝ, 0 < δ →
  ContDiff ℝ 2 (testK y δ) ∧ HasCompactSupport (testK y δ)

def B_paperFT_testK : Prop := ∀ y δ : ℝ, 1 ≤ y → 0 < δ → ∀ s : ℂ, s ≠ 0 →
  Zeta23.paperFT (testK y δ) (Zeta23.gammaOf s) = (Complex.exp (s * y) * omega δ s - kappa0 s) / s

def B_omega_bounds : Prop := ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 →
  ‖omega δ s‖ ≤ C ∧ ‖omega δ s - 1‖ ≤ C * δ * ‖s‖ ∧ ‖omega δ s‖ * (δ * ‖s‖) ≤ C ∧
  ‖Complex.exp (-(s * δ)) * omega δ s - 1‖ ≤ C * δ * ‖s‖ ∧ ‖kappa0 s‖ * (1 + ‖s‖) ≤ C

/-- sandwich of the sharp sum by the smoothed one, for non-negative coefficients -/
def B_smoothPsi_sandwich : Prop := ∀ (c : ℕ → ℝ), (∀ n, 0 ≤ c n) → ∀ y δ : ℝ, 0 < δ →
  ∑ n ∈ Finset.Ioc 0 ⌊Real.exp y⌋₊, ArithmeticFunction.vonMangoldt n * c n
      ≤ (smoothPsi (fun n => (c n : ℂ)) δ y).re ∧
  (smoothPsi (fun n => (c n : ℂ)) δ y).re
      ≤ ∑ n ∈ Finset.Ioc 0 ⌊Real.exp (y + δ)⌋₊, ArithmeticFunction.vonMangoldt n * c n

/-- uniform bound for the Gamma term -/
def B_gammaTerm_bound : Prop := ∀ κ q : ℕ, κ ≤ 1 → 1 ≤ q →
  ∃ C : ℝ, ∀ y δ : ℝ, 1 ≤ y → 0 < δ → δ ≤ 1 →
    ‖gammaTerm κ q (testK y δ)‖ ≤ C * (Real.exp (y / 2) / y + 1)

def B_smoothEF_zeta : Prop := SmoothEF (fun _ => 1) Zeta23.zetaZeroConfig 1

def B_smoothEF_chi : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hprim : χ.IsPrimitive),
    SmoothEF (fun n => χ (n : ZMod q)) (Zeta23.ThmE.LZeros (Zeta23.ThmE.LSeam_of hq hprim)) 0

def B_localCount_zeta : Prop := LogLocalCount Zeta23.zetaZeroConfig
def B_localCount_chi : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hprim : χ.IsPrimitive),
    LogLocalCount (Zeta23.ThmE.LZeros (Zeta23.ThmE.LSeam_of hq hprim))

def B_zero_sums : Prop := ∀ Z : Zeta23.ZeroConfig, LogLocalCount Z →
  Summable (fun ρ : Z.carrier =>
    (Z.mult ρ : ℝ) ^ 2 * Real.log (|(ρ : ℂ).im| + 3) / (1 + (ρ : ℂ).im ^ 2))

end ChebyshevBias.Iface
