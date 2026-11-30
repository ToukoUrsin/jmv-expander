/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Asymp/Basic.lean — elementary inputs for (1.7): the lower bound for li, the trivial bound
|λ_χ| ≤ k, k ≤ 2x, and √x·log(xq) ≤ (B+1)·x^{1/2+1/B} when (log q)^B ≤ x.
-/
import Mathlib
import JMVExpander.Iface

noncomputable section

namespace JMV.Asymp

open MeasureTheory Set

/-- `(x − 2) / log x ≤ li x` for `x ≥ 2` (the integrand is `≥ 1 / log x` on `[2, x]`).
Same argument as `JMVExpander/PrimeLi/Li.lean` (`li_ge`), reproved here to keep this directory self-contained. -/
theorem li_ge {x : ℝ} (hx : 2 ≤ x) : (x - 2) / Real.log x ≤ li x := by
  have hcont : ContinuousOn (fun t : ℝ => 1 / Real.log t) (uIcc 2 x) := by
    intro t ht
    rw [uIcc_of_le hx] at ht
    have h1 : 1 < t := by linarith [ht.1]
    have hc : ContinuousAt (fun t : ℝ => (Real.log t)⁻¹) t :=
      (Real.continuousAt_log (by linarith)).inv₀ (Real.log_pos h1).ne'
    simpa only [one_div] using hc.continuousWithinAt
  have h1 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume 2 x :=
    hcont.intervalIntegrable
  have hc : ∫ _t in (2:ℝ)..x, 1 / Real.log x = (x - 2) / Real.log x := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [← hc]
  unfold li
  refine intervalIntegral.integral_mono_on hx intervalIntegrable_const h1 (fun t ht => ?_)
  have hl : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
  exact one_div_le_one_div_of_le hl (Real.log_le_log (by linarith [ht.1]) ht.2)

/-- character values have modulus 1 -/
theorem norm_char (q : ℕ) [NeZero q] (χ : (ZMod q)ˣ →* ℂˣ) (u : (ZMod q)ˣ) :
    ‖((χ u : ℂˣ) : ℂ)‖ = 1 := by
  have h1 : (χ u) ^ orderOf u = 1 := by
    rw [← map_pow χ u (orderOf u), pow_orderOf_eq_one, map_one]
  have h : ((χ u : ℂˣ) : ℂ) ^ orderOf u = 1 := by
    rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one h (orderOf_pos u).ne'

/-- the trivial bound `|λ_χ| ≤ k` -/
theorem norm_eigenvalue_le_deg (q : ℕ) [NeZero q] (x : ℝ) (χ : (ZMod q)ˣ →* ℂˣ) :
    ‖eigenvalue q x χ‖ ≤ (deg q x : ℝ) := by
  unfold eigenvalue deg
  refine (norm_sum_le _ _).trans ?_
  have h2 : ∀ p ∈ gens q x,
      ‖((χ (unitOf q p) : ℂˣ) : ℂ) + (((χ (unitOf q p))⁻¹ : ℂˣ) : ℂ)‖ ≤ (2:ℝ) := by
    intro p _
    refine (norm_add_le _ _).trans ?_
    rw [Units.val_inv_eq_inv_val, norm_inv, norm_char]
    norm_num
  have e : (gens q x).card • (2:ℝ) = ((2 * (gens q x).card : ℕ) : ℝ) := by
    rw [nsmul_eq_mul]
    push_cast
    ring
  exact (Finset.sum_le_card_nsmul _ _ 2 h2).trans e.le

/-- `k ≤ 2x` -/
theorem deg_le (q : ℕ) {x : ℝ} (hx : 0 ≤ x) : (deg q x : ℝ) ≤ 2 * x := by
  have h1 : (gens q x).card ≤ ⌊x⌋₊ := by
    unfold gens
    exact (Finset.card_filter_le _ _).trans (by simp)
  have h2 : ((gens q x).card : ℝ) ≤ x := (Nat.cast_le.mpr h1).trans (Nat.floor_le hx)
  unfold deg
  push_cast
  linarith

/-- `(log q)^B ≤ x` gives `log q ≤ x^{1/B}` -/
theorem log_q_le {B : ℝ} (hB : 0 < B) (q : ℕ) {x : ℝ} (h : Real.log q ^ B ≤ x) :
    Real.log q ≤ x ^ (1 / B) := by
  have h0 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  calc Real.log q = (Real.log q ^ B) ^ (1 / B) := by
        rw [one_div, Real.rpow_rpow_inv h0 hB.ne']
    _ ≤ x ^ (1 / B) := Real.rpow_le_rpow (Real.rpow_nonneg h0 B) h (by positivity)

/-- `log x ≤ √x` for `x > 0` -/
theorem log_le_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have ht : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hs
  have h1 : Real.log (Real.sqrt (Real.sqrt x)) = Real.log x / 4 := by
    rw [Real.log_sqrt hs.le, Real.log_sqrt hx.le]
    ring
  have h2 := Real.log_le_sub_one_of_pos ht
  have h3 : Real.sqrt (Real.sqrt x) ^ 2 = Real.sqrt x := Real.sq_sqrt hs.le
  nlinarith [sq_nonneg (Real.sqrt (Real.sqrt x) - 2)]

/-- the error term of Theorem 1.1 in the range `(log q)^B ≤ x`:
`√x·log(xq) ≤ (B+1)·x^{1/2+1/B}` -/
theorem err_le {B : ℝ} (hB : 2 < B) (q : ℕ) [NeZero q] {x : ℝ} (hx : 2 ≤ x)
    (h : Real.log q ^ B ≤ x) :
    Real.sqrt x * Real.log (x * q) ≤ (B + 1) * x ^ (1 / 2 + 1 / B) := by
  have hx0 : 0 < x := by linarith
  have hB0 : 0 < B := by linarith
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have h1 : Real.log (x * q) = Real.log x + Real.log q := Real.log_mul hx0.ne' hq
  have h2 : Real.log q ≤ x ^ (1 / B) := log_q_le hB0 q h
  have h3 : Real.log x ≤ B * x ^ (1 / B) := by
    have h3' := Real.log_le_rpow_div hx0.le (show (0:ℝ) < 1 / B by positivity)
    have e : x ^ (1 / B) / (1 / B) = B * x ^ (1 / B) := by
      rw [div_div_eq_mul_div, div_one, mul_comm]
    linarith
  have h4 : x ^ (1 / 2 + 1 / B) = Real.sqrt x * x ^ (1 / B) := by
    rw [Real.rpow_add hx0, Real.sqrt_eq_rpow]
  have hs : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have h5 : Real.log x + Real.log q ≤ (B + 1) * x ^ (1 / B) := by linarith
  rw [h1, h4]
  calc Real.sqrt x * (Real.log x + Real.log q)
      ≤ Real.sqrt x * ((B + 1) * x ^ (1 / B)) := mul_le_mul_of_nonneg_left h5 hs
    _ = (B + 1) * (Real.sqrt x * x ^ (1 / B)) := by ring

end JMV.Asymp
