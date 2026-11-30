/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
PrimeLi/Li.lean — basic facts on `li x = ∫₂ˣ dt / log t`: integration by parts, positivity,
monotonicity and the lower bound `(x − 2)/log x ≤ li x`.
-/
import Mathlib
import JMVExpander.Iface

noncomputable section

namespace JMV.PrimeLi

open MeasureTheory Set

theorem continuousOn_inv_log {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    ContinuousOn (fun t : ℝ => 1 / Real.log t) (uIcc a b) := by
  intro t ht
  rw [mem_uIcc] at ht
  have h1 : 1 < t := by rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have hl : Real.log t ≠ 0 := (Real.log_pos h1).ne'
  have h0 : t ≠ 0 := by linarith
  have hc : ContinuousAt (fun t : ℝ => (Real.log t)⁻¹) t := (Real.continuousAt_log h0).inv₀ hl
  simpa only [one_div] using hc.continuousWithinAt

/-- `1 / log t` is interval integrable between any two points `> 1`. -/
theorem intervalIntegrable_inv_log {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume a b :=
  (continuousOn_inv_log ha hb).intervalIntegrable

/-- the derivative of `t / log t` is `1 / log t − 1 / log² t` -/
theorem hasDerivAt_div_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun t : ℝ => t / Real.log t) (1 / Real.log t - 1 / Real.log t ^ 2) t := by
  have h0 : t ≠ 0 := by linarith
  have hl : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have h := (hasDerivAt_id' t).div (Real.hasDerivAt_log h0) hl
  refine h.congr_deriv ?_
  field

theorem li_two : li 2 = 0 := by
  unfold li
  exact intervalIntegral.integral_same

/-- integration by parts: `li x = x / log x − 2 / log 2 + ∫₂ˣ dt / log² t` -/
theorem li_eq {x : ℝ} (hx : 2 ≤ x) :
    li x = x / Real.log x - 2 / Real.log 2 + ∫ t in (2:ℝ)..x, 1 / Real.log t ^ 2 := by
  have h1 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume 2 x :=
    intervalIntegrable_inv_log (by norm_num) (by linarith)
  have h2 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t ^ 2) volume 2 x :=
    Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by linarith)
  have hF : ∫ t in (2:ℝ)..x, (1 / Real.log t - 1 / Real.log t ^ 2)
      = x / Real.log x - 2 / Real.log 2 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => t / Real.log t)
      (fun t ht => ?_) (h1.sub h2)
    rw [uIcc_of_le hx] at ht
    exact hasDerivAt_div_log (by linarith [ht.1])
  rw [intervalIntegral.integral_sub h1 h2] at hF
  unfold li
  linarith

/-- `(x − 2) / log x ≤ li x` for `x ≥ 2` (the integrand is `≥ 1 / log x` on `[2, x]`) -/
theorem li_ge {x : ℝ} (hx : 2 ≤ x) : (x - 2) / Real.log x ≤ li x := by
  have h1 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume 2 x :=
    intervalIntegrable_inv_log (by norm_num) (by linarith)
  have hc : ∫ _t in (2:ℝ)..x, 1 / Real.log x = (x - 2) / Real.log x := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [← hc]
  unfold li
  refine intervalIntegral.integral_mono_on hx intervalIntegrable_const h1 (fun t ht => ?_)
  have hl : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
  exact one_div_le_one_div_of_le hl (Real.log_le_log (by linarith [ht.1]) ht.2)

theorem li_nonneg {x : ℝ} (hx : 2 ≤ x) : 0 ≤ li x :=
  le_trans (div_nonneg (by linarith) (Real.log_pos (by linarith)).le) (li_ge hx)

theorem li_mono {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) : li x ≤ li y := by
  have h1 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume 2 x :=
    intervalIntegrable_inv_log (by norm_num) (by linarith)
  have h2 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume x y :=
    intervalIntegrable_inv_log (by linarith) (by linarith)
  have h := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have h3 : 0 ≤ ∫ t in x..y, 1 / Real.log t :=
    intervalIntegral.integral_nonneg hxy (fun t ht => by
      have : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      positivity)
  unfold li
  linarith

theorem li_monotoneOn : MonotoneOn li (Ici 2) := fun _ hx _ _ hxy => li_mono hx hxy

end JMV.PrimeLi

#print axioms JMV.PrimeLi.li_eq
#print axioms JMV.PrimeLi.li_ge
#print axioms JMV.PrimeLi.li_nonneg
#print axioms JMV.PrimeLi.li_mono
