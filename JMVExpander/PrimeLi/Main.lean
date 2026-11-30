/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
PrimeLi/Main.lean — from `ψ(x) − x ≪ √x log² x` to `π(x) − li(x) ≪ √x log x`.
`π(x) − li(x) = (θ(x) − x)/log x + 2/log 2 + ∫₂ˣ (θ(t) − t)/(t log² t) dt`.
-/
import Mathlib
import JMVExpander.Iface
import JMVExpander.PrimeLi.Li

noncomputable section

namespace JMV.PrimeLi

open MeasureTheory Set

/-- `|θ(t) − t| ≤ (C + 4) √t log² t` from the bound on `ψ` -/
theorem abs_theta_sub_le {C : ℝ}
    (hC : ∀ x : ℝ, 2 ≤ x → |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Real.log x ^ 2)
    {t : ℝ} (ht : 2 ≤ t) :
    |Chebyshev.theta t - t| ≤ (C + 4) * Real.sqrt t * Real.log t ^ 2 := by
  have h1 := hC t ht
  have h2 := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (x := t) (by linarith)
  have hl : (1:ℝ) / 2 ≤ Real.log t := by
    have h := Real.log_two_gt_d9
    have h' := Real.log_le_log (by norm_num : (0:ℝ) < 2) ht
    linarith
  have hs : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have h3 : 2 * Real.sqrt t * Real.log t ≤ 4 * Real.sqrt t * Real.log t ^ 2 := by
    have h : Real.log t ≤ 2 * Real.log t ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h hs]
  obtain ⟨a1, a2⟩ := abs_le.mp h1
  obtain ⟨b1, b2⟩ := abs_le.mp h2
  rw [abs_le]
  constructor <;> linarith

/-- the exact formula for `π(x) − li(x)` -/
theorem pi_sub_li_eq {x : ℝ} (hx : 2 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) - li x
      = (Chebyshev.theta x - x) / Real.log x + 2 / Real.log 2
        + ∫ t in (2:ℝ)..x, (Chebyshev.theta t - t) / (t * Real.log t ^ 2) := by
  have h1 : IntervalIntegrable (fun t : ℝ => Chebyshev.theta t / (t * Real.log t ^ 2)) volume 2 x :=
    IntegrableOn.intervalIntegrable
      (by rw [uIcc_of_le hx]; exact Chebyshev.integrableOn_theta_div_id_mul_log_sq x)
  have h2 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t ^ 2) volume 2 x :=
    Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by linarith)
  have h3 : ∫ t in (2:ℝ)..x, (Chebyshev.theta t - t) / (t * Real.log t ^ 2)
      = (∫ t in (2:ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2))
        - ∫ t in (2:ℝ)..x, 1 / Real.log t ^ 2 := by
    rw [← intervalIntegral.integral_sub h1 h2]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [uIcc_of_le hx] at ht
    have h0 : t ≠ 0 := by linarith [ht.1]
    have hl : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    show (Chebyshev.theta t - t) / (t * Real.log t ^ 2)
      = Chebyshev.theta t / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2
    field
  rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx, li_eq hx, h3]
  ring

theorem intervalIntegrable_inv_sqrt {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t : ℝ => 1 / (2 * Real.sqrt t)) volume 2 x := by
  refine ContinuousOn.intervalIntegrable (fun t ht => ContinuousAt.continuousWithinAt ?_)
  rw [uIcc_of_le hx] at ht
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith [ht.1])
  have hne : 2 * Real.sqrt t ≠ 0 := by positivity
  exact continuousAt_const.div (continuousAt_const.mul Real.continuous_sqrt.continuousAt) hne

theorem integral_inv_sqrt_le {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in (2:ℝ)..x, 1 / (2 * Real.sqrt t) ≤ Real.sqrt x := by
  have h : ∫ t in (2:ℝ)..x, 1 / (2 * Real.sqrt t) = Real.sqrt x - Real.sqrt 2 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => Real.sqrt t)
      (fun t ht => ?_) (intervalIntegrable_inv_sqrt hx)
    rw [uIcc_of_le hx] at ht
    exact Real.hasDerivAt_sqrt (by linarith [ht.1])
  rw [h]
  linarith [Real.sqrt_nonneg 2]

/-- pointwise bound of the integrand -/
theorem integrand_le {C₁ : ℝ}
    (hθ : ∀ t : ℝ, 2 ≤ t → |Chebyshev.theta t - t| ≤ C₁ * Real.sqrt t * Real.log t ^ 2)
    {t : ℝ} (ht : 2 ≤ t) :
    |(Chebyshev.theta t - t) / (t * Real.log t ^ 2)| ≤ 2 * C₁ * (1 / (2 * Real.sqrt t)) := by
  have ht0 : 0 < t := by linarith
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
  have hL : 0 < Real.log t := Real.log_pos (by linarith)
  have hd : 0 < t * Real.log t ^ 2 := by positivity
  rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
  have e : 2 * C₁ * (1 / (2 * Real.sqrt t)) * (Real.sqrt t * Real.sqrt t * Real.log t ^ 2)
      = C₁ * Real.sqrt t * Real.log t ^ 2 := by
    field
  calc |Chebyshev.theta t - t| ≤ C₁ * Real.sqrt t * Real.log t ^ 2 := hθ t ht
    _ = 2 * C₁ * (1 / (2 * Real.sqrt t)) * (Real.sqrt t * Real.sqrt t * Real.log t ^ 2) := e.symm
    _ = 2 * C₁ * (1 / (2 * Real.sqrt t)) * (t * Real.log t ^ 2) := by rw [hsq]

theorem abs_integral_le {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hθ : ∀ t : ℝ, 2 ≤ t → |Chebyshev.theta t - t| ≤ C₁ * Real.sqrt t * Real.log t ^ 2)
    {x : ℝ} (hx : 2 ≤ x) :
    |∫ t in (2:ℝ)..x, (Chebyshev.theta t - t) / (t * Real.log t ^ 2)| ≤ 2 * C₁ * Real.sqrt x := by
  have hg : IntervalIntegrable (fun t : ℝ => 2 * C₁ * (1 / (2 * Real.sqrt t))) volume 2 x :=
    (intervalIntegrable_inv_sqrt hx).const_mul (2 * C₁)
  have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := fun t : ℝ => (Chebyshev.theta t - t) / (t * Real.log t ^ 2))
    (g := fun t : ℝ => 2 * C₁ * (1 / (2 * Real.sqrt t))) hx
    (Filter.Eventually.of_forall (fun t ht => by
      rw [Real.norm_eq_abs]
      exact integrand_le hθ ht.1.le)) hg
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hb
  refine hb.trans ?_
  exact mul_le_mul_of_nonneg_left (integral_inv_sqrt_le hx) (by positivity)

/-- the quantitative statement: `|π(x) − li(x)| ≤ (5 C₁ + 8) √x log x` if `|θ(t) − t| ≤ C₁ √t log² t` -/
theorem abs_pi_sub_li_le {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hθ : ∀ t : ℝ, 2 ≤ t → |Chebyshev.theta t - t| ≤ C₁ * Real.sqrt t * Real.log t ^ 2)
    {x : ℝ} (hx : 2 ≤ x) :
    |(Nat.primeCounting ⌊x⌋₊ : ℝ) - li x| ≤ (5 * C₁ + 8) * Real.sqrt x * Real.log x := by
  have hl2 : (1:ℝ) / 2 < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hL : (1:ℝ) / 2 ≤ Real.log x := by
    have h' := Real.log_le_log (by norm_num : (0:ℝ) < 2) hx
    linarith
  have hLpos : 0 < Real.log x := by linarith
  have hs1 : 1 ≤ Real.sqrt x := by
    rw [Real.one_le_sqrt]
    linarith
  -- first term
  have hA : |(Chebyshev.theta x - x) / Real.log x| ≤ C₁ * Real.sqrt x * Real.log x := by
    rw [abs_div, abs_of_pos hLpos, div_le_iff₀ hLpos]
    calc |Chebyshev.theta x - x| ≤ C₁ * Real.sqrt x * Real.log x ^ 2 := hθ x hx
      _ = C₁ * Real.sqrt x * Real.log x * Real.log x := by ring
  -- second term
  have hB : 2 / Real.log 2 ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hB0 : 0 ≤ 2 / Real.log 2 := by positivity
  -- third term
  have hI := abs_integral_le hC₁ hθ hx
  have hSL : (1:ℝ) / 2 ≤ Real.sqrt x * Real.log x := by nlinarith
  have hCS : 0 ≤ C₁ * Real.sqrt x := by positivity
  have hCSL : C₁ * Real.sqrt x * (1 / 2) ≤ C₁ * Real.sqrt x * Real.log x :=
    mul_le_mul_of_nonneg_left hL hCS
  rw [pi_sub_li_eq hx]
  obtain ⟨a1, a2⟩ := abs_le.mp hA
  obtain ⟨i1, i2⟩ := abs_le.mp hI
  rw [abs_le]
  constructor <;> nlinarith

/-- **π(x) − li(x) ≪ √x log x**, from **ψ(x) − x ≪ √x log² x**. -/
theorem primeCountLi_of (h : Iface.PsiZeta) : Iface.PrimeCountLi := by
  obtain ⟨C, hCpos, hC⟩ := h
  refine ⟨5 * (C + 4) + 8, by positivity, fun x hx => ?_⟩
  exact abs_pi_sub_li_le (by positivity) (fun t ht => abs_theta_sub_le hC ht) hx

end JMV.PrimeLi

#print axioms JMV.PrimeLi.primeCountLi_of
#print axioms JMV.PrimeLi.li_eq
#print axioms JMV.PrimeLi.li_ge
#print axioms JMV.PrimeLi.li_nonneg
#print axioms JMV.PrimeLi.li_mono
