/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The lemmas `integrableOn_sum_div` and `sum_inv_log_mul` in this file are adapted from the companion
project chebyshev-bias (file ChebyshevBias/Arith/Abel.lean), Copyright 2026 Touko Ursin,
Apache License 2.0. Adapted and modified 2026-11-30 by Touko Ursin.
-/
/-
CharSum/Abel.lean — partial summation against 1/log, with a √t·log t bound on the partial sums.
`integrableOn_sum_div` and `sum_inv_log_mul` are adapted from chebyshev-bias (see the header above).
-/
import Mathlib
import JMVExpander.Iface

open Finset Real MeasureTheory

noncomputable section

namespace JMV.CharSum

/-- Abel summation against `1/log`, for a real coefficient sequence vanishing at `0` and `1`. -/
theorem sum_inv_log_mul (c : ℕ → ℝ) (hc0 : c 0 = 0) (hc1 : c 1 = 0) {x : ℝ} (hx : 2 ≤ x) :
    ∑ n ∈ Icc 0 ⌊x⌋₊, (log n)⁻¹ * c n =
      (∑ n ∈ Icc 0 ⌊x⌋₊, c n) / log x
        + ∫ t in (2:ℝ)..x, (∑ n ∈ Icc 0 ⌊t⌋₊, c n) / (t * log t ^ 2) := by
  rw [sum_mul_eq_sub_integral_mul₁ c (f := fun n ↦ (log n)⁻¹) hc0 hc1,
    ← intervalIntegral.integral_of_le hx]
  · have int_deriv (f : ℝ → ℝ) :
        ∫ u in (2:ℝ)..x, deriv (fun x ↦ (log x)⁻¹) u * f u =
        ∫ u in (2:ℝ)..x, f u * -(u * log u ^ 2)⁻¹ :=
      intervalIntegral.integral_congr fun u _ ↦ by simp [field]
    have int_neg (f : ℝ → ℝ) :
        ∫ u in (2:ℝ)..x, f u * -(u * log u ^ 2)⁻¹ = -∫ u in (2:ℝ)..x, f u / (u * log u ^ 2) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun u _ ↦ by ring
    rw [int_deriv, int_neg]
    ring
  · intro z ⟨_, _⟩
    have : z ≠ 0 := by linarith
    have : log z ≠ 0 := by apply log_ne_zero_of_pos_of_ne_one <;> linarith
    fun_prop
  · refine ContinuousOn.integrableOn_Icc fun z ⟨_, _⟩ ↦ ContinuousWithinAt.congr ?_
      (fun _ _ ↦ deriv_inv_log_apply) deriv_inv_log_apply
    have : z ≠ 0 := by linarith
    have : log z ^ 2 ≠ 0 := by
      refine pow_ne_zero 2 <| log_ne_zero_of_pos_of_ne_one ?_ ?_ <;> linarith
    exact ContinuousAt.continuousWithinAt <| by fun_prop

/-- If the partial sums of `c` are `≤ A·√t·log t·L` on `[2, x]`, then
`|Σ_{n ≤ x} c n / log n| ≤ A·(1 + 2/log 2)·√x·L`. -/
theorem abs_sum_inv_log_mul_le (c : ℕ → ℝ) (hc0 : c 0 = 0) (hc1 : c 1 = 0) {x A L : ℝ}
    (hx : 2 ≤ x) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hS : ∀ t : ℝ, 2 ≤ t → t ≤ x → |∑ n ∈ Icc 0 ⌊t⌋₊, c n| ≤ A * √t * log t * L) :
    |∑ n ∈ Icc 0 ⌊x⌋₊, (log n)⁻¹ * c n| ≤ A * (1 + 2 / log 2) * √x * L := by
  rw [sum_inv_log_mul c hc0 hc1 hx]
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hlx : 0 < log x := lt_of_lt_of_le hlog2 (log_le_log (by norm_num) hx)
  have h1 : |(∑ n ∈ Icc 0 ⌊x⌋₊, c n) / log x| ≤ A * √x * L := by
    rw [abs_div, abs_of_pos hlx, div_le_iff₀ hlx]
    calc |∑ n ∈ Icc 0 ⌊x⌋₊, c n| ≤ A * √x * log x * L := hS x hx le_rfl
      _ = A * √x * L * log x := by ring
  have h2 : |∫ t in (2:ℝ)..x, (∑ n ∈ Icc 0 ⌊t⌋₊, c n) / (t * log t ^ 2)|
      ≤ ∫ t in (2:ℝ)..x, (A * L / log 2) * t ^ (-(1 / 2) : ℝ) := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hx
      (Filter.Eventually.of_forall fun t ht ↦ ?_)
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _)
    have ht2 : 2 ≤ t := ht.1.le
    have ht0 : 0 < t := by linarith
    have hlt : log 2 ≤ log t := log_le_log (by norm_num) ht2
    have hlt0 : 0 < log t := lt_of_lt_of_le hlog2 hlt
    have hsq : 0 < √t := Real.sqrt_pos.2 ht0
    have hden : 0 < t * log t ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden, div_le_iff₀ hden]
    have hrp : t ^ (-(1 / 2) : ℝ) = (√t)⁻¹ := by
      rw [Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow]
    have key : (√t)⁻¹ * t = √t := by rw [inv_mul_eq_div, Real.div_sqrt]
    rw [hrp]
    calc |∑ n ∈ Icc 0 ⌊t⌋₊, c n| ≤ A * √t * log t * L := hS t ht2 ht.2
      _ ≤ A * √t * log t * L * (log t / log 2) :=
          le_mul_of_one_le_right (by positivity) ((one_le_div hlog2).2 hlt)
      _ = A * L / log 2 * ((√t)⁻¹ * t) * log t ^ 2 := by rw [key]; ring
      _ = A * L / log 2 * (√t)⁻¹ * (t * log t ^ 2) := by ring
  have h3 : ∫ t in (2:ℝ)..x, (A * L / log 2) * t ^ (-(1 / 2) : ℝ) ≤ A * L / log 2 * (2 * √x) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
    have e : (-(1 / 2) + 1 : ℝ) = 1 / 2 := by norm_num
    rw [e, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have h0 : 0 ≤ A * L / log 2 := by positivity
    have h2' : 0 ≤ √(2:ℝ) := Real.sqrt_nonneg _
    refine mul_le_mul_of_nonneg_left ?_ h0
    rw [div_le_iff₀ (by norm_num)]
    linarith
  calc |(∑ n ∈ Icc 0 ⌊x⌋₊, c n) / log x
        + ∫ t in (2:ℝ)..x, (∑ n ∈ Icc 0 ⌊t⌋₊, c n) / (t * log t ^ 2)|
      ≤ |(∑ n ∈ Icc 0 ⌊x⌋₊, c n) / log x|
        + |∫ t in (2:ℝ)..x, (∑ n ∈ Icc 0 ⌊t⌋₊, c n) / (t * log t ^ 2)| := abs_add_le _ _
    _ ≤ A * √x * L + A * L / log 2 * (2 * √x) := by linarith
    _ = A * (1 + 2 / log 2) * √x * L := by ring

/-- real prime sums: from `Σ_{p ≤ t} a(p) log p` to `Σ_{p ≤ x} a(p)` -/
theorem abs_prime_sum_le (a : ℕ → ℝ) {x A L : ℝ} (hx : 2 ≤ x) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hT : ∀ t : ℝ, 2 ≤ t → t ≤ x →
      |∑ n ∈ Icc 0 ⌊t⌋₊, (if n.Prime then a n * log (n : ℝ) else 0)| ≤ A * √t * log t * L) :
    |∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, a p| ≤ A * (1 + 2 / log 2) * √x * L := by
  have key := abs_sum_inv_log_mul_le (fun n ↦ if n.Prime then a n * log (n : ℝ) else 0)
    (by simp) (by simp [Nat.not_prime_one]) hx hA hL hT
  have e : ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, a p
      = ∑ n ∈ Icc 0 ⌊x⌋₊, (log (n : ℝ))⁻¹ * (if n.Prime then a n * log (n : ℝ) else 0) := by
    calc ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, a p
        = ∑ n ∈ Icc 1 ⌊x⌋₊, (if n.Prime then a n else 0) := sum_filter _ _
      _ = ∑ n ∈ Icc 0 ⌊x⌋₊, (if n.Prime then a n else 0) := by
          refine sum_subset (Icc_subset_Icc_left zero_le_one) fun n hn hn' ↦ ?_
          have h0 : n = 0 := by
            simp only [mem_Icc] at hn hn'
            omega
          simp [h0, Nat.not_prime_zero]
      _ = ∑ n ∈ Icc 0 ⌊x⌋₊, (log (n : ℝ))⁻¹ * (if n.Prime then a n * log (n : ℝ) else 0) := by
          refine sum_congr rfl fun n _ ↦ ?_
          split_ifs with h
          · have hl : log (n : ℝ) ≠ 0 :=
              log_ne_zero_of_pos_of_ne_one (mod_cast h.pos) (mod_cast h.ne_one)
            field_simp
          · simp
  rw [e]
  exact key

/-- complex prime sums: from `Σ_{p ≤ t} f(p) log p` to `Σ_{p ≤ x} f(p)` (via real and imaginary parts) -/
theorem norm_prime_sum_le (f : ℕ → ℂ) {x A L : ℝ} (hx : 2 ≤ x) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hT : ∀ t : ℝ, 2 ≤ t → t ≤ x →
      ‖∑ n ∈ Icc 0 ⌊t⌋₊, (if n.Prime then f n * ((log (n : ℝ) : ℝ) : ℂ) else 0)‖
        ≤ A * √t * log t * L) :
    ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, f p‖ ≤ 2 * (A * (1 + 2 / log 2) * √x * L) := by
  have hre := abs_prime_sum_le (fun n ↦ (f n).re) hx hA hL (fun t ht ht' ↦ by
    have e : ∑ n ∈ Icc 0 ⌊t⌋₊, (if n.Prime then (f n).re * log (n : ℝ) else 0)
        = (∑ n ∈ Icc 0 ⌊t⌋₊, (if n.Prime then f n * ((log (n : ℝ) : ℝ) : ℂ) else 0)).re := by
      rw [Complex.re_sum]
      refine sum_congr rfl fun n _ ↦ ?_
      split_ifs
      · rw [Complex.re_mul_ofReal]
      · rfl
    rw [e]
    exact (Complex.abs_re_le_norm _).trans (hT t ht ht'))
  have him := abs_prime_sum_le (fun n ↦ (f n).im) hx hA hL (fun t ht ht' ↦ by
    have e : ∑ n ∈ Icc 0 ⌊t⌋₊, (if n.Prime then (f n).im * log (n : ℝ) else 0)
        = (∑ n ∈ Icc 0 ⌊t⌋₊, (if n.Prime then f n * ((log (n : ℝ) : ℝ) : ℂ) else 0)).im := by
      rw [Complex.im_sum]
      refine sum_congr rfl fun n _ ↦ ?_
      split_ifs
      · rw [Complex.im_mul_ofReal]
      · rfl
    rw [e]
    exact (Complex.abs_im_le_norm _).trans (hT t ht ht'))
  calc ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, f p‖
      ≤ |(∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, f p).re|
        + |(∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, f p).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 * (A * (1 + 2 / log 2) * √x * L) := by
        rw [Complex.re_sum, Complex.im_sum]
        linarith

end JMV.CharSum
