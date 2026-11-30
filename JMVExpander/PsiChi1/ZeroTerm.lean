/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
PsiChi1/ZeroTerm.lean — the contribution of one on-line zero to the smoothed explicit formula:
‖(e^{ρy}·ω_δ(ρ) − κ₀(ρ))/ρ‖ ≤ 3C·e^{y/2}·wt δ ⌊|γ|⌋.
-/
import Mathlib
import JMVExpander.CB.Iface
import JMVExpander.PsiChi1.Sums

noncomputable section

namespace JMV.PsiChi1

open ChebyshevBias

theorem term_le {C : ℝ} (hC : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 →
      ‖omega δ s‖ ≤ C ∧ ‖omega δ s - 1‖ ≤ C * δ * ‖s‖ ∧ ‖omega δ s‖ * (δ * ‖s‖) ≤ C ∧
      ‖Complex.exp (-(s * δ)) * omega δ s - 1‖ ≤ C * δ * ‖s‖ ∧ ‖kappa0 s‖ * (1 + ‖s‖) ≤ C)
    {y δ : ℝ} (hy : 0 ≤ y) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ‖(Complex.exp (ρ * y) * omega δ ρ - kappa0 ρ) / ρ‖
      ≤ 3 * C * Real.exp (y / 2) * wt δ ⌊|ρ.im|⌋₊ := by
  obtain ⟨hω, -, hω2, -, hκ⟩ := hC δ hδ hδ1 ρ (by rw [hρ]; norm_num) (by rw [hρ]; norm_num)
  set o := ‖omega δ ρ‖ with ho
  set k := ‖kappa0 ρ‖ with hk
  set r := ‖ρ‖ with hr
  set E := Real.exp (y / 2) with hE
  have ho0 : 0 ≤ o := norm_nonneg _
  have hk0 : 0 ≤ k := norm_nonneg _
  have hC0 : 0 ≤ C := le_trans ho0 hω
  have hE1 : 1 ≤ E := Real.one_le_exp (by linarith)
  have hE0 : 0 ≤ E := by linarith
  have hr2 : 1 / 2 ≤ r := by
    have := Complex.abs_re_le_norm ρ
    rw [hρ, abs_of_pos (by norm_num)] at this
    exact this
  have hr0 : 0 < r := by linarith
  have hexp : ‖Complex.exp (ρ * y)‖ = E := by
    rw [Complex.norm_exp, hE]
    congr 1
    simp [hρ]; ring
  have hnum : ‖Complex.exp (ρ * y) * omega δ ρ - kappa0 ρ‖ ≤ E * o + k := by
    calc ‖Complex.exp (ρ * y) * omega δ ρ - kappa0 ρ‖
        ≤ ‖Complex.exp (ρ * y) * omega δ ρ‖ + ‖kappa0 ρ‖ := norm_sub_le _ _
      _ = E * o + k := by rw [norm_mul, hexp]
  have hkC : k ≤ C := by nlinarith
  have hkr : k * r ≤ C := by nlinarith
  have hEo : E * o ≤ E * C := mul_le_mul_of_nonneg_left hω hE0
  have hCE : C ≤ C * E := by nlinarith
  rw [norm_div]
  refine (div_le_div_of_nonneg_right hnum hr0.le).trans ?_
  set a := ⌊|ρ.im|⌋₊ with ha
  have har : (a : ℝ) ≤ r := (Nat.floor_le (abs_nonneg _)).trans (Complex.abs_im_le_norm ρ)
  rcases Nat.eq_zero_or_pos a with h0 | hpos
  · have hwt : wt δ a = 2 := by simp [wt, h0]
    rw [hwt, div_le_iff₀ hr0]
    have h1 : E * o + k ≤ 2 * (C * E) := by linarith
    have h2 : 0 ≤ C * E := mul_nonneg hC0 hE0
    nlinarith
  · have hne : a ≠ 0 := by omega
    have hwt : wt δ a = min (1 / (a : ℝ)) (1 / (δ * (a : ℝ) ^ 2)) := by simp [wt, hne]
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast hpos
    have ha0 : (0 : ℝ) < a := by linarith
    have hr1 : 1 ≤ r := le_trans ha1 har
    have hCE0 : 0 ≤ C * E := mul_nonneg hC0 hE0
    have hCEr : C * E ≤ C * E * r := le_mul_of_one_le_right hCE0 hr1
    -- first bound
    have m1 : (E * o + k) * a ≤ 2 * (C * E) * r := by
      have t1 : E * o * a ≤ E * C * r := mul_le_mul hEo har ha0.le (mul_nonneg hE0 hC0)
      have t2 : k * a ≤ k * r := mul_le_mul_of_nonneg_left har hk0
      nlinarith
    -- second bound
    have m2 : (E * o + k) * (δ * (a : ℝ) ^ 2) ≤ 2 * (C * E) * r := by
      have ha2 : (a : ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ ha0.le har 2
      have t1 : o * (δ * (a : ℝ) ^ 2) ≤ C * r := by
        calc o * (δ * (a : ℝ) ^ 2) ≤ o * (δ * r ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha2 hδ.le) ho0
          _ = o * (δ * r) * r := by ring
          _ ≤ C * r := mul_le_mul_of_nonneg_right hω2 hr0.le
      have t1' : E * (o * (δ * (a : ℝ) ^ 2)) ≤ E * (C * r) := mul_le_mul_of_nonneg_left t1 hE0
      have t2 : k * (δ * (a : ℝ) ^ 2) ≤ C * r := by
        calc k * (δ * (a : ℝ) ^ 2) ≤ k * (1 * r ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hδ1 ha2 (by positivity) (by norm_num)) hk0
          _ = k * r * r := by ring
          _ ≤ C * r := mul_le_mul_of_nonneg_right hkr hr0.le
      have t3 : C * r ≤ C * E * r := by nlinarith
      nlinarith
    have hmin : (E * o + k) / r ≤ 2 * (C * E) * min (1 / (a : ℝ)) (1 / (δ * (a : ℝ) ^ 2)) := by
      rw [div_le_iff₀ hr0]
      rcases min_choice (1 / (a : ℝ)) (1 / (δ * (a : ℝ) ^ 2)) with h | h
      · rw [h, show 2 * (C * E) * (1 / (a : ℝ)) * r = 2 * (C * E) * r / a by ring,
          le_div_iff₀ ha0]
        exact m1
      · rw [h, show 2 * (C * E) * (1 / (δ * (a : ℝ) ^ 2)) * r
            = 2 * (C * E) * r / (δ * (a : ℝ) ^ 2) by ring, le_div_iff₀ (by positivity)]
        exact m2
    have hmin0 : 0 ≤ min (1 / (a : ℝ)) (1 / (δ * (a : ℝ) ^ 2)) :=
      le_min (by positivity) (by positivity)
    rw [hwt]
    nlinarith [mul_nonneg hCE0 hmin0]

end JMV.PsiChi1
