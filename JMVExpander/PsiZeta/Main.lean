/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
PsiZeta/Main.lean — von Koch under RH:  ψ(x) − x ≪ √x·log² x  (`Iface.PsiZeta`).
Sandwich ψ(e^y) ≤ Re smoothPsi(δ,y) ≤ ψ(e^{y+δ}) at y and at y − δ with δ = e^{−y/2}.
-/
import Mathlib
import JMVExpander.Iface
import JMVExpander.PsiZeta.Smooth

set_option linter.all false

noncomputable section

namespace JMV.PsiZeta

open Zeta23 ChebyshevBias

/-- the sandwich of CB/FT.lean for coefficients 1, in terms of `Chebyshev.psi`. -/
lemma sandwich (y δ : ℝ) (hδ : 0 < δ) :
    Chebyshev.psi (Real.exp y) ≤ (smoothPsi (fun _ => 1) δ y).re ∧
    (smoothPsi (fun _ => 1) δ y).re ≤ Chebyshev.psi (Real.exp (y + δ)) := by
  have hs := ChebyshevBias.smoothPsi_sandwich (fun _ => (1 : ℝ)) (fun _ => zero_le_one) y δ hδ
  simp only [mul_one, Complex.ofReal_one] at hs
  exact hs

lemma abs_re_sub_le (z : ℂ) (a : ℝ) : |z.re - a| ≤ ‖z - (a : ℂ)‖ := by
  have := Complex.abs_re_le_norm (z - (a : ℂ))
  simpa using this

/-- large x = e^y, y ≥ 2. -/
theorem psi_exp_bound (hRH : OnLine zetaZeroConfig) : ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y →
    |Chebyshev.psi (Real.exp y) - Real.exp y| ≤ C * Real.exp (y / 2) * y ^ 2 := by
  obtain ⟨C, hC, hb⟩ := smooth_bound hRH
  refine ⟨1 + 3 * C, by positivity, ?_⟩
  intro y hy
  set E : ℝ := Real.exp (y / 2) with hE
  set δ : ℝ := Real.exp (-(y / 2)) with hδdef
  have hδ : 0 < δ := Real.exp_pos _
  have hδ1 : δ ≤ 1 := by
    rw [hδdef]; exact Real.exp_le_one_iff.mpr (by linarith)
  have hE1 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by linarith)
  have hE0 : 0 < E := by linarith
  have hEδ : Real.exp y * δ = E := by
    rw [hδdef, hE, ← Real.exp_add]; congr 1; ring
  -- L = log 3 + y/2
  have h3 : 3 / δ = 3 * E := by
    rw [hδdef, hE, Real.exp_neg, div_inv_eq_mul]
  have hL : Real.log (3 / δ) = Real.log 3 + y / 2 := by
    rw [h3, Real.log_mul (by norm_num) hE0.ne', hE, Real.log_exp]
  have hlog3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have hlog30 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hL2 : Real.log (3 / δ) ^ 2 ≤ 9 / 4 * y ^ 2 := by
    rw [hL]
    have h1 : Real.log 3 + y / 2 ≤ 3 / 2 * y := by linarith
    have h0 : 0 ≤ Real.log 3 + y / 2 := by linarith
    calc (Real.log 3 + y / 2) ^ 2 ≤ (3 / 2 * y) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = 9 / 4 * y ^ 2 := by ring
  have hLsq0 : 0 ≤ Real.log (3 / δ) ^ 2 := sq_nonneg _
  -- the common remainder bound
  have hR : ∀ y' : ℝ, 1 ≤ y' → y' ≤ y →
      ‖smoothPsi (fun _ => 1) δ y' - (Real.exp y' : ℂ)‖ ≤ C * (E + E * (9 / 4 * y ^ 2) + y) := by
    intro y' hy1 hy'
    refine (hb y' δ hy1 hδ hδ1).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    have e1 : Real.exp y' * δ ≤ E := by
      rw [← hEδ]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hy') hδ.le
    have e2 : Real.exp (y' / 2) ≤ E := by rw [hE]; exact Real.exp_le_exp.mpr (by linarith)
    have e3 : Real.exp (y' / 2) * Real.log (3 / δ) ^ 2 ≤ E * (9 / 4 * y ^ 2) :=
      mul_le_mul e2 hL2 hLsq0 hE0.le
    linarith
  have hy2 : 4 ≤ y ^ 2 := by nlinarith
  have hP4 : E ≤ E * y ^ 2 / 4 := by
    have := mul_le_mul_of_nonneg_left hy2 hE0.le
    linarith
  have hPy : y ≤ E * y ^ 2 / 2 := by
    have h1 : y ≤ y ^ 2 / 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right hE1 (sq_nonneg y)
    linarith
  have hRbar : C * (E + E * (9 / 4 * y ^ 2) + y) ≤ 3 * C * (E * y ^ 2) := by
    have : E + E * (9 / 4 * y ^ 2) + y ≤ 3 * (E * y ^ 2) := by linarith
    calc C * (E + E * (9 / 4 * y ^ 2) + y) ≤ C * (3 * (E * y ^ 2)) :=
          mul_le_mul_of_nonneg_left this hC.le
      _ = 3 * C * (E * y ^ 2) := by ring
  -- upper bound
  have hup : Chebyshev.psi (Real.exp y) - Real.exp y ≤ C * (E + E * (9 / 4 * y ^ 2) + y) := by
    have h1 := (sandwich y δ hδ).1
    have h2 := (abs_le.mp ((abs_re_sub_le _ _).trans (hR y (by linarith) le_rfl))).2
    linarith
  -- lower bound
  have hlow : Real.exp y - Chebyshev.psi (Real.exp y)
      ≤ E + C * (E + E * (9 / 4 * y ^ 2) + y) := by
    have h1 := (sandwich (y - δ) δ hδ).2
    rw [sub_add_cancel] at h1
    have h2 := (abs_le.mp ((abs_re_sub_le _ _).trans (hR (y - δ) (by linarith) (by linarith)))).1
    have h3 : Real.exp y - E ≤ Real.exp (y - δ) := by
      have h4 := Real.add_one_le_exp (-δ)
      have h5 : Real.exp (y - δ) = Real.exp y * Real.exp (-δ) := by
        rw [← Real.exp_add]; congr 1
      rw [h5, ← hEδ]
      nlinarith [Real.exp_pos y]
    linarith
  rw [abs_le]
  constructor <;> nlinarith

/-- **von Koch under RH**: `ψ(x) − x ≪ √x·log² x`. -/
theorem psiZeta (hRH : Iface.OnLineZeta) : Iface.PsiZeta := by
  unfold Iface.PsiZeta
  obtain ⟨C₁, hC₁, hbig⟩ := psi_exp_bound hRH
  set D : ℝ := Real.log 4 + 4 with hD
  have hD4 : 4 ≤ D := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num); linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C₀ : ℝ := D * Real.exp 2 / Real.log 2 ^ 2 with hC₀
  have hC₀pos : 0 < C₀ := by positivity
  refine ⟨C₁ + C₀, by positivity, ?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  have hsq1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr (by linarith)
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hmain0 : 0 ≤ Real.sqrt x * Real.log x ^ 2 := by positivity
  rcases le_or_gt 2 (Real.log x) with hy | hy
  · have h := hbig (Real.log x) hy
    rw [Real.exp_log hx0] at h
    have hsqrt : Real.exp (Real.log x / 2) = Real.sqrt x := by
      have e : x = Real.exp (Real.log x / 2) ^ 2 := by
        rw [sq, ← Real.exp_add, add_halves, Real.exp_log hx0]
      conv_rhs => rw [e]
      rw [Real.sqrt_sq (Real.exp_pos _).le]
    rw [hsqrt] at h
    calc |Chebyshev.psi x - x| ≤ C₁ * Real.sqrt x * Real.log x ^ 2 := h
      _ = C₁ * (Real.sqrt x * Real.log x ^ 2) := by ring
      _ ≤ (C₁ + C₀) * (Real.sqrt x * Real.log x ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hmain0
      _ = (C₁ + C₀) * Real.sqrt x * Real.log x ^ 2 := by ring
  · have hxe : x < Real.exp 2 := (Real.log_lt_iff_lt_exp hx0).mp hy
    have hpsi := Chebyshev.psi_le_const_mul_self hx0.le
    have hpsi0 := Chebyshev.psi_nonneg x
    have habs : |Chebyshev.psi x - x| ≤ D * Real.exp 2 := by
      have hDx : D * x ≤ D * Real.exp 2 := mul_le_mul_of_nonneg_left hxe.le (by linarith)
      rw [abs_le]
      constructor
      · nlinarith
      · linarith
    have hlow : Real.log 2 ^ 2 ≤ Real.sqrt x * Real.log x ^ 2 := by
      have h1 : Real.log 2 ^ 2 ≤ Real.log x ^ 2 := pow_le_pow_left₀ hl2.le hlogx 2
      nlinarith [sq_nonneg (Real.log x)]
    have hC₀e : C₀ * Real.log 2 ^ 2 = D * Real.exp 2 := by
      rw [hC₀]; field_simp
    calc |Chebyshev.psi x - x| ≤ D * Real.exp 2 := habs
      _ = C₀ * Real.log 2 ^ 2 := hC₀e.symm
      _ ≤ C₀ * (Real.sqrt x * Real.log x ^ 2) := mul_le_mul_of_nonneg_left hlow hC₀pos.le
      _ ≤ (C₁ + C₀) * (Real.sqrt x * Real.log x ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hmain0
      _ = (C₁ + C₀) * Real.sqrt x * Real.log x ^ 2 := by ring

end JMV.PsiZeta

end

#print axioms JMV.PsiZeta.zero_sum_bound
#print axioms JMV.PsiZeta.psiZeta
