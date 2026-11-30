/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
PsiZeta/Smooth.lean — under RH, the smoothed Chebyshev sum is close to e^y:
  ‖smoothPsi 1 δ y − e^y‖ ≤ C·(e^y·δ + e^{y/2}·log²(3/δ) + y)      (1 ≤ y, 0 < δ ≤ 1).
Inputs: the smoothed explicit formula for ζ (CB/SmoothZeta), omega_bounds (CB/Cutoffs), the local zero
count of ζ, and the generic zero-sum lemma (ZeroSum.lean).
-/
import Mathlib
import JMVExpander.Iface
import JMVExpander.PsiZeta.ZeroSum
import JMVExpander.CB.SmoothZeta
import JMVExpander.CB.Cutoffs
import JMVExpander.CB.FT
import JMVExpander.CB.GammaTermB

set_option linter.all false

noncomputable section

namespace JMV.PsiZeta

open Zeta23 ChebyshevBias

/-- the smoothed explicit formula for ζ (all four base facts are proved in CB/). -/
theorem smoothEF_zeta' : SmoothEF (fun _ => 1) zetaZeroConfig 1 :=
  ChebyshevBias.smoothEF_zeta ChebyshevBias.testK_smooth ChebyshevBias.paperFT_testK
    ChebyshevBias.omega_bounds (ChebyshevBias.b_gammaTerm_bound ChebyshevBias.testK_smooth)

/-- one zero term of the explicit formula, on the line. -/
lemma term_norm_le {Z : ZeroConfig} (hOn : OnLine Z) {Cω : ℝ} (hC0 : 0 ≤ Cω) {δ : ℝ} (hδ : 0 < δ)
    {ρ : ℂ} (hρ : ρ ∈ Z.carrier) (h1 : ‖omega δ ρ‖ ≤ Cω) (h2 : ‖omega δ ρ‖ * (δ * ‖ρ‖) ≤ Cω)
    (y : ℝ) :
    ‖(Z.mult ρ : ℂ) * (Complex.exp (ρ * y) * omega δ ρ / ρ)‖
      ≤ Cω * Real.exp (y / 2) * ((Z.mult ρ : ℝ) * G δ ρ) := by
  have hr0 : 0 < ‖ρ‖ := by linarith [ZeroSums.onLine_half_le_norm hOn hρ]
  have hre : (ρ * (y : ℂ)).re = y / 2 := by
    rw [Complex.re_mul_ofReal, hOn ρ hρ]; ring
  have hG : ‖omega δ ρ‖ / ‖ρ‖ ≤ Cω * G δ ρ := by
    unfold G
    rw [mul_min_of_nonneg _ _ hC0]
    refine le_min ?_ ?_
    · rw [mul_one_div]
      exact div_le_div_of_nonneg_right h1 hr0.le
    · rw [mul_one_div, div_le_div_iff₀ hr0 (by positivity)]
      calc ‖omega δ ρ‖ * (δ * ‖ρ‖ ^ 2) = ‖omega δ ρ‖ * (δ * ‖ρ‖) * ‖ρ‖ := by ring
        _ ≤ Cω * ‖ρ‖ := mul_le_mul_of_nonneg_right h2 hr0.le
  have hm : (0 : ℝ) ≤ Z.mult ρ := Nat.cast_nonneg _
  have hE : 0 < Real.exp (y / 2) := Real.exp_pos _
  rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_exp, hre]
  calc (Z.mult ρ : ℝ) * (Real.exp (y / 2) * ‖omega δ ρ‖ / ‖ρ‖)
      = (Z.mult ρ : ℝ) * Real.exp (y / 2) * (‖omega δ ρ‖ / ‖ρ‖) := by ring
    _ ≤ (Z.mult ρ : ℝ) * Real.exp (y / 2) * (Cω * G δ ρ) :=
        mul_le_mul_of_nonneg_left hG (by positivity)
    _ = Cω * Real.exp (y / 2) * ((Z.mult ρ : ℝ) * G δ ρ) := by ring

/-- **RH ⟹ smoothPsi(δ,y) = e^y + O(e^y δ + e^{y/2} log²(3/δ) + y).** -/
theorem smooth_bound (hRH : OnLine zetaZeroConfig) : ∃ C : ℝ, 0 < C ∧
    ∀ y δ : ℝ, 1 ≤ y → 0 < δ → δ ≤ 1 →
      ‖smoothPsi (fun _ => 1) δ y - (Real.exp y : ℂ)‖
        ≤ C * (Real.exp y * δ + Real.exp (y / 2) * Real.log (3 / δ) ^ 2 + y) := by
  have hEF := smoothEF_zeta'
  unfold SmoothEF at hEF
  obtain ⟨CE, hEF⟩ := hEF
  have hω := ChebyshevBias.omega_bounds
  unfold ChebyshevBias.Iface.B_omega_bounds at hω
  obtain ⟨Cω, hω⟩ := hω
  obtain ⟨K, hK, hZS⟩ := zero_sum_bound
  obtain ⟨A₀, hA₀, hloc⟩ := Zeta23.RvM.zetaZeroConfig_local_count
  have hC0 : 0 ≤ Cω :=
    (norm_nonneg _).trans (hω 1 one_pos le_rfl 0 (by simp) (by simp)).1
  have hA0 : 0 ≤ A₀ := by linarith
  have hCKA : 0 ≤ Cω * K * A₀ := by positivity
  refine ⟨|CE| + Cω + Cω * K * A₀ + 1, by positivity, ?_⟩
  intro y δ hy hδ hδ1
  obtain ⟨hS, hmain⟩ := hEF y δ hy hδ hδ1
  obtain ⟨hGs, hGle⟩ := hZS zetaZeroConfig hRH A₀ 0 hA0 le_rfl
    (fun t => by rw [zero_add]; exact hloc t) δ hδ hδ1
  rw [zero_add] at hGle
  set L : ℝ := Real.log (3 / δ) with hL
  set E : ℝ := Real.exp (y / 2) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have h3δ : 3 ≤ 3 / δ := by rw [le_div_iff₀ hδ]; nlinarith
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  set T : zetaZeroConfig.carrier → ℂ := fun ρ =>
    (zetaZeroConfig.mult ρ : ℂ) * (Complex.exp ((ρ : ℂ) * y) * omega δ ρ / (ρ : ℂ)) with hTdef
  have hT : ∀ ρ : zetaZeroConfig.carrier,
      ‖T ρ‖ ≤ Cω * E * ((zetaZeroConfig.mult (ρ : ℂ) : ℝ) * G δ ρ) := by
    intro ρ
    have hre : 0 ≤ (ρ : ℂ).re ∧ (ρ : ℂ).re ≤ 1 := by
      rw [hRH ρ ρ.2]; constructor <;> norm_num
    have hb := hω δ hδ hδ1 (ρ : ℂ) hre.1 hre.2
    exact term_norm_le hRH hC0 hδ ρ.2 hb.1 hb.2.2.1 y
  have hnS : Summable fun ρ => ‖T ρ‖ :=
    Summable.of_nonneg_of_le (fun ρ => norm_nonneg _) hT (hGs.mul_left _)
  have hSum : ‖∑' ρ, T ρ‖ ≤ Cω * E * (K * A₀ * L * L) := by
    calc ‖∑' ρ, T ρ‖ ≤ ∑' ρ, ‖T ρ‖ := norm_tsum_le_tsum_norm hnS
      _ ≤ ∑' ρ : zetaZeroConfig.carrier,
            Cω * E * ((zetaZeroConfig.mult (ρ : ℂ) : ℝ) * G δ ρ) :=
          hnS.tsum_le_tsum hT (hGs.mul_left _)
      _ = Cω * E * ∑' ρ : zetaZeroConfig.carrier,
            (zetaZeroConfig.mult (ρ : ℂ) : ℝ) * G δ ρ := tsum_mul_left
      _ ≤ Cω * E * (K * A₀ * L * L) := mul_le_mul_of_nonneg_left hGle (by positivity)
  have hω1 : ‖omega δ 1 - 1‖ ≤ Cω * δ := by
    have := (hω δ hδ hδ1 1 (by simp) (by simp)).2.1
    simpa using this
  have hdec : smoothPsi (fun _ => 1) δ y - (Real.exp y : ℂ)
      = (smoothPsi (fun _ => 1) δ y - (1 * (Real.exp y : ℂ) * omega δ 1 - ∑' ρ, T ρ))
        + ((Real.exp y : ℂ) * (omega δ 1 - 1) - ∑' ρ, T ρ) := by ring
  have hpole : ‖(Real.exp y : ℂ) * (omega δ 1 - 1)‖ ≤ Real.exp y * (Cω * δ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos y)]
    exact mul_le_mul_of_nonneg_left hω1 (Real.exp_pos y).le
  have htri : ‖smoothPsi (fun _ => 1) δ y - (Real.exp y : ℂ)‖
      ≤ CE * (E / y + y) + Real.exp y * (Cω * δ) + Cω * E * (K * A₀ * L * L) := by
    rw [hdec]
    refine (norm_add_le _ _).trans ?_
    have h2 := norm_sub_le ((Real.exp y : ℂ) * (omega δ 1 - 1)) (∑' ρ, T ρ)
    linarith
  refine htri.trans ?_
  have hy0 : 0 < y := by linarith
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have hEy : E / y ≤ E * L ^ 2 := by
    calc E / y ≤ E := div_le_self hE0.le hy
      _ ≤ E * L ^ 2 := le_mul_of_one_le_right hE0.le hL2
  have ha : 0 ≤ Real.exp y * δ := by positivity
  have hb : 0 ≤ E * L ^ 2 := by positivity
  have hCE : CE * (E / y + y) ≤ |CE| * (E * L ^ 2 + y) :=
    (mul_le_mul_of_nonneg_right (le_abs_self CE) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg CE))
  have hCEa := abs_nonneg CE
  nlinarith [mul_nonneg hCEa ha, mul_nonneg hC0 hb, mul_nonneg hC0 hy0.le, mul_nonneg hCKA ha,
    mul_nonneg hCKA hy0.le]

end JMV.PsiZeta

end
