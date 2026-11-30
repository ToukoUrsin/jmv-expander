/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
AsympCor/Core.lean — real-analysis core of Corollary 1.3: for x large (depending on B, C₀ only) and
L ≥ 0 with L^B ≤ x, any k with |k − 2 li x| ≤ c := C₀ √x (log x + L) satisfies k > 0 and
c / k ≤ x^(−δ), δ = 1/4 − 1/(2B) = (B−2)/(4B).
-/
import Mathlib
import JMVExpander.Iface
import JMVExpander.PrimeLi.Li

noncomputable section

namespace JMV.AsympCor

open Filter Asymptotics

/-- eventually `log x ≤ c * x ^ r` -/
theorem exists_log_le_rpow (r c : ℝ) (hr : 0 < r) (hc : 0 < c) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → Real.log x ≤ c * x ^ r := by
  have h := ((isLittleO_log_rpow_atTop hr).def hc).and (eventually_ge_atTop (0:ℝ))
  obtain ⟨X, hX⟩ := eventually_atTop.1 h
  refine ⟨X, fun x hx => ?_⟩
  obtain ⟨h1, h0⟩ := hX x hx
  have h2 : ‖x ^ r‖ = x ^ r := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0 r)]
  rw [h2] at h1
  calc Real.log x ≤ |Real.log x| := le_abs_self _
    _ = ‖Real.log x‖ := (Real.norm_eq_abs _).symm
    _ ≤ c * x ^ r := h1

theorem inv_lt_half {B : ℝ} (hB : 2 < B) : B⁻¹ < 1 / 2 := by
  have hBpos : 0 < B := by linarith
  have h1 : B⁻¹ * B = 1 := inv_mul_cancel₀ hBpos.ne'
  nlinarith [mul_pos (inv_pos.2 hBpos) (sub_pos.2 hB)]

theorem delta_pos {B : ℝ} (hB : 2 < B) : 0 < 1 / 4 - B⁻¹ / 2 := by
  have := inv_lt_half hB
  linarith

/-- the core estimate -/
theorem core (B C₀ : ℝ) (hB : 2 < B) (hC₀ : 0 < C₀) :
    ∃ X : ℝ, 4 ≤ X ∧ ∀ x : ℝ, X ≤ x → ∀ L : ℝ, 0 ≤ L → L ^ B ≤ x → ∀ k : ℝ,
      |k - 2 * JMV.li x| ≤ C₀ * Real.sqrt x * (Real.log x + L) →
      0 < k ∧ C₀ * Real.sqrt x * (Real.log x + L) / k ≤ x ^ (-(1 / 4 - B⁻¹ / 2)) := by
  have hBpos : 0 < B := by linarith
  have hBinv : 0 < B⁻¹ := inv_pos.2 hBpos
  have hδpos : 0 < 1 / 4 - B⁻¹ / 2 := delta_pos hB
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / 4 - B⁻¹ / 2 := ⟨_, rfl⟩
  rw [← hδ] at hδpos ⊢
  obtain ⟨X₁, hX₁⟩ := exists_log_le_rpow B⁻¹ 1 hBinv one_pos
  obtain ⟨X₂, hX₂⟩ := exists_log_le_rpow δ (1 / (4 * C₀)) hδpos (by positivity)
  refine ⟨max 4 (max X₁ X₂), le_max_left _ _, ?_⟩
  intro x hx L hL hLx k hk
  have hx4 : (4:ℝ) ≤ x := (le_max_left _ _).trans hx
  have hx1 : X₁ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx2 : X₂ ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hm := JMV.PrimeLi.li_ge (x := x) (by linarith)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt x := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = x ^ B⁻¹ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = x ^ δ := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg x
  have ha0 : 0 < a := ha ▸ Real.rpow_pos_of_pos hx0 _
  have hd0 : 0 < d := hd ▸ Real.rpow_pos_of_pos hx0 _
  have hd1 : 1 ≤ d := hd ▸ Real.one_le_rpow (by linarith) hδpos.le
  have hprod : s * a * d * d = x := by
    rw [hs, ha, hd, Real.sqrt_eq_rpow, ← Real.rpow_add hx0, ← Real.rpow_add hx0,
      ← Real.rpow_add hx0]
    have h1 : (1:ℝ) / 2 + B⁻¹ + δ + δ = 1 := by rw [hδ]; ring
    rw [h1, Real.rpow_one]
  have hneg : x ^ (-δ) = d⁻¹ := by rw [hd, Real.rpow_neg hx0.le]
  have h1 : Real.log x ≤ a := by
    have := hX₁ x hx1
    rw [one_mul] at this
    exact ha ▸ this
  have h2 : 4 * C₀ * Real.log x ≤ d := by
    have h3 := hX₂ x hx2
    rw [← hd] at h3
    have h4 : 0 < 4 * C₀ := by positivity
    have h5 := mul_le_mul_of_nonneg_left h3 h4.le
    have h6 : 4 * C₀ * (1 / (4 * C₀) * d) = d := by field_simp
    linarith
  have hL' : L ≤ a := by
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hL B) hLx hBinv.le
    rw [Real.rpow_rpow_inv hL hBpos.ne'] at h3
    exact ha ▸ h3
  rw [← hs] at hk ⊢
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = C₀ * s * (Real.log x + L) := ⟨_, rfl⟩
  rw [← hc] at hk ⊢
  have hc0 : 0 ≤ c := hc ▸ mul_nonneg (mul_nonneg hC₀.le hs0) (add_nonneg hlog.le hL)
  have hclog : c * Real.log x ≤ s * a * d / 2 := by
    have h3 : c * Real.log x ≤ C₀ * s * (a + a) * Real.log x := by
      rw [hc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add h1 hL') (mul_nonneg hC₀.le hs0)) hlog.le
    have h4 : C₀ * s * (a + a) * Real.log x = s * a * (4 * C₀ * Real.log x) / 2 := by ring
    have h5 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hs0 ha0.le)
    linarith
  have hdx : d⁻¹ * x = s * a * d := by
    calc d⁻¹ * x = d⁻¹ * (s * a * d * d) := by rw [hprod]
      _ = s * a * d := by field_simp
  have hdinv_pos : 0 < d⁻¹ := inv_pos.2 hd0
  have hdinv_le : d⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd1
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = (x - 2) / Real.log x := ⟨_, rfl⟩
  rw [← hmdef] at hm
  have hm0 : 0 < m := hmdef ▸ div_pos (by linarith) hlog
  have hcm : c ≤ d⁻¹ * m := by
    rw [hmdef, ← mul_div_assoc, le_div_iff₀ hlog]
    have h3 : d⁻¹ * (x / 2) ≤ d⁻¹ * (x - 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hdinv_pos.le
    have h4 : d⁻¹ * (x / 2) = s * a * d / 2 := by rw [← hdx]; ring
    linarith
  have hk1 : 2 * m - c ≤ k := by
    have := (abs_le.1 hk).1
    linarith
  have hkm : m ≤ k := by
    have := mul_le_mul_of_nonneg_right hdinv_le hm0.le
    linarith
  have hkpos : 0 < k := lt_of_lt_of_le hm0 hkm
  refine ⟨hkpos, ?_⟩
  rw [hneg, div_le_iff₀ hkpos]
  nlinarith [mul_le_mul_of_nonneg_left hk1 hdinv_pos.le, mul_nonneg (sub_nonneg.2 hdinv_le) hc0]

end JMV.AsympCor
