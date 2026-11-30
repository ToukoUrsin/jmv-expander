/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
PsiChi1/Smooth.lean — the smoothed twisted Chebyshev sum under GRH, uniformly in q:
‖smoothPsi χ δ y‖ ≤ K·(y + 1 + e^{y/2}·(5 + log T)·log(q(T+4))),  T ≥ 1/δ,  K absolute.
From Zeta23's explicit formula at testK y δ (template: CB/SmoothChi.lean `smoothEF_of_lit`), the q-uniform local
zero count, and the explicit q-free Gamma-term bound of CB/GammaTermB.lean.
-/
import Mathlib
import JMVExpander.Iface
import JMVExpander.CB.Cutoffs
import JMVExpander.CB.FT
import JMVExpander.CB.GammaTermB
import JMVExpander.CB.SmoothChi
import JMVExpander.PsiChi1.Window
import JMVExpander.PsiChi1.ZeroTerm

noncomputable section

namespace JMV.PsiChi1

open ChebyshevBias Zeta23 Zeta23.ThmE

/-- three windows of the uniform local count are at most 3·A₀·log(q(a+4)) -/
lemma three_windows {A₀ Q : ℝ} (hA₀ : 0 ≤ A₀) (hQ : 0 < Q) (a : ℕ) :
    A₀ * Real.log (Q * (|(a : ℝ) - 1| + 3)) + A₀ * Real.log (Q * (|(a : ℝ)| + 3))
      + A₀ * Real.log (Q * (|(-(a : ℝ) - 1)| + 3)) ≤ 3 * A₀ * Real.log (Q * ((a : ℝ) + 4)) := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h1 : |(a : ℝ) - 1| ≤ a + 1 := by rw [abs_le]; constructor <;> linarith
  have h2 : |(a : ℝ)| = a := abs_of_nonneg ha
  have h3 : |(-(a : ℝ) - 1)| = a + 1 := by rw [abs_of_neg (by linarith)]; ring
  have m : ∀ u : ℝ, 0 ≤ u → u ≤ (a : ℝ) + 1 →
      Real.log (Q * (u + 3)) ≤ Real.log (Q * ((a : ℝ) + 4)) := fun u hu0 hu =>
    Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hQ.le)
  have e1 := mul_le_mul_of_nonneg_left (m _ (abs_nonneg _) h1) hA₀
  have e2 := mul_le_mul_of_nonneg_left (m _ (abs_nonneg _) (by rw [h2]; linarith)) hA₀
  have e3 := mul_le_mul_of_nonneg_left (m _ (abs_nonneg _) (by rw [h3])) hA₀
  linarith

theorem smoothPsi_le : ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hprim : χ.IsPrimitive), OnLine (LZeros (LSeam_of hq hprim)) →
    ∀ (y δ : ℝ) (T : ℕ), 1 ≤ y → 0 < δ → δ ≤ 1 → 1 ≤ T → 1 / δ ≤ T →
      ‖smoothPsi (fun n => χ (n : ZMod q)) δ y‖
        ≤ K * (y + 1 + Real.exp (y / 2) * ((5 + Real.log T) * Real.log (q * ((T : ℝ) + 4)))) := by
  obtain ⟨C, hC⟩ := ChebyshevBias.omega_bounds
  obtain ⟨A₀, hA₀, hloc⟩ := localCountChi_uniform_proof
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 1 one_pos le_rfl 0 (by simp) (by simp)).1
  have hc : 0 < 1 - Real.exp (-(1 / 2 : ℝ)) := by
    have : Real.exp (-(1 / 2 : ℝ)) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
    rw [Real.exp_zero] at this
    linarith
  set c₀ : ℝ := (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ with hc₀
  have hc₀0 : 0 ≤ c₀ := inv_nonneg.mpr hc.le
  have hA0 : 0 ≤ A₀ := by linarith
  refine ⟨c₀ + 9 * C * A₀ + 1, by positivity, ?_⟩
  intro q _ χ hq hprim hOn y δ T hy hδ hδ1 hT1 hT
  set Z := LZeros (LSeam_of hq hprim) with hZ
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  obtain ⟨hk2, hkc⟩ := ChebyshevBias.testK_smooth y δ hδ
  obtain ⟨hS, hEq⟩ := EF_lit_chi_L hq hprim (testK y δ) hk2 hkc
  rw [SmoothChi.litRHS_eq] at hEq
  set E := Real.exp (y / 2) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  set X := (5 + Real.log T) * Real.log (q * ((T : ℝ) + 4)) with hX
  have hX0 : 0 ≤ X := by
    have h1 : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast hT1)
    have h2 : 0 ≤ Real.log (q * ((T : ℝ) + 4)) :=
      Real.log_nonneg (by nlinarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)])
    positivity
  -- each zero's term
  set g : Z.carrier → ℝ := fun ρ =>
    ‖(Complex.exp ((ρ : ℂ) * y) * omega δ ρ - kappa0 ρ) / (ρ : ℂ)‖ with hg
  have hterm : ∀ ρ : Z.carrier, ‖(Z.mult ρ : ℂ) * paperFT (testK y δ) (gammaOf ρ)‖
      = (Z.mult ρ : ℝ) * g ρ := by
    intro ρ
    have hne : (ρ : ℂ) ≠ 0 := by
      intro h0
      have := hOn ρ ρ.2
      rw [h0] at this
      norm_num at this
    rw [ChebyshevBias.paperFT_testK y δ hy hδ ρ hne, norm_mul, Complex.norm_natCast]
  have hgw : ∀ ρ : Z.carrier, g ρ ≤ 3 * C * E * wt δ ⌊|(ρ : ℂ).im|⌋₊ := fun ρ =>
    term_le hC (by linarith) hδ hδ1 (hOn ρ ρ.2)
  have hB : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (q * (|t| + 3)) := by
    intro t
    rw [hZ, LZeros_N]
    exact hloc q χ hq hprim t
  have hfin : ∀ s : Finset Z.carrier,
      ∑ ρ ∈ s, ‖(Z.mult ρ : ℂ) * paperFT (testK y δ) (gammaOf ρ)‖ ≤ 9 * C * A₀ * E * X := by
    intro s
    obtain ⟨M, hM⟩ := sum_zeros_le Z (fun t => A₀ * Real.log (q * (|t| + 3))) hB
      (fun a => 3 * A₀ * Real.log (q * ((a : ℝ) + 4))) (fun a => three_windows hA0 hq0 a)
      g (fun a => 3 * C * E * wt δ a)
      (fun a => mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC0) hE0) (wt_nonneg hδ a)) hgw s
    rw [Finset.sum_congr rfl fun ρ _ => hterm ρ]
    refine hM.trans ?_
    have hw := wt_sum_le hδ hq2 hT1 hT M
    calc ∑ a ∈ Finset.range M, 3 * C * E * wt δ a * (3 * A₀ * Real.log (q * ((a : ℝ) + 4)))
        = 9 * C * A₀ * E * ∑ a ∈ Finset.range M, wt δ a * Real.log (q * ((a : ℝ) + 4)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ ≤ 9 * C * A₀ * E * X := mul_le_mul_of_nonneg_left hw (by positivity)
  have hsum : Summable fun ρ : Z.carrier => ‖(Z.mult ρ : ℂ) * paperFT (testK y δ) (gammaOf ρ)‖ :=
    summable_of_sum_le (fun _ => norm_nonneg _) hfin
  have hzero : ‖∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * paperFT (testK y δ) (gammaOf ρ)‖
      ≤ 9 * C * A₀ * E * X :=
    (norm_tsum_le_tsum_norm hsum).trans (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hfin)
  have hγ : ‖gammaTerm (parity χ) q (testK y δ)‖ ≤ c₀ * (y + 1) :=
    gammaTerm_testK_le ChebyshevBias.testK_smooth (parity χ) q (parity_le_one' χ) hq.le y δ hy hδ hδ1
  have hrepr : smoothPsi (fun n => χ (n : ZMod q)) δ y
      = gammaTerm (parity χ) q (testK y δ)
        - ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * paperFT (testK y δ) (gammaOf ρ) := by
    show smoothPsi (coeff χ) δ y = _
    linear_combination hEq
  rw [hrepr]
  have hy0 : 0 ≤ y + 1 := by linarith
  have hEX : 0 ≤ E * X := mul_nonneg hE0 hX0
  calc ‖gammaTerm (parity χ) q (testK y δ)
        - ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * paperFT (testK y δ) (gammaOf ρ)‖
      ≤ c₀ * (y + 1) + 9 * C * A₀ * E * X := (norm_sub_le _ _).trans (add_le_add hγ hzero)
    _ ≤ (c₀ + 9 * C * A₀ + 1) * (y + 1 + E * X) := by
        have h1 : 0 ≤ c₀ * (E * X) := mul_nonneg hc₀0 hEX
        have h2 : 0 ≤ 9 * C * A₀ * (y + 1) := by positivity
        nlinarith

end JMV.PsiChi1
