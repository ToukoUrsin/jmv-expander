/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
PsiChi1/Desmooth.lean — the smoothed sum differs from the sharp one only on (x, x·e^δ):
‖smoothPsi c δ y − Σ_{n ≤ e^y} Λ(n)c(n)‖ ≤ (e^y(e^δ−1)+1)(y+δ) for ‖c n‖ ≤ 1.
-/
import Mathlib
import JMVExpander.CB.Defs

noncomputable section

namespace JMV.PsiChi1

open ChebyshevBias ArithmeticFunction

theorem desmooth (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) {y δ : ℝ} (hy : 0 ≤ y) (hδ : 0 < δ) :
    ‖smoothPsi c δ y - ∑ n ∈ Finset.Ioc 0 ⌊Real.exp y⌋₊, (vonMangoldt n : ℂ) * c n‖
      ≤ (Real.exp y * (Real.exp δ - 1) + 1) * (y + δ) := by
  set f : ℕ → ℂ := fun n =>
    (vonMangoldt n : ℂ) * c n * ((cutW ((Real.log n - y) / δ) : ℝ) : ℂ) with hf
  set N := ⌊Real.exp (y + δ)⌋₊ with hN
  set N0 := ⌊Real.exp y⌋₊ with hN0
  have hNN : N0 ≤ N := Nat.floor_le_floor (Real.exp_le_exp.mpr (by linarith))
  have hNle : (N : ℝ) ≤ Real.exp (y + δ) := Nat.floor_le (Real.exp_pos _).le
  have hN0gt : Real.exp y - 1 < (N0 : ℝ) := Nat.sub_one_lt_floor _
  have hzero : ∀ n ∉ Finset.Ioc 0 N, f n = 0 := by
    intro n hn
    rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hn
    rcases hn with h | h
    · have : n = 0 := by omega
      subst this
      simp [hf]
    · have h1 : Real.exp (y + δ) < n := Nat.lt_of_floor_lt h
      have h2 : y + δ < Real.log n := by
        rw [Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) h1)]; exact h1
      have h3 : cutW ((Real.log n - y) / δ) = 0 := by
        unfold cutW
        apply Real.smoothTransition.zero_of_nonpos
        rw [sub_nonpos, le_div_iff₀ hδ]; linarith
      simp [hf, h3]
  have hone : ∀ n ∈ Finset.Ioc 0 N0, f n = (vonMangoldt n : ℂ) * c n := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
    have h1 : (n : ℝ) ≤ Real.exp y :=
      (Nat.cast_le.mpr hn.2).trans (Nat.floor_le (Real.exp_pos _).le)
    have h2 : Real.log n ≤ y := (Real.log_le_iff_le_exp hn0).mpr h1
    have h3 : cutW ((Real.log n - y) / δ) = 1 := by
      unfold cutW
      apply Real.smoothTransition.one_of_one_le
      have : (Real.log n - y) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      linarith
    simp [hf, h3]
  have hsm : smoothPsi c δ y = ∑ n ∈ Finset.Ioc 0 N, f n := by
    unfold smoothPsi
    exact tsum_eq_sum hzero
  have hsplit : ∑ n ∈ Finset.Ioc 0 N, f n
      = ∑ n ∈ Finset.Ioc 0 N0, (vonMangoldt n : ℂ) * c n + ∑ n ∈ Finset.Ioc N0 N, f n := by
    rw [← Finset.sum_Ioc_consecutive f (Nat.zero_le _) hNN, Finset.sum_congr rfl hone]
  rw [hsm, hsplit, add_sub_cancel_left]
  have hbd : ∀ n ∈ Finset.Ioc N0 N, ‖f n‖ ≤ y + δ := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h1 : (n : ℝ) ≤ Real.exp (y + δ) := (Nat.cast_le.mpr hn.2).trans hNle
    have h2 : Real.log n ≤ y + δ := (Real.log_le_iff_le_exp hn0).mpr h1
    have hΛ0 : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
    have hΛ : vonMangoldt n ≤ Real.log n := vonMangoldt_le_log
    have hw0 : 0 ≤ cutW ((Real.log n - y) / δ) := Real.smoothTransition.nonneg _
    have hw1 : cutW ((Real.log n - y) / δ) ≤ 1 := Real.smoothTransition.le_one _
    have : ‖f n‖ = vonMangoldt n * ‖c n‖ * cutW ((Real.log n - y) / δ) := by
      simp only [hf, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛ0,
        abs_of_nonneg hw0]
    rw [this]
    calc vonMangoldt n * ‖c n‖ * cutW ((Real.log n - y) / δ)
        ≤ vonMangoldt n * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hc n) hΛ0) hw1 hw0 (by linarith)
      _ ≤ y + δ := by linarith
  have h := norm_sum_le_of_le (Finset.Ioc N0 N) hbd
  rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hNN] at h
  refine h.trans ?_
  have hyδ : 0 ≤ y + δ := by linarith
  refine mul_le_mul_of_nonneg_right ?_ hyδ
  rw [Real.exp_add] at hNle
  linarith

end JMV.PsiChi1
