/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
AsympCor/Main.lean — Corollary 1.3 from Theorem 1.1 and the mixing lemma.
-/
import Mathlib
import JMVExpander.Iface
import JMVExpander.AsympCor.Core

noncomputable section

namespace JMV.AsympCor

/-- `r^t ≤ N⁻²` from `r ≤ L^(-γ)` and `2·log N ≤ γ·t·log L` -/
theorem pow_le_inv_sq {r L γ N : ℝ} {t : ℕ} (hr0 : 0 ≤ r) (hL : 1 < L) (hN : 0 < N)
    (hr : r ≤ L ^ (-γ)) (ht : 2 * Real.log N ≤ γ * (t * Real.log L)) : r ^ t ≤ (N ^ 2)⁻¹ := by
  have hL0 : 0 < L := by linarith
  calc r ^ t ≤ (L ^ (-γ)) ^ t := pow_le_pow_left₀ hr0 hr t
    _ = L ^ (-γ * t) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    _ = Real.exp (Real.log L * (-γ * t)) := Real.rpow_def_of_pos hL0 _
    _ ≤ Real.exp (-(2 * Real.log N)) := Real.exp_le_exp.2 (by nlinarith)
    _ = (N ^ 2)⁻¹ := by rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hN, sq]

/-- `n/N − p·√n ≥ n/(2N)` when `p ≤ N⁻²`, `N ≥ 2` -/
theorem final_ineq {N p : ℝ} {n : ℕ} (hN : 2 ≤ N) (hp : p ≤ (N ^ 2)⁻¹) :
    1 / 2 * ((n : ℝ) / N) ≤ (n : ℝ) / N - p * Real.sqrt n := by
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hN0 : 0 < N := by linarith
  have hsq : Real.sqrt n ≤ n := by
    have h1 : (n:ℝ) ≤ (n:ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · have : (1:ℝ) ≤ n := by exact_mod_cast h
        nlinarith
    calc Real.sqrt n ≤ Real.sqrt ((n:ℝ) ^ 2) := Real.sqrt_le_sqrt h1
      _ = n := Real.sqrt_sq hn0
  have hinv : N⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hN0 two_pos]
    linarith
  have h1 : p * Real.sqrt n ≤ (N ^ 2)⁻¹ * n :=
    mul_le_mul hp hsq (Real.sqrt_nonneg _) (inv_nonneg.2 (sq_nonneg N))
  have h2 : (N ^ 2)⁻¹ * n = ((n:ℝ) / N) * N⁻¹ := by rw [div_eq_mul_inv]; ring
  have h3 : ((n:ℝ) / N) * N⁻¹ ≤ ((n:ℝ) / N) * (1 / 2) :=
    mul_le_mul_of_nonneg_left hinv (div_nonneg hn0 hN0.le)
  linarith

/-- **Corollary 1.3** (K = ℚ) from Theorem 1.1 and the mixing lemma. -/
theorem cor13_of (h : Iface.Thm11) (hm : Iface.MixingLemma) : Iface.Cor13 := by
  intro B hB
  obtain ⟨C₀, hC₀, hT⟩ := h
  obtain ⟨X, hX4, hcore⟩ := core B C₀ hB hC₀
  have hB2 : 0 < B - 2 := by linarith
  have hBne : B ≠ 0 := by linarith
  refine ⟨8 / (B - 2), div_pos (by norm_num) hB2, ⌈Real.exp X⌉₊, ?_⟩
  intro q _ hq x hx t ht v S
  have hqX : Real.exp X ≤ (q:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hq)
  have hq0 : (0:ℝ) < q := lt_of_lt_of_le (Real.exp_pos X) hqX
  have hLX : X ≤ Real.log q := by
    have := Real.log_le_log (Real.exp_pos X) hqX
    rwa [Real.log_exp] at this
  have hL4 : (4:ℝ) ≤ Real.log q := hX4.trans hLX
  have hL0 : (0:ℝ) ≤ Real.log q := by linarith
  have hLB : Real.log q ≤ Real.log q ^ B :=
    Real.self_le_rpow_of_one_le (by linarith) (by linarith)
  have hxX : X ≤ x := hLX.trans (hLB.trans hx)
  have hx2 : (2:ℝ) ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  obtain ⟨hdeg, heig⟩ := hT q x hx2
  have hlogmul : Real.log (x * q) = Real.log x + Real.log q := Real.log_mul hx0.ne' hq0.ne'
  rw [hlogmul] at hdeg heig
  obtain ⟨hkpos, hratio⟩ := hcore x hxX (Real.log q) hL0 hx (deg q x) hdeg
  have hk : 0 < deg q x := Nat.cast_pos.1 hkpos
  have hc0 : 0 ≤ C₀ * Real.sqrt x * (Real.log x + Real.log q) :=
    mul_nonneg (mul_nonneg hC₀.le (Real.sqrt_nonneg x))
      (add_nonneg (Real.log_nonneg (by linarith)) hL0)
  have hr0 : 0 ≤ C₀ * Real.sqrt x * (Real.log x + Real.log q) / (deg q x : ℝ) :=
    div_nonneg hc0 hkpos.le
  have hmix := hm q x _ hk hc0 heig t v S
  refine le_trans ?_ hmix
  have hq3 : 2 < q := by
    have h1 : X + 1 ≤ Real.exp X := Real.add_one_le_exp X
    have h2 : (5:ℝ) ≤ q := by linarith
    have h3 : 5 ≤ q := by exact_mod_cast h2
    omega
  have hN2 : (2:ℝ) ≤ (q.totient : ℝ) := by
    obtain ⟨m, hm'⟩ := Nat.totient_even hq3
    have hpos : 0 < q.totient := Nat.totient_pos.2 (by omega)
    have h1 : 2 ≤ q.totient := by omega
    exact_mod_cast h1
  apply final_ineq hN2
  have hlogL : 0 < Real.log (Real.log q) := Real.log_pos (by linarith)
  refine pow_le_inv_sq (L := Real.log q) (N := (q.totient : ℝ)) (γ := (B - 2) / 4) hr0
    (by linarith) (by linarith) ?_ ?_
  · refine hratio.trans ?_
    have hLBpos : 0 < Real.log q ^ B := Real.rpow_pos_of_pos (by linarith) B
    have h1 := Real.rpow_le_rpow_of_nonpos hLBpos hx (z := -(1 / 4 - B⁻¹ / 2))
      (by have := delta_pos hB; linarith)
    have h2 : (Real.log q ^ B) ^ (-(1 / 4 - B⁻¹ / 2)) = Real.log q ^ (-((B - 2) / 4)) := by
      rw [← Real.rpow_mul hL0]
      congr 1
      linear_combination (1 / 2 : ℝ) * mul_inv_cancel₀ hBne
    rw [h2] at h1
    exact h1
  · rw [div_le_iff₀ hlogL] at ht
    have hC : 8 / (B - 2) * (B - 2) = 8 := div_mul_cancel₀ _ hB2.ne'
    have h1 : (B - 2) / 4 * (8 / (B - 2) * Real.log q.totient) = 2 * Real.log q.totient := by
      linear_combination (Real.log q.totient / 4) * hC
    have h2 := mul_le_mul_of_nonneg_left ht (by linarith : (0:ℝ) ≤ (B - 2) / 4)
    linarith

end JMV.AsympCor

#print axioms JMV.AsympCor.cor13_of
