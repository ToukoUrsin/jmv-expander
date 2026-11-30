/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
CharSum/Theta.lean — from ψ(x,χ) to θ(x,χ) = Σ_{p ≤ x} χ(p) log p, and the prime character sum
for primitive characters.
-/
import Mathlib
import JMVExpander.Iface
import JMVExpander.CharSum.Abel

open Finset Real

noncomputable section

namespace JMV.CharSum

/-- the hypothesis of `Iface.PsiChiPrimitive` for a given constant -/
def PsiBound (C : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive → ∀ x : ℝ, 2 ≤ x →
    ‖∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖
      ≤ C * Real.sqrt x * Real.log x * Real.log (x * q)

/-- `θ(t,χ) = Σ_{p ≤ t} χ(p) log p` -/
def thetaChi {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ n ∈ Icc 0 ⌊t⌋₊, (if n.Prime then χ (n : ZMod q) * ((log (n : ℝ) : ℝ) : ℂ) else 0)

/-- `‖ψ(x,χ) − θ(x,χ)‖ ≤ ψ(x) − θ(x)` -/
theorem norm_psiChi_sub_thetaChi_le {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) :
    ‖∑ n ∈ Ioc 0 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) - thetaChi χ x‖
      ≤ Chebyshev.psi x - Chebyshev.theta x := by
  have e : thetaChi χ x = ∑ n ∈ Ioc 0 ⌊x⌋₊,
      (if n.Prime then χ (n : ZMod q) * ((log (n : ℝ) : ℝ) : ℂ) else 0) := by
    unfold thetaChi
    symm
    refine sum_subset Ioc_subset_Icc_self fun n hn hn' ↦ ?_
    have h0 : n = 0 := by
      simp only [mem_Icc, mem_Ioc] at hn hn'
      omega
    simp [h0, Nat.not_prime_zero]
  rw [e, ← sum_sub_distrib, Chebyshev.psi, Chebyshev.theta, sum_filter, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ ?_)
  split_ifs with h
  · rw [ArithmeticFunction.vonMangoldt_apply_prime h]
    have h0 : ((log (n : ℝ) : ℝ) : ℂ) * χ (n : ZMod q) - χ (n : ZMod q) * ((log (n : ℝ) : ℝ) : ℂ)
        = 0 := by ring
    rw [h0, norm_zero, sub_self]
  · rw [sub_zero, sub_zero, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)

theorem one_le_log_mul {t : ℝ} {q : ℕ} (ht : 2 ≤ t) (hq : 1 < q) : 1 ≤ log (t * q) := by
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have h4 : (4:ℝ) ≤ t * q := by nlinarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_three]

/-- `‖θ(t,χ)‖ ≤ (C+2)·√t·log t·log(tq)` for primitive χ mod q > 1 -/
theorem norm_thetaChi_le {C : ℝ} (hb : PsiBound C) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hprim : χ.IsPrimitive) {t : ℝ} (ht : 2 ≤ t) :
    ‖thetaChi χ t‖ ≤ (C + 2) * √t * log t * log (t * q) := by
  have h1 := hb q χ hq hprim t ht
  have h2 := norm_psiChi_sub_thetaChi_le χ t
  have h3 := Chebyshev.psi_sub_theta_le (x := t) (by linarith)
  have hL := one_le_log_mul ht hq
  have hlt : 0 ≤ log t := log_nonneg (by linarith)
  have h4 : 2 * √t * log t ≤ 2 * √t * log t * log (t * q) :=
    le_mul_of_one_le_right (by positivity) hL
  have h5 : ‖thetaChi χ t‖
      ≤ ‖∑ n ∈ Ioc 0 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖
        + ‖∑ n ∈ Ioc 0 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)
            - thetaChi χ t‖ := by
    have := norm_sub_le
      (∑ n ∈ Ioc 0 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))
      (∑ n ∈ Ioc 0 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) - thetaChi χ t)
    rwa [sub_sub_cancel] at this
  calc ‖thetaChi χ t‖ ≤ C * √t * log t * log (t * q) + 2 * √t * log t * log (t * q) := by
        linarith
    _ = (C + 2) * √t * log t * log (t * q) := by ring

/-- the prime character sum for primitive χ mod q > 1 -/
theorem primeSum_primitive_le {C : ℝ} (hC : 0 < C) (hb : PsiBound C) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hprim : χ.IsPrimitive) {x : ℝ} (hx : 2 ≤ x) :
    ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, χ (p : ZMod q)‖
      ≤ 2 * ((C + 2) * (1 + 2 / log 2) * √x * log (x * q)) := by
  have hL : 0 ≤ log (x * q) := le_trans zero_le_one (one_le_log_mul hx hq)
  refine norm_prime_sum_le (fun n ↦ χ (n : ZMod q)) hx (by linarith) hL fun t ht ht' ↦ ?_
  have h := norm_thetaChi_le hb q χ hq hprim ht
  have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hmono : log (t * q) ≤ log (x * q) :=
    log_le_log (by nlinarith) (mul_le_mul_of_nonneg_right ht' hq0.le)
  have hlt : 0 ≤ log t := log_nonneg (by linarith)
  calc _ ≤ (C + 2) * √t * log t * log (t * q) := h
    _ ≤ (C + 2) * √t * log t * log (x * q) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)

end JMV.CharSum
