/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Asymp/Main.lean — (1.7) of Theorem 1.1 from (1.5)+(1.6): `thm117_of`, and the degree lower bound
`deg_lower` (k ≥ x / log x for x ≥ x₀(B)), with an explicit threshold `x0 B C`.
-/
import Mathlib
import JMVExpander.Asymp.Basic

noncomputable section

namespace JMV.Asymp

/-- the gap exponent `δ = (1/2 − 1/B)/2`, so that `1/2 + 1/B + 2δ = 1` -/
def del (B : ℝ) : ℝ := (1 / 2 - 1 / B) / 2

/-- `M = 2·C·(B+1)/δ` -/
def Mc (B C : ℝ) : ℝ := 2 * (C * (B + 1)) / del B

/-- the explicit threshold `x₀(B, C) = max 9 (M^{1/δ})` -/
def x0 (B C : ℝ) : ℝ := max 9 (Mc B C ^ (1 / del B))

theorem del_pos {B : ℝ} (hB : 2 < B) : 0 < del B := by
  unfold del
  have h : 1 / B < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hB
  linarith

theorem nine_le_x0 (B C : ℝ) : (9:ℝ) ≤ x0 B C := le_max_left _ _

/-- for `x ≥ x₀`: `C(B+1)·x^{1/2+1/B}·log x ≤ x − 4` -/
theorem key_ineq {B C x : ℝ} (hB : 2 < B) (hC : 0 < C) (hx : x0 B C ≤ x) :
    C * ((B + 1) * x ^ (1 / 2 + 1 / B)) * Real.log x ≤ x - 4 := by
  have hd : 0 < del B := del_pos hB
  have hB1 : 0 < B + 1 := by linarith
  have hK : 0 < C * (B + 1) := mul_pos hC hB1
  have hx9 : (9:ℝ) ≤ x := (nine_le_x0 B C).trans hx
  have hx0 : 0 < x := by linarith
  have hM0 : 0 < Mc B C := div_pos (mul_pos (by norm_num) hK) hd
  have hxM : Mc B C ^ (1 / del B) ≤ x := (le_max_right _ _).trans hx
  have h1 : Mc B C ≤ x ^ del B := by
    calc Mc B C = (Mc B C ^ (1 / del B)) ^ del B := by
          rw [one_div, Real.rpow_inv_rpow hM0.le hd.ne']
      _ ≤ x ^ del B := Real.rpow_le_rpow (Real.rpow_nonneg hM0.le _) hxM hd.le
  have h2 : Real.log x ≤ x ^ del B / del B := Real.log_le_rpow_div hx0.le hd
  have hxd : 0 < x ^ del B := Real.rpow_pos_of_pos hx0 _
  have hxe : 0 < x ^ (1 / 2 + 1 / B) := Real.rpow_pos_of_pos hx0 _
  have h3 : x ^ (1 / 2 + 1 / B) * x ^ del B * x ^ del B = x := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
    have e : 1 / 2 + 1 / B + del B + del B = 1 := by
      unfold del
      ring
    rw [e, Real.rpow_one]
  have h4 : C * ((B + 1) * x ^ (1 / 2 + 1 / B)) * Real.log x
      ≤ C * ((B + 1) * x ^ (1 / 2 + 1 / B)) * (x ^ del B / del B) :=
    mul_le_mul_of_nonneg_left h2 (mul_pos hC (mul_pos hB1 hxe)).le
  have hM2 : Mc B C / 2 = C * (B + 1) / del B := by
    unfold Mc
    ring
  have h5 : C * ((B + 1) * x ^ (1 / 2 + 1 / B)) * (x ^ del B / del B)
      = (Mc B C / 2) * (x ^ (1 / 2 + 1 / B) * x ^ del B) := by
    rw [hM2]
    ring
  have h6 : (Mc B C / 2) * (x ^ (1 / 2 + 1 / B) * x ^ del B)
      ≤ (x ^ del B / 2) * (x ^ (1 / 2 + 1 / B) * x ^ del B) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_pos hxe hxd).le
  have h7 : (x ^ del B / 2) * (x ^ (1 / 2 + 1 / B) * x ^ del B) = x / 2 := by
    calc (x ^ del B / 2) * (x ^ (1 / 2 + 1 / B) * x ^ del B)
        = (x ^ (1 / 2 + 1 / B) * x ^ del B * x ^ del B) / 2 := by ring
      _ = x / 2 := by rw [h3]
  linarith

/-- explicit form of the degree lower bound: from (1.5) with constant `C`, `k ≥ x / log x` for
`x ≥ x0 B C` in the range `(log q)^B ≤ x` -/
theorem deg_lower_explicit {B C : ℝ} (hB : 2 < B) (hC : 0 < C)
    (h11 : ∀ (q : ℕ) [NeZero q] (x : ℝ), 2 ≤ x →
      |(deg q x : ℝ) - 2 * li x| ≤ C * Real.sqrt x * Real.log (x * q))
    (q : ℕ) [NeZero q] (x : ℝ) (hx : x0 B C ≤ x) (hq : Real.log q ^ B ≤ x) :
    x / Real.log x ≤ deg q x := by
  have hx9 : (9:ℝ) ≤ x := (nine_le_x0 B C).trans hx
  have hx2 : (2:ℝ) ≤ x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have h1 := (abs_le.mp (h11 q x hx2)).1
  have h2 := err_le hB q hx2 hq
  have h3 := key_ineq hB hC hx
  have h4 := li_ge hx2
  have h6 : C * Real.sqrt x * Real.log (x * q) ≤ C * ((B + 1) * x ^ (1 / 2 + 1 / B)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 hC.le
  have h7 : C * ((B + 1) * x ^ (1 / 2 + 1 / B)) ≤ (x - 4) / Real.log x := by
    rw [le_div_iff₀ hL]
    exact h3
  have e1 : (x - 2) / Real.log x = x / Real.log x - 2 / Real.log x := sub_div _ _ _
  have e2 : (x - 4) / Real.log x = x / Real.log x - 4 / Real.log x := sub_div _ _ _
  have e3 : 4 / Real.log x = 2 * (2 / Real.log x) := by ring
  linarith

/-- the degree lower bound: under Theorem 1.1, `k = |S_x| ≥ x / log x` for `x ≥ x₀(B)` in the range
`(log q)^B ≤ x` -/
theorem deg_lower (h : Iface.Thm11) (B : ℝ) (hB : 2 < B) :
    ∃ x₀ : ℝ, 2 ≤ x₀ ∧ ∀ (q : ℕ) [NeZero q] (x : ℝ), x₀ ≤ x → Real.log q ^ B ≤ x →
      x / Real.log x ≤ deg q x := by
  obtain ⟨C, hC, hT⟩ := h
  refine ⟨x0 B C, le_trans (by norm_num) (nine_le_x0 B C), ?_⟩
  intro q _ x hx hq
  refine deg_lower_explicit hB hC ?_ q x hx hq
  intro q _ x hx
  exact (hT q x hx).1

/-- (1.7) of Theorem 1.1 -/
theorem thm117_of (h : Iface.Thm11) : Iface.Thm117 := by
  intro B hB
  obtain ⟨C, hC, hT⟩ := h
  have hB0 : 0 < B := by linarith
  have hB1 : 0 < B + 1 := by linarith
  have he0 : (0:ℝ) < 1 / 2 + 1 / B := by positivity
  have hX : (9:ℝ) ≤ x0 B C := nine_le_x0 B C
  have hc1 : 0 < C * (B + 1) * (2:ℝ) ^ (1 / 2 + 1 / B) :=
    mul_pos (mul_pos hC hB1) (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨max (C * (B + 1) * (2:ℝ) ^ (1 / 2 + 1 / B)) (2 * x0 B C), lt_max_of_lt_left hc1, ?_⟩
  intro q _ x hx2 hq χ hχ
  have hk := norm_eigenvalue_le_deg q x χ
  have hR : 0 ≤ (deg q x : ℝ) * Real.log (deg q x) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hRe : 0 ≤ ((deg q x : ℝ) * Real.log (deg q x)) ^ (1 / 2 + 1 / B) := Real.rpow_nonneg hR _
  have hx0 : 0 < x := by linarith
  rcases le_or_gt (x0 B C) x with hx | hx
  · -- large x: k ≥ x / log x ≥ √x, so k·log k ≥ x/2
    have hdl : x / Real.log x ≤ deg q x := by
      refine deg_lower_explicit hB hC ?_ q x hx hq
      intro q _ x hx
      exact (hT q x hx).1
    have hx9 : (9:ℝ) ≤ x := hX.trans hx
    have hL : 0 < Real.log x := Real.log_pos (by linarith)
    have hsq : Real.log x ≤ Real.sqrt x := log_le_sqrt hx0
    have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    have hy : Real.sqrt x ≤ x / Real.log x := by
      rw [le_div_iff₀ hL]
      calc Real.sqrt x * Real.log x ≤ Real.sqrt x * Real.sqrt x :=
            mul_le_mul_of_nonneg_left hsq hs0.le
        _ = x := hss
    have hk1 : Real.sqrt x ≤ deg q x := hy.trans hdl
    have hk0 : (0:ℝ) < deg q x := hs0.trans_le hk1
    have hlogk : Real.log x / 2 ≤ Real.log (deg q x) := by
      rw [← Real.log_sqrt hx0.le]
      exact Real.log_le_log hs0 hk1
    have hxL : x / 2 = x / Real.log x * (Real.log x / 2) := by
      field_simp
    have hklk : x / 2 ≤ (deg q x : ℝ) * Real.log (deg q x) := by
      rw [hxL]
      exact mul_le_mul hdl hlogk (by linarith) hk0.le
    have hpow : (x / 2) ^ (1 / 2 + 1 / B)
        ≤ ((deg q x : ℝ) * Real.log (deg q x)) ^ (1 / 2 + 1 / B) :=
      Real.rpow_le_rpow (by linarith) hklk he0.le
    have hxe : x ^ (1 / 2 + 1 / B) = (2:ℝ) ^ (1 / 2 + 1 / B) * (x / 2) ^ (1 / 2 + 1 / B) := by
      rw [← Real.mul_rpow (by norm_num) (by linarith)]
      congr 1
      ring
    have hlam := (hT q x hx2).2 χ hχ
    have herr := err_le hB q hx2 hq
    calc ‖eigenvalue q x χ‖ ≤ C * Real.sqrt x * Real.log (x * q) := hlam
      _ = C * (Real.sqrt x * Real.log (x * q)) := mul_assoc _ _ _
      _ ≤ C * ((B + 1) * x ^ (1 / 2 + 1 / B)) := mul_le_mul_of_nonneg_left herr hC.le
      _ = C * (B + 1) * (2:ℝ) ^ (1 / 2 + 1 / B) * (x / 2) ^ (1 / 2 + 1 / B) := by
          rw [hxe]
          ring
      _ ≤ C * (B + 1) * (2:ℝ) ^ (1 / 2 + 1 / B)
            * ((deg q x : ℝ) * Real.log (deg q x)) ^ (1 / 2 + 1 / B) :=
          mul_le_mul_of_nonneg_left hpow hc1.le
      _ ≤ max (C * (B + 1) * (2:ℝ) ^ (1 / 2 + 1 / B)) (2 * x0 B C)
            * ((deg q x : ℝ) * Real.log (deg q x)) ^ (1 / 2 + 1 / B) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hRe
  · -- small x: trivial bound |λ| ≤ k ≤ 2x < 2x₀
    have hkx : (deg q x : ℝ) ≤ 2 * x := deg_le q hx0.le
    by_cases hk0 : deg q x = 0
    · have hk0' : (deg q x : ℝ) = 0 := by exact_mod_cast hk0
      rw [hk0'] at hk ⊢
      rw [zero_mul, Real.zero_rpow he0.ne', mul_zero]
      exact hk
    · have hk2 : 2 ≤ deg q x := by
        unfold deg at hk0 ⊢
        omega
      have hk2' : (2:ℝ) ≤ deg q x := by exact_mod_cast hk2
      have hlog : Real.log 2 ≤ Real.log (deg q x) := Real.log_le_log (by norm_num) hk2'
      have hlk : (0.69:ℝ) ≤ Real.log (deg q x) := by
        have := Real.log_two_gt_d9
        linarith
      have h1 : (1:ℝ) ≤ (deg q x : ℝ) * Real.log (deg q x) := by
        calc (1:ℝ) ≤ 2 * 0.69 := by norm_num
          _ ≤ (deg q x : ℝ) * Real.log (deg q x) :=
            mul_le_mul hk2' hlk (by norm_num) (by linarith)
      have h2 : (1:ℝ) ≤ ((deg q x : ℝ) * Real.log (deg q x)) ^ (1 / 2 + 1 / B) :=
        Real.one_le_rpow h1 he0.le
      calc ‖eigenvalue q x χ‖ ≤ deg q x := hk
        _ ≤ 2 * x0 B C := by linarith
        _ = 2 * x0 B C * 1 := (mul_one _).symm
        _ ≤ 2 * x0 B C * ((deg q x : ℝ) * Real.log (deg q x)) ^ (1 / 2 + 1 / B) :=
            mul_le_mul_of_nonneg_left h2 (by linarith)
        _ ≤ max (C * (B + 1) * (2:ℝ) ^ (1 / 2 + 1 / B)) (2 * x0 B C)
              * ((deg q x : ℝ) * Real.log (deg q x)) ^ (1 / 2 + 1 / B) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hRe

end JMV.Asymp

#print axioms JMV.Asymp.deg_lower
#print axioms JMV.Asymp.thm117_of
