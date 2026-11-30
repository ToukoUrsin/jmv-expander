/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
PsiChi1/Main.lean — ψ(x,χ) ≪ √x·log x·log(xq) under GRH, uniformly in q and the primitive χ mod q
(Iwaniec–Kowalski Thm 5.15 for Dirichlet L-functions): `Iface.PsiChiPrimitive` from `Iface.OnLineChi`.
Smoothed explicit formula at δ = e^{−y/2} = 1/√x (Smooth.lean), de-smoothing (Desmooth.lean); x < e separately.
-/
import Mathlib
import JMVExpander.Iface
import JMVExpander.PsiChi1.Smooth
import JMVExpander.PsiChi1.Desmooth

noncomputable section

namespace JMV.PsiChi1

open ChebyshevBias ArithmeticFunction

/-- trivial bound, used for small x -/
lemma trivial_bound {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 1 ≤ x) :
    ‖∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ (n : ZMod q)‖ ≤ x * Real.log x := by
  have hbd : ∀ n ∈ Finset.Ioc 0 ⌊x⌋₊, ‖(vonMangoldt n : ℂ) * χ (n : ZMod q)‖ ≤ Real.log x := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
    have h1 : (n : ℝ) ≤ x := (Nat.cast_le.mpr hn.2).trans (Nat.floor_le (by linarith))
    have hΛ0 : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
    have hΛ : vonMangoldt n ≤ Real.log n := vonMangoldt_le_log
    have h2 : Real.log n ≤ Real.log x := Real.log_le_log hn0 h1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛ0]
    calc vonMangoldt n * ‖χ (n : ZMod q)‖ ≤ vonMangoldt n * 1 :=
          mul_le_mul_of_nonneg_left (χ.norm_le_one _) hΛ0
      _ ≤ Real.log x := by linarith
  have h := norm_sum_le_of_le (Finset.Ioc 0 ⌊x⌋₊) hbd
  rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (Real.log_nonneg hx))

/-- the logarithms: with T = ⌈R⌉, log R = y/2, y ≥ 1, q ≥ 2. -/
lemma logs_le {R y Q : ℝ} (hR1 : 1 ≤ R) (hy : 1 ≤ y) (hlogR : Real.log R = y / 2) (hQ : 2 ≤ Q) :
    (5 + Real.log (⌈R⌉₊ : ℝ)) * Real.log (Q * ((⌈R⌉₊ : ℝ) + 4)) ≤ 21 * (y * (y + Real.log Q)) := by
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hTR : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
  have hTR1 : (⌈R⌉₊ : ℝ) < R + 1 := Nat.ceil_lt_add_one (by linarith)
  set T : ℝ := (⌈R⌉₊ : ℝ) with hT
  have hT1 : (1 : ℝ) ≤ T := le_trans hR1 hTR
  have hl2 := Real.log_two_gt_d9
  have hlQ : Real.log 2 ≤ Real.log Q := Real.log_le_log (by norm_num) hQ
  have hlogT : Real.log T ≤ 1 + y / 2 := by
    have h1 : Real.log T ≤ Real.log (2 * R) := Real.log_le_log (by linarith) (by linarith)
    have e1 : Real.log (2 * R) = Real.log 2 + y / 2 := by
      rw [Real.log_mul (by norm_num) (by linarith), hlogR]
    have := Real.log_two_lt_d9
    linarith
  have hlogT0 : 0 ≤ Real.log T := Real.log_nonneg hT1
  have h6 : Real.log 6 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h4 := Real.exp_one_gt_d9
    nlinarith
  have hlogqT : Real.log (Q * (T + 4)) ≤ 3 * (y + Real.log Q) := by
    have h1 : Real.log (Q * (T + 4)) ≤ Real.log (Q * (6 * R)) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hQ0.le)
    have e1 : Real.log (Q * (6 * R)) = Real.log Q + (Real.log 6 + y / 2) := by
      rw [Real.log_mul hQ0.ne' (by positivity), Real.log_mul (by norm_num) (by linarith), hlogR]
    linarith
  have hlogqT0 : 0 ≤ Real.log (Q * (T + 4)) := Real.log_nonneg (by nlinarith)
  have h1 : 5 + Real.log T ≤ 7 * y := by linarith
  calc (5 + Real.log T) * Real.log (Q * (T + 4)) ≤ (7 * y) * (3 * (y + Real.log Q)) :=
        mul_le_mul h1 hlogqT hlogqT0 (by linarith)
    _ = 21 * (y * (y + Real.log Q)) := by ring

/-- the de-smoothing error at δ with x·δ = R -/
lemma desmooth_arith {x δ R y L : ℝ} (hx0 : 0 < x) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hxδ : x * δ = R)
    (hR1 : 1 ≤ R) (hy : 1 ≤ y) (hL1 : 1 ≤ L) :
    (x * (Real.exp δ - 1) + 1) * (y + δ) ≤ 6 * (R * y * L) := by
  have he : Real.exp δ - 1 ≤ 2 * δ := by
    have := Real.abs_exp_sub_one_le (x := δ) (by rw [abs_of_pos hδ0]; exact hδ1)
    rw [abs_of_pos hδ0] at this
    exact (le_abs_self _).trans this
  have h1 : x * (Real.exp δ - 1) ≤ 2 * R := by
    have h := mul_le_mul_of_nonneg_left he hx0.le
    have e : x * (2 * δ) = 2 * R := by rw [← hxδ]; ring
    linarith
  have h2 : x * (Real.exp δ - 1) + 1 ≤ 3 * R := by linarith
  have h3 : y + δ ≤ 2 * y := by linarith
  have h4 : 0 ≤ x * (Real.exp δ - 1) + 1 := by
    have : 0 ≤ Real.exp δ - 1 := by linarith [Real.add_one_le_exp δ]
    positivity
  calc (x * (Real.exp δ - 1) + 1) * (y + δ) ≤ (3 * R) * (2 * y) :=
        mul_le_mul h2 h3 (by linarith) (by linarith)
    _ = 6 * (R * y * 1) := by ring
    _ ≤ 6 * (R * y * L) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL1 (by positivity)) (by norm_num)

/-- the final combination -/
lemma combine {K R y L X S D : ℝ} (hK : 0 < K) (hR1 : 1 ≤ R) (hy : 1 ≤ y) (hL1 : 1 ≤ L)
    (hS : S ≤ K * (y + 1 + R * X)) (hX : X ≤ 21 * (y * L)) (hD : D ≤ 6 * (R * y * L)) :
    S + D ≤ (23 * K + 6) * R * y * L := by
  have hRL : 1 ≤ R * L := one_le_mul_of_one_le_of_one_le hR1 hL1
  have h0 : y + 1 ≤ 2 * (R * y * L) := by
    have : y * 1 ≤ y * (R * L) := mul_le_mul_of_nonneg_left hRL (by linarith)
    have e : y * (R * L) = R * y * L := by ring
    linarith
  have h1 : R * X ≤ 21 * (R * y * L) := by
    have := mul_le_mul_of_nonneg_left hX (by linarith : (0 : ℝ) ≤ R)
    have e : R * (21 * (y * L)) = 21 * (R * y * L) := by ring
    linarith
  have h2 : K * (y + 1 + R * X) ≤ K * (23 * (R * y * L)) :=
    mul_le_mul_of_nonneg_left (by linarith) hK.le
  have e : (23 * K + 6) * R * y * L = K * (23 * (R * y * L)) + 6 * (R * y * L) := by ring
  linarith

/-- **ψ(x,χ) ≪ √x·log x·log(xq)** for primitive χ mod q > 1, absolute constant, under GRH. -/
theorem psiChiPrimitive (hGRH : Iface.OnLineChi) : Iface.PsiChiPrimitive := by
  obtain ⟨K, hK, hsm⟩ := smoothPsi_le
  refine ⟨23 * K + 6, by positivity, ?_⟩
  intro q _ χ hq hprim x hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hl2 := Real.log_two_gt_d9
  have hy2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hy0 : 0 < Real.log x := by linarith
  have hlq : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) hq2
  have hLsplit : Real.log (x * q) = Real.log x + Real.log q := Real.log_mul hx0.ne' hq0.ne'
  have hL1 : 1 ≤ Real.log (x * q) := by linarith
  have hR1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr (by linarith)
  rcases lt_or_ge (Real.log x) 1 with hsmall | hbig
  · -- x < e : trivial bound
    have hx3 : x ≤ 3 := by
      have h1 : x < Real.exp 1 := by
        rw [← Real.exp_log hx0]; exact Real.exp_lt_exp.mpr hsmall
      have := Real.exp_one_lt_d9
      linarith
    have h := trivial_bound χ (by linarith : (1 : ℝ) ≤ x)
    have hRL : 1 ≤ Real.sqrt x * Real.log (x * q) := one_le_mul_of_one_le_of_one_le hR1 hL1
    calc ‖∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ (n : ZMod q)‖
        ≤ x * Real.log x := h
      _ ≤ 3 * Real.log x := mul_le_mul_of_nonneg_right hx3 hy0.le
      _ ≤ (23 * K + 6) * Real.log x := mul_le_mul_of_nonneg_right (by linarith) hy0.le
      _ = (23 * K + 6) * Real.log x * 1 := by ring
      _ ≤ (23 * K + 6) * Real.log x * (Real.sqrt x * Real.log (x * q)) :=
          mul_le_mul_of_nonneg_left hRL (by positivity)
      _ = (23 * K + 6) * Real.sqrt x * Real.log x * Real.log (x * q) := by ring
  · -- x ≥ e : smoothed explicit formula with δ = e^{−y/2}
    have hOn := hGRH q χ hq hprim
    have hδ0 : 0 < Real.exp (-(Real.log x / 2)) := Real.exp_pos _
    have hδ1 : Real.exp (-(Real.log x / 2)) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    have hexpy : Real.exp (Real.log x) = x := Real.exp_log hx0
    have hE : Real.exp (Real.log x / 2) = Real.sqrt x := by rw [Real.exp_half, hexpy]
    have hδE : 1 / Real.exp (-(Real.log x / 2)) = Real.sqrt x := by
      rw [Real.exp_neg, one_div, inv_inv, hE]
    have hxδ : x * Real.exp (-(Real.log x / 2)) = Real.sqrt x := by
      rw [← hE]
      nth_rewrite 1 [← hexpy]
      rw [← Real.exp_add]; congr 1; ring
    have hlogR : Real.log (Real.sqrt x) = Real.log x / 2 := by rw [← hE, Real.log_exp]
    have hTR : Real.sqrt x ≤ (⌈Real.sqrt x⌉₊ : ℝ) := Nat.le_ceil _
    have hT1 : 1 ≤ ⌈Real.sqrt x⌉₊ := by
      have : (1 : ℝ) ≤ (⌈Real.sqrt x⌉₊ : ℝ) := le_trans hR1 hTR
      exact_mod_cast this
    have hsmooth := hsm q χ hq hprim hOn (Real.log x) (Real.exp (-(Real.log x / 2)))
      ⌈Real.sqrt x⌉₊ hbig hδ0 hδ1 hT1 (by rw [hδE]; exact hTR)
    rw [hE] at hsmooth
    have hc : ∀ n : ℕ, ‖(fun n : ℕ => χ (n : ZMod q)) n‖ ≤ 1 := fun n => χ.norm_le_one _
    have hds := desmooth (fun n : ℕ => χ (n : ZMod q)) hc hy0.le hδ0
    rw [hexpy] at hds
    have hX := logs_le hR1 hbig hlogR hq2
    rw [← hLsplit] at hX
    have hD := desmooth_arith hx0 hδ0 hδ1 hxδ hR1 hbig hL1
    have htri : ‖∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ (n : ZMod q)‖
        ≤ ‖smoothPsi (fun n => χ (n : ZMod q)) (Real.exp (-(Real.log x / 2))) (Real.log x)‖
          + ‖smoothPsi (fun n => χ (n : ZMod q)) (Real.exp (-(Real.log x / 2))) (Real.log x)
              - ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ (n : ZMod q)‖ := by
      have := norm_sub_le
        (smoothPsi (fun n => χ (n : ZMod q)) (Real.exp (-(Real.log x / 2))) (Real.log x))
        (smoothPsi (fun n => χ (n : ZMod q)) (Real.exp (-(Real.log x / 2))) (Real.log x)
          - ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ (n : ZMod q))
      rwa [sub_sub_cancel] at this
    exact htri.trans (combine hK hR1 hbig hL1 hsmooth hX (hds.trans hD))

end JMV.PsiChi1

#print axioms JMV.PsiChi1.psiChiPrimitive
