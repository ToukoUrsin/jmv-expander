/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
PsiChi1/Sums.lean — the weight wt δ a (a = ⌊|γ|⌋) and the finite sums
Σ_{a<M} wt δ a · log(Q(a+4)) ≤ (5 + log T)·log(Q(T+4)) for T ≥ 1/δ.
-/
import Mathlib

noncomputable section

namespace JMV.PsiChi1

/-- weight: 2 at a = 0, min(1/a, 1/(δ a²)) for a ≥ 1 -/
def wt (δ : ℝ) (a : ℕ) : ℝ := if a = 0 then 2 else min (1 / (a : ℝ)) (1 / (δ * (a : ℝ) ^ 2))

lemma wt_nonneg {δ : ℝ} (hδ : 0 < δ) (a : ℕ) : 0 ≤ wt δ a := by
  unfold wt
  split_ifs
  · norm_num
  · exact le_min (by positivity) (by positivity)

/-- telescoping bound for a tail sum written with an indicator -/
lemma tele (f F : ℕ → ℝ) (T : ℕ) (hF : ∀ b, T ≤ b → f (b + 1) ≤ F b - F (b + 1)) (M : ℕ) :
    ∑ a ∈ Finset.range M, (if T < a then f a else 0) ≤ F T - F (max T (M - 1)) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    by_cases h : T < m
    · rw [if_pos h]
      obtain ⟨b, rfl⟩ : ∃ b, m = b + 1 := ⟨m - 1, by omega⟩
      have hb : T ≤ b := by omega
      have e1 : max T (b + 1 - 1) = b := by rw [Nat.add_sub_cancel]; exact max_eq_right hb
      have e2 : max T (b + 1 + 1 - 1) = b + 1 := by
        rw [Nat.add_sub_cancel]; exact max_eq_right (by omega)
      rw [e1] at ih
      rw [e2]
      linarith [hF b hb]
    · rw [if_neg h]
      have e1 : max T (m - 1) = T := max_eq_left (by omega)
      have e2 : max T (m + 1 - 1) = T := by rw [Nat.add_sub_cancel]; exact max_eq_left (by omega)
      rw [e1] at ih
      rw [e2]
      linarith

lemma tailA {T : ℕ} (hT : 1 ≤ T) (M : ℕ) :
    ∑ a ∈ Finset.range M, (if T < a then 1 / (a : ℝ) ^ 2 else 0) ≤ 1 / (T : ℝ) := by
  have h := tele (fun a => 1 / (a : ℝ) ^ 2) (fun a => 1 / (a : ℝ)) T (fun b hb => by
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    have e : 1 / (b : ℝ) - 1 / ((b + 1 : ℕ) : ℝ) = 1 / ((b : ℝ) * ((b : ℝ) + 1)) := by
      push_cast; field_simp; ring
    show 1 / ((b + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (b : ℝ) - 1 / ((b + 1 : ℕ) : ℝ)
    rw [e]; push_cast
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)) M
  have h0 : (0 : ℝ) ≤ 1 / ((max T (M - 1) : ℕ) : ℝ) := by positivity
  have h' : ∑ a ∈ Finset.range M, (if T < a then 1 / (a : ℝ) ^ 2 else 0)
      ≤ 1 / (T : ℝ) - 1 / ((max T (M - 1) : ℕ) : ℝ) := h
  linarith

lemma tailB {T : ℕ} (hT : 1 ≤ T) (M : ℕ) :
    ∑ a ∈ Finset.range M, (if T < a then Real.log ((a : ℝ) + 4) / (a : ℝ) ^ 2 else 0)
      ≤ (Real.log ((T : ℝ) + 4) + 1) / (T : ℝ) := by
  have h := tele (fun a => Real.log ((a : ℝ) + 4) / (a : ℝ) ^ 2)
    (fun a => (Real.log ((a : ℝ) + 4) + 1) / (a : ℝ)) T (fun b hb => by
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    show Real.log (((b + 1 : ℕ) : ℝ) + 4) / ((b + 1 : ℕ) : ℝ) ^ 2
      ≤ (Real.log ((b : ℝ) + 4) + 1) / (b : ℝ)
        - (Real.log (((b + 1 : ℕ) : ℝ) + 4) + 1) / ((b + 1 : ℕ) : ℝ)
    push_cast
    set L := Real.log ((b : ℝ) + 1 + 4) with hL
    set L' := Real.log ((b : ℝ) + 4) with hL'
    have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
    have h1 : L - L' ≤ 1 / ((b : ℝ) + 4) := by
      rw [hL, hL', ← Real.log_div (by positivity) (by positivity)]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((b : ℝ) + 1 + 4) / ((b : ℝ) + 4) by positivity)
      have e : ((b : ℝ) + 1 + 4) / ((b : ℝ) + 4) - 1 = 1 / ((b : ℝ) + 4) := by field_simp; ring
      linarith
    have h2 : ((b : ℝ) + 1) * (L - L') ≤ 1 := by
      have h3 : ((b : ℝ) + 1) * (1 / ((b : ℝ) + 4)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; linarith
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h3
    have e : (L' + 1) / (b : ℝ) - (L + 1) / ((b : ℝ) + 1)
        = (1 + L - ((b : ℝ) + 1) * (L - L')) / ((b : ℝ) * ((b : ℝ) + 1)) := by
      field_simp; ring
    rw [e]
    calc L / ((b : ℝ) + 1) ^ 2 ≤ L / ((b : ℝ) * ((b : ℝ) + 1)) :=
          div_le_div_of_nonneg_left hL0 (by positivity) (by nlinarith)
      _ ≤ (1 + L - ((b : ℝ) + 1) * (L - L')) / ((b : ℝ) * ((b : ℝ) + 1)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)) M
  have h0 : (0 : ℝ) ≤ (Real.log (((max T (M - 1) : ℕ) : ℝ) + 4) + 1) / ((max T (M - 1) : ℕ) : ℝ) := by
    have : 0 ≤ Real.log (((max T (M - 1) : ℕ) : ℝ) + 4) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg (max T (M - 1)) : (0 : ℝ) ≤ _)])
    positivity
  have h' : ∑ a ∈ Finset.range M, (if T < a then Real.log ((a : ℝ) + 4) / (a : ℝ) ^ 2 else 0)
      ≤ (Real.log ((T : ℝ) + 4) + 1) / (T : ℝ)
        - (Real.log (((max T (M - 1) : ℕ) : ℝ) + 4) + 1) / ((max T (M - 1) : ℕ) : ℝ) := h
  linarith

lemma harm {T : ℕ} (M : ℕ) :
    ∑ a ∈ Finset.range M, (if 1 ≤ a ∧ a ≤ T then 1 / (a : ℝ) else 0) ≤ 1 + Real.log T := by
  have h1 : ∑ a ∈ Finset.range M, (if 1 ≤ a ∧ a ≤ T then 1 / (a : ℝ) else 0)
      ≤ ∑ a ∈ Finset.Icc 1 T, 1 / (a : ℝ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => by positivity)
    intro a ha
    rw [Finset.mem_filter] at ha
    exact Finset.mem_Icc.mpr ha.2
  have h2 : ∑ a ∈ Finset.Icc 1 T, 1 / (a : ℝ) = ((harmonic T : ℚ) : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast
    exact Finset.sum_congr rfl fun a _ => one_div _
  rw [h2] at h1
  exact h1.trans (harmonic_le_one_add_log T)

/-- the weighted log sum -/
theorem wt_sum_le {δ Q : ℝ} (hδ : 0 < δ) (hQ : 2 ≤ Q) {T : ℕ} (hT1 : 1 ≤ T)
    (hT : 1 / δ ≤ T) (M : ℕ) :
    ∑ a ∈ Finset.range M, wt δ a * Real.log (Q * ((a : ℝ) + 4))
      ≤ (5 + Real.log T) * Real.log (Q * ((T : ℝ) + 4)) := by
  set Λ := Real.log (Q * ((T : ℝ) + 4)) with hΛ
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hT1' : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have hQ0 : 0 < Q := by linarith
  have hlQ : 0 ≤ Real.log Q := Real.log_nonneg (by linarith)
  have hlT : 0 ≤ Real.log T := Real.log_nonneg hT1'
  have hlT4 : 0 ≤ Real.log ((T : ℝ) + 4) := Real.log_nonneg (by linarith)
  have hΛsplit : Λ = Real.log Q + Real.log ((T : ℝ) + 4) := by
    rw [hΛ, Real.log_mul hQ0.ne' (by positivity)]
  have hΛ1 : 1 ≤ Λ := by
    rw [hΛ, Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    nlinarith
  have hmono : ∀ a : ℕ, a ≤ T → Real.log (Q * ((a : ℝ) + 4)) ≤ Λ := fun a ha => by
    have : (a : ℝ) ≤ T := by exact_mod_cast ha
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hlog0 : ∀ a : ℕ, 0 ≤ Real.log (Q * ((a : ℝ) + 4)) := fun a =>
    Real.log_nonneg (by nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)])
  -- termwise bound
  have hterm : ∀ a : ℕ, wt δ a * Real.log (Q * ((a : ℝ) + 4))
      ≤ (if a = 0 then 2 * Λ else 0) + Λ * (if 1 ≤ a ∧ a ≤ T then 1 / (a : ℝ) else 0)
        + (1 / δ) * (Real.log Q * (if T < a then 1 / (a : ℝ) ^ 2 else 0)
          + (if T < a then Real.log ((a : ℝ) + 4) / (a : ℝ) ^ 2 else 0)) := by
    intro a
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have h1 : ¬ (T < 0) := by omega
      have h2 : ¬ (1 ≤ 0 ∧ 0 ≤ T) := by omega
      simp only [if_neg h1, if_neg h2]
      have : wt δ 0 = 2 := by simp [wt]
      rw [this]
      have := hmono 0 (Nat.zero_le _)
      simp only [mul_zero, add_zero, if_true]
      linarith
    · have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
      have hne : a ≠ 0 := by omega
      have hwt : wt δ a = min (1 / (a : ℝ)) (1 / (δ * (a : ℝ) ^ 2)) := by simp [wt, hne]
      rw [if_neg hne, hwt]
      by_cases hTa : T < a
      · have h2 : ¬ (1 ≤ a ∧ a ≤ T) := by omega
        simp only [if_pos hTa, if_neg h2]
        have hsplit : Real.log (Q * ((a : ℝ) + 4)) = Real.log Q + Real.log ((a : ℝ) + 4) :=
          Real.log_mul hQ0.ne' (by positivity)
        calc min (1 / (a : ℝ)) (1 / (δ * (a : ℝ) ^ 2)) * Real.log (Q * ((a : ℝ) + 4))
            ≤ 1 / (δ * (a : ℝ) ^ 2) * Real.log (Q * ((a : ℝ) + 4)) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (hlog0 a)
          _ = 0 + Λ * 0 + (1 / δ) * (Real.log Q * (1 / (a : ℝ) ^ 2)
                + Real.log ((a : ℝ) + 4) / (a : ℝ) ^ 2) := by
              rw [hsplit]; field_simp; ring
      · have h2 : 1 ≤ a ∧ a ≤ T := by omega
        simp only [if_neg hTa, if_pos h2]
        calc min (1 / (a : ℝ)) (1 / (δ * (a : ℝ) ^ 2)) * Real.log (Q * ((a : ℝ) + 4))
            ≤ 1 / (a : ℝ) * Λ :=
              mul_le_mul (min_le_left _ _) (hmono a h2.2) (hlog0 a) (by positivity)
          _ = 0 + Λ * (1 / (a : ℝ)) + (1 / δ) * (Real.log Q * 0 + 0) := by ring
  have hS0 : ∑ a ∈ Finset.range M, (if a = 0 then 2 * Λ else 0) ≤ 2 * Λ := by
    rw [Finset.sum_ite_eq']
    split_ifs <;> linarith
  have hSA := tailA hT1 M
  have hSB := tailB hT1 M
  have hSH := harm (T := T) M
  have hr : (1 / δ) / (T : ℝ) ≤ 1 := by rw [div_le_one hT0]; exact hT
  have hδ' : 0 ≤ 1 / δ := by positivity
  calc ∑ a ∈ Finset.range M, wt δ a * Real.log (Q * ((a : ℝ) + 4))
      ≤ ∑ a ∈ Finset.range M, ((if a = 0 then 2 * Λ else 0)
          + Λ * (if 1 ≤ a ∧ a ≤ T then 1 / (a : ℝ) else 0)
          + (1 / δ) * (Real.log Q * (if T < a then 1 / (a : ℝ) ^ 2 else 0)
            + (if T < a then Real.log ((a : ℝ) + 4) / (a : ℝ) ^ 2 else 0))) :=
        Finset.sum_le_sum fun a _ => hterm a
    _ = ∑ a ∈ Finset.range M, (if a = 0 then 2 * Λ else 0)
          + Λ * ∑ a ∈ Finset.range M, (if 1 ≤ a ∧ a ≤ T then 1 / (a : ℝ) else 0)
          + (1 / δ) * (Real.log Q * ∑ a ∈ Finset.range M, (if T < a then 1 / (a : ℝ) ^ 2 else 0)
            + ∑ a ∈ Finset.range M, (if T < a then Real.log ((a : ℝ) + 4) / (a : ℝ) ^ 2 else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2 * Λ + Λ * (1 + Real.log T)
          + (1 / δ) * (Real.log Q * (1 / (T : ℝ)) + (Real.log ((T : ℝ) + 4) + 1) / (T : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hSH (by linarith : (0 : ℝ) ≤ Λ)
        have h2 := mul_le_mul_of_nonneg_left hSA hlQ
        have h3 := mul_le_mul_of_nonneg_left (add_le_add h2 hSB) hδ'
        linarith
    _ = 2 * Λ + Λ * (1 + Real.log T) + (1 / δ) / (T : ℝ) * (Λ + 1) := by
        rw [hΛsplit]; field_simp; ring
    _ ≤ 2 * Λ + Λ * (1 + Real.log T) + 1 * (Λ + 1) := by
        have := mul_le_mul_of_nonneg_right hr (by linarith : (0 : ℝ) ≤ Λ + 1)
        linarith
    _ ≤ (5 + Real.log T) * Λ := by nlinarith

end JMV.PsiChi1
