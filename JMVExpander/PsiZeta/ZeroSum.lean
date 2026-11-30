/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
PsiZeta/ZeroSum.lean — the generic zero-sum lemma `zero_sum_bound`:
for an on-line zero configuration with window counts `N(t,t+1) ≤ A (B + log(|t|+3))`,
  Σ_ρ m_ρ · min(1/‖ρ‖, 1/(δ‖ρ‖²)) ≤ K · A · (B + log(3/δ)) · log(3/δ)     (0 < δ ≤ 1, K absolute).
-/
import Mathlib
import JMVExpander.PsiZeta.Window

set_option linter.all false

noncomputable section

namespace JMV.PsiZeta

open Zeta23 ChebyshevBias

/-- the weight of a zero: `min(1/‖ρ‖, 1/(δ‖ρ‖²))` -/
def G (δ : ℝ) (ρ : ℂ) : ℝ := min (1 / ‖ρ‖) (1 / (δ * ‖ρ‖ ^ 2))

lemma G_nonneg {δ : ℝ} (hδ : 0 < δ) (ρ : ℂ) : 0 ≤ G δ ρ :=
  le_min (by positivity) (by positivity)

/-- head weight (windows with |n| ≤ M) -/
def w1 (M : ℕ) (n : ℤ) : ℝ := if n.natAbs ≤ M then 4 / (|(n : ℝ)| + 1) else 0
/-- tail weight -/
def w2 (n : ℤ) : ℝ := 8 / ((|(n : ℝ)| + 1) * Real.sqrt (|(n : ℝ)| + 1))

lemma w1_nonneg (M : ℕ) (n : ℤ) : 0 ≤ w1 M n := by
  unfold w1; split_ifs <;> positivity
lemma w2_nonneg (n : ℤ) : 0 ≤ w2 n := by unfold w2; positivity

lemma rpow_three_half {r : ℝ} (hr : 0 < r) : r ^ (3 / 2 : ℝ) = r * Real.sqrt r := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hr, Real.rpow_one,
    Real.sqrt_eq_rpow]

lemma w2_log_le (n : ℤ) (hn : n ≠ 0) :
    w2 n * Real.log (|(n : ℝ)| + 3) ≤ 128 * |(n : ℝ)| ^ (-(5 / 4 : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hn0 : (0 : ℝ) < |(n : ℝ)| := by linarith
  have h1 := Real.log_le_rpow_div (show (0:ℝ) ≤ |(n:ℝ)| + 3 by positivity)
    (show (0:ℝ) < 1/4 by norm_num)
  have h2 : (|(n : ℝ)| + 3) ^ (1 / 4 : ℝ) ≤ (4 * |(n : ℝ)|) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have h4 : (4 : ℝ) ^ (1 / 4 : ℝ) ≤ 4 := by
    calc (4 : ℝ) ^ (1 / 4 : ℝ) ≤ (4 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := Real.rpow_one 4
  have h3 : (4 * |(n : ℝ)|) ^ (1 / 4 : ℝ) ≤ 4 * |(n : ℝ)| ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hn0.le]
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have hlog : Real.log (|(n : ℝ)| + 3) ≤ 16 * |(n : ℝ)| ^ (1 / 4 : ℝ) := by
    have : (|(n : ℝ)| + 3) ^ (1 / 4 : ℝ) / (1 / 4) = 4 * (|(n : ℝ)| + 3) ^ (1 / 4 : ℝ) := by ring
    linarith
  have hlog0 : 0 ≤ Real.log (|(n : ℝ)| + 3) := Real.log_nonneg (by linarith)
  have hs : Real.sqrt |(n : ℝ)| ≤ Real.sqrt (|(n : ℝ)| + 1) := Real.sqrt_le_sqrt (by linarith)
  have hs0 : 0 < Real.sqrt |(n : ℝ)| := Real.sqrt_pos.mpr hn0
  have hw : w2 n ≤ 8 * |(n : ℝ)| ^ (-(3 / 2 : ℝ)) := by
    unfold w2
    rw [Real.rpow_neg hn0.le, rpow_three_half hn0, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    exact mul_le_mul (by linarith) hs hs0.le (by positivity)
  calc w2 n * Real.log (|(n : ℝ)| + 3)
      ≤ 8 * |(n : ℝ)| ^ (-(3 / 2 : ℝ)) * (16 * |(n : ℝ)| ^ (1 / 4 : ℝ)) :=
        mul_le_mul hw hlog hlog0 (by positivity)
    _ = 128 * (|(n : ℝ)| ^ (-(3 / 2 : ℝ)) * |(n : ℝ)| ^ (1 / 4 : ℝ)) := by ring
    _ = 128 * |(n : ℝ)| ^ (-(5 / 4 : ℝ)) := by
        rw [← Real.rpow_add hn0]; norm_num

lemma summable_w2_log : Summable (fun n : ℤ => w2 n * Real.log (|(n : ℝ)| + 3)) := by
  refine Summable.of_norm_bounded_eventually
    ((Real.summable_abs_int_rpow (show (1:ℝ) < 5/4 by norm_num)).mul_left 128) ?_
  filter_upwards [Filter.eventually_cofinite_ne 0] with n hn
  have h0 : 0 ≤ w2 n * Real.log (|(n : ℝ)| + 3) :=
    mul_nonneg (w2_nonneg n) (Real.log_nonneg (by linarith [abs_nonneg (n : ℝ)]))
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact w2_log_le n hn

/-- the absolute constant Σ_n w2(n)·log(|n|+3) -/
def K2 : ℝ := ∑' n : ℤ, w2 n * Real.log (|(n : ℝ)| + 3)

lemma K2_nonneg : 0 ≤ K2 :=
  tsum_nonneg fun n => mul_nonneg (w2_nonneg n) (Real.log_nonneg (by linarith [abs_nonneg (n : ℝ)]))

/-- on the line, a zero in the window `(n, n+1]` has `‖ρ‖ ≥ (|n|+1)/4`. -/
lemma norm_ge_key {Z : ZeroConfig} (h : OnLine Z) {ρ : ℂ} (hρ : ρ ∈ Z.carrier) :
    (|(WeilEF.key ρ.im : ℝ)| + 1) / 4 ≤ ‖ρ‖ := by
  have h1 := WeilEF.key_lt ρ.im
  have h2 := WeilEF.le_key_add_one ρ.im
  have hhalf := ZeroSums.onLine_half_le_norm h hρ
  have him := Complex.abs_im_le_norm ρ
  generalize WeilEF.key ρ.im = n at h1 h2 ⊢
  rcases le_or_gt n 1 with hn1 | hn1
  · rcases le_or_gt (-1) n with hn2 | hn2
    · have hn1' : (n : ℝ) ≤ 1 := by exact_mod_cast hn1
      have hn2' : (-1 : ℝ) ≤ n := by exact_mod_cast hn2
      have : |(n : ℝ)| ≤ 1 := abs_le.mpr ⟨hn2', hn1'⟩
      linarith
    · have hn3 : (n : ℝ) ≤ -2 := by exact_mod_cast (by omega : n ≤ -2)
      have e : |(n : ℝ)| = -(n : ℝ) := abs_of_nonpos (by linarith)
      have := neg_abs_le ρ.im
      linarith
  · have hn3 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : (2 : ℤ) ≤ n)
    have e : |(n : ℝ)| = n := abs_of_nonneg (by linarith)
    have := le_abs_self ρ.im
    linarith

/-- pointwise domination of the zero weight by the two window weights. -/
lemma G_le {Z : ZeroConfig} (h : OnLine Z) {ρ : ℂ} (hρ : ρ ∈ Z.carrier) {δ : ℝ} (hδ : 0 < δ)
    (M : ℕ) (hM : 4 / δ ^ 2 ≤ (M : ℝ)) :
    G δ ρ ≤ w1 M (WeilEF.key ρ.im) + w2 (WeilEF.key ρ.im) := by
  have hk := norm_ge_key h hρ
  generalize WeilEF.key ρ.im = n at hk ⊢
  have ha0 : (0 : ℝ) < |(n : ℝ)| + 1 := by positivity
  have hr0 : 0 < ‖ρ‖ := by linarith
  by_cases hT : ‖ρ‖ < 1 / δ ^ 2
  · have hnM : n.natAbs ≤ M := by
      have e : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      have h4 : 4 / δ ^ 2 = 4 * (1 / δ ^ 2) := by ring
      have : ((n.natAbs : ℕ) : ℝ) ≤ (M : ℝ) := by rw [e]; linarith
      exact_mod_cast this
    have h1 : G δ ρ ≤ 4 / (|(n : ℝ)| + 1) := by
      refine (min_le_left _ _).trans ?_
      rw [div_le_div_iff₀ hr0 ha0]
      linarith
    have h2 : w1 M n = 4 / (|(n : ℝ)| + 1) := by unfold w1; rw [if_pos hnM]
    linarith [w2_nonneg n]
  · have hT' : 1 / δ ^ 2 ≤ ‖ρ‖ := not_lt.mp hT
    have hsq : 1 / δ ≤ Real.sqrt ‖ρ‖ := by
      rw [Real.le_sqrt' (by positivity)]
      rw [div_pow, one_pow]; exact hT'
    have hδs : 1 ≤ δ * Real.sqrt ‖ρ‖ := by
      have := mul_le_mul_of_nonneg_left hsq hδ.le
      rwa [mul_one_div_cancel hδ.ne'] at this
    have hs0 : 0 < Real.sqrt ‖ρ‖ := Real.sqrt_pos.mpr hr0
    have hrr : ‖ρ‖ ^ 2 = (‖ρ‖ * Real.sqrt ‖ρ‖) * Real.sqrt ‖ρ‖ := by
      rw [mul_assoc, Real.mul_self_sqrt hr0.le, sq]
    have h1 : G δ ρ ≤ 1 / (‖ρ‖ * Real.sqrt ‖ρ‖) := by
      refine (min_le_right _ _).trans ?_
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [hrr]
      nlinarith [mul_pos hr0 hs0]
    have hs4 : Real.sqrt ((|(n : ℝ)| + 1) / 4) = Real.sqrt (|(n : ℝ)| + 1) / 2 := by
      rw [Real.sqrt_div ha0.le]
      congr 1
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have hsa0 : 0 < Real.sqrt (|(n : ℝ)| + 1) := Real.sqrt_pos.mpr ha0
    have h2 : 1 / (‖ρ‖ * Real.sqrt ‖ρ‖) ≤ w2 n := by
      have hmono : (|(n : ℝ)| + 1) / 4 * Real.sqrt ((|(n : ℝ)| + 1) / 4)
          ≤ ‖ρ‖ * Real.sqrt ‖ρ‖ :=
        mul_le_mul hk (Real.sqrt_le_sqrt hk) (Real.sqrt_nonneg _) hr0.le
      have e : w2 n = 1 / ((|(n : ℝ)| + 1) / 4 * Real.sqrt ((|(n : ℝ)| + 1) / 4)) := by
        unfold w2
        rw [hs4]
        field_simp
        norm_num
      rw [e]
      exact one_div_le_one_div_of_le (by rw [hs4]; positivity) hmono
    linarith [w1_nonneg M n]

/-- **Generic zero-sum lemma.** For an on-line configuration with window counts
`N(t,t+1) ≤ A·(B + log(|t|+3))`:
`Σ_ρ m_ρ·min(1/‖ρ‖, 1/(δ‖ρ‖²)) ≤ K·A·(B + log(3/δ))·log(3/δ)`, K absolute. -/
theorem zero_sum_bound : ∃ K : ℝ, 0 < K ∧ ∀ (Z : ZeroConfig), OnLine Z →
    ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
    (∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A * (B + Real.log (|t| + 3))) →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      Summable (fun ρ : Z.carrier => (Z.mult (ρ : ℂ) : ℝ) * G δ ρ) ∧
      ∑' ρ : Z.carrier, (Z.mult (ρ : ℂ) : ℝ) * G δ ρ
        ≤ K * A * (B + Real.log (3 / δ)) * Real.log (3 / δ) := by
  classical
  refine ⟨48 + K2, by linarith [K2_nonneg], ?_⟩
  intro Z hOn A B hA hB hloc δ hδ hδ1
  set L : ℝ := Real.log (3 / δ) with hL
  have h3δ : 3 ≤ 3 / δ := by rw [le_div_iff₀ hδ]; nlinarith
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  set M : ℕ := ⌈4 / δ ^ 2⌉₊ with hMdef
  have hM : 4 / δ ^ 2 ≤ (M : ℝ) := Nat.le_ceil _
  have hM' : (M : ℝ) < 4 / δ ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hδ2 : 1 ≤ 1 / δ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  -- log(M+3) ≤ 2L
  have hlogM : Real.log ((M : ℝ) + 3) ≤ 2 * L := by
    have e : 2 * L = Real.log ((3 / δ) ^ 2) := by rw [Real.log_pow, ← hL]; norm_num
    rw [e]
    refine Real.log_le_log (by positivity) ?_
    have : (3 / δ) ^ 2 = 9 * (1 / δ ^ 2) := by rw [div_pow]; ring
    have h4 : 4 / δ ^ 2 = 4 * (1 / δ ^ 2) := by ring
    rw [this]; linarith
  have hlogM1 : Real.log ((M : ℝ) + 1) ≤ 2 * L :=
    (Real.log_le_log (by positivity) (by linarith)).trans hlogM
  have hfin : ∀ s : Finset Z.carrier, ∑ ρ ∈ s, (Z.mult (ρ : ℂ) : ℝ) * G δ ρ
      ≤ (48 + K2) * A * (B + L) * L := by
    intro s
    have hkey := sum_le_of_key Z (fun n : ℤ => A * (B + Real.log (|(n : ℝ)| + 3)))
      (fun n => hloc n) (fun ρ : Z.carrier => G δ ρ) (fun n => w1 M n + w2 n)
      (fun n => add_nonneg (w1_nonneg M n) (w2_nonneg n))
      (fun ρ => G_le hOn ρ.2 hδ M hM) s
    refine hkey.trans ?_
    set S : Finset ℤ := s.image (fun ρ : Z.carrier => WeilEF.key (ρ : ℂ).im) with hS
    have hsplit : ∑ n ∈ S, (w1 M n + w2 n) * (A * (B + Real.log (|(n : ℝ)| + 3)))
        = ∑ n ∈ S, w1 M n * (A * (B + Real.log (|(n : ℝ)| + 3)))
          + ∑ n ∈ S, w2 n * (A * (B + Real.log (|(n : ℝ)| + 3))) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [hsplit]
    -- head
    have hhead : ∑ n ∈ S, w1 M n * (A * (B + Real.log (|(n : ℝ)| + 3)))
        ≤ 4 * A * (B + 2 * L) * (2 * (1 + 2 * L)) := by
      have hterm : ∀ n ∈ S, w1 M n * (A * (B + Real.log (|(n : ℝ)| + 3)))
          ≤ if n.natAbs ≤ M then 4 * A * (B + 2 * L) * (1 / (|(n : ℝ)| + 1)) else 0 := by
        intro n _
        unfold w1
        split_ifs with hn
        · have e : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
          have hnM : |(n : ℝ)| ≤ (M : ℝ) := by rw [← e]; exact_mod_cast hn
          have hl : Real.log (|(n : ℝ)| + 3) ≤ 2 * L :=
            (Real.log_le_log (by positivity) (by linarith)).trans hlogM
          have hpos : (0 : ℝ) ≤ 4 / (|(n : ℝ)| + 1) := by positivity
          calc 4 / (|(n : ℝ)| + 1) * (A * (B + Real.log (|(n : ℝ)| + 3)))
              ≤ 4 / (|(n : ℝ)| + 1) * (A * (B + 2 * L)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hA) hpos
            _ = 4 * A * (B + 2 * L) * (1 / (|(n : ℝ)| + 1)) := by ring
        · simp
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (sum_inv_natAbs_le M _ (fun n hn => (Finset.mem_filter.mp hn).2)).trans ?_
      linarith
    -- tail
    have htail : ∑ n ∈ S, w2 n * (A * (B + Real.log (|(n : ℝ)| + 3))) ≤ A * (B + 1) * K2 := by
      have hterm : ∀ n ∈ S, w2 n * (A * (B + Real.log (|(n : ℝ)| + 3)))
          ≤ A * (B + 1) * (w2 n * Real.log (|(n : ℝ)| + 3)) := by
        intro n _
        have hl := ZeroSums.one_le_log (n : ℝ)
        have hw := w2_nonneg n
        have hBl : B + Real.log (|(n : ℝ)| + 3) ≤ (B + 1) * Real.log (|(n : ℝ)| + 3) := by
          nlinarith
        calc w2 n * (A * (B + Real.log (|(n : ℝ)| + 3)))
            ≤ w2 n * (A * ((B + 1) * Real.log (|(n : ℝ)| + 3))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBl hA) hw
          _ = A * (B + 1) * (w2 n * Real.log (|(n : ℝ)| + 3)) := by ring
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact summable_w2_log.sum_le_tsum _ fun n _ =>
        mul_nonneg (w2_nonneg n) (Real.log_nonneg (by linarith [abs_nonneg (n : ℝ)]))
    have hK := K2_nonneg
    have hBL : 0 ≤ B + L := by linarith
    have e1 : 4 * A * (B + 2 * L) * (2 * (1 + 2 * L)) ≤ 48 * A * (B + L) * L := by
      have a1 : B + 2 * L ≤ 2 * (B + L) := by linarith
      have a2 : 2 * (1 + 2 * L) ≤ 6 * L := by linarith
      calc 4 * A * (B + 2 * L) * (2 * (1 + 2 * L))
          ≤ 4 * A * (2 * (B + L)) * (6 * L) :=
            mul_le_mul (mul_le_mul_of_nonneg_left a1 (by positivity)) a2 (by linarith)
              (by positivity)
        _ = 48 * A * (B + L) * L := by ring
    have e2 : A * (B + 1) * K2 ≤ K2 * A * (B + L) * L := by
      have a1 : B + 1 ≤ B + L := by linarith
      have a3 : A * (B + 1) ≤ A * (B + L) * L := by
        calc A * (B + 1) ≤ A * (B + L) := mul_le_mul_of_nonneg_left a1 hA
          _ ≤ A * (B + L) * L := le_mul_of_one_le_right (by positivity) hL1
      calc A * (B + 1) * K2 ≤ A * (B + L) * L * K2 := mul_le_mul_of_nonneg_right a3 hK
        _ = K2 * A * (B + L) * L := by ring
    calc _ ≤ 48 * A * (B + L) * L + K2 * A * (B + L) * L := by linarith
      _ = (48 + K2) * A * (B + L) * L := by ring
  have hnn : 0 ≤ fun ρ : Z.carrier => (Z.mult (ρ : ℂ) : ℝ) * G δ ρ :=
    fun ρ => mul_nonneg (Nat.cast_nonneg _) (G_nonneg hδ _)
  have hsum := summable_of_sum_le hnn hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

end JMV.PsiZeta

end
