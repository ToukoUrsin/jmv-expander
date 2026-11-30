/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Mixing2/Main.lean — the two-sided form of Lemma 2.1 of Jao–Miller–Venkatesan, for Γ_x (K = ℚ, m = (q)):
`mixingLemmaAbs : MixingLemmaAbs` (|P_t(v,S) − |S|/|G|| ≤ (c/k)^t·√|S|) and `lemma21Full : Lemma21Full`
(probability between (1/2)|S|/|G| and (3/2)|S|/|G|). Reuses the Fourier expansion of Mixing/Main.lean
(`JMV.Mixing.count_main_plus_rest`).
-/
import Mathlib
import JMVExpander.Mixing.Main

noncomputable section

namespace JMV.Mixing2

open JMV.Mixing

/-- two-sided quantitative form of Lemma 2.1 for Γ_x: if every nontrivial eigenvalue has modulus ≤ c then
`|P_t(v, S) − |S|/|G|| ≤ (c/k)^t·√|S|`. -/
def MixingLemmaAbs : Prop := ∀ (q : ℕ) [NeZero q] (x : ℝ) (c : ℝ), 0 < deg q x → 0 ≤ c →
  (∀ χ : (ZMod q)ˣ →* ℂˣ, χ ≠ 1 → ‖eigenvalue q x χ‖ ≤ c) →
  ∀ (t : ℕ) (v : (ZMod q)ˣ) (S : Finset (ZMod q)ˣ),
    |walkProb q x t v S - (S.card : ℝ) / q.totient| ≤ (c / deg q x) ^ t * Real.sqrt S.card

/-- Lemma 2.1 in the paper's (two-sided) form, for Γ_x: nontrivial eigenvalues bounded by c < k; a walk of
length `t ≥ log(2|G|/|S|^{1/2}) / log(k/c)` lands in S with probability between |S|/(2|G|) and 3|S|/(2|G|). -/
def Lemma21Full : Prop := ∀ (q : ℕ) [NeZero q] (x : ℝ) (c : ℝ), 0 < c → c < deg q x →
  (∀ χ : (ZMod q)ˣ →* ℂˣ, χ ≠ 1 → ‖eigenvalue q x χ‖ ≤ c) →
  ∀ (t : ℕ) (v : (ZMod q)ˣ) (S : Finset (ZMod q)ˣ), S.Nonempty →
    Real.log (2 * q.totient / Real.sqrt S.card) / Real.log (deg q x / c) ≤ t →
    (1 / 2) * ((S.card : ℝ) / q.totient) ≤ walkProb q x t v S ∧
    walkProb q x t v S ≤ (3 / 2) * ((S.card : ℝ) / q.totient)

variable {q : ℕ} [NeZero q] {x : ℝ}

/-- the mixing bound before normalization, two-sided -/
theorem mixing_count_abs (c : ℝ) (hc : 0 ≤ c)
    (hev : ∀ χ : (ZMod q)ˣ →* ℂˣ, χ ≠ 1 → ‖eigenvalue q x χ‖ ≤ c)
    (t : ℕ) (v : (ZMod q)ˣ) (S : Finset (ZMod q)ˣ) :
    |(q.totient : ℝ) * (∑ w : Fin t → ↥(gens q x) × Bool,
          (if walkEnd q x v w ∈ S then (1 : ℝ) else 0)) - (deg q x : ℝ) ^ t * S.card|
      ≤ c ^ t * (q.totient * Real.sqrt S.card) := by
  obtain ⟨R, hRn, h⟩ := count_main_plus_rest c hc hev t v S
  obtain ⟨cnt, hcnt⟩ : ∃ cnt : ℝ, cnt = ∑ w : Fin t → ↥(gens q x) × Bool,
      (if walkEnd q x v w ∈ S then (1 : ℝ) else 0) := ⟨_, rfl⟩
  have hcast : (∑ w : Fin t → ↥(gens q x) × Bool,
      (if walkEnd q x v w ∈ S then (1 : ℂ) else 0)) = (cnt : ℂ) := by
    rw [hcnt, Complex.ofReal_sum]
    refine Fintype.sum_congr _ _ (fun w => ?_)
    split_ifs <;> simp
  rw [hcast] at h
  rw [← hcnt]
  have hReal : R = ((q.totient * cnt - (deg q x : ℝ) ^ t * S.card : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
    linear_combination (-1 : ℂ) * h
  rw [hReal, Complex.norm_real, Real.norm_eq_abs] at hRn
  exact hRn

/-- two-sided quantitative Lemma 2.1: `|P_t(v, S) − |S|/|G|| ≤ (c/k)^t·√|S|` -/
theorem mixingLemmaAbs : MixingLemmaAbs := by
  intro q _ x c hdeg hc hev t v S
  have h := mixing_count_abs c hc hev t v S
  rw [walkProb_eq_sum]
  obtain ⟨cnt, hcnt⟩ : ∃ cnt : ℝ, cnt = ∑ w : Fin t → ↥(gens q x) × Bool,
      (if walkEnd q x v w ∈ S then (1 : ℝ) else 0) := ⟨_, rfl⟩
  rw [← hcnt] at h ⊢
  have hT : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hDt : (0 : ℝ) < (deg q x : ℝ) ^ t := pow_pos (Nat.cast_pos.mpr hdeg) t
  have hden : (0 : ℝ) < (deg q x : ℝ) ^ t * q.totient := mul_pos hDt hT
  have hcomm : cnt * (q.totient : ℝ) = q.totient * cnt := mul_comm _ _
  rw [div_sub_div _ _ hDt.ne' hT.ne', abs_div, abs_of_pos hden, div_le_iff₀ hden, hcomm]
  refine h.trans (le_of_eq ?_)
  rw [div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hDt.ne']
  ring

/-- at the paper's walk length the error term is at most half the main term -/
theorem error_le_half (c : ℝ) (hc : 0 < c) (hcd : c < deg q x)
    (t : ℕ) (S : Finset (ZMod q)ˣ) (hS : S.Nonempty)
    (ht : Real.log (2 * q.totient / Real.sqrt S.card) / Real.log (deg q x / c) ≤ t) :
    (c / (deg q x : ℝ)) ^ t * Real.sqrt S.card ≤ (1 / 2) * ((S.card : ℝ) / q.totient) := by
  have hk : (0 : ℝ) < deg q x := hc.trans hcd
  have hN : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hcard : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hs : 0 < Real.sqrt S.card := Real.sqrt_pos.mpr hcard
  have hlog : 0 < Real.log (deg q x / c) := Real.log_pos ((one_lt_div hc).mpr hcd)
  have hpos : 0 < 2 * (q.totient : ℝ) / Real.sqrt S.card := by positivity
  have h2 : 2 * (q.totient : ℝ) / Real.sqrt S.card ≤ ((deg q x : ℝ) / c) ^ t := by
    rw [← Real.log_le_log_iff hpos (by positivity), Real.log_pow]
    exact (div_le_iff₀ hlog).mp ht
  have h3 : (c / (deg q x : ℝ)) ^ t ≤ Real.sqrt S.card / (2 * q.totient) := by
    have e1 : (c / (deg q x : ℝ)) ^ t = (((deg q x : ℝ) / c) ^ t)⁻¹ := by rw [← inv_pow, inv_div]
    have e2 : Real.sqrt S.card / (2 * q.totient) = (2 * (q.totient : ℝ) / Real.sqrt S.card)⁻¹ := by
      rw [inv_div]
    rw [e1, e2]
    exact inv_anti₀ hpos h2
  calc (c / (deg q x : ℝ)) ^ t * Real.sqrt S.card
      ≤ Real.sqrt S.card / (2 * q.totient) * Real.sqrt S.card :=
        mul_le_mul_of_nonneg_right h3 hs.le
    _ = (S.card : ℝ) / (2 * q.totient) := by
        rw [div_mul_eq_mul_div, Real.mul_self_sqrt hcard.le]
    _ = 1 / 2 * ((S.card : ℝ) / q.totient) := by ring

/-- Lemma 2.1 of the paper, two-sided, for Γ_x -/
theorem lemma21Full : Lemma21Full := by
  intro q _ x c hc hcd hev t v S hS ht
  have hk : (0 : ℝ) < deg q x := hc.trans hcd
  have hmix := mixingLemmaAbs q x c (Nat.cast_pos.mp hk) hc.le hev t v S
  have herr := error_le_half c hc hcd t S hS ht
  have h := abs_le.mp (hmix.trans herr)
  constructor <;> linarith [h.1, h.2]

/-- the two-sided statements contain the interface's one-sided ones -/
theorem mixingLemma_of_abs (h : MixingLemmaAbs) : Iface.MixingLemma := by
  intro q _ x c hdeg hc hev t v S
  have := (abs_le.mp (h q x c hdeg hc hev t v S)).1
  linarith

theorem lemma21_of_full (h : Lemma21Full) : Iface.Lemma21 :=
  fun q _ x c hc hcd hev t v S hS ht => (h q x c hc hcd hev t v S hS ht).1

end JMV.Mixing2

#print axioms JMV.Mixing2.mixingLemmaAbs
#print axioms JMV.Mixing2.lemma21Full
