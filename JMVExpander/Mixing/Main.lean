/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Mixing/Main.lean — Lemma 2.1 of Jao–Miller–Venkatesan for Γ_x: `mixingLemma : Iface.MixingLemma`
and `lemma21 : Iface.Lemma21`.
-/
import Mathlib
import JMVExpander.Mixing.Fourier

noncomputable section

namespace JMV.Mixing

variable {q : ℕ} [NeZero q] {x : ℝ}

/-- main term + remainder: `φ(q)·#{walks ending in S} = |S|·k^t + R`, `|R| ≤ c^t·φ(q)·√|S|` -/
theorem count_main_plus_rest (c : ℝ) (hc : 0 ≤ c)
    (hev : ∀ χ : (ZMod q)ˣ →* ℂˣ, χ ≠ 1 → ‖eigenvalue q x χ‖ ≤ c)
    (t : ℕ) (v : (ZMod q)ˣ) (S : Finset (ZMod q)ˣ) :
    ∃ R : ℂ, ‖R‖ ≤ c ^ t * (q.totient * Real.sqrt S.card) ∧
      (q.totient : ℂ) * ∑ w : Fin t → ↥(gens q x) × Bool,
          (if walkEnd q x v w ∈ S then (1 : ℂ) else 0)
        = (S.card : ℂ) * (deg q x : ℂ) ^ t + R := by
  classical
  refine ⟨∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
    (∑ s ∈ S, χ ((s⁻¹ * v : (ZMod q)ˣ) : ZMod q)) * (eigenvalue q x (toHom χ)) ^ t, ?_, ?_⟩
  · calc ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
          (∑ s ∈ S, χ ((s⁻¹ * v : (ZMod q)ˣ) : ZMod q)) * (eigenvalue q x (toHom χ)) ^ t‖
        ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
          ‖(∑ s ∈ S, χ ((s⁻¹ * v : (ZMod q)ˣ) : ZMod q)) * (eigenvalue q x (toHom χ)) ^ t‖ :=
          norm_sum_le _ _
      _ ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
          ‖∑ s ∈ S, χ ((s⁻¹ * v : (ZMod q)ˣ) : ZMod q)‖ * c ^ t :=
          Finset.sum_le_sum (fun χ hχ => by
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _)
                (hev _ (toHom_ne_one (Finset.ne_of_mem_erase hχ))) t) (norm_nonneg _))
      _ ≤ ∑ χ : DirichletCharacter ℂ q,
          ‖∑ s ∈ S, χ ((s⁻¹ * v : (ZMod q)ˣ) : ZMod q)‖ * c ^ t :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hc _))
      _ = c ^ t * ∑ χ : DirichletCharacter ℂ q,
          ‖∑ s ∈ S, χ ((s⁻¹ * v : (ZMod q)ˣ) : ZMod q)‖ := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ c ^ t * (q.totient * Real.sqrt S.card) :=
          mul_le_mul_of_nonneg_left (sum_norm_le v S) (pow_nonneg hc _)
  · rw [count_fourier, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q)),
      eigenvalue_one]
    simp only [MulChar.one_apply_coe, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- the mixing bound before normalization -/
theorem mixing_count (c : ℝ) (hc : 0 ≤ c)
    (hev : ∀ χ : (ZMod q)ˣ →* ℂˣ, χ ≠ 1 → ‖eigenvalue q x χ‖ ≤ c)
    (t : ℕ) (v : (ZMod q)ˣ) (S : Finset (ZMod q)ˣ) :
    (deg q x : ℝ) ^ t * S.card - c ^ t * (q.totient * Real.sqrt S.card)
      ≤ q.totient * ∑ w : Fin t → ↥(gens q x) × Bool,
          (if walkEnd q x v w ∈ S then (1 : ℝ) else 0) := by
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
  linarith [neg_abs_le ((q.totient : ℝ) * cnt - (deg q x : ℝ) ^ t * S.card)]

/-- quantitative Lemma 2.1: `P_t(v, S) ≥ |S|/|G| − (c/k)^t·√|S|` -/
theorem mixingLemma : Iface.MixingLemma := by
  intro q _ x c hdeg hc hev t v S
  have h := mixing_count c hc hev t v S
  rw [walkProb_eq_sum]
  obtain ⟨cnt, hcnt⟩ : ∃ cnt : ℝ, cnt = ∑ w : Fin t → ↥(gens q x) × Bool,
      (if walkEnd q x v w ∈ S then (1 : ℝ) else 0) := ⟨_, rfl⟩
  rw [← hcnt] at h ⊢
  have hT : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hDt : (0 : ℝ) < (deg q x : ℝ) ^ t := pow_pos (Nat.cast_pos.mpr hdeg) t
  rw [div_pow, sub_le_iff_le_add, div_le_iff₀ hT]
  have e : (cnt / (deg q x : ℝ) ^ t + c ^ t / (deg q x : ℝ) ^ t * Real.sqrt S.card) * q.totient
      = (q.totient * cnt + c ^ t * (q.totient * Real.sqrt S.card)) / (deg q x : ℝ) ^ t := by ring
  rw [e, le_div_iff₀ hDt]
  linarith

/-- Lemma 2.1 in the paper's form -/
theorem lemma21 : Iface.Lemma21 := by
  intro q _ x c hc hcd hev t v S hS ht
  have hk : (0 : ℝ) < deg q x := hc.trans hcd
  have hmix := mixingLemma q x c (Nat.cast_pos.mp hk) hc.le hev t v S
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
  have h4 : (c / (deg q x : ℝ)) ^ t * Real.sqrt S.card ≤ (S.card : ℝ) / (2 * q.totient) := by
    calc (c / (deg q x : ℝ)) ^ t * Real.sqrt S.card
        ≤ Real.sqrt S.card / (2 * q.totient) * Real.sqrt S.card :=
          mul_le_mul_of_nonneg_right h3 hs.le
      _ = (S.card : ℝ) / (2 * q.totient) := by
          rw [div_mul_eq_mul_div, Real.mul_self_sqrt hcard.le]
  have e3 : (S.card : ℝ) / (2 * q.totient) = 1 / 2 * ((S.card : ℝ) / q.totient) := by ring
  linarith

end JMV.Mixing

#print axioms JMV.Mixing.mixingLemma
#print axioms JMV.Mixing.lemma21
#print axioms JMV.Mixing.walkProb_zero
#print axioms JMV.Mixing.walkProb_succ
#print axioms JMV.Mixing.walkProb_univ
#print axioms JMV.Mixing.walkProb_union
#print axioms JMV.Mixing.walkProb_le_one
#print axioms JMV.Mixing.walkProb_eq_adj_pow
#print axioms JMV.Mixing.adj_char
