/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The proof of `window_le` in this file is adapted from Zeta23
(https://github.com/anthropics/formal-math, directory zeta23/, commit db8472ee; `Zeta23.Tail.LocalCount.ofWindowCount` in Zeta23/Tail.lean),
Copyright (c) 2026 Anthropic, PBC, Apache License 2.0.
Adapted and modified 2026-11-30 by Touko Ursin.
-/
/-
PsiChi1/Window.lean — zeros grouped by a = ⌊|γ|⌋: a finite weighted sum over zeros is bounded by a
finite sum over a of weight × (count of three unit windows).
(`window_le` follows the proof of `Zeta23.Tail.LocalCount.ofWindowCount`, vendor/zeta23/Zeta23/Tail.lean; see the header above.)
-/
import Mathlib
import JMVExpander.Iface

noncomputable section

namespace JMV.PsiChi1

open Zeta23

/-- the zeros of a finite family lying in one unit window: multiplicities sum to at most N(t,t+1). -/
lemma window_le (Z : ZeroConfig) (t : ℝ) (s : Finset Z.carrier)
    (hs : ∀ ρ ∈ s, t < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ t + 1) :
    ∑ ρ ∈ s, (Z.mult ρ : ℝ) ≤ (Z.N t (t + 1) : ℝ) := by
  classical
  have hfin : (Z.window t (t + 1)).Finite := Z.finite_window t (t + 1)
  unfold ZeroConfig.N
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hsub : s.map (Function.Embedding.subtype _) ⊆ hfin.toFinset := by
    intro x hx
    rw [Finset.mem_map] at hx
    obtain ⟨ρ, hρ, rfl⟩ := hx
    rw [Set.Finite.mem_toFinset]
    exact ⟨ρ.2, hs ρ hρ⟩
  have h := Finset.sum_le_sum_of_subset (f := Z.mult) hsub
  rw [Finset.sum_map] at h
  exact_mod_cast h

/-- window predicate -/
def inWin (t γ : ℝ) : Prop := t < γ ∧ γ ≤ t + 1

lemma mem_three (a : ℕ) (γ : ℝ) (ha : ⌊|γ|⌋₊ = a) :
    inWin ((a : ℝ) - 1) γ ∨ inWin a γ ∨ inWin (-(a : ℝ) - 1) γ := by
  have hfl : (a : ℝ) ≤ |γ| := by rw [← ha]; exact Nat.floor_le (abs_nonneg _)
  have hlt : |γ| < a + 1 := by rw [← ha]; exact Nat.lt_floor_add_one _
  unfold inWin
  rcases le_or_gt 0 γ with h0 | h0
  · rw [abs_of_nonneg h0] at hfl hlt
    rcases hfl.eq_or_lt with he | hl
    · left; constructor <;> linarith
    · right; left; constructor <;> linarith
  · rw [abs_of_neg h0] at hfl hlt
    right; right; constructor <;> linarith

/-- zeros with ⌊|γ|⌋ = a lie in three unit windows. -/
lemma shell_le (Z : ZeroConfig) (B : ℝ → ℝ) (hB : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ B t)
    (a : ℕ) (s : Finset Z.carrier) (hs : ∀ ρ ∈ s, ⌊|(ρ : ℂ).im|⌋₊ = a) :
    ∑ ρ ∈ s, (Z.mult ρ : ℝ) ≤ B ((a : ℝ) - 1) + B a + B (-(a : ℝ) - 1) := by
  classical
  have hw : ∀ t : ℝ, ∑ ρ ∈ s, (if inWin t (ρ : ℂ).im then (Z.mult (ρ : ℂ) : ℝ) else 0) ≤ B t := by
    intro t
    have h := window_le Z t (s.filter fun ρ => inWin t (ρ : ℂ).im)
      (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    rw [Finset.sum_filter] at h
    exact h.trans (hB t)
  calc ∑ ρ ∈ s, (Z.mult ρ : ℝ)
      ≤ ∑ ρ ∈ s, ((if inWin ((a : ℝ) - 1) (ρ : ℂ).im then (Z.mult (ρ : ℂ) : ℝ) else 0)
          + (if inWin a (ρ : ℂ).im then (Z.mult (ρ : ℂ) : ℝ) else 0)
          + (if inWin (-(a : ℝ) - 1) (ρ : ℂ).im then (Z.mult (ρ : ℂ) : ℝ) else 0)) := by
        refine Finset.sum_le_sum fun ρ hρ => ?_
        have hm : (0 : ℝ) ≤ Z.mult (ρ : ℂ) := Nat.cast_nonneg _
        rcases mem_three a _ (hs ρ hρ) with h | h | h
        · rw [if_pos h]; split_ifs <;> linarith
        · rw [if_pos h]; split_ifs <;> linarith
        · rw [if_pos h]; split_ifs <;> linarith
    _ ≤ B ((a : ℝ) - 1) + B a + B (-(a : ℝ) - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        linarith [hw ((a : ℝ) - 1), hw a, hw (-(a : ℝ) - 1)]

/-- **Shell summation.** If N(t,t+1) ≤ B t, B(a−1)+B(a)+B(−a−1) ≤ D a and g ρ ≤ w ⌊|γ_ρ|⌋ then every
finite sum Σ m_ρ g(ρ) is at most a finite sum Σ_{a<M} w a · D a. -/
theorem sum_zeros_le (Z : ZeroConfig) (B : ℝ → ℝ) (hB : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ B t)
    (D : ℕ → ℝ) (hD : ∀ a : ℕ, B ((a : ℝ) - 1) + B a + B (-(a : ℝ) - 1) ≤ D a)
    (g : Z.carrier → ℝ) (w : ℕ → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hgw : ∀ ρ : Z.carrier, g ρ ≤ w ⌊|(ρ : ℂ).im|⌋₊) (s : Finset Z.carrier) :
    ∃ M : ℕ, ∑ ρ ∈ s, (Z.mult ρ : ℝ) * g ρ ≤ ∑ a ∈ Finset.range M, w a * D a := by
  classical
  set κ : Z.carrier → ℕ := fun ρ => ⌊|(ρ : ℂ).im|⌋₊ with hκ
  have hD0 : ∀ a, 0 ≤ D a := fun a => by
    have h1 : (0 : ℝ) ≤ B ((a : ℝ) - 1) := le_trans (Nat.cast_nonneg _) (hB _)
    have h2 : (0 : ℝ) ≤ B a := le_trans (Nat.cast_nonneg _) (hB _)
    have h3 : (0 : ℝ) ≤ B (-(a : ℝ) - 1) := le_trans (Nat.cast_nonneg _) (hB _)
    linarith [hD a]
  refine ⟨(s.image κ).sup id + 1, ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := κ) (t := s.image κ)
    (fun ρ hρ => Finset.mem_image_of_mem κ hρ)]
  have hfiber : ∀ a ∈ s.image κ,
      ∑ ρ ∈ s with κ ρ = a, (Z.mult (ρ : ℂ) : ℝ) * g ρ ≤ w a * D a := by
    intro a _
    have hsh := shell_le Z B hB a (s.filter fun ρ => κ ρ = a)
      (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    calc ∑ ρ ∈ s with κ ρ = a, (Z.mult (ρ : ℂ) : ℝ) * g ρ
        ≤ ∑ ρ ∈ s with κ ρ = a, w a * (Z.mult (ρ : ℂ) : ℝ) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          have h1 : g ρ ≤ w a := by
            have := hgw ρ
            rwa [show ⌊|(ρ : ℂ).im|⌋₊ = a from (Finset.mem_filter.mp hρ).2] at this
          have hm : (0 : ℝ) ≤ Z.mult (ρ : ℂ) := Nat.cast_nonneg _
          calc (Z.mult (ρ : ℂ) : ℝ) * g ρ ≤ (Z.mult (ρ : ℂ) : ℝ) * w a :=
                mul_le_mul_of_nonneg_left h1 hm
            _ = w a * (Z.mult (ρ : ℂ) : ℝ) := by ring
      _ = w a * ∑ ρ ∈ s with κ ρ = a, (Z.mult (ρ : ℂ) : ℝ) := by rw [Finset.mul_sum]
      _ ≤ w a * D a := mul_le_mul_of_nonneg_left (hsh.trans (hD a)) (hw0 a)
  calc ∑ a ∈ s.image κ, ∑ ρ ∈ s with κ ρ = a, (Z.mult (ρ : ℂ) : ℝ) * g ρ
      ≤ ∑ a ∈ s.image κ, w a * D a := Finset.sum_le_sum hfiber
    _ ≤ ∑ a ∈ Finset.range ((s.image κ).sup id + 1), w a * D a := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun a _ _ => mul_nonneg (hw0 a) (hD0 a))
        intro a ha
        rw [Finset.mem_range, Nat.lt_succ_iff]
        exact Finset.le_sup (f := id) ha

end JMV.PsiChi1
