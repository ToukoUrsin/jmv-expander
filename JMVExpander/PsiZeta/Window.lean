/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The proofs of `window_sum_le` and `sum_le_of_key` in this file are adapted from Zeta23
(https://github.com/anthropics/formal-math, directory zeta23/, commit db8472ee; `Zeta23.Tail.LocalCount.ofWindowCount` in Zeta23/Tail.lean),
Copyright (c) 2026 Anthropic, PBC, Apache License 2.0.
Adapted and modified 2026-11-30 by Touko Ursin.
They also follow `ChebyshevBias.ZeroSums.summable_of_key` (JMVExpander/CB/ZeroSums.lean, from the companion
project chebyshev-bias, Copyright 2026 Touko Ursin, Apache License 2.0).
-/
/-
PsiZeta/Window.lean — window-keyed finite sums over the zeros of a `Zeta23.ZeroConfig`
(generic: any bound `c n` for the window counts `N(n, n+1)`), and a harmonic-sum bound over ℤ.
The proofs of `window_sum_le` / `sum_le_of_key` follow `Zeta23.Tail.LocalCount.ofWindowCount` and
`ChebyshevBias.ZeroSums.summable_of_key` (CB/ZeroSums.lean), with the count bound kept abstract.
-/
import Mathlib
import JMVExpander.CB.ZeroSums

set_option linter.all false

noncomputable section

namespace JMV.PsiZeta

open Zeta23

/-- a finite family of zeros with ordinates in `(t, t+1]` has total multiplicity ≤ `N(t, t+1)`. -/
lemma window_sum_le (Z : ZeroConfig) (t : ℝ) (s : Finset Z.carrier)
    (hs : ∀ ρ ∈ s, t < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ t + 1) :
    (∑ ρ ∈ s, (Z.mult (ρ : ℂ) : ℝ)) ≤ (Z.N t (t + 1) : ℝ) := by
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

/-- Window-keyed finite sums: if `N(n, n+1) ≤ c n`, `g ρ ≤ w (key γ_ρ)`, `0 ≤ w`, then
`Σ_{ρ∈s} m_ρ g ρ ≤ Σ_{n ∈ key(s)} w n · c n`. -/
theorem sum_le_of_key (Z : ZeroConfig) (c : ℤ → ℝ)
    (hc : ∀ n : ℤ, (Z.N (n : ℝ) ((n : ℝ) + 1) : ℝ) ≤ c n)
    (g : Z.carrier → ℝ) (w : ℤ → ℝ) (hw0 : ∀ n, 0 ≤ w n)
    (hgw : ∀ ρ : Z.carrier, g ρ ≤ w (WeilEF.key (ρ : ℂ).im)) (s : Finset Z.carrier) :
    ∑ ρ ∈ s, (Z.mult (ρ : ℂ) : ℝ) * g ρ
      ≤ ∑ n ∈ s.image (fun ρ : Z.carrier => WeilEF.key (ρ : ℂ).im), w n * c n := by
  classical
  set κ : Z.carrier → ℤ := fun ρ => WeilEF.key (ρ : ℂ).im with hκ
  rw [← Finset.sum_fiberwise_of_maps_to (g := κ) (t := s.image κ)
    (fun ρ hρ => Finset.mem_image_of_mem κ hρ)]
  refine Finset.sum_le_sum fun n _ => ?_
  have hwin := window_sum_le Z n (s.filter fun ρ => κ ρ = n) (fun ρ hρ => by
    simp only [Finset.mem_filter] at hρ
    rw [← hρ.2]; exact ⟨WeilEF.key_lt _, WeilEF.le_key_add_one _⟩)
  calc ∑ ρ ∈ s with κ ρ = n, (Z.mult (ρ : ℂ) : ℝ) * g ρ
      ≤ ∑ ρ ∈ s with κ ρ = n, w n * (Z.mult (ρ : ℂ) : ℝ) := by
        refine Finset.sum_le_sum fun ρ hρ => ?_
        simp only [Finset.mem_filter] at hρ
        have h1 : g ρ ≤ w n := by rw [← hρ.2]; exact hgw ρ
        have hm : (0:ℝ) ≤ Z.mult (ρ : ℂ) := Nat.cast_nonneg _
        calc (Z.mult (ρ : ℂ) : ℝ) * g ρ ≤ (Z.mult (ρ : ℂ) : ℝ) * w n :=
              mul_le_mul_of_nonneg_left h1 hm
          _ = w n * (Z.mult (ρ : ℂ) : ℝ) := by ring
    _ = w n * ∑ ρ ∈ s with κ ρ = n, (Z.mult (ρ : ℂ) : ℝ) := by rw [Finset.mul_sum]
    _ ≤ w n * c n := mul_le_mul_of_nonneg_left (hwin.trans (hc n)) (hw0 n)

/-- Σ_{n ∈ S, |n| ≤ M} 1/(|n|+1) ≤ 2(1 + log(M+1)). -/
lemma sum_inv_natAbs_le (M : ℕ) (S : Finset ℤ) (hS : ∀ n ∈ S, n.natAbs ≤ M) :
    ∑ n ∈ S, 1 / (|(n : ℝ)| + 1) ≤ 2 * (1 + Real.log ((M : ℝ) + 1)) := by
  classical
  have h1 : ∑ n ∈ S, 1 / (|(n : ℝ)| + 1) = ∑ n ∈ S, 1 / ((n.natAbs : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := Int.natAbs) (t := Finset.range (M + 1))
    (fun n hn => Finset.mem_range.mpr (Nat.lt_succ_of_le (hS n hn)))]
  have h2 : ∀ k ∈ Finset.range (M + 1),
      ∑ n ∈ S with n.natAbs = k, 1 / ((n.natAbs : ℝ) + 1) ≤ 2 * (1 / ((k : ℝ) + 1)) := by
    intro k _
    have hsub : (S.filter fun n => n.natAbs = k) ⊆ ({(k : ℤ), -(k : ℤ)} : Finset ℤ) := by
      intro n hn
      simp only [Finset.mem_filter] at hn
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have h := Int.natAbs_eq n
      rw [hn.2] at h
      exact h
    have hcard : (S.filter fun n => n.natAbs = k).card ≤ 2 :=
      (Finset.card_le_card hsub).trans Finset.card_le_two
    calc ∑ n ∈ S with n.natAbs = k, 1 / ((n.natAbs : ℝ) + 1)
        = ∑ n ∈ S with n.natAbs = k, 1 / ((k : ℝ) + 1) :=
          Finset.sum_congr rfl fun n hn => by rw [(Finset.mem_filter.mp hn).2]
      _ = ((S.filter fun n => n.natAbs = k).card : ℝ) * (1 / ((k : ℝ) + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (1 / ((k : ℝ) + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hcard
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.mul_sum]
  have h3 : ∑ k ∈ Finset.range (M + 1), 1 / ((k : ℝ) + 1) = ((harmonic (M + 1) : ℚ) : ℝ) := by
    unfold harmonic
    push_cast
    exact Finset.sum_congr rfl fun k _ => by rw [one_div]
  rw [h3]
  have h4 := harmonic_le_one_add_log (M + 1)
  push_cast at h4
  linarith

end JMV.PsiZeta

end
