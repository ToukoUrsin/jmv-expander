/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Bridge.lean — from the Upstream axiom to the form of GRH that the explicit formula uses.
Non-vanishing for Re s > 1/2 plus the symmetry ρ ↦ 1 − ρ̄ of the zero set
(the functional equation, already part of Zeta23's zero configurations) puts every nontrivial zero on
the critical line.
-/
import JMVExpander.Upstream
import JMVExpander.Iface

namespace JMV

open Zeta23 Zeta23.ThmE

private lemma reflect_re (ρ : ℂ) : (Zeta23.reflect ρ).re = 1 - ρ.re := by
  simp [Zeta23.reflect]

/-- GRH on the line for every primitive Dirichlet L-function of modulus > 1. -/
theorem onLineChi : Iface.OnLineChi := by
  intro q _ χ hq hprim
  have key : ∀ ρ ∈ (LZeros (LSeam_of hq hprim)).carrier, ρ.re ≤ 1 / 2 := by
    intro ρ hρ
    by_contra h
    have hz : IsNontrivialZeroL χ ρ := hρ
    exact LFunction_ne_zero_of_half_lt_re q χ ρ (not_le.mp h)
      (Or.inl (ne_one_of_primitive hq hprim)) hz.1
  intro ρ hρ
  have h1 := key ρ hρ
  have h2 := key _ ((LZeros (LSeam_of hq hprim)).reflect_mem ρ hρ)
  rw [reflect_re] at h2
  linarith

/-- RH on the line for ζ (the case N = 1 of the Upstream axiom). -/
theorem onLineZeta : Iface.OnLineZeta := by
  have key : ∀ ρ ∈ zetaZeroConfig.carrier, ρ.re ≤ 1 / 2 := by
    intro ρ hρ
    by_contra h
    have hz : IsNontrivialZero ρ := by simpa using hρ
    have hne : ρ ≠ 1 := by
      intro h1
      have := hz.2.2
      rw [h1] at this
      simp at this
    have e : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) ρ = riemannZeta ρ := by
      convert congrFun (DirichletCharacter.LFunction_modOne_eq (χ := 1)) ρ
    exact LFunction_ne_zero_of_half_lt_re 1 (1 : DirichletCharacter ℂ 1) ρ (not_le.mp h)
      (Or.inr hne) (e.trans hz.1)
  intro ρ hρ
  have h1 := key ρ hρ
  have h2 := key _ (zetaZeroConfig.reflect_mem ρ hρ)
  rw [reflect_re] at h2
  linarith

end JMV
