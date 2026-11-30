/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Sanity/Statements.lean — the interface statements with every coercion and numeral written out (so that
e.g. the 1 / 2 are real numbers, not natural-number divisions), the hypotheses are satisfiable, and the
axiom footprint of Bridge.lean. Statement-fidelity checks.
-/
import Mathlib
import JMVExpander.Iface
import JMVExpander.Bridge

namespace JMV.Sanity
open JMV

theorem thm11_iff : Iface.Thm11 ↔
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (x : ℝ), (2 : ℝ) ≤ x →
      |((deg q x : ℕ) : ℝ) - (2 : ℝ) * li x| ≤ C * Real.sqrt x * Real.log (x * (q : ℝ)) ∧
      ∀ χ : (ZMod q)ˣ →* ℂˣ, χ ≠ 1 →
        ‖eigenvalue q x χ‖ ≤ C * Real.sqrt x * Real.log (x * (q : ℝ)) :=
  Iff.rfl

theorem thm117_iff : Iface.Thm117 ↔
    ∀ B : ℝ, (2 : ℝ) < B → ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q] (x : ℝ), (2 : ℝ) ≤ x → Real.rpow (Real.log (q : ℝ)) B ≤ x →
        ∀ χ : (ZMod q)ˣ →* ℂˣ, χ ≠ 1 →
          ‖eigenvalue q x χ‖ ≤
            C * Real.rpow (((deg q x : ℕ) : ℝ) * Real.log ((deg q x : ℕ) : ℝ))
              ((1 : ℝ) / (2 : ℝ) + (1 : ℝ) / B) :=
  Iff.rfl

theorem lemma21_iff : Iface.Lemma21 ↔
    ∀ (q : ℕ) [NeZero q] (x : ℝ) (c : ℝ), 0 < c → c < ((deg q x : ℕ) : ℝ) →
      (∀ χ : (ZMod q)ˣ →* ℂˣ, χ ≠ 1 → ‖eigenvalue q x χ‖ ≤ c) →
      ∀ (t : ℕ) (v : (ZMod q)ˣ) (S : Finset (ZMod q)ˣ), S.Nonempty →
        Real.log ((2 : ℝ) * ((q.totient : ℕ) : ℝ) / Real.sqrt ((S.card : ℕ) : ℝ))
            / Real.log (((deg q x : ℕ) : ℝ) / c) ≤ ((t : ℕ) : ℝ) →
        ((1 : ℝ) / (2 : ℝ)) * (((S.card : ℕ) : ℝ) / ((q.totient : ℕ) : ℝ)) ≤ walkProb q x t v S :=
  Iff.rfl

theorem cor13_iff : Iface.Cor13 ↔
    ∀ B : ℝ, (2 : ℝ) < B → ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ, ∀ (q : ℕ) [NeZero q], q₀ ≤ q →
      ∀ x : ℝ, Real.rpow (Real.log (q : ℝ)) B ≤ x →
        ∀ t : ℕ, C * Real.log ((q.totient : ℕ) : ℝ) / Real.log (Real.log (q : ℝ)) ≤ ((t : ℕ) : ℝ) →
          ∀ (v : (ZMod q)ˣ) (S : Finset (ZMod q)ˣ),
            ((1 : ℝ) / (2 : ℝ)) * (((S.card : ℕ) : ℝ) / ((q.totient : ℕ) : ℝ))
              ≤ walkProb q x t v S :=
  Iff.rfl

/-! ## the hypotheses are satisfiable -/

theorem exists_x (q : ℕ) (B : ℝ) : ∃ x : ℝ, 2 ≤ x ∧ Real.log q ^ B ≤ x :=
  ⟨max 2 (Real.log q ^ B), le_max_left _ _, le_max_right _ _⟩

theorem exists_t (C : ℝ) (q : ℕ) : ∃ t : ℕ, C * Real.log q.totient / Real.log (Real.log q) ≤ t :=
  exists_nat_ge _

/-- the bound of (1.5)/(1.6) is a positive number in the whole range x ≥ 2, q ≥ 1 -/
theorem bound_pos {C : ℝ} (hC : 0 < C) (q : ℕ) [NeZero q] {x : ℝ} (hx : 2 ≤ x) :
    0 < C * Real.sqrt x * Real.log (x * q) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h1 : 1 < x * q := by nlinarith
  have h2 : 0 < Real.log (x * q) := Real.log_pos h1
  have h3 : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  positivity

/-- no negative base in (log q)^B -/
theorem log_q_nonneg (q : ℕ) : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q

/-- no negative base in (k log k)^(1/2+1/B) -/
theorem deg_log_deg_nonneg (q : ℕ) (x : ℝ) : 0 ≤ (deg q x : ℝ) * Real.log (deg q x) :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

end JMV.Sanity

#print axioms JMV.onLineChi
#print axioms JMV.onLineZeta
#print axioms JMV.Sanity.cor13_iff
#print axioms JMV.Sanity.thm117_iff
