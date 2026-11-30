/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Mixing/Walk.lean — the walk probability `walkProb` of Defs.lean is the true t-step walk probability on Γ_x:
sanity lemmas (start, Markov step, total mass, additivity) and `walkProb = A^t 1_S / k^t`.
-/
import Mathlib
import JMVExpander.Iface

noncomputable section

namespace JMV.Mixing

variable {q : ℕ} {x : ℝ}

/-- the index type `↥(gens q x) × Bool` of the multiset `S_x` has `k = deg q x` elements -/
theorem card_step (q : ℕ) (x : ℝ) : Fintype.card (↥(gens q x) × Bool) = deg q x := by
  simp [deg, Fintype.card_prod, mul_comm]

/-- a sum over the steps is the sum over the generating primes of the values at `p` and `p⁻¹` -/
theorem sum_step {M : Type*} [AddCommMonoid M] (q : ℕ) (x : ℝ) (F : (ZMod q)ˣ → M) :
    ∑ s : ↥(gens q x) × Bool, F (stepUnit q x s)
      = ∑ p ∈ gens q x, (F (unitOf q p) + F (unitOf q p)⁻¹) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, stepUnit, ite_true, Bool.false_eq_true, ite_false]
  exact Finset.sum_coe_sort (gens q x) (fun p => F (unitOf q p) + F (unitOf q p)⁻¹)

/-- the adjacency operator is the sum over the steps -/
theorem adj_apply (f : (ZMod q)ˣ → ℂ) (g : (ZMod q)ˣ) :
    adj q x f g = ∑ s : ↥(gens q x) × Bool, f (stepUnit q x s * g) := by
  rw [sum_step q x (fun u => f (u * g))]; rfl

/-- the eigenvalue (1.4) is the sum of the character over the steps -/
theorem eigenvalue_eq_sum (ψ : (ZMod q)ˣ →* ℂˣ) :
    eigenvalue q x ψ = ∑ s : ↥(gens q x) × Bool, ((ψ (stepUnit q x s) : ℂˣ) : ℂ) := by
  rw [sum_step q x (fun u => ((ψ u : ℂˣ) : ℂ))]
  simp only [eigenvalue, map_inv]

/-- characters are eigenfunctions of `adj`, with eigenvalue (1.4) -/
theorem adj_char (ψ : (ZMod q)ˣ →* ℂˣ) :
    adj q x (fun g => ((ψ g : ℂˣ) : ℂ)) = eigenvalue q x ψ • (fun g => ((ψ g : ℂˣ) : ℂ)) := by
  funext g
  rw [adj_apply, Pi.smul_apply, smul_eq_mul, eigenvalue_eq_sum, Finset.sum_mul]
  refine Fintype.sum_congr _ _ (fun s => ?_)
  rw [map_mul, Units.val_mul]

/-- number of step sequences of length `t` -/
theorem card_walks (q : ℕ) (x : ℝ) (t : ℕ) :
    Fintype.card (Fin t → ↥(gens q x) × Bool) = deg q x ^ t := by
  rw [Fintype.card_pi_const, card_step]

/-- splitting off the first step of a walk -/
theorem sum_walk_succ {M : Type*} [AddCommMonoid M] (t : ℕ) (F : (ZMod q)ˣ → M) :
    ∑ w : Fin (t + 1) → ↥(gens q x) × Bool, F (∏ i, stepUnit q x (w i))
      = ∑ s : ↥(gens q x) × Bool, ∑ w : Fin t → ↥(gens q x) × Bool,
          F (stepUnit q x s * ∏ i, stepUnit q x (w i)) := by
  rw [← Fintype.sum_prod_type',
    ← (Fin.consEquiv (fun _ : Fin (t + 1) => ↥(gens q x) × Bool)).sum_comp]
  refine Fintype.sum_congr _ _ (fun p => ?_)
  rw [Fin.consEquiv_apply, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- `A^t f (v)` is the sum of `f` over the end points of all walks of length `t` from `v` -/
theorem adj_pow_apply (t : ℕ) (f : (ZMod q)ˣ → ℂ) (v : (ZMod q)ˣ) :
    ((adj q x) ^ t) f v = ∑ w : Fin t → ↥(gens q x) × Bool, f (walkEnd q x v w) := by
  induction t generalizing f with
  | zero => simp [walkEnd]
  | succ t ih =>
    rw [pow_succ]
    change ((adj q x) ^ t) (adj q x f) v = _
    rw [ih]
    simp only [walkEnd, adj_apply]
    rw [sum_walk_succ t (fun u => f (v * u)), Finset.sum_comm]
    refine Fintype.sum_congr _ _ (fun s => Fintype.sum_congr _ _ (fun w => ?_))
    rw [mul_left_comm]

/-- splitting off the first step of a walk, in terms of end points -/
theorem sum_walkEnd_succ {M : Type*} [AddCommMonoid M] (t : ℕ) (v : (ZMod q)ˣ)
    (F : (ZMod q)ˣ → M) :
    ∑ w : Fin (t + 1) → ↥(gens q x) × Bool, F (walkEnd q x v w)
      = ∑ s : ↥(gens q x) × Bool, ∑ w : Fin t → ↥(gens q x) × Bool,
          F (walkEnd q x (stepUnit q x s * v) w) := by
  have h := sum_walk_succ (q := q) (x := x) t (fun u => F (v * u))
  simp only [walkEnd]
  rw [h]
  refine Fintype.sum_congr _ _ (fun s => Fintype.sum_congr _ _ (fun w => ?_))
  rw [mul_left_comm, ← mul_assoc]

/-- `walkProb` as a normalized sum of indicators -/
theorem walkProb_eq_sum (t : ℕ) (v : (ZMod q)ˣ) (S : Finset (ZMod q)ˣ) :
    walkProb q x t v S
      = (∑ w : Fin t → ↥(gens q x) × Bool, if walkEnd q x v w ∈ S then (1 : ℝ) else 0)
          / (deg q x : ℝ) ^ t := by
  unfold walkProb
  rw [Finset.natCast_card_filter]

theorem walkProb_nonneg (t : ℕ) (v : (ZMod q)ˣ) (S : Finset (ZMod q)ˣ) :
    0 ≤ walkProb q x t v S :=
  div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)

theorem walkProb_le_one (t : ℕ) (v : (ZMod q)ˣ) (S : Finset (ZMod q)ˣ) :
    walkProb q x t v S ≤ 1 := by
  unfold walkProb
  refine div_le_one_of_le₀ ?_ (pow_nonneg (Nat.cast_nonneg _) _)
  calc _ ≤ ((Fintype.card (Fin t → ↥(gens q x) × Bool) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_univ _)
    _ = _ := by rw [card_walks, Nat.cast_pow]

/-- the walk of length 0 stays at `v` -/
theorem walkProb_zero (v : (ZMod q)ˣ) (S : Finset (ZMod q)ˣ) :
    walkProb q x 0 v S = if v ∈ S then 1 else 0 := by
  rw [walkProb_eq_sum]
  simp [walkEnd]

/-- Markov property (first step): `P_{t+1}(v, S) = (1/k) Σ_{s ∈ S_x} P_t(s·v, S)` -/
theorem walkProb_succ (t : ℕ) (v : (ZMod q)ˣ) (S : Finset (ZMod q)ˣ) :
    walkProb q x (t + 1) v S
      = (1 / (deg q x : ℝ)) * ∑ s : ↥(gens q x) × Bool, walkProb q x t (stepUnit q x s * v) S := by
  rw [walkProb_eq_sum, sum_walkEnd_succ t v (fun u => if u ∈ S then (1 : ℝ) else 0)]
  simp only [walkProb_eq_sum]
  rw [← Finset.sum_div, pow_succ]
  ring

/-- total mass 1 -/
theorem walkProb_univ [NeZero q] (h : 0 < deg q x) (t : ℕ) (v : (ZMod q)ˣ) :
    walkProb q x t v Finset.univ = 1 := by
  rw [walkProb_eq_sum]
  simp only [Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, card_walks,
    nsmul_eq_mul, mul_one, Nat.cast_pow]
  exact div_self (pow_ne_zero _ (Nat.cast_ne_zero.mpr h.ne'))

/-- finite additivity -/
theorem walkProb_union (t : ℕ) (v : (ZMod q)ˣ) {S T : Finset (ZMod q)ˣ} (h : Disjoint S T) :
    walkProb q x t v (S ∪ T) = walkProb q x t v S + walkProb q x t v T := by
  simp only [walkProb_eq_sum]
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Fintype.sum_congr _ _ (fun w => ?_)
  by_cases hS : walkEnd q x v w ∈ S
  · have hT := Finset.disjoint_left.mp h hS
    simp [hS, hT]
  · by_cases hT : walkEnd q x v w ∈ T <;> simp [hS, hT]

/-- monotonicity in the target set -/
theorem walkProb_mono (t : ℕ) (v : (ZMod q)ˣ) {S T : Finset (ZMod q)ˣ} (h : S ⊆ T) :
    walkProb q x t v S ≤ walkProb q x t v T := by
  simp only [walkProb_eq_sum]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg _) _)
  refine Finset.sum_le_sum (fun w _ => ?_)
  by_cases hS : walkEnd q x v w ∈ S
  · simp [hS, h hS]
  · by_cases hT : walkEnd q x v w ∈ T <;> simp [hS, hT]

/-- `P_t(v, S) = (A^t 1_S)(v) / k^t` -/
theorem walkProb_eq_adj_pow (t : ℕ) (v : (ZMod q)ˣ) (S : Finset (ZMod q)ˣ) :
    (walkProb q x t v S : ℂ)
      = ((adj q x) ^ t) (fun g => if g ∈ S then (1 : ℂ) else 0) v / (deg q x : ℂ) ^ t := by
  rw [adj_pow_apply, walkProb_eq_sum]
  push_cast
  congr 1
  refine Fintype.sum_congr _ _ (fun w => ?_)
  split_ifs <;> simp

end JMV.Mixing
