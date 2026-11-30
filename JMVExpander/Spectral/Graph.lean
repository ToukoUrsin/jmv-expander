/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Spectral/Graph.lean — graph sanity for Γ_x = Cay((ZMod q)ˣ, S_x): the adjacency operator is the
multigraph adjacency matrix edgeCount, which is symmetric (undirected) and k-regular.
Ends with `#print axioms` for the results of Spectral/.
-/
import JMVExpander.Spectral.Adj

set_option linter.unusedSectionVars false

noncomputable section

namespace JMV.Spectral

open Finset

/-- number of edges g → h of Γ_x: the steps s ∈ S_x (with multiplicity) with s·g = h -/
def edgeCount (q : ℕ) (x : ℝ) (g h : (ZMod q)ˣ) : ℕ :=
  #{s : ↥(gens q x) × Bool | stepUnit q x s * g = h}

variable (q : ℕ) [NeZero q] (x : ℝ)

/-- reversing a step: (p, b) ↦ (p, !b) -/
def flipStep : ↥(gens q x) × Bool ≃ ↥(gens q x) × Bool :=
  Equiv.prodCongr (Equiv.refl _) Equiv.boolNot

theorem stepUnit_flipStep (s : ↥(gens q x) × Bool) :
    stepUnit q x (flipStep q x s) = (stepUnit q x s)⁻¹ := by
  obtain ⟨p, b⟩ := s
  cases b <;> simp [stepUnit, flipStep]

/-- the adjacency operator as a sum over the steps -/
theorem adj_eq_sum_steps (f : (ZMod q)ˣ → ℂ) (g : (ZMod q)ˣ) :
    adj q x f g = ∑ s : ↥(gens q x) × Bool, f (stepUnit q x s * g) := by
  rw [adj_apply, Fintype.sum_prod_type,
    ← Finset.sum_coe_sort (gens q x) (fun p => f (unitOf q p * g) + f ((unitOf q p)⁻¹ * g))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_bool]
  simp [stepUnit]

/-- the adjacency operator is the adjacency matrix of the multigraph -/
theorem adj_eq_sum_edgeCount (f : (ZMod q)ˣ → ℂ) (g : (ZMod q)ˣ) :
    adj q x f g = ∑ h, (edgeCount q x g h : ℂ) * f h := by
  rw [adj_eq_sum_steps]
  symm
  calc ∑ h, (edgeCount q x g h : ℂ) * f h
      = ∑ h, ∑ s : ↥(gens q x) × Bool, if stepUnit q x s * g = h then f h else 0 := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [edgeCount, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        split_ifs <;> simp
    _ = ∑ s : ↥(gens q x) × Bool, ∑ h, if stepUnit q x s * g = h then f h else 0 :=
        Finset.sum_comm
    _ = ∑ s : ↥(gens q x) × Bool, f (stepUnit q x s * g) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_ite_eq]
        simp

/-- Γ_x is undirected -/
theorem edgeCount_symm (g h : (ZMod q)ˣ) : edgeCount q x g h = edgeCount q x h g := by
  unfold edgeCount
  refine Finset.card_equiv (flipStep q x) fun s => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, stepUnit_flipStep]
  constructor
  · rintro rfl
    rw [inv_mul_cancel_left]
  · intro e
    rw [← e, mul_inv_cancel_left]

/-- Γ_x is k-regular, k = deg -/
theorem sum_edgeCount (g : (ZMod q)ˣ) : ∑ h, edgeCount q x g h = deg q x := by
  unfold edgeCount
  rw [← Finset.card_eq_sum_card_fiberwise (fun s _ => Finset.mem_univ _), Finset.card_univ,
    Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, deg, mul_comm]

end JMV.Spectral

#print axioms JMV.Spectral.adj_char
#print axioms JMV.Spectral.eigenvalue_one
#print axioms JMV.Spectral.adj_const
#print axioms JMV.Spectral.eigenvalue_im
#print axioms JMV.Spectral.norm_eigenvalue_le
#print axioms JMV.Spectral.hasEigenvalue_adj_iff
#print axioms JMV.Spectral.nontrivial_eigenvector
#print axioms JMV.Spectral.char_sum_zero
#print axioms JMV.Spectral.adj_l2_bound
#print axioms JMV.Spectral.adj_mean_zero
#print axioms JMV.Spectral.adj_eq_sum_edgeCount
#print axioms JMV.Spectral.edgeCount_symm
#print axioms JMV.Spectral.sum_edgeCount
#print axioms JMV.Spectral.charFourier_adj
#print axioms JMV.Spectral.charFourier_inversion
#print axioms JMV.Spectral.parseval
