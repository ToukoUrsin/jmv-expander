/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Sanity/Walk.lean — small independent checks of walkProb (statement-fidelity checks).
-/
import Mathlib
import JMVExpander.Iface

namespace JMV.Sanity
open JMV

/-- walkProb with any decidability instance (the definition uses the classical one). -/
theorem walkProb_eq (q : ℕ) (x : ℝ) (t : ℕ) (v : (ZMod q)ˣ) (S : Finset (ZMod q)ˣ)
    [DecidablePred (fun w : Fin t → ↥(gens q x) × Bool => walkEnd q x v w ∈ S)] :
    walkProb q x t v S =
      ((Finset.univ.filter (fun w : Fin t → ↥(gens q x) × Bool => walkEnd q x v w ∈ S)).card : ℝ)
        / (deg q x : ℝ) ^ t := by
  unfold walkProb
  congr!

/-- the index type of the multiset S_x has k = deg elements -/
theorem card_steps (q : ℕ) (x : ℝ) : Fintype.card (↥(gens q x) × Bool) = deg q x := by
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, deg, mul_comm]

/-- there are k^t step sequences of length t -/
theorem card_walks (q : ℕ) (x : ℝ) (t : ℕ) :
    Fintype.card (Fin t → ↥(gens q x) × Bool) = deg q x ^ t := by
  rw [Fintype.card_pi_const, card_steps]

theorem walkProb_nonneg (q : ℕ) (x : ℝ) (t : ℕ) (v : (ZMod q)ˣ) (S : Finset (ZMod q)ˣ) :
    0 ≤ walkProb q x t v S := by
  unfold walkProb
  positivity

theorem walkProb_le_one (q : ℕ) (x : ℝ) (t : ℕ) (v : (ZMod q)ˣ) (S : Finset (ZMod q)ˣ) :
    walkProb q x t v S ≤ 1 := by
  classical
  rw [walkProb_eq]
  refine div_le_one_of_le₀ ?_ (by positivity)
  have h := Finset.card_le_univ
    (Finset.univ.filter (fun w : Fin t → ↥(gens q x) × Bool => walkEnd q x v w ∈ S))
  rw [card_walks] at h
  exact_mod_cast h

/-- total probability 1 (when the graph has at least one generator) -/
theorem walkProb_univ (q : ℕ) [NeZero q] (x : ℝ) (t : ℕ) (v : (ZMod q)ˣ) (h : 0 < deg q x) :
    walkProb q x t v Finset.univ = 1 := by
  classical
  rw [walkProb_eq]
  have hu : (Finset.univ.filter (fun w : Fin t → ↥(gens q x) × Bool =>
      walkEnd q x v w ∈ (Finset.univ : Finset (ZMod q)ˣ))) = Finset.univ := by
    simp
  rw [hu, Finset.card_univ, card_walks]
  push_cast
  exact div_self (pow_ne_zero _ (by exact_mod_cast h.ne'))

/-- junk case: no generators and t ≥ 1 (no walk exists) gives walkProb = 0 -/
theorem walkProb_eq_zero_of_deg_zero {q : ℕ} {x : ℝ} {t : ℕ} {v : (ZMod q)ˣ} {S : Finset (ZMod q)ˣ}
    (hd : deg q x = 0) (ht : t ≠ 0) : walkProb q x t v S = 0 := by
  unfold walkProb
  rw [hd, Nat.cast_zero, zero_pow ht, div_zero]

theorem walkEnd_zero (q : ℕ) (x : ℝ) (v : (ZMod q)ˣ) (w : Fin 0 → ↥(gens q x) × Bool) :
    walkEnd q x v w = v := by
  simp [walkEnd]

/-- a walk of length 0 stays at v -/
theorem walkProb_zero (q : ℕ) (x : ℝ) (v : (ZMod q)ˣ) (S : Finset (ZMod q)ˣ) :
    walkProb q x 0 v S = if v ∈ S then 1 else 0 := by
  classical
  rw [walkProb_eq]
  simp only [walkEnd_zero, pow_zero, div_one, Finset.filter_const]
  split_ifs with h
  · simp
  · simp

/-- one step: the probability of going from v to w is (number of s ∈ S_x with s·v = w)/k -/
theorem walkProb_one (q : ℕ) (x : ℝ) (v w : (ZMod q)ˣ) :
    walkProb q x 1 v {w} =
      ((Finset.univ.filter (fun s : ↥(gens q x) × Bool => stepUnit q x s * v = w)).card : ℝ)
        / (deg q x : ℝ) := by
  classical
  rw [walkProb_eq, pow_one]
  congr 2
  refine Finset.card_bij (fun f _ => f 0) ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, walkEnd,
      Fin.prod_univ_one] at hf ⊢
    rw [mul_comm]; exact hf
  · intro f _ g _ h
    funext i
    rw [Subsingleton.elim i 0]; exact h
  · intro s hs
    refine ⟨fun _ => s, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, walkEnd,
      Fin.prod_univ_one] at hs ⊢
    rw [mul_comm]; exact hs

/-- Cor13 has content: it forces the graph to have edges for all large q (it cannot hold through the
junk value of walkProb). -/
theorem cor13_deg_pos (h : Iface.Cor13) : ∀ B : ℝ, 2 < B → ∃ q₀ : ℕ, ∀ (q : ℕ) [NeZero q], q₀ ≤ q →
    ∀ x : ℝ, Real.log q ^ B ≤ x → 0 < deg q x := by
  intro B hB
  obtain ⟨C, _, q₀, hq⟩ := h B hB
  refine ⟨q₀, fun q _ hq0 x hx => ?_⟩
  by_contra hd
  have hd0 : deg q x = 0 := by omega
  obtain ⟨t, ht⟩ := exists_nat_ge (max 1 (C * Real.log q.totient / Real.log (Real.log q)))
  have ht1 : (1 : ℝ) ≤ t := le_trans (le_max_left _ _) ht
  have htne : t ≠ 0 := by
    rintro rfl
    norm_num at ht1
  have key := hq q hq0 x hx t (le_trans (le_max_right _ _) ht) 1 Finset.univ
  rw [walkProb_eq_zero_of_deg_zero hd0 htne, Finset.card_univ, ZMod.card_units_eq_totient] at key
  have hpos : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  rw [div_self hpos.ne'] at key
  norm_num at key

end JMV.Sanity

#print axioms JMV.Sanity.walkProb_le_one
#print axioms JMV.Sanity.walkProb_univ
#print axioms JMV.Sanity.walkProb_zero
#print axioms JMV.Sanity.walkProb_one
#print axioms JMV.Sanity.cor13_deg_pos
