/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Sanity/Basic.lean — small independent checks of the definitions in Defs.lean (statement-fidelity checks).
Only `thm117_all_x` is used by Main.lean (it removes the hypothesis 2 ≤ x from (1.7)); nothing else here is
used by the main proof.
-/
import Mathlib
import JMVExpander.Iface

namespace JMV.Sanity
open JMV

/-! ## gens, unitOf, the group -/

/-- gens q x is exactly the set of primes p ≤ x, p ∤ q. -/
theorem mem_gens {q : ℕ} {x : ℝ} {p : ℕ} :
    p ∈ gens q x ↔ p.Prime ∧ (p : ℝ) ≤ x ∧ ¬ p ∣ q := by
  unfold gens
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, h2⟩, hp, hq⟩
    exact ⟨hp, (Nat.le_floor_iff' hp.ne_zero).mp h2, hq⟩
  · rintro ⟨hp, h2, hq⟩
    exact ⟨⟨hp.one_lt.le, (Nat.le_floor_iff' hp.ne_zero).mpr h2⟩, hp, hq⟩

/-- every generator is coprime to q, so unitOf never takes its junk value on gens. -/
theorem coprime_of_mem_gens {q : ℕ} {x : ℝ} {p : ℕ} (h : p ∈ gens q x) : p.Coprime q :=
  (Nat.Prime.coprime_iff_not_dvd (mem_gens.mp h).1).mpr (mem_gens.mp h).2.2

/-- no generators (the graph has no edges) for x < 2. -/
theorem gens_eq_empty_of_lt_two {q : ℕ} {x : ℝ} (hx : x < 2) : gens q x = ∅ := by
  by_contra h
  obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr h
  have h1 := mem_gens.mp hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast h1.1.two_le
  linarith [h1.2.1]

/-- gens only depends on ⌊x⌋. -/
theorem gens_natCast (q n : ℕ) :
    gens q (n : ℝ) = (Finset.Icc 1 n).filter (fun p => p.Prime ∧ ¬ p ∣ q) := by
  unfold gens
  rw [Nat.floor_natCast]

/-- unitOf q n is the class of n mod q. -/
theorem unitOf_val {q n : ℕ} (h : n.Coprime q) :
    ((unitOf q n : (ZMod q)ˣ) : ZMod q) = (n : ZMod q) := by
  unfold unitOf
  split
  · exact ZMod.coe_unitOfCoprime n _
  · contradiction

theorem unitOf_of_not_coprime {q n : ℕ} (h : ¬ n.Coprime q) : unitOf q n = 1 := by
  unfold unitOf
  simp only [h, ↓reduceDIte]

/-- |G| = φ(q). -/
theorem card_units (q : ℕ) [NeZero q] : Fintype.card (ZMod q)ˣ = q.totient :=
  ZMod.card_units_eq_totient q

/-! ## concrete evaluations -/

theorem gens_7_6 : gens 7 6 = {2, 3, 5} := by
  ext p
  rw [mem_gens]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hle, hq⟩
    have hle' : p ≤ 6 := by exact_mod_cast hle
    interval_cases p <;> revert hp hq <;> norm_num
  · rintro (rfl | rfl | rfl) <;> norm_num

theorem deg_7_6 : deg 7 6 = 6 := by
  rw [deg, gens_7_6]; decide

/-- q = 6, x = 10: the primes 2, 3 divide q and are left out. -/
theorem gens_6_10 : gens 6 10 = {5, 7} := by
  ext p
  rw [mem_gens]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hle, hq⟩
    have hle' : p ≤ 10 := by exact_mod_cast hle
    interval_cases p <;> revert hp hq <;> norm_num
  · rintro (rfl | rfl) <;> norm_num

theorem deg_6_10 : deg 6 10 = 4 := by
  rw [deg, gens_6_10]; decide

/-- the class of 2 mod 5 is not trivial -/
theorem unitOf_5_2_ne_one : unitOf 5 2 ≠ 1 := by
  intro h
  have h2 : ((unitOf 5 2 : (ZMod 5)ˣ) : ZMod 5) = ((2 : ℕ) : ZMod 5) := unitOf_val (by decide)
  rw [h, Units.val_one] at h2
  exact absurd h2 (by decide)

/-! ## li -/

theorem li_two : li 2 = 0 := by
  unfold li
  exact intervalIntegral.integral_same

theorem li_nonneg {x : ℝ} (hx : 2 ≤ x) : 0 ≤ li x := by
  unfold li
  refine intervalIntegral.integral_nonneg hx (fun t ht => ?_)
  have h : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
  positivity

/-! ## eigenvalues and the adjacency operator -/

/-- the trivial character gives λ_triv = k = |S_x|. -/
theorem eigenvalue_one (q : ℕ) (x : ℝ) : eigenvalue q x 1 = (deg q x : ℂ) := by
  unfold eigenvalue deg
  simp only [MonoidHom.one_apply, inv_one, Units.val_one, Finset.sum_const, nsmul_eq_mul]
  push_cast
  ring

theorem norm_char (q : ℕ) [NeZero q] (χ : (ZMod q)ˣ →* ℂˣ) (u : (ZMod q)ˣ) :
    ‖((χ u : ℂˣ) : ℂ)‖ = 1 := by
  have h : ((χ u : ℂˣ) : ℂ) ^ Fintype.card (ZMod q)ˣ = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one h Fintype.card_ne_zero

/-- trivial bound: every eigenvalue has modulus at most k = λ_triv. -/
theorem norm_eigenvalue_le (q : ℕ) [NeZero q] (x : ℝ) (χ : (ZMod q)ˣ →* ℂˣ) :
    ‖eigenvalue q x χ‖ ≤ (deg q x : ℝ) := by
  unfold eigenvalue deg
  calc ‖∑ p ∈ gens q x, (((χ (unitOf q p) : ℂˣ) : ℂ) + (((χ (unitOf q p))⁻¹ : ℂˣ) : ℂ))‖
      ≤ ∑ p ∈ gens q x, ‖((χ (unitOf q p) : ℂˣ) : ℂ) + (((χ (unitOf q p))⁻¹ : ℂˣ) : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _p ∈ gens q x, (2 : ℝ) := Finset.sum_le_sum (fun p _ => by
        refine (norm_add_le _ _).trans ?_
        rw [Units.val_inv_eq_inv_val, norm_inv, norm_char]
        norm_num)
    _ = ((2 * (gens q x).card : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring

theorem adj_apply (q : ℕ) (x : ℝ) (f : (ZMod q)ˣ → ℂ) (g : (ZMod q)ˣ) :
    adj q x f g = ∑ p ∈ gens q x, (f (unitOf q p * g) + f ((unitOf q p)⁻¹ * g)) := rfl

/-- (A f)(g) = Σ_{s ∈ S_x} f(s·g), the sum over the multiset S_x (indexed by gens × Bool): (1.1), (1.4). -/
theorem adj_eq_sum_steps (q : ℕ) (x : ℝ) (f : (ZMod q)ˣ → ℂ) (g : (ZMod q)ˣ) :
    adj q x f g = ∑ s : ↥(gens q x) × Bool, f (stepUnit q x s * g) := by
  rw [adj_apply, Fintype.sum_prod_type, ← Finset.sum_coe_sort (gens q x)]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Fintype.sum_bool]
  rfl

/-- the graph is k-regular: constants are eigenfunctions with eigenvalue k = deg. -/
theorem adj_const (q : ℕ) (x : ℝ) (c : ℂ) :
    adj q x (fun _ => c) = fun _ => (deg q x : ℂ) * c := by
  funext g
  simp only [adj_apply, Finset.sum_const, nsmul_eq_mul, deg]
  push_cast
  ring

/-- (1.4): every character is an eigenfunction of adj, with eigenvalue (eigenvalue q x χ). -/
theorem adj_char (q : ℕ) (x : ℝ) (χ : (ZMod q)ˣ →* ℂˣ) :
    adj q x (fun g => ((χ g : ℂˣ) : ℂ)) = fun g => eigenvalue q x χ * ((χ g : ℂˣ) : ℂ) := by
  funext g
  simp only [adj_apply, eigenvalue, Finset.sum_mul, map_mul, map_inv, Units.val_mul, add_mul]

/-- adj applied to the delta function at w, evaluated at g, counts the edges between g and w
(elements s of the multiset S_x with s·g = w). -/
theorem adj_single (q : ℕ) (x : ℝ) (w g : (ZMod q)ˣ) :
    adj q x (Pi.single w 1) g =
      ((Finset.univ.filter (fun s : ↥(gens q x) × Bool => stepUnit q x s * g = w)).card : ℂ) := by
  rw [adj_eq_sum_steps, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Pi.single_apply]

/-- nontrivial characters exist as soon as the group is nontrivial (so (1.6) is not vacuous) -/
theorem exists_nontrivial_char (q : ℕ) [NeZero q] (u : (ZMod q)ˣ) (hu : u ≠ 1) :
    ∃ χ : (ZMod q)ˣ →* ℂˣ, χ ≠ 1 := by
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (ZMod q)ˣ ℂ hu
  exact ⟨φ, fun h => hφ (by rw [h]; rfl)⟩

theorem exists_nontrivial_char_five : ∃ χ : (ZMod 5)ˣ →* ℂˣ, χ ≠ 1 :=
  exists_nontrivial_char 5 _ unitOf_5_2_ne_one

/-! ## (1.7) needs no lower bound on x -/

/-- The hypothesis 2 ≤ x of Iface.Thm117 is harmless: for x < 2 there are no generators and
both sides vanish. So Thm117 gives (1.7) exactly as in the paper (only x ≥ (log q)^B). -/
theorem thm117_all_x (h : Iface.Thm117) : ∀ B : ℝ, 2 < B → ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (x : ℝ), Real.log q ^ B ≤ x →
      ∀ χ : (ZMod q)ˣ →* ℂˣ, χ ≠ 1 →
        ‖eigenvalue q x χ‖ ≤ C * ((deg q x : ℝ) * Real.log (deg q x)) ^ (1 / 2 + 1 / B) := by
  intro B hB
  obtain ⟨C, hC, hmain⟩ := h B hB
  refine ⟨C, hC, fun q _ x hx χ hχ => ?_⟩
  by_cases h2 : 2 ≤ x
  · exact hmain q x h2 hx χ hχ
  · have he : gens q x = ∅ := gens_eq_empty_of_lt_two (not_le.mp h2)
    have h0 : eigenvalue q x χ = 0 := by simp [eigenvalue, he]
    have hd : deg q x = 0 := by simp [deg, he]
    rw [h0, norm_zero, hd]
    exact mul_nonneg hC.le (Real.rpow_nonneg (by simp) _)

end JMV.Sanity

#print axioms JMV.Sanity.mem_gens
#print axioms JMV.Sanity.gens_7_6
#print axioms JMV.Sanity.gens_6_10
#print axioms JMV.Sanity.adj_char
#print axioms JMV.Sanity.adj_single
#print axioms JMV.Sanity.norm_eigenvalue_le
#print axioms JMV.Sanity.exists_nontrivial_char_five
#print axioms JMV.Sanity.thm117_all_x
