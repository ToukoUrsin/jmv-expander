/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Glue/Thm11.lean — (1.5) and (1.6) of Jao–Miller–Venkatesan Theorem 1.1 (K = ℚ) from the two prime-sum
estimates Iface.PrimeCharSum and Iface.PrimeCountLi.  All elementary.
-/
import Mathlib
import JMVExpander.Iface

noncomputable section

namespace JMV.Glue

open Finset

/-- the Dirichlet character mod q (zero on non-units) attached to a character of (ℤ/qℤ)* -/
def psi (q : ℕ) (χ : (ZMod q)ˣ →* ℂˣ) : DirichletCharacter ℂ q := MulChar.ofUnitHom χ

lemma psi_coe_unit (q : ℕ) (χ : (ZMod q)ˣ →* ℂˣ) (u : (ZMod q)ˣ) :
    psi q χ (u : ZMod q) = ((χ u : ℂˣ) : ℂ) := MulChar.ofUnitHom_coe χ u

lemma psi_prime_of_not_dvd {q p : ℕ} (χ : (ZMod q)ˣ →* ℂˣ) (hp : p.Prime) (h : ¬ p ∣ q) :
    psi q χ (p : ZMod q) = ((χ (unitOf q p) : ℂˣ) : ℂ) := by
  have hc : p.Coprime q := (Nat.Prime.coprime_iff_not_dvd hp).2 h
  have hu : unitOf q p = ZMod.unitOfCoprime p hc := dite_eq_left hc
  rw [hu, ← psi_coe_unit, ZMod.coe_unitOfCoprime]

lemma psi_prime_of_dvd {q p : ℕ} (χ : (ZMod q)ˣ →* ℂˣ) (hp : p.Prime) (h : p ∣ q) :
    psi q χ (p : ZMod q) = 0 := by
  apply MulChar.map_nonunit
  rw [ZMod.isUnit_iff_coprime, Nat.Prime.coprime_iff_not_dvd hp]
  exact not_not.2 h

/-- a nontrivial character of (ℤ/qℤ)* gives a non-principal Dirichlet character -/
lemma psi_ne_one {q : ℕ} {χ : (ZMod q)ˣ →* ℂˣ} (hχ : χ ≠ 1) : psi q χ ≠ 1 := by
  intro h
  apply hχ
  refine MonoidHom.ext fun u => Units.ext ?_
  have := psi_coe_unit q χ u
  rw [h, MulChar.one_apply_coe] at this
  rw [MonoidHom.one_apply, Units.val_one]
  exact this.symm

/-- the half eigenvalue Σ_{p ≤ x, p ∤ q} χ(p) -/
def charsum (q : ℕ) (x : ℝ) (χ : (ZMod q)ˣ →* ℂˣ) : ℂ :=
  ∑ p ∈ gens q x, ((χ (unitOf q p) : ℂˣ) : ℂ)

/-- Σ_{p ∈ gens q x} χ(p) = Σ_{p ≤ x prime} ψ(p), the sum of Iface.PrimeCharSum -/
lemma charsum_eq (q : ℕ) (x : ℝ) (χ : (ZMod q)ˣ →* ℂˣ) :
    charsum q x χ = ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, psi q χ (p : ZMod q) := by
  unfold charsum gens
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · by_cases hd : p ∣ q
    · rw [ite_eq_right (fun h => h.2 hd), ite_eq_left hp, psi_prime_of_dvd χ hp hd]
    · rw [ite_eq_left ⟨hp, hd⟩, ite_eq_left hp, psi_prime_of_not_dvd χ hp hd]
  · rw [ite_eq_right (fun h => hp h.1), ite_eq_right hp]

lemma norm_chi_unit (q : ℕ) (χ : (ZMod q)ˣ →* ℂˣ) (u : (ZMod q)ˣ) : ‖((χ u : ℂˣ) : ℂ)‖ = 1 := by
  rw [← psi_coe_unit]
  exact DirichletCharacter.unit_norm_eq_one _ u

lemma coe_inv_chi (q : ℕ) (χ : (ZMod q)ˣ →* ℂˣ) (u : (ZMod q)ˣ) :
    (((χ u)⁻¹ : ℂˣ) : ℂ) = (starRingEnd ℂ) ((χ u : ℂˣ) : ℂ) := by
  rw [Units.val_inv_eq_inv_val, Complex.inv_eq_conj (norm_chi_unit q χ u)]

/-- λ_χ = S + conj S with S = Σ_{p ≤ x prime} ψ(p) -/
theorem eigenvalue_eq_charsum (q : ℕ) (x : ℝ) (χ : (ZMod q)ˣ →* ℂˣ) :
    eigenvalue q x χ =
      (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, psi q χ (p : ZMod q)) +
        (starRingEnd ℂ) (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, psi q χ (p : ZMod q)) := by
  rw [← charsum_eq]
  unfold eigenvalue charsum
  rw [map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coe_inv_chi]

theorem norm_eigenvalue_le_two_mul (q : ℕ) (x : ℝ) (χ : (ZMod q)ˣ →* ℂˣ) :
    ‖eigenvalue q x χ‖ ≤
      2 * ‖∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, psi q χ (p : ZMod q)‖ := by
  rw [eigenvalue_eq_charsum]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_conj, two_mul]

/-- the primes p ≤ x dividing q -/
def badPrimes (q : ℕ) (x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ∣ q)

lemma primeCounting_eq_card (n : ℕ) :
    Nat.primeCounting n = ((Finset.Icc 1 n).filter Nat.Prime).card := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h2.one_lt.le, by omega⟩, h2⟩
  · rintro ⟨⟨_, h1⟩, h2⟩
    exact ⟨by omega, h2⟩

lemma gens_union_badPrimes (q : ℕ) (x : ℝ) :
    (gens q x).card + (badPrimes q x).card = ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).card := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime) (fun p => ¬ p ∣ q)
  rw [Finset.filter_filter, Finset.filter_filter] at h
  rw [← h]
  unfold gens badPrimes
  congr 2
  refine Finset.filter_congr fun p _ => ?_
  rw [not_not]

/-- |S_x| = 2·π(x) − 2·#{p ≤ x : p ∣ q} -/
theorem deg_eq (q : ℕ) (x : ℝ) :
    deg q x + 2 * (badPrimes q x).card = 2 * Nat.primeCounting ⌊x⌋₊ := by
  rw [primeCounting_eq_card, ← gens_union_badPrimes]
  unfold deg
  ring

/-- #{p ≤ x : p ∣ q} ≤ ω(q) ≤ log q / log 2 -/
theorem card_primes_dvd_le_log {q : ℕ} (hq : q ≠ 0) (x : ℝ) :
    ((badPrimes q x).card : ℝ) ≤ Real.log q / Real.log 2 := by
  have hsub : badPrimes q x ⊆ q.primeFactors := by
    intro p hp
    have := (Finset.mem_filter.1 hp).2
    exact Nat.mem_primeFactors.2 ⟨this.1, this.2, hq⟩
  have h1 : (badPrimes q x).card ≤ q.primeFactors.card := Finset.card_le_card hsub
  have h2 : 2 ^ q.primeFactors.card ≤ q :=
    calc 2 ^ q.primeFactors.card ≤ ∏ p ∈ q.primeFactors, p :=
          Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero hq) (Nat.prod_primeFactors_dvd q)
  have h3 : (2:ℝ) ^ (badPrimes q x).card ≤ q :=
    calc (2:ℝ) ^ (badPrimes q x).card ≤ (2:ℝ) ^ q.primeFactors.card :=
          pow_le_pow_right₀ (by norm_num) h1
      _ ≤ q := by exact_mod_cast h2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hl2]
  calc ((badPrimes q x).card : ℝ) * Real.log 2
      = Real.log ((2:ℝ) ^ (badPrimes q x).card) := by rw [Real.log_pow]
    _ ≤ Real.log q := Real.log_le_log (by positivity) h3

/-- Theorem 1.1, (1.5) and (1.6), from the prime character sum bound and π(x) − li(x). -/
theorem thm11_of (h1 : Iface.PrimeCharSum) (h2 : Iface.PrimeCountLi) : Iface.Thm11 := by
  obtain ⟨C₁, hC₁, H1⟩ := h1
  obtain ⟨C₂, hC₂, H2⟩ := h2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : 0 < 1 / Real.log 2 := one_div_pos.2 hl2
  refine ⟨2 * C₁ + (2 * C₂ + 2 * (1 / Real.log 2)), by positivity, ?_⟩
  intro q _ x hx
  have hq : q ≠ 0 := NeZero.ne q
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hq
  have hx0 : (0:ℝ) < x := by linarith
  have hx1 : (1:ℝ) ≤ x := by linarith
  have hsx : 1 ≤ Real.sqrt x := by
    have h := Real.sqrt_le_sqrt hx1
    rwa [Real.sqrt_one] at h
  have hlx0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlx : Real.log x ≤ Real.log (x * q) :=
    Real.log_le_log hx0 (le_mul_of_one_le_right hx0.le hq1)
  have hlq : Real.log q ≤ Real.log (x * q) :=
    Real.log_le_log (by linarith) (le_mul_of_one_le_left (by linarith) hx1)
  have hL : 0 ≤ Real.log (x * q) := hlx0.trans hlx
  have hT : 0 ≤ Real.sqrt x * Real.log (x * q) := mul_nonneg (Real.sqrt_nonneg x) hL
  have key : (2 * C₁ + (2 * C₂ + 2 * (1 / Real.log 2))) * Real.sqrt x * Real.log (x * q)
      = 2 * (C₁ * (Real.sqrt x * Real.log (x * q))) + 2 * (C₂ * (Real.sqrt x * Real.log (x * q)))
        + 2 * ((1 / Real.log 2) * (Real.sqrt x * Real.log (x * q))) := by ring
  have t1 : 0 ≤ C₁ * (Real.sqrt x * Real.log (x * q)) := mul_nonneg hC₁.le hT
  have t2 : 0 ≤ C₂ * (Real.sqrt x * Real.log (x * q)) := mul_nonneg hC₂.le hT
  have t3 : 0 ≤ (1 / Real.log 2) * (Real.sqrt x * Real.log (x * q)) := mul_nonneg hl2'.le hT
  rw [key]
  constructor
  · have hdeg : ((deg q x : ℕ) : ℝ) + 2 * ((badPrimes q x).card : ℝ)
        = 2 * (Nat.primeCounting ⌊x⌋₊ : ℝ) := by exact_mod_cast deg_eq q x
    have hpi := H2 x hx
    have hbad := card_primes_dvd_le_log hq x
    have hbad0 : (0:ℝ) ≤ ((badPrimes q x).card : ℝ) := Nat.cast_nonneg _
    have e1 : C₂ * Real.sqrt x * Real.log x ≤ C₂ * (Real.sqrt x * Real.log (x * q)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlx (Real.sqrt_nonneg x)) hC₂.le
    have hqT : Real.log q ≤ Real.sqrt x * Real.log (x * q) :=
      hlq.trans (le_mul_of_one_le_left hL hsx)
    have e2 : Real.log q / Real.log 2 ≤ (1 / Real.log 2) * (Real.sqrt x * Real.log (x * q)) := by
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_left hqT hl2'.le
    rw [abs_le] at hpi ⊢
    constructor <;> linarith [hpi.1, hpi.2]
  · intro χ hχ
    have hn := norm_eigenvalue_le_two_mul q x χ
    have hs := H1 q (psi q χ) (psi_ne_one hχ) x hx
    have e : C₁ * Real.sqrt x * Real.log (x * q) = C₁ * (Real.sqrt x * Real.log (x * q)) := by ring
    linarith

end JMV.Glue

#print axioms JMV.Glue.deg_eq
#print axioms JMV.Glue.card_primes_dvd_le_log
#print axioms JMV.Glue.eigenvalue_eq_charsum
#print axioms JMV.Glue.norm_eigenvalue_le_two_mul
#print axioms JMV.Glue.thm11_of
