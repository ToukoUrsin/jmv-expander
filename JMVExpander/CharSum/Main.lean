/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
CharSum/Main.lean — reduction of an arbitrary non-principal character to its primitive character,
and the result `primeCharSum_of : Iface.PsiChiPrimitive → Iface.PrimeCharSum`.
-/
import Mathlib
import JMVExpander.Iface
import JMVExpander.CharSum.Theta

open Finset Real

noncomputable section

namespace JMV.CharSum

/-- `2^{ω(q)} ≤ q` -/
theorem two_pow_card_primeFactors_le {q : ℕ} (hq : q ≠ 0) : 2 ^ q.primeFactors.card ≤ q := by
  calc 2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ q.primeFactors, p :=
        Finset.prod_le_prod (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero hq) (Nat.prod_primeFactors_dvd q)

/-- `ω(q) ≤ log q / log 2` -/
theorem card_primeFactors_le_log {q : ℕ} (hq : q ≠ 0) :
    (q.primeFactors.card : ℝ) ≤ log q / log 2 := by
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  rw [le_div_iff₀ hlog2]
  have h : ((2:ℝ)) ^ q.primeFactors.card ≤ q := by exact_mod_cast two_pow_card_primeFactors_le hq
  have := log_le_log (by positivity) h
  rwa [log_pow] at this

/-- for a prime `p ∤ q`, `χ(p) = χ*(p)` -/
theorem eq_primitive_of_not_dvd {q : ℕ} (χ : DirichletCharacter ℂ q) {p : ℕ} (hp : p.Prime)
    (hpq : ¬ p ∣ q) : χ (p : ZMod q) = χ.primitiveCharacter (p : ZMod χ.conductor) := by
  have hcop : IsCoprime (p : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr hpq)
  have h := χ.primitiveCharacter_apply_of_isCoprime hcop
  simpa using h.symm

/-- for a prime `p ∣ q`, `χ(p) = 0` -/
theorem eq_zero_of_dvd {q : ℕ} (χ : DirichletCharacter ℂ q) {p : ℕ} (hp : p.Prime)
    (hpq : p ∣ q) : χ (p : ZMod q) = 0 :=
  MulChar.map_nonunit χ (by rw [ZMod.isUnit_prime_iff_not_dvd hp]; exact not_not.mpr hpq)

/-- the prime sum of `χ` and of its primitive character differ by at most `ω(q)` -/
theorem norm_primeSum_sub_le {q : ℕ} (hq : q ≠ 0) (χ : DirichletCharacter ℂ q) (N : ℕ) :
    ‖∑ p ∈ (Icc 1 N).filter Nat.Prime, χ (p : ZMod q)
      - ∑ p ∈ (Icc 1 N).filter Nat.Prime, χ.primitiveCharacter (p : ZMod χ.conductor)‖
      ≤ q.primeFactors.card := by
  have h1 := sum_filter_add_sum_filter_not ((Icc 1 N).filter Nat.Prime) (fun p ↦ p ∣ q)
    (fun p ↦ χ (p : ZMod q))
  have h2 := sum_filter_add_sum_filter_not ((Icc 1 N).filter Nat.Prime) (fun p ↦ p ∣ q)
    (fun p ↦ χ.primitiveCharacter (p : ZMod χ.conductor))
  have h3 : ∑ p ∈ ((Icc 1 N).filter Nat.Prime).filter (fun p ↦ p ∣ q), χ (p : ZMod q) = 0 :=
    sum_eq_zero fun p hp ↦ by
      rw [mem_filter, mem_filter] at hp
      exact eq_zero_of_dvd χ hp.1.2 hp.2
  have h4 : ∑ p ∈ ((Icc 1 N).filter Nat.Prime).filter (fun p ↦ ¬ p ∣ q), χ (p : ZMod q)
      = ∑ p ∈ ((Icc 1 N).filter Nat.Prime).filter (fun p ↦ ¬ p ∣ q),
          χ.primitiveCharacter (p : ZMod χ.conductor) :=
    sum_congr rfl fun p hp ↦ by
      rw [mem_filter, mem_filter] at hp
      exact eq_primitive_of_not_dvd χ hp.1.2 hp.2
  have e : ∑ p ∈ (Icc 1 N).filter Nat.Prime, χ (p : ZMod q)
      - ∑ p ∈ (Icc 1 N).filter Nat.Prime, χ.primitiveCharacter (p : ZMod χ.conductor)
      = - ∑ p ∈ ((Icc 1 N).filter Nat.Prime).filter (fun p ↦ p ∣ q),
          χ.primitiveCharacter (p : ZMod χ.conductor) := by
    rw [← h1, ← h2, h3, h4]
    ring
  rw [e, norm_neg]
  have hsub : ((Icc 1 N).filter Nat.Prime).filter (fun p ↦ p ∣ q) ⊆ q.primeFactors := by
    intro p hp
    rw [mem_filter, mem_filter] at hp
    exact Nat.mem_primeFactors.2 ⟨hp.1.2, hp.2, hq⟩
  calc ‖∑ p ∈ ((Icc 1 N).filter Nat.Prime).filter (fun p ↦ p ∣ q),
          χ.primitiveCharacter (p : ZMod χ.conductor)‖
      ≤ ∑ _p ∈ ((Icc 1 N).filter Nat.Prime).filter (fun p ↦ p ∣ q), (1:ℝ) :=
        norm_sum_le_of_le _ fun p _ ↦ χ.primitiveCharacter.norm_le_one _
    _ = ((((Icc 1 N).filter Nat.Prime).filter (fun p ↦ p ∣ q)).card : ℝ) := by simp
    _ ≤ q.primeFactors.card := by exact_mod_cast card_le_card hsub

/-- **Main result of this file**: `Σ_{p ≤ x} χ(p) ≪ √x·log(xq)` for every non-principal χ mod q, from the bound
for `ψ(x,χ)`, χ primitive. -/
theorem primeCharSum_of (h : Iface.PsiChiPrimitive) : Iface.PrimeCharSum := by
  obtain ⟨C, hC, hb⟩ := h
  have hb' : PsiBound C := hb
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨2 * ((C + 2) * (1 + 2 / log 2)) + 1 / log 2, by positivity, ?_⟩
  intro q _ χ hχ x hx
  have hq0 : q ≠ 0 := NeZero.ne q
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hc1 : χ.conductor ≠ 1 := fun h1 ↦ hχ (χ.eq_one_iff_conductor_eq_one.2 h1)
  have hc0 : χ.conductor ≠ 0 := χ.conductor_ne_zero
  have hcq : 1 < χ.conductor := by omega
  have hP := primeSum_primitive_le hC hb' χ.conductor χ.primitiveCharacter hcq
    χ.primitiveCharacter_isPrimitive hx
  have hD := norm_primeSum_sub_le hq0 χ ⌊x⌋₊
  have hω := card_primeFactors_le_log hq0
  have hcle : (χ.conductor : ℝ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) χ.conductor_dvd_level
  have hcpos : (0:ℝ) < χ.conductor := by exact_mod_cast Nat.pos_of_ne_zero hc0
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero hq0
  have hx0 : (0:ℝ) < x := by linarith
  have hmono : log (x * χ.conductor) ≤ log (x * q) :=
    log_le_log (mul_pos hx0 hcpos) (mul_le_mul_of_nonneg_left hcle hx0.le)
  have hsx : (1:ℝ) ≤ √x := by
    rw [show (1:ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlq : 0 ≤ log (q : ℝ) := log_nonneg hq1
  have hlq' : log (q : ℝ) ≤ log (x * q) :=
    log_le_log (by linarith) (by nlinarith)
  have hlq'' : log (q : ℝ) ≤ √x * log (x * q) := by
    calc log (q : ℝ) = 1 * log (q : ℝ) := (one_mul _).symm
      _ ≤ √x * log (x * q) := mul_le_mul hsx hlq' hlq (by linarith)
  have hK : 0 ≤ 2 * ((C + 2) * (1 + 2 / log 2)) * √x := by positivity
  have htri := norm_add_le
    (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, χ (p : ZMod q)
      - ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, χ.primitiveCharacter (p : ZMod χ.conductor))
    (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, χ.primitiveCharacter (p : ZMod χ.conductor))
  rw [sub_add_cancel] at htri
  calc ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, χ (p : ZMod q)‖
      ≤ log q / log 2 + 2 * ((C + 2) * (1 + 2 / log 2) * √x * log (x * χ.conductor)) := by
        linarith
    _ = (1 / log 2) * log q + 2 * ((C + 2) * (1 + 2 / log 2)) * √x * log (x * χ.conductor) := by
        ring
    _ ≤ (1 / log 2) * (√x * log (x * q))
          + 2 * ((C + 2) * (1 + 2 / log 2)) * √x * log (x * q) :=
        add_le_add (mul_le_mul_of_nonneg_left hlq'' (by positivity))
          (mul_le_mul_of_nonneg_left hmono hK)
    _ = (2 * ((C + 2) * (1 + 2 / log 2)) + 1 / log 2) * √x * log (x * q) := by ring

end JMV.CharSum

#print axioms JMV.CharSum.primeCharSum_of
