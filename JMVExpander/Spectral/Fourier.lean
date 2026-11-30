/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Spectral/Fourier.lean — Fourier analysis on a finite abelian group G with characters G →* ℂˣ
(orthogonality, inversion, Plancherel/Parseval).  Used with G = (ZMod q)ˣ.

All statements that sum over characters take an ARBITRARY instance [Fintype (G →* ℂˣ)], so they apply
whatever Fintype instance the caller has; charFintype (low priority) provides one.
-/
import Mathlib

noncomputable section

namespace JMV.Spectral

open Finset

variable {G : Type*} [CommGroup G] [Fintype G]

/-- a Fintype instance on the character group (noncomputable; any other instance works as well) -/
instance (priority := low) charFintype : Fintype (G →* ℂˣ) := Fintype.ofFinite _

theorem enoughRoots (G : Type*) [CommGroup G] [Fintype G] :
    HasEnoughRootsOfUnity ℂ (Monoid.exponent G) := inferInstance

/-! ## values of characters -/

theorem char_pow_card (χ : G →* ℂˣ) (g : G) : ((χ g : ℂˣ) : ℂ) ^ Fintype.card G = 1 := by
  rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]

theorem norm_char (χ : G →* ℂˣ) (g : G) : ‖((χ g : ℂˣ) : ℂ)‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (char_pow_card χ g) Fintype.card_ne_zero

/-- χ(g)⁻¹ = conj χ(g) -/
theorem char_inv (χ : G →* ℂˣ) (g : G) :
    (((χ g)⁻¹ : ℂˣ) : ℂ) = (starRingEnd ℂ) ((χ g : ℂˣ) : ℂ) := by
  rw [Units.val_inv_eq_inv_val, Complex.inv_eq_conj (norm_char χ g)]

theorem norm_char_inv (χ : G →* ℂˣ) (g : G) : ‖(((χ g)⁻¹ : ℂˣ) : ℂ)‖ = 1 := by
  rw [← map_inv]; exact norm_char χ g⁻¹

theorem exists_ne_one_of_ne_one {χ : G →* ℂˣ} (hχ : χ ≠ 1) : ∃ h, χ h ≠ 1 := by
  by_contra hcon
  push Not at hcon
  exact hχ (MonoidHom.ext fun g => by simpa using hcon g)

/-! ## orthogonality -/

/-- a nontrivial character sums to 0 over the group -/
theorem sum_char_eq_zero {χ : G →* ℂˣ} (hχ : χ ≠ 1) : ∑ g, ((χ g : ℂˣ) : ℂ) = 0 := by
  obtain ⟨h, hh⟩ := exists_ne_one_of_ne_one hχ
  have key : ((χ h : ℂˣ) : ℂ) * ∑ g, ((χ g : ℂˣ) : ℂ) = ∑ g, ((χ g : ℂˣ) : ℂ) := by
    rw [Finset.mul_sum]
    calc ∑ g, ((χ h : ℂˣ) : ℂ) * ((χ g : ℂˣ) : ℂ) = ∑ g, ((χ (h * g) : ℂˣ) : ℂ) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [map_mul, Units.val_mul]
      _ = ∑ g, ((χ g : ℂˣ) : ℂ) :=
          Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun g => rfl)
  exact eq_zero_of_mul_eq_self_left (fun e => hh (Units.val_eq_one.mp e)) key

theorem sum_one_char : ∑ g : G, (((1 : G →* ℂˣ) g : ℂˣ) : ℂ) = (Fintype.card G : ℂ) := by
  simp only [MonoidHom.one_apply, Units.val_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]

/-- the number of characters is |G| -/
theorem card_chars [Fintype (G →* ℂˣ)] : Fintype.card (G →* ℂˣ) = Fintype.card G := by
  have := enoughRoots G
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ

/-- the characters separate points -/
theorem exists_char_ne_one {g : G} (hg : g ≠ 1) : ∃ φ : G →* ℂˣ, φ g ≠ 1 := by
  have := enoughRoots G
  exact CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ hg

/-- dual orthogonality: for g ≠ 1 the values χ(g) sum to 0 over all characters -/
theorem sum_chars_eq_zero [Fintype (G →* ℂˣ)] {g : G} (hg : g ≠ 1) :
    ∑ χ : G →* ℂˣ, ((χ g : ℂˣ) : ℂ) = 0 := by
  obtain ⟨φ, hφ⟩ := exists_char_ne_one hg
  have key : ((φ g : ℂˣ) : ℂ) * ∑ χ : G →* ℂˣ, ((χ g : ℂˣ) : ℂ)
      = ∑ χ : G →* ℂˣ, ((χ g : ℂˣ) : ℂ) := by
    rw [Finset.mul_sum]
    calc ∑ χ : G →* ℂˣ, ((φ g : ℂˣ) : ℂ) * ((χ g : ℂˣ) : ℂ)
        = ∑ χ : G →* ℂˣ, (((φ * χ) g : ℂˣ) : ℂ) := by
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [MonoidHom.mul_apply, Units.val_mul]
      _ = ∑ χ : G →* ℂˣ, ((χ g : ℂˣ) : ℂ) :=
          Fintype.sum_equiv (Equiv.mulLeft φ) _ _ (fun χ => rfl)
  exact eq_zero_of_mul_eq_self_left (fun e => hφ (Units.val_eq_one.mp e)) key

theorem sum_chars_one [Fintype (G →* ℂˣ)] :
    ∑ χ : G →* ℂˣ, ((χ (1 : G) : ℂˣ) : ℂ) = (Fintype.card G : ℂ) := by
  simp only [map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    card_chars]

/-! ## the Fourier transform -/

/-- Fourier coefficient: f̂(χ) = Σ_g f(g)·χ(g)⁻¹ -/
def charFourier (f : G → ℂ) (χ : G →* ℂˣ) : ℂ := ∑ g, f g * (((χ g)⁻¹ : ℂˣ) : ℂ)

theorem charFourier_one (f : G → ℂ) : charFourier f 1 = ∑ g, f g := by
  simp only [charFourier, MonoidHom.one_apply, inv_one, Units.val_one, mul_one]

theorem charFourier_add (f k : G → ℂ) (χ : G →* ℂˣ) :
    charFourier (f + k) χ = charFourier f χ + charFourier k χ := by
  simp only [charFourier, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem charFourier_smul (c : ℂ) (f : G → ℂ) (χ : G →* ℂˣ) :
    charFourier (c • f) χ = c * charFourier f χ := by
  simp only [charFourier, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- translation: the transform of g ↦ f(u·g) is χ(u)·f̂(χ) -/
theorem charFourier_shift (f : G → ℂ) (u : G) (χ : G →* ℂˣ) :
    charFourier (fun g => f (u * g)) χ = ((χ u : ℂˣ) : ℂ) * charFourier f χ := by
  rw [charFourier, charFourier, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ (fun g => ?_)
  have hu : (χ g)⁻¹ = χ u * (χ (u * g))⁻¹ := by
    rw [map_mul, mul_inv_rev, mul_comm ((χ g)⁻¹), mul_inv_cancel_left]
  rw [Equiv.coe_mulLeft, hu, Units.val_mul]
  ring

theorem conj_charFourier (k : G → ℂ) (χ : G →* ℂˣ) :
    (starRingEnd ℂ) (charFourier k χ) = ∑ g, (starRingEnd ℂ) (k g) * ((χ g : ℂˣ) : ℂ) := by
  rw [charFourier, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_mul, char_inv, Complex.conj_conj]

/-- **Fourier inversion**: Σ_χ f̂(χ)·χ(g) = |G|·f(g) -/
theorem charFourier_inversion [Fintype (G →* ℂˣ)] (f : G → ℂ) (g : G) :
    ∑ χ : G →* ℂˣ, charFourier f χ * ((χ g : ℂˣ) : ℂ) = (Fintype.card G : ℂ) * f g := by
  have h1 : ∀ h : G, ∑ χ : G →* ℂˣ, f h * (((χ h)⁻¹ : ℂˣ) : ℂ) * ((χ g : ℂˣ) : ℂ)
      = f h * ∑ χ : G →* ℂˣ, ((χ (h⁻¹ * g) : ℂˣ) : ℂ) := by
    intro h
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [map_mul, map_inv, Units.val_mul, mul_assoc]
  calc ∑ χ : G →* ℂˣ, charFourier f χ * ((χ g : ℂˣ) : ℂ)
      = ∑ χ : G →* ℂˣ, ∑ h, f h * (((χ h)⁻¹ : ℂˣ) : ℂ) * ((χ g : ℂˣ) : ℂ) := by
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [charFourier, Finset.sum_mul]
    _ = ∑ h, ∑ χ : G →* ℂˣ, f h * (((χ h)⁻¹ : ℂˣ) : ℂ) * ((χ g : ℂˣ) : ℂ) := Finset.sum_comm
    _ = ∑ h, f h * ∑ χ : G →* ℂˣ, ((χ (h⁻¹ * g) : ℂˣ) : ℂ) :=
        Finset.sum_congr rfl fun h _ => h1 h
    _ = f g * ∑ χ : G →* ℂˣ, ((χ (g⁻¹ * g) : ℂˣ) : ℂ) := by
        refine Finset.sum_eq_single g (fun h _ hne => ?_)
          (fun hn => absurd (Finset.mem_univ g) hn)
        have hne' : h⁻¹ * g ≠ 1 := fun e => hne (inv_mul_eq_one.mp e)
        rw [sum_chars_eq_zero hne', mul_zero]
    _ = (Fintype.card G : ℂ) * f g := by
        rw [inv_mul_cancel, sum_chars_one, mul_comm]

/-- **Plancherel**: Σ_χ f̂(χ)·conj k̂(χ) = |G|·Σ_g f(g)·conj k(g) -/
theorem plancherel [Fintype (G →* ℂˣ)] (f k : G → ℂ) :
    ∑ χ : G →* ℂˣ, charFourier f χ * (starRingEnd ℂ) (charFourier k χ)
      = (Fintype.card G : ℂ) * ∑ g, f g * (starRingEnd ℂ) (k g) := by
  calc ∑ χ : G →* ℂˣ, charFourier f χ * (starRingEnd ℂ) (charFourier k χ)
      = ∑ χ : G →* ℂˣ, ∑ g, (starRingEnd ℂ) (k g) * (charFourier f χ * ((χ g : ℂˣ) : ℂ)) := by
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [conj_charFourier, Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ => by ring
    _ = ∑ g, ∑ χ : G →* ℂˣ, (starRingEnd ℂ) (k g) * (charFourier f χ * ((χ g : ℂˣ) : ℂ)) :=
        Finset.sum_comm
    _ = ∑ g, (starRingEnd ℂ) (k g) * ((Fintype.card G : ℂ) * f g) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← Finset.mul_sum, charFourier_inversion]
    _ = (Fintype.card G : ℂ) * ∑ g, f g * (starRingEnd ℂ) (k g) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ => by ring

/-- **Parseval**: Σ_χ |f̂(χ)|² = |G|·Σ_g |f(g)|² -/
theorem parseval [Fintype (G →* ℂˣ)] (f : G → ℂ) :
    ∑ χ : G →* ℂˣ, ‖charFourier f χ‖ ^ 2 = (Fintype.card G : ℝ) * ∑ g, ‖f g‖ ^ 2 := by
  have h := plancherel f f
  simp only [Complex.mul_conj'] at h
  exact_mod_cast h

/-- a function all of whose Fourier coefficients vanish is 0 -/
theorem eq_zero_of_charFourier_eq_zero {f : G → ℂ} (h : ∀ χ : G →* ℂˣ, charFourier f χ = 0) : f = 0 := by
  funext g
  have hinv := charFourier_inversion f g
  simp only [h, zero_mul, Finset.sum_const_zero] at hinv
  have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact (mul_eq_zero.mp hinv.symm).resolve_left hc

theorem exists_charFourier_ne_zero {f : G → ℂ} (hf : f ≠ 0) : ∃ χ : G →* ℂˣ, charFourier f χ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact hf (eq_zero_of_charFourier_eq_zero hcon)

/-- the transform of a character χ at ψ is Σ_g (χ·ψ⁻¹)(g) -/
theorem charFourier_char (χ ψ : G →* ℂˣ) :
    charFourier (fun g => ((χ g : ℂˣ) : ℂ)) ψ = ∑ g, (((χ * ψ⁻¹) g : ℂˣ) : ℂ) := by
  rw [charFourier]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul]

theorem charFourier_char_self (χ : G →* ℂˣ) :
    charFourier (fun g => ((χ g : ℂˣ) : ℂ)) χ = (Fintype.card G : ℂ) := by
  rw [charFourier_char, show χ * χ⁻¹ = 1 from mul_inv_cancel χ, sum_one_char]

theorem charFourier_char_of_ne {χ ψ : G →* ℂˣ} (h : χ ≠ ψ) :
    charFourier (fun g => ((χ g : ℂˣ) : ℂ)) ψ = 0 := by
  rw [charFourier_char]
  exact sum_char_eq_zero (fun e => h (mul_inv_eq_one.mp e))

omit [Fintype G] in
/-- a character, as a function, is not 0 -/
theorem char_ne_zero (χ : G →* ℂˣ) : (fun g => ((χ g : ℂˣ) : ℂ)) ≠ 0 := fun e =>
  (χ 1).ne_zero (congrFun e 1)

end JMV.Spectral

#print axioms JMV.Spectral.charFourier_inversion
#print axioms JMV.Spectral.parseval
#print axioms JMV.Spectral.sum_char_eq_zero
