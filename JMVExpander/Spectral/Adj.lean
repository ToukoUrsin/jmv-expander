/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Spectral/Adj.lean — the characters of G = (ZMod q)ˣ are exactly the eigenfunctions of the adjacency
operator JMV.adj q x of Γ_x (paper (1.1)–(1.4)); L² bound on the mean-zero subspace.
-/
import JMVExpander.Spectral.Fourier
import JMVExpander.Defs

set_option linter.unusedSectionVars false

noncomputable section

namespace JMV.Spectral

open Finset

variable (q : ℕ) [NeZero q] (x : ℝ)

omit [NeZero q] in
theorem adj_apply (f : (ZMod q)ˣ → ℂ) (g : (ZMod q)ˣ) :
    adj q x f g = ∑ p ∈ gens q x, (f (unitOf q p * g) + f ((unitOf q p)⁻¹ * g)) := rfl

/-- (1.4): every character is an eigenfunction of the adjacency operator, with eigenvalue λ_χ -/
theorem adj_char (χ : (ZMod q)ˣ →* ℂˣ) :
    adj q x (fun g => ((χ g : ℂˣ) : ℂ)) = eigenvalue q x χ • (fun g => ((χ g : ℂˣ) : ℂ)) := by
  funext g
  rw [adj_apply, Pi.smul_apply, smul_eq_mul, eigenvalue, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, add_mul]

/-- the trivial eigenvalue is the degree -/
theorem eigenvalue_one : eigenvalue q x 1 = (deg q x : ℂ) := by
  unfold eigenvalue deg
  simp only [MonoidHom.one_apply, inv_one, Units.val_one, Finset.sum_const, nsmul_eq_mul]
  push_cast
  ring

/-- the constant function 1 is an eigenfunction with eigenvalue k = deg -/
theorem adj_const :
    adj q x (fun _ => (1 : ℂ)) = (deg q x : ℂ) • (fun _ : (ZMod q)ˣ => (1 : ℂ)) := by
  funext g
  rw [adj_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  unfold deg
  simp only [Finset.sum_const, nsmul_eq_mul]
  push_cast
  ring

/-- λ_χ = Σ_p 2·Re χ(p) -/
theorem eigenvalue_eq_ofReal (χ : (ZMod q)ˣ →* ℂˣ) :
    eigenvalue q x χ = ((∑ p ∈ gens q x, 2 * ((χ (unitOf q p) : ℂˣ) : ℂ).re : ℝ) : ℂ) := by
  rw [eigenvalue, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [char_inv, Complex.add_conj]

/-- λ_χ is real -/
theorem eigenvalue_im (χ : (ZMod q)ˣ →* ℂˣ) : (eigenvalue q x χ).im = 0 := by
  rw [eigenvalue_eq_ofReal, Complex.ofReal_im]

/-- |λ_χ| ≤ k -/
theorem norm_eigenvalue_le (χ : (ZMod q)ˣ →* ℂˣ) : ‖eigenvalue q x χ‖ ≤ deg q x := by
  have h1 : ∀ p ∈ gens q x,
      ‖((χ (unitOf q p) : ℂˣ) : ℂ) + (((χ (unitOf q p))⁻¹ : ℂˣ) : ℂ)‖ ≤ (2 : ℝ) := by
    intro p _
    refine (norm_add_le _ _).trans ?_
    rw [norm_char, norm_char_inv]
    norm_num
  have h2 := norm_sum_le_of_le (gens q x) h1
  have h3 : (∑ p ∈ gens q x, (2 : ℝ)) = (deg q x : ℝ) := by
    unfold deg
    simp only [Finset.sum_const, nsmul_eq_mul]
    push_cast
    ring
  rw [h3] at h2
  exact h2

/-- the adjacency operator is diagonal on the Fourier side: (A f)^(χ) = λ_χ·f̂(χ) -/
theorem charFourier_adj (f : (ZMod q)ˣ → ℂ) (χ : (ZMod q)ˣ →* ℂˣ) :
    charFourier (adj q x f) χ = eigenvalue q x χ * charFourier f χ := by
  have hsplit : adj q x f = ∑ p ∈ gens q x,
      ((fun g => f (unitOf q p * g)) + (fun g => f ((unitOf q p)⁻¹ * g))) := by
    funext g
    rw [adj_apply, Finset.sum_apply]
    rfl
  have hsum : ∀ (s : Finset ℕ) (F : ℕ → ((ZMod q)ˣ → ℂ)),
      charFourier (∑ p ∈ s, F p) χ = ∑ p ∈ s, charFourier (F p) χ := by
    intro s F
    simp only [charFourier, Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hsplit, hsum, eigenvalue, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [charFourier_add, charFourier_shift, charFourier_shift, map_inv, add_mul]

/-- A f sums to k·Σ f -/
theorem sum_adj (f : (ZMod q)ˣ → ℂ) : ∑ g, adj q x f g = (deg q x : ℂ) * ∑ g, f g := by
  rw [← charFourier_one, ← charFourier_one, charFourier_adj, eigenvalue_one]

/-- the adjacency operator preserves the mean-zero subspace -/
theorem adj_mean_zero (f : (ZMod q)ˣ → ℂ) (h0 : ∑ g, f g = 0) : ∑ g, adj q x f g = 0 := by
  rw [sum_adj, h0, mul_zero]

/-- an eigenvector has a nonzero Fourier coefficient at a character with the same eigenvalue -/
theorem exists_char_of_eigen (μ : ℂ) (f : (ZMod q)ˣ → ℂ) (hf : f ≠ 0) (h : adj q x f = μ • f) :
    ∃ χ : (ZMod q)ˣ →* ℂˣ, charFourier f χ ≠ 0 ∧ eigenvalue q x χ = μ := by
  obtain ⟨χ, hχ⟩ := exists_charFourier_ne_zero hf
  refine ⟨χ, hχ, ?_⟩
  have h1 : eigenvalue q x χ * charFourier f χ = μ * charFourier f χ := by
    rw [← charFourier_adj, h, charFourier_smul]
  exact mul_right_cancel₀ hχ h1

/-- the spectrum of the adjacency operator is exactly {λ_χ} -/
theorem hasEigenvalue_adj_iff (μ : ℂ) :
    Module.End.HasEigenvalue (adj q x) μ ↔ ∃ χ : (ZMod q)ˣ →* ℂˣ, eigenvalue q x χ = μ := by
  constructor
  · intro hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    obtain ⟨χ, -, hχ⟩ := exists_char_of_eigen q x μ v hv.2 hv.apply_eq_smul
    exact ⟨χ, hχ⟩
  · rintro ⟨χ, rfl⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := fun g => ((χ g : ℂˣ) : ℂ))
      ⟨Module.End.mem_eigenspace_iff.mpr (adj_char q x χ), char_ne_zero χ⟩

/-- an eigenvalue with an eigenvector orthogonal to the constants is a nontrivial λ_χ -/
theorem nontrivial_eigenvector (μ : ℂ) (f : (ZMod q)ˣ → ℂ) (hf : f ≠ 0) (h : adj q x f = μ • f)
    (h0 : ∑ g, f g = 0) : ∃ χ : (ZMod q)ˣ →* ℂˣ, χ ≠ 1 ∧ eigenvalue q x χ = μ := by
  obtain ⟨χ, hχ, hμ⟩ := exists_char_of_eigen q x μ f hf h
  refine ⟨χ, ?_, hμ⟩
  rintro rfl
  exact hχ (by rw [charFourier_one, h0])

/-- conversely, a nontrivial character is orthogonal to the constants -/
theorem char_sum_zero (χ : (ZMod q)ˣ →* ℂˣ) (hχ : χ ≠ 1) : ∑ g, ((χ g : ℂˣ) : ℂ) = 0 :=
  sum_char_eq_zero hχ

/-- L² operator bound on the mean-zero subspace: if every nontrivial eigenvalue has modulus ≤ c
then ‖A f‖₂ ≤ c·‖f‖₂ for f of mean 0 -/
theorem adj_l2_bound (c : ℝ) (hc : ∀ χ : (ZMod q)ˣ →* ℂˣ, χ ≠ 1 → ‖eigenvalue q x χ‖ ≤ c)
    (f : (ZMod q)ˣ → ℂ) (h0 : ∑ g, f g = 0) :
    ∑ g, ‖adj q x f g‖ ^ 2 ≤ c ^ 2 * ∑ g, ‖f g‖ ^ 2 := by
  have hterm : ∀ χ : (ZMod q)ˣ →* ℂˣ,
      ‖charFourier (adj q x f) χ‖ ^ 2 ≤ c ^ 2 * ‖charFourier f χ‖ ^ 2 := by
    intro χ
    rw [charFourier_adj, norm_mul, mul_pow]
    by_cases hχ : χ = 1
    · subst hχ
      rw [charFourier_one, h0, norm_zero]
      simp
    · exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hc χ hχ) 2) (sq_nonneg _)
  have hsum : ∑ χ : (ZMod q)ˣ →* ℂˣ, ‖charFourier (adj q x f) χ‖ ^ 2
      ≤ ∑ χ : (ZMod q)ˣ →* ℂˣ, c ^ 2 * ‖charFourier f χ‖ ^ 2 :=
    Finset.sum_le_sum fun χ _ => hterm χ
  rw [parseval, ← Finset.mul_sum, parseval] at hsum
  have hcard : (0 : ℝ) < (Fintype.card (ZMod q)ˣ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum' : (Fintype.card (ZMod q)ˣ : ℝ) * ∑ g, ‖adj q x f g‖ ^ 2
      ≤ (Fintype.card (ZMod q)ˣ : ℝ) * (c ^ 2 * ∑ g, ‖f g‖ ^ 2) := by
    calc (Fintype.card (ZMod q)ˣ : ℝ) * ∑ g, ‖adj q x f g‖ ^ 2
        ≤ c ^ 2 * ((Fintype.card (ZMod q)ˣ : ℝ) * ∑ g, ‖f g‖ ^ 2) := hsum
      _ = (Fintype.card (ZMod q)ˣ : ℝ) * (c ^ 2 * ∑ g, ‖f g‖ ^ 2) := by ring
  exact le_of_mul_le_mul_left hsum' hcard

end JMV.Spectral
