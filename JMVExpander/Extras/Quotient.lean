/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Extras/Quotient.lean — Remark 1.2(a): the quotient graphs Cay(G/H, image of S_x), G = (ℤ/qℤ)*.
Characters of G/H are eigenfunctions of `adjQ` with eigenvalue λ_{ψ∘π} (`adjQ_char`), these are all
the eigenvalues (`quotientSpectrum`), and the bound (1.6) holds for them (`quotient_bound_of`,
`quotient_gap_of`).
-/
import JMVExpander.Extras.Diameter
import JMVExpander.Spectral.Fourier

noncomputable section

namespace JMV.Extras

variable {q : ℕ} {x : ℝ} {H : Subgroup (ZMod q)ˣ}

theorem adjQ_apply (f : (ZMod q)ˣ ⧸ H → ℂ) (g : (ZMod q)ˣ ⧸ H) :
    adjQ q x H f g = ∑ p ∈ gens q x,
      (f (QuotientGroup.mk' H (unitOf q p) * g) + f (QuotientGroup.mk' H (unitOf q p)⁻¹ * g)) :=
  rfl

/-- the pull-back of `adjQ f` to G is `adj` of the pull-back of f: Cay(G/H) is the quotient of Γ_x -/
theorem adj_pullback (f : (ZMod q)ˣ ⧸ H → ℂ) :
    adj q x (fun g => f (QuotientGroup.mk' H g)) = fun g => adjQ q x H f (QuotientGroup.mk' H g) :=
  rfl

/-- every character of G/H is an eigenfunction of `adjQ`, with eigenvalue λ_{ψ∘π} -/
theorem adjQ_char : QuotientEigenStmt := by
  intro q x H ψ
  funext g
  rw [adjQ_apply, Pi.smul_apply, smul_eq_mul, eigenvalue, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [map_mul, map_inv, Units.val_mul, MonoidHom.comp_apply, add_mul]

/-- a nontrivial character of G/H is a nontrivial character of G -/
theorem comp_mk_ne_one {ψ : (ZMod q)ˣ ⧸ H →* ℂˣ} (hψ : ψ ≠ 1) :
    ψ.comp (QuotientGroup.mk' H) ≠ 1 := by
  intro h
  apply hψ
  refine MonoidHom.ext (fun g => ?_)
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective H g
  exact DFunLike.congr_fun h u

/-- the bound (1.6) for the quotient graphs -/
theorem quotient_bound_of (h : Iface.Thm11) : QuotientBoundStmt := by
  obtain ⟨C, hC, hb⟩ := h
  refine ⟨C, hC, ?_⟩
  intro q _ x hx H ψ hψ
  exact (hb q x hx).2 _ (comp_mk_ne_one hψ)

/-! ## the characters of G/H give the whole spectrum -/

section Spectrum

variable [Fintype ((ZMod q)ˣ ⧸ H)]

/-- `adjQ` is diagonal on the Fourier side -/
theorem charFourier_adjQ (f : (ZMod q)ˣ ⧸ H → ℂ) (ψ : (ZMod q)ˣ ⧸ H →* ℂˣ) :
    Spectral.charFourier (adjQ q x H f) ψ
      = eigenvalue q x (ψ.comp (QuotientGroup.mk' H)) * Spectral.charFourier f ψ := by
  have hsplit : adjQ q x H f = ∑ p ∈ gens q x,
      ((fun g => f (QuotientGroup.mk' H (unitOf q p) * g))
        + (fun g => f (QuotientGroup.mk' H (unitOf q p)⁻¹ * g))) := by
    funext g
    rw [adjQ_apply, Finset.sum_apply]
    rfl
  have hsum : ∀ (s : Finset ℕ) (F : ℕ → ((ZMod q)ˣ ⧸ H → ℂ)),
      Spectral.charFourier (∑ p ∈ s, F p) ψ = ∑ p ∈ s, Spectral.charFourier (F p) ψ := by
    intro s F
    simp only [Spectral.charFourier, Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hsplit, hsum, eigenvalue, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Spectral.charFourier_add, Spectral.charFourier_shift, Spectral.charFourier_shift]
  simp only [map_inv, MonoidHom.comp_apply, add_mul]

/-- an eigenvector of `adjQ` has a nonzero Fourier coefficient at a character with that eigenvalue -/
theorem exists_char_of_eigenQ (μ : ℂ) (f : (ZMod q)ˣ ⧸ H → ℂ) (hf : f ≠ 0)
    (h : adjQ q x H f = μ • f) :
    ∃ ψ : (ZMod q)ˣ ⧸ H →* ℂˣ, Spectral.charFourier f ψ ≠ 0 ∧
      eigenvalue q x (ψ.comp (QuotientGroup.mk' H)) = μ := by
  obtain ⟨ψ, hψ⟩ := Spectral.exists_charFourier_ne_zero hf
  refine ⟨ψ, hψ, ?_⟩
  have h1 : eigenvalue q x (ψ.comp (QuotientGroup.mk' H)) * Spectral.charFourier f ψ
      = μ * Spectral.charFourier f ψ := by
    rw [← charFourier_adjQ, h, Spectral.charFourier_smul]
  exact mul_right_cancel₀ hψ h1

/-- an eigenvector of mean zero belongs to a NONTRIVIAL character of G/H -/
theorem nontrivial_eigenvectorQ (μ : ℂ) (f : (ZMod q)ˣ ⧸ H → ℂ) (hf : f ≠ 0)
    (h : adjQ q x H f = μ • f) (h0 : ∑ g, f g = 0) :
    ∃ ψ : (ZMod q)ˣ ⧸ H →* ℂˣ, ψ ≠ 1 ∧ eigenvalue q x (ψ.comp (QuotientGroup.mk' H)) = μ := by
  obtain ⟨ψ, hψ, hμ⟩ := exists_char_of_eigenQ μ f hf h
  refine ⟨ψ, ?_, hμ⟩
  rintro rfl
  exact hψ (by rw [Spectral.charFourier_one, h0])

end Spectrum

/-- the spectrum of `adjQ` in terms of the characters of G/H -/
theorem hasEigenvalue_adjQ_iff [NeZero q] (μ : ℂ) :
    Module.End.HasEigenvalue (adjQ q x H) μ ↔
      ∃ ψ : (ZMod q)ˣ ⧸ H →* ℂˣ, eigenvalue q x (ψ.comp (QuotientGroup.mk' H)) = μ := by
  have : Finite ((ZMod q)ˣ ⧸ H) := Finite.of_surjective _ (QuotientGroup.mk'_surjective H)
  have : Fintype ((ZMod q)ˣ ⧸ H) := Fintype.ofFinite _
  constructor
  · intro hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    obtain ⟨ψ, -, hψ⟩ := exists_char_of_eigenQ μ v hv.2 hv.apply_eq_smul
    exact ⟨ψ, hψ⟩
  · rintro ⟨ψ, rfl⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := fun g => ((ψ g : ℂˣ) : ℂ))
      ⟨Module.End.mem_eigenspace_iff.mpr (adjQ_char q x H ψ), Spectral.char_ne_zero (G := (ZMod q)ˣ ⧸ H) ψ⟩

/-- Remark 1.2(a): the spectrum of the quotient graph is {λ_χ : χ trivial on H} -/
theorem quotientSpectrum : QuotientSpectrumStmt := by
  intro q _ x H μ
  rw [hasEigenvalue_adjQ_iff]
  constructor
  · rintro ⟨ψ, hψ⟩
    refine ⟨ψ.comp (QuotientGroup.mk' H), ?_, hψ⟩
    intro u hu
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply,
      show QuotientGroup.mk' H u = 1 from (QuotientGroup.eq_one_iff u).mpr hu, map_one]
  · rintro ⟨χ, hker, hχ⟩
    refine ⟨QuotientGroup.lift H χ hker, ?_⟩
    rw [QuotientGroup.lift_comp_mk', hχ]

/-- (1.6) for the quotient graphs, as a statement about the operator `adjQ` -/
theorem quotient_gap_of (h : Iface.Thm11) : QuotientGapStmt := by
  obtain ⟨C, hC, hb⟩ := quotient_bound_of h
  refine ⟨C, hC, ?_⟩
  intro q _ x hx H _ μ f hf hμ h0
  obtain ⟨ψ, hψ, rfl⟩ := nontrivial_eigenvectorQ μ f hf hμ h0
  exact hb q x hx H ψ hψ

end JMV.Extras

#print axioms JMV.Extras.diameter_of
#print axioms JMV.Extras.generation_of
#print axioms JMV.Extras.generationPrimes_of
#print axioms JMV.Extras.adjQ_char
#print axioms JMV.Extras.quotient_bound_of
#print axioms JMV.Extras.quotientSpectrum
#print axioms JMV.Extras.quotient_gap_of
