/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Extras/Statements.lean — statements of the two bonus consequences.
1. Diameter / generation corollary of Cor 1.3.   2. Remark 1.2(a): quotient Cayley graphs.
Only definitions here (no proofs): the proofs are in Extras/Diameter.lean and Extras/Quotient.lean.
-/
import Mathlib
import JMVExpander.Iface

noncomputable section

namespace JMV.Extras

/-! ## 1. Diameter and generation (consequence of Corollary 1.3) -/

/-- Fix B > 2. There are C > 0 and q₀ such that for q ≥ q₀, x ≥ (log q)^B and EVERY
t ≥ C·log φ(q)/log log q, any two vertices v, w of Γ_x are joined by a walk of length exactly t:
every unit mod q is v times a product of exactly t factors p^{±1}, p ≤ x prime, p ∤ q.
(So diam Γ_x ≤ ⌈C·log φ(q)/log log q⌉.) -/
def DiameterStmt : Prop := ∀ B : ℝ, 2 < B → ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ, ∀ (q : ℕ) [NeZero q], q₀ ≤ q →
  ∀ x : ℝ, Real.log q ^ B ≤ x →
    ∀ t : ℕ, C * Real.log q.totient / Real.log (Real.log q) ≤ t →
      ∀ v w : (ZMod q)ˣ, ∃ w' : Fin t → ↥(gens q x) × Bool, walkEnd q x v w' = w

/-- Fix B > 2. For q large and x ≥ (log q)^B the classes of the primes p ≤ x, p ∤ q generate (ℤ/qℤ)*
(in terms of the generating set `gens`/`unitOf` of Defs.lean). -/
def GenerationStmt : Prop := ∀ B : ℝ, 2 < B → ∃ q₀ : ℕ, ∀ (q : ℕ) [NeZero q], q₀ ≤ q →
  ∀ x : ℝ, Real.log q ^ B ≤ x →
    Subgroup.closure {u : (ZMod q)ˣ | ∃ p ∈ gens q x, u = unitOf q p} = ⊤

/-- The same with every definition unfolded: the units of ℤ/qℤ that are the residue class of a prime
p ≤ x (necessarily p ∤ q) generate (ℤ/qℤ)*. -/
def GenerationPrimesStmt : Prop := ∀ B : ℝ, 2 < B → ∃ q₀ : ℕ, ∀ (q : ℕ) [NeZero q], q₀ ≤ q →
  ∀ x : ℝ, Real.log q ^ B ≤ x →
    Subgroup.closure {u : (ZMod q)ˣ | ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ x ∧ ((u : ZMod q) = (p : ZMod q))} = ⊤

/-! ## 2. Remark 1.2(a): the quotient graphs Cay(G/H, image of S_x) -/

/-- the adjacency operator of the Cayley graph on G/H, G = (ℤ/qℤ)*, with the image multiset of S_x:
`(A f)(ḡ) = Σ_{p ≤ x, p ∤ q} (f(p̄·ḡ) + f(p̄⁻¹·ḡ))`. -/
def adjQ (q : ℕ) (x : ℝ) (H : Subgroup (ZMod q)ˣ) :
    ((ZMod q)ˣ ⧸ H → ℂ) →ₗ[ℂ] ((ZMod q)ˣ ⧸ H → ℂ) where
  toFun f := fun g => ∑ p ∈ gens q x,
    (f (QuotientGroup.mk' H (unitOf q p) * g) + f (QuotientGroup.mk' H (unitOf q p)⁻¹ * g))
  map_add' f₁ f₂ := by
    funext g
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  map_smul' c f := by
    funext g
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- every character ψ of G/H is an eigenfunction of `adjQ`, with eigenvalue λ_χ of (1.4) for the
character χ = ψ ∘ (G → G/H) of G (the characters of G that are trivial on H). -/
def QuotientEigenStmt : Prop := ∀ (q : ℕ) (x : ℝ) (H : Subgroup (ZMod q)ˣ) (ψ : (ZMod q)ˣ ⧸ H →* ℂˣ),
  adjQ q x H (fun g => ((ψ g : ℂˣ) : ℂ))
    = eigenvalue q x (ψ.comp (QuotientGroup.mk' H)) • (fun g => ((ψ g : ℂˣ) : ℂ))

/-- the bound (1.6) for the quotient graphs: absolute constant, uniform in q, x, H and ψ ≠ 1. -/
def QuotientBoundStmt : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (x : ℝ), 2 ≤ x →
  ∀ (H : Subgroup (ZMod q)ˣ) (ψ : (ZMod q)ˣ ⧸ H →* ℂˣ), ψ ≠ 1 →
    ‖eigenvalue q x (ψ.comp (QuotientGroup.mk' H))‖ ≤ C * Real.sqrt x * Real.log (x * q)

/-- Remark 1.2(a): the spectrum of the quotient graph Cay(G/H, image of S_x) is exactly
{λ_χ : χ a character of G = (ℤ/qℤ)* that is trivial on H}. -/
def QuotientSpectrumStmt : Prop := ∀ (q : ℕ) [NeZero q] (x : ℝ) (H : Subgroup (ZMod q)ˣ) (μ : ℂ),
  Module.End.HasEigenvalue (adjQ q x H) μ ↔
    ∃ χ : (ZMod q)ˣ →* ℂˣ, H ≤ χ.ker ∧ eigenvalue q x χ = μ

/-- (1.6) for the quotient graphs as a statement about the operator: every eigenvalue of `adjQ` that
has an eigenfunction of mean zero (orthogonal to the constants) is O(√x·log(xq)); absolute constant,
uniform in q, x and H. (The Fintype instance on G/H is arbitrary; it only serves to write the sum.) -/
def QuotientGapStmt : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (x : ℝ), 2 ≤ x →
  ∀ (H : Subgroup (ZMod q)ˣ) [Fintype ((ZMod q)ˣ ⧸ H)] (μ : ℂ) (f : (ZMod q)ˣ ⧸ H → ℂ),
    f ≠ 0 → adjQ q x H f = μ • f → ∑ g, f g = 0 →
      ‖μ‖ ≤ C * Real.sqrt x * Real.log (x * q)

end JMV.Extras
