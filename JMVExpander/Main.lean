/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Main.lean — Jao–Miller–Venkatesan, "Expander graphs based on GRH with an application to elliptic curve
cryptography", J. Number Theory 129 (2009), arXiv:0811.0647: Theorem 1.1 and Corollary 1.3 for K = ℚ.

K = ℚ, m = (q): G = (ℤ/qℤ)* (narrow ray class group of ℚ mod q), n = 1, D = 1, the paper's "q = D·Nm" is q.
S_x = the multiset of the classes of the primes p ≤ x, p ∤ q, and of their inverses; Γ_x = Cay(G, S_x).
Definitions: Defs.lean (`gens`, `unitOf`, `adj`, `deg`, `li`, `eigenvalue`, `walkProb`).

The only non-standard axiom is `LFunction_ne_zero_of_half_lt_re` (Upstream.lean): GRH for Dirichlet
L-functions, proved upstream in github.com/lsernau/grh-lean and assumed here.
-/
import JMVExpander.Bridge
import JMVExpander.Assembly
import JMVExpander.PsiZeta.Main
import JMVExpander.PsiChi1.Main
import JMVExpander.Spectral.Graph
import JMVExpander.Mixing2.Main
import JMVExpander.Sanity.Basic
import JMVExpander.Extras.Diameter
import JMVExpander.Extras.Quotient

namespace JMV

/-! ## The analytic input, now unconditional (modulo the Upstream axiom) -/

/-- ψ(x,χ) ≪ √x·log x·log(xq), uniformly in q and in the primitive χ mod q. -/
theorem psiChiPrimitive : Iface.PsiChiPrimitive := PsiChi1.psiChiPrimitive onLineChi

/-- ψ(x) − x ≪ √x·log² x. -/
theorem psiZeta : Iface.PsiZeta := PsiZeta.psiZeta onLineZeta

/-- Σ_{p ≤ x} χ(p) ≪ √x·log(xq) for every non-principal Dirichlet character χ mod q; absolute constant. -/
theorem prime_character_sum :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ x : ℝ, 2 ≤ x →
      ‖∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, χ (p : ZMod q)‖
        ≤ C * Real.sqrt x * Real.log (x * q) :=
  CharSum.primeCharSum_of psiChiPrimitive

/-- π(x) − li(x) ≪ √x·log x. -/
theorem prime_counting_li :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |(Nat.primeCounting ⌊x⌋₊ : ℝ) - li x| ≤ C * Real.sqrt x * Real.log x :=
  PrimeLi.primeCountLi_of psiZeta

/-! ## The spectrum of Γ_x is given by the characters of G, (1.4) -/

/-- every character χ of G = (ℤ/qℤ)* is an eigenfunction of the adjacency operator, with eigenvalue λ_χ -/
theorem adj_character (q : ℕ) [NeZero q] (x : ℝ) (χ : (ZMod q)ˣ →* ℂˣ) :
    adj q x (fun g => ((χ g : ℂˣ) : ℂ)) = eigenvalue q x χ • (fun g => ((χ g : ℂˣ) : ℂ)) :=
  Spectral.adj_char q x χ

/-- the trivial eigenvalue is the degree: λ_triv = λ_1 = |S_x| -/
theorem eigenvalue_trivial (q : ℕ) [NeZero q] (x : ℝ) : eigenvalue q x 1 = (deg q x : ℂ) :=
  Spectral.eigenvalue_one q x

/-- the spectrum of the adjacency operator is exactly {λ_χ : χ a character of G} -/
theorem spectrum_adj (q : ℕ) [NeZero q] (x : ℝ) (μ : ℂ) :
    Module.End.HasEigenvalue (adj q x) μ ↔ ∃ χ : (ZMod q)ˣ →* ℂˣ, eigenvalue q x χ = μ :=
  Spectral.hasEigenvalue_adj_iff q x μ

/-! ## Theorem 1.1 -/

/-- **Theorem 1.1, (1.5) and (1.6), K = ℚ.** There is an absolute constant C such that for every q ≥ 1
and x ≥ 2 the graph Γ_x = Cay((ℤ/qℤ)*, S_x) has
`|λ_triv − 2 li(x)| ≤ C·√x·log(xq)` and `|λ_χ| ≤ C·√x·log(xq)` for every nontrivial character χ. -/
theorem jmv_theorem_1_1 :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (x : ℝ), 2 ≤ x →
      |(deg q x : ℝ) - 2 * li x| ≤ C * Real.sqrt x * Real.log (x * q) ∧
      ∀ χ : (ZMod q)ˣ →* ℂˣ, χ ≠ 1 → ‖eigenvalue q x χ‖ ≤ C * Real.sqrt x * Real.log (x * q) :=
  thm11_of_psi psiChiPrimitive psiZeta

/-- **Theorem 1.1 in operator form.** Every eigenvalue μ of the adjacency operator that has an
eigenvector orthogonal to the constants (a "nontrivial eigenvalue") satisfies `|μ| ≤ C·√x·log(xq)`, and
the adjacency operator has norm ≤ C·√x·log(xq) on the functions of mean zero (ℓ² norm). -/
theorem jmv_theorem_1_1_operator :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (x : ℝ), 2 ≤ x →
      (∀ (μ : ℂ) (f : (ZMod q)ˣ → ℂ), f ≠ 0 → adj q x f = μ • f → ∑ g, f g = 0 →
        ‖μ‖ ≤ C * Real.sqrt x * Real.log (x * q)) ∧
      (∀ f : (ZMod q)ˣ → ℂ, ∑ g, f g = 0 →
        ∑ g, ‖adj q x f g‖ ^ 2 ≤ (C * Real.sqrt x * Real.log (x * q)) ^ 2 * ∑ g, ‖f g‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := jmv_theorem_1_1
  refine ⟨C, hC, fun q _ x hx => ⟨fun μ f hf hμ h0 => ?_, fun f h0 => ?_⟩⟩
  · obtain ⟨χ, hχ, rfl⟩ := Spectral.nontrivial_eigenvector q x μ f hf hμ h0
    exact (h q x hx).2 χ hχ
  · exact Spectral.adj_l2_bound q x _ (h q x hx).2 f h0

/-- **Theorem 1.1, (1.7), K = ℚ.** If B > 2 there is C = C(B) such that for every q ≥ 1 and x ≥ (log q)^B
every nontrivial eigenvalue satisfies `|λ_χ| ≤ C·(λ_triv·log λ_triv)^(1/2+1/B)`. -/
theorem jmv_theorem_1_1_seven (B : ℝ) (hB : 2 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (x : ℝ), Real.log q ^ B ≤ x →
      ∀ χ : (ZMod q)ˣ →* ℂˣ, χ ≠ 1 →
        ‖eigenvalue q x χ‖ ≤ C * ((deg q x : ℝ) * Real.log (deg q x)) ^ (1 / 2 + 1 / B) :=
  Sanity.thm117_all_x (thm117_of_psi psiChiPrimitive psiZeta) B hB

/-! ## Random walks: Lemma 2.1 for Γ_x and Corollary 1.3 -/

/-- **Lemma 2.1 for Γ_x** (two-sided, as in the paper; the paper states it for every finite k-regular graph,
here it is proved for the graphs Γ_x): if all nontrivial eigenvalues are bounded by c < k, a random walk of
length `t ≥ log(2|G|/|S|^{1/2}) / log(k/c)` from any vertex v lands in S with probability between
`(1/2)·|S|/|G|` and `(3/2)·|S|/|G|`. Unconditional. -/
theorem jmv_lemma_2_1 (q : ℕ) [NeZero q] (x : ℝ) (c : ℝ) (hc : 0 < c) (hck : c < deg q x)
    (h : ∀ χ : (ZMod q)ˣ →* ℂˣ, χ ≠ 1 → ‖eigenvalue q x χ‖ ≤ c)
    (t : ℕ) (v : (ZMod q)ˣ) (S : Finset (ZMod q)ˣ) (hS : S.Nonempty)
    (ht : Real.log (2 * q.totient / Real.sqrt S.card) / Real.log (deg q x / c) ≤ t) :
    (1 / 2) * ((S.card : ℝ) / q.totient) ≤ walkProb q x t v S ∧
    walkProb q x t v S ≤ (3 / 2) * ((S.card : ℝ) / q.totient) :=
  Mixing2.lemma21Full q x c hc hck h t v S hS ht

/-- **Corollary 1.3, K = ℚ.** Fix B > 2. There are C > 0 and q₀ such that for every q ≥ q₀, every
x ≥ (log q)^B and every `t ≥ C·log|G| / log log q`, the random walk of length t on Γ_x from any vertex v
lands in any subset S of G = (ℤ/qℤ)* with probability at least `(1/2)·|S|/|G|` (|G| = φ(q)). -/
theorem jmv_corollary_1_3 (B : ℝ) (hB : 2 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ, ∀ (q : ℕ) [NeZero q], q₀ ≤ q →
      ∀ x : ℝ, Real.log q ^ B ≤ x →
        ∀ t : ℕ, C * Real.log q.totient / Real.log (Real.log q) ≤ t →
          ∀ (v : (ZMod q)ˣ) (S : Finset (ZMod q)ˣ),
            (1 / 2) * ((S.card : ℝ) / q.totient) ≤ walkProb q x t v S :=
  cor13_of_psi psiChiPrimitive psiZeta B hB

/-! ## Bonus consequences -/

/-- Diameter: for q ≥ q₀(B), x ≥ (log q)^B and every t ≥ C·log φ(q)/log log q, any two units mod q are joined by
a walk of length exactly t in Γ_x. -/
theorem jmv_diameter : Extras.DiameterStmt :=
  Extras.diameter_of (cor13_of_psi psiChiPrimitive psiZeta)

/-- Generation: for q ≥ q₀(B) the residue classes of the primes p ≤ (log q)^B generate (ℤ/qℤ)*. -/
theorem jmv_generation : Extras.GenerationPrimesStmt :=
  Extras.generationPrimes_of (cor13_of_psi psiChiPrimitive psiZeta)

/-- Remark 1.2(a), eigenfunctions: every character ψ of G/H is an eigenfunction of the adjacency operator of the
quotient graph Cay(G/H, S_x) (`Extras.adjQ`), with eigenvalue λ_{ψ∘π}. Unconditional. -/
theorem jmv_quotient_eigen : Extras.QuotientEigenStmt := Extras.adjQ_char

/-- Remark 1.2(a), spectrum: the spectrum of Cay(G/H, S_x) is exactly {λ_{ψ∘π} : ψ a character of G/H}.
Unconditional. -/
theorem jmv_quotient_spectrum : Extras.QuotientSpectrumStmt := Extras.quotientSpectrum

/-- Remark 1.2(a), the bound (1.6) for the characters of G that factor through G/H. -/
theorem jmv_quotient_bound : Extras.QuotientBoundStmt :=
  Extras.quotient_bound_of (thm11_of_psi psiChiPrimitive psiZeta)

/-- Remark 1.2(a): the bound (1.6) for every nontrivial eigenvalue of every quotient graph Cay(G/H, S_x). -/
theorem jmv_quotient_gap : Extras.QuotientGapStmt :=
  Extras.quotient_gap_of (thm11_of_psi psiChiPrimitive psiZeta)

end JMV

#print axioms JMV.jmv_theorem_1_1
#print axioms JMV.jmv_theorem_1_1_operator
#print axioms JMV.jmv_theorem_1_1_seven
#print axioms JMV.jmv_corollary_1_3
#print axioms JMV.jmv_lemma_2_1
#print axioms JMV.spectrum_adj
#print axioms JMV.adj_character
#print axioms JMV.eigenvalue_trivial
#print axioms JMV.prime_character_sum
#print axioms JMV.prime_counting_li
#print axioms JMV.psiChiPrimitive
#print axioms JMV.psiZeta
#print axioms JMV.jmv_diameter
#print axioms JMV.jmv_generation
#print axioms JMV.jmv_quotient_bound
#print axioms JMV.jmv_quotient_eigen
#print axioms JMV.jmv_quotient_spectrum
#print axioms JMV.jmv_quotient_gap
