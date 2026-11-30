/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Iface.lean — the interface statements that connect the files of the proof.
Every item is a `def X : Prop` (a statement, not a proof; no axiom, no sorry). One file proves
`theorem x : Iface.X` (possibly from other interface statements taken as hypotheses).
-/
import JMVExpander.Defs
import JMVExpander.CB.Defs

noncomputable section

namespace JMV.Iface

/-! ## GRH, in the form the explicit formula uses (proved from the Upstream axiom in Bridge.lean) -/

/-- all nontrivial zeros of every primitive `L(s,χ)`, `q > 1`, have real part 1/2 -/
def OnLineChi : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hprim : χ.IsPrimitive),
    ChebyshevBias.OnLine (Zeta23.ThmE.LZeros (Zeta23.ThmE.LSeam_of hq hprim))

/-- all nontrivial zeros of ζ have real part 1/2 -/
def OnLineZeta : Prop := ChebyshevBias.OnLine Zeta23.zetaZeroConfig

/-! ## Analytic input -/

/-- ψ(x,χ) ≪ √x·log x·log(xq), uniformly in q and in the primitive χ mod q (Iwaniec–Kowalski Thm 5.15). -/
def PsiChiPrimitive : Prop := ∃ C : ℝ, 0 < C ∧
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive → ∀ x : ℝ, 2 ≤ x →
    ‖∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖
      ≤ C * Real.sqrt x * Real.log x * Real.log (x * q)

/-- ψ(x) − x ≪ √x·log² x -/
def PsiZeta : Prop := ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
  |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Real.log x ^ 2

/-- Σ_{p ≤ x} χ(p) ≪ √x·log(xq), uniformly in q and in the non-principal χ mod q (primitive or not) -/
def PrimeCharSum : Prop := ∃ C : ℝ, 0 < C ∧
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ x : ℝ, 2 ≤ x →
    ‖∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, χ (p : ZMod q)‖
      ≤ C * Real.sqrt x * Real.log (x * q)

/-- π(x) − li(x) ≪ √x·log x -/
def PrimeCountLi : Prop := ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
  |(Nat.primeCounting ⌊x⌋₊ : ℝ) - li x| ≤ C * Real.sqrt x * Real.log x

/-! ## The paper's statements -/

/-- Theorem 1.1, (1.5) and (1.6), K = ℚ: absolute constant. -/
def Thm11 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (x : ℝ), 2 ≤ x →
  |(deg q x : ℝ) - 2 * li x| ≤ C * Real.sqrt x * Real.log (x * q) ∧
  ∀ χ : (ZMod q)ˣ →* ℂˣ, χ ≠ 1 → ‖eigenvalue q x χ‖ ≤ C * Real.sqrt x * Real.log (x * q)

/-- Theorem 1.1, (1.7), K = ℚ: the constant depends only on B. -/
def Thm117 : Prop := ∀ B : ℝ, 2 < B → ∃ C : ℝ, 0 < C ∧
  ∀ (q : ℕ) [NeZero q] (x : ℝ), 2 ≤ x → Real.log q ^ B ≤ x →
    ∀ χ : (ZMod q)ˣ →* ℂˣ, χ ≠ 1 →
      ‖eigenvalue q x χ‖ ≤ C * ((deg q x : ℝ) * Real.log (deg q x)) ^ (1 / 2 + 1 / B)

/-- quantitative form of Lemma 2.1 for Γ_x: if every nontrivial eigenvalue has modulus ≤ c then
`P_t(v, S) ≥ |S|/|G| − (c/k)^t·√|S|`. -/
def MixingLemma : Prop := ∀ (q : ℕ) [NeZero q] (x : ℝ) (c : ℝ), 0 < deg q x → 0 ≤ c →
  (∀ χ : (ZMod q)ˣ →* ℂˣ, χ ≠ 1 → ‖eigenvalue q x χ‖ ≤ c) →
  ∀ (t : ℕ) (v : (ZMod q)ˣ) (S : Finset (ZMod q)ˣ),
    (S.card : ℝ) / q.totient - (c / deg q x) ^ t * Real.sqrt S.card ≤ walkProb q x t v S

/-- Lemma 2.1 in the paper's form, for Γ_x: nontrivial eigenvalues bounded by c < k; a walk of length
`t ≥ log(2|G|/|S|^{1/2}) / log(k/c)` lands in S with probability ≥ |S|/(2|G|). -/
def Lemma21 : Prop := ∀ (q : ℕ) [NeZero q] (x : ℝ) (c : ℝ), 0 < c → c < deg q x →
  (∀ χ : (ZMod q)ˣ →* ℂˣ, χ ≠ 1 → ‖eigenvalue q x χ‖ ≤ c) →
  ∀ (t : ℕ) (v : (ZMod q)ˣ) (S : Finset (ZMod q)ˣ), S.Nonempty →
    Real.log (2 * q.totient / Real.sqrt S.card) / Real.log (deg q x / c) ≤ t →
    (1 / 2) * ((S.card : ℝ) / q.totient) ≤ walkProb q x t v S

/-- Corollary 1.3, K = ℚ. -/
def Cor13 : Prop := ∀ B : ℝ, 2 < B → ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ, ∀ (q : ℕ) [NeZero q], q₀ ≤ q →
  ∀ x : ℝ, Real.log q ^ B ≤ x →
    ∀ t : ℕ, C * Real.log q.totient / Real.log (Real.log q) ≤ t →
      ∀ (v : (ZMod q)ˣ) (S : Finset (ZMod q)ˣ),
        (1 / 2) * ((S.card : ℝ) / q.totient) ≤ walkProb q x t v S

end JMV.Iface
