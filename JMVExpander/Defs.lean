/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Defs.lean — the objects of Jao–Miller–Venkatesan, Theorem 1.1 and Corollary 1.3, for K = ℚ.

K = ℚ, m = (q): the narrow ray class group is G = (ℤ/qℤ)*, n = 1, D = 1, so the paper's q = D·Nm is q.
S_x is the MULTISET consisting of the classes of the primes p ≤ x, p ∤ q, and of their inverses
(2·#{p ≤ x : p ∤ q} elements with multiplicity), and Γ_x = Cay(G, S_x).
-/
import Mathlib

noncomputable section

namespace JMV

/-- the primes `p ≤ x` not dividing `q` -/
def gens (q : ℕ) (x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ q)

/-- the class of `n` in `(ℤ/qℤ)*` (junk value `1` when `n` is not coprime to `q`) -/
def unitOf (q n : ℕ) : (ZMod q)ˣ :=
  if h : n.Coprime q then ZMod.unitOfCoprime n h else 1

/-- the adjacency operator (1.1) of `Γ_x = Cay((ℤ/qℤ)*, S_x)`:
`(A f)(g) = Σ_{p ≤ x, p ∤ q} (f(p·g) + f(p⁻¹·g))`. -/
def adj (q : ℕ) (x : ℝ) : ((ZMod q)ˣ → ℂ) →ₗ[ℂ] ((ZMod q)ˣ → ℂ) where
  toFun f := fun g => ∑ p ∈ gens q x, (f (unitOf q p * g) + f ((unitOf q p)⁻¹ * g))
  map_add' f₁ f₂ := by
    funext g
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  map_smul' c f := by
    funext g
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- the degree `k = |S_x|` of `Γ_x` (with multiplicity); it is the trivial eigenvalue `λ_triv` -/
def deg (q : ℕ) (x : ℝ) : ℕ := 2 * (gens q x).card

/-- `li(x) = ∫₂ˣ dt / log t`, as in (1.5) -/
def li (x : ℝ) : ℝ := ∫ t in (2:ℝ)..x, 1 / Real.log t

/-- the eigenvalue (1.4) of the character `χ` of `G`: `λ_χ = Σ_{s ∈ S_x} χ(s)` -/
def eigenvalue (q : ℕ) (x : ℝ) (χ : (ZMod q)ˣ →* ℂˣ) : ℂ :=
  ∑ p ∈ gens q x, (((χ (unitOf q p) : ℂˣ) : ℂ) + (((χ (unitOf q p))⁻¹ : ℂˣ) : ℂ))

/-- one step of the random walk: a generating prime together with a sign (`true`: multiply by `p`,
`false`: by `p⁻¹`). The type `↥(gens q x) × Bool` indexes the multiset `S_x`. -/
def stepUnit (q : ℕ) (x : ℝ) (s : ↥(gens q x) × Bool) : (ZMod q)ˣ :=
  if s.2 then unitOf q s.1 else (unitOf q s.1)⁻¹

/-- end point of the walk that starts at `v` and takes the steps `w 0, …, w (t-1)` -/
def walkEnd (q : ℕ) (x : ℝ) {t : ℕ} (v : (ZMod q)ˣ) (w : Fin t → ↥(gens q x) × Bool) : (ZMod q)ˣ :=
  v * ∏ i, stepUnit q x (w i)

open Classical in
/-- probability that the simple random walk of length `t` on `Γ_x` started at `v` ends in `S`:
the proportion of the `k^t` step sequences whose walk ends in `S`. -/
def walkProb (q : ℕ) (x : ℝ) (t : ℕ) (v : (ZMod q)ˣ) (S : Finset (ZMod q)ˣ) : ℝ :=
  ((Finset.univ.filter (fun w : Fin t → ↥(gens q x) × Bool => walkEnd q x v w ∈ S)).card : ℝ)
    / (deg q x : ℝ) ^ t

end JMV
