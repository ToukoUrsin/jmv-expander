/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Mixing/Fourier.lean — Fourier expansion of the walk count over the Dirichlet characters mod q, Parseval,
and the mixing bound (quantitative Lemma 2.1 of Jao–Miller–Venkatesan).
-/
import Mathlib
import JMVExpander.Mixing.Walk

noncomputable section

namespace JMV.Mixing

variable {q : ℕ} [NeZero q] {x : ℝ}

/-- the character of `(ℤ/qℤ)*` attached to a Dirichlet character mod `q` -/
abbrev toHom (χ : DirichletCharacter ℂ q) : (ZMod q)ˣ →* ℂˣ := MulChar.equivToUnitHom χ

omit [NeZero q] in
theorem toHom_coe (χ : DirichletCharacter ℂ q) (a : (ZMod q)ˣ) :
    ((toHom χ a : ℂˣ) : ℂ) = χ (a : ZMod q) :=
  MulChar.coe_equivToUnitHom χ a

omit [NeZero q] in
theorem toHom_ne_one {χ : DirichletCharacter ℂ q} (h : χ ≠ 1) : toHom χ ≠ 1 := by
  intro h1
  apply h
  ext a
  rw [MulChar.one_apply_coe, ← toHom_coe, h1]
  simp

omit [NeZero q] in
/-- eigenvalue of the character attached to `χ` -/
theorem eigenvalue_toHom (χ : DirichletCharacter ℂ q) :
    eigenvalue q x (toHom χ)
      = ∑ s : ↥(gens q x) × Bool, χ ((stepUnit q x s : (ZMod q)ˣ) : ZMod q) := by
  rw [eigenvalue_eq_sum]
  simp only [toHom_coe]

/-- the trivial eigenvalue is the degree -/
theorem eigenvalue_one : eigenvalue q x (toHom (1 : DirichletCharacter ℂ q)) = (deg q x : ℂ) := by
  rw [eigenvalue_toHom]
  simp only [MulChar.one_apply_coe, Finset.sum_const, Finset.card_univ, card_step, nsmul_eq_mul,
    mul_one]

/-- the character sum over all walks of length `t` is the `t`-th power of the eigenvalue -/
theorem sum_walk_char (χ : DirichletCharacter ℂ q) (t : ℕ) :
    ∑ w : Fin t → ↥(gens q x) × Bool, χ ((∏ i, stepUnit q x (w i) : (ZMod q)ˣ) : ZMod q)
      = (eigenvalue q x (toHom χ)) ^ t := by
  rw [eigenvalue_toHom, Fintype.sum_pow]
  refine Fintype.sum_congr _ _ (fun w => ?_)
  simp only [Units.coe_prod, map_prod]

/-- orthogonality of characters: `Σ_χ χ(a⁻¹ b) = φ(q)·[a = b]` -/
theorem indicator_eq (a b : (ZMod q)ˣ) :
    ∑ χ : DirichletCharacter ℂ q, χ ((a⁻¹ * b : (ZMod q)ˣ) : ZMod q)
      = if a = b then (q.totient : ℂ) else 0 := by
  rw [DirichletCharacter.sum_characters_eq]
  simp only [Units.val_eq_one, inv_mul_eq_one]

omit [NeZero q] in
theorem conj_char (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) :
    (starRingEnd ℂ) (χ (u : ZMod q)) = χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) := by
  have h1 : χ (u : ZMod q) * χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  rw [← Complex.inv_eq_conj (χ.unit_norm_eq_one u)]
  exact inv_eq_of_mul_eq_one_right h1

/-- Fourier expansion of the number of walks of length `t` from `v` that end in `S` -/
theorem count_fourier (t : ℕ) (v : (ZMod q)ˣ) (S : Finset (ZMod q)ˣ) :
    (q.totient : ℂ) * ∑ w : Fin t → ↥(gens q x) × Bool,
        (if walkEnd q x v w ∈ S then (1 : ℂ) else 0)
      = ∑ χ : DirichletCharacter ℂ q, (∑ s ∈ S, χ ((s⁻¹ * v : (ZMod q)ˣ) : ZMod q))
          * (eigenvalue q x (toHom χ)) ^ t := by
  let F : DirichletCharacter ℂ q → (ZMod q)ˣ → (Fin t → ↥(gens q x) × Bool) → ℂ :=
    fun χ s w => χ ((s⁻¹ * v : (ZMod q)ˣ) : ZMod q)
      * χ ((∏ i, stepUnit q x (w i) : (ZMod q)ˣ) : ZMod q)
  have h1 : ∀ w : Fin t → ↥(gens q x) × Bool,
      (q.totient : ℂ) * (if walkEnd q x v w ∈ S then (1 : ℂ) else 0)
        = ∑ s ∈ S, ∑ χ : DirichletCharacter ℂ q, F χ s w := by
    intro w
    have h2 : ∀ s ∈ S, ∑ χ : DirichletCharacter ℂ q, F χ s w
        = if s = walkEnd q x v w then (q.totient : ℂ) else 0 := by
      intro s _
      rw [← indicator_eq s (walkEnd q x v w)]
      refine Fintype.sum_congr _ _ (fun χ => ?_)
      simp only [F]
      rw [← map_mul, ← Units.val_mul, walkEnd, mul_assoc]
    rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq']
    split_ifs <;> simp
  rw [Finset.mul_sum, Fintype.sum_congr _ _ h1]
  calc ∑ w : Fin t → ↥(gens q x) × Bool, ∑ s ∈ S, ∑ χ : DirichletCharacter ℂ q, F χ s w
      = ∑ s ∈ S, ∑ w : Fin t → ↥(gens q x) × Bool, ∑ χ : DirichletCharacter ℂ q, F χ s w :=
        Finset.sum_comm
    _ = ∑ s ∈ S, ∑ χ : DirichletCharacter ℂ q, ∑ w : Fin t → ↥(gens q x) × Bool, F χ s w :=
        Finset.sum_congr rfl (fun s _ => Finset.sum_comm)
    _ = ∑ χ : DirichletCharacter ℂ q, ∑ s ∈ S, ∑ w : Fin t → ↥(gens q x) × Bool, F χ s w :=
        Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun χ _ => by
        rw [← sum_walk_char, Finset.sum_mul_sum])

/-- Parseval for the coefficients of `1_S` (translated by `v`) -/
theorem parseval (v : (ZMod q)ˣ) (S : Finset (ZMod q)ˣ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ s ∈ S, χ ((s⁻¹ * v : (ZMod q)ˣ) : ZMod q)‖ ^ 2
      = (q.totient : ℝ) * S.card := by
  have hC : ((∑ χ : DirichletCharacter ℂ q,
      ‖∑ s ∈ S, χ ((s⁻¹ * v : (ZMod q)ˣ) : ZMod q)‖ ^ 2 : ℝ) : ℂ)
      = (((q.totient : ℝ) * S.card : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
    have h1 : ∀ χ : DirichletCharacter ℂ q,
        ((‖∑ s ∈ S, χ ((s⁻¹ * v : (ZMod q)ˣ) : ZMod q)‖ : ℝ) : ℂ) ^ 2
          = ∑ s ∈ S, ∑ s' ∈ S, χ ((s⁻¹ * s' : (ZMod q)ˣ) : ZMod q) := by
      intro χ
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun s' _ => ?_))
      rw [conj_char, ← map_mul, ← Units.val_mul, mul_inv_rev, inv_inv, mul_assoc,
        mul_inv_cancel_left]
    have h2 : ∀ s ∈ S, ∑ χ : DirichletCharacter ℂ q,
        ∑ s' ∈ S, χ ((s⁻¹ * s' : (ZMod q)ˣ) : ZMod q) = (q.totient : ℂ) := by
      intro s hs
      rw [Finset.sum_comm, Finset.sum_congr rfl (fun s' _ => indicator_eq s s'),
        Finset.sum_ite_eq]
      simp only [hs, ite_true]
    rw [Fintype.sum_congr _ _ h1, Finset.sum_comm, Finset.sum_congr rfl h2, Finset.sum_const,
      nsmul_eq_mul, mul_comm]
  exact_mod_cast hC

/-- Cauchy–Schwarz + Parseval: `Σ_χ |ĉ(χ)| ≤ φ(q)·√|S|` -/
theorem sum_norm_le (v : (ZMod q)ˣ) (S : Finset (ZMod q)ˣ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ s ∈ S, χ ((s⁻¹ * v : (ZMod q)ˣ) : ZMod q)‖
      ≤ q.totient * Real.sqrt S.card := by
  have hcard : ((Finset.univ : Finset (DirichletCharacter ℂ q)).card : ℝ) = q.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (DirichletCharacter ℂ q)))
    (f := fun χ => ‖∑ s ∈ S, χ ((s⁻¹ * v : (ZMod q)ˣ) : ZMod q)‖)
  rw [hcard, parseval] at h
  have h0 : 0 ≤ (q.totient : ℝ) * Real.sqrt S.card := by positivity
  refine (pow_le_pow_iff_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) h0
    two_ne_zero).mp ?_
  calc _ ≤ _ := h
    _ = _ := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring

end JMV.Mixing
