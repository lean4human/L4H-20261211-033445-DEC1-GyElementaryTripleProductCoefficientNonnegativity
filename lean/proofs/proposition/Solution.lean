import Mathlib
import Target

/-!
Counterexample to the frozen statement of Gy's Conjecture 5.1 (elementary part).

Take the degree-zero real polynomials `x 0 = x 1 = 1` and `x k = -2` for `k ≥ 2`.
For `0 ≤ i ≤ r` the value `x (i + 1) * x r - x i * x (r + 1)` is `3` when `(i, r) = (0, 1)`,
`6` when `i = 1 ≤ 2 ≤ r`, and `0` otherwise, so every coefficient is nonnegative.

For `(n, p, j) = (3, 2, 1)` the prefix values are `x 1, x 2, x 3 = 1, -2, -2`, so
`e₁(X₃) = -3`, `e₁(X₂) = -1`, `e₂(X₂) = -2`, `e₁(X₁) = 1` and `e₂(X₃) = 0`.
The difference is `(-3) * (-1) * (-2) - (-1) * 1 * 0 = -6`, whose coefficient of degree zero is negative.
The sequence changes sign, so the version restricted to nonnegative coefficients is not affected.
-/

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  simp only [wishpool_target_prop] at h
  let s : ℕ → ℝ := fun k => if k ≤ 1 then 1 else -2
  -- The input comparison holds coefficientwise; every polynomial has degree zero.
  have hyp : ∀ i r : ℕ, i ≤ r → ∀ k : ℕ,
      0 ≤ (Polynomial.C (s (i + 1)) * Polynomial.C (s r) -
        Polynomial.C (s i) * Polynomial.C (s (r + 1))).coeff k := by
    intro i r hir k
    rw [← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_sub, Polynomial.coeff_C]
    split_ifs with hk
    · simp only [s]
      split_ifs <;> first | omega | norm_num
    · exact le_refl 0
  have key := h (fun k => Polynomial.C (s k)) hyp 3 2 1 le_rfl (by norm_num) (by norm_num) 0
  -- The index sets of the elementary symmetric polynomials that occur.
  have p31 : (Finset.powersetCard 1 (Finset.univ : Finset (Fin 3))) = {{0}, {1}, {2}} := by
    decide
  have p32 : (Finset.powersetCard 2 (Finset.univ : Finset (Fin 3))) =
      {{0, 1}, {0, 2}, {1, 2}} := by
    decide
  have p21 : (Finset.powersetCard 1 (Finset.univ : Finset (Fin 2))) = {{0}, {1}} := by
    decide
  have p22 : (Finset.powersetCard 2 (Finset.univ : Finset (Fin 2))) = {{0, 1}} := by
    decide
  have p11 : (Finset.powersetCard 1 (Finset.univ : Finset (Fin 1))) = {{0}} := by
    decide
  -- The degree-zero coefficient is the value at zero; evaluate it to get `0 ≤ -6`.
  rw [Polynomial.coeff_zero_eq_eval_zero] at key
  simp only [show (3 : ℕ) - 2 = 1 from rfl, show (3 : ℕ) - 1 = 2 from rfl, MvPolynomial.esymm,
    map_sum, map_prod, MvPolynomial.eval_X, p31, p32, p21, p22, p11] at key
  simp (config := { decide := true }) [Finset.sum_insert, Finset.prod_insert, s] at key
  norm_num at key
