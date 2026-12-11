import Mathlib

def wishpool_target_prop : Prop :=
  let elementary (x : ℕ → Polynomial ℝ) (m d : ℕ) : Polynomial ℝ :=
    MvPolynomial.eval (fun i : Fin m => x (i.val + 1))
      (MvPolynomial.esymm (Fin m) (Polynomial ℝ) d)
  ∀ x : ℕ → Polynomial ℝ,
    (∀ i r : ℕ, i ≤ r → ∀ k : ℕ,
      0 ≤ (x (i + 1) * x r - x i * x (r + 1)).coeff k) →
    ∀ n p j : ℕ, 1 ≤ j → j ≤ p → p ≤ n →
      let difference : Polynomial ℝ :=
        elementary x n (n - p) * elementary x p (p - j) *
          elementary x (n - 1) (n - j) -
        elementary x (n - 1) (n - p) * elementary x (p - 1) (p - j) *
          elementary x n (n - j)
      ∀ k : ℕ, 0 ≤ difference.coeff k
