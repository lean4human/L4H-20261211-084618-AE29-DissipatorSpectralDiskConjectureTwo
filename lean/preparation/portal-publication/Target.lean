import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n m : ℕ), 0 < n →
    ∀ (γ : Fin m → ℝ) (L : Fin m → Matrix (Fin n) (Fin n) ℂ),
      (∀ k, 0 ≤ γ k) →
      let A : Matrix (Fin n) (Fin n) ℂ :=
        Finset.univ.sum (fun k : Fin m =>
          (γ k : ℂ) • (Matrix.conjTranspose (L k) * L k))
      let ν₂ : ℝ :=
        sSup {r : ℝ | ∃ x : Fin n → ℂ,
          Finset.univ.sum (fun i : Fin n => ‖x i‖ ^ 2) = 1 ∧
            r = Complex.re (Finset.univ.sum (fun i : Fin n =>
              star (x i) * Finset.univ.sum (fun j : Fin n => A i j * x j)))}
      let generator : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ :=
        fun X =>
          Finset.univ.sum (fun k : Fin m =>
            (γ k : ℂ) • (L k * X * Matrix.conjTranspose (L k))) -
          (1 / 2 : ℂ) • (A * X + X * A)
      (0 < ν₂ →
        ∀ (lam : ℂ) (X : Matrix (Fin n) (Fin n) ℂ),
          X ≠ 0 → generator X = lam • X → ‖1 + lam / (ν₂ : ℂ)‖ ≤ 1) ∧
      ((∀ k, Matrix.trace (L k) = 0) →
        (∀ j k : Fin m, Matrix.trace (Matrix.conjTranspose (L j) * L k) =
          (if j = k then (1 : ℂ) else 0)) →
        ν₂ ≤ Finset.univ.sum (fun k : Fin m => γ k))
