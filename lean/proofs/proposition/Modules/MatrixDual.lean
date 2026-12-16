import Mathlib

open scoped Matrix ComplexOrder

namespace DissipatorDisk

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {ι : Type*} [Fintype ι]

private abbrev M := Matrix n n ℂ

noncomputable def leftRight (A B : M (n := n)) : M (n := n) →ₗ[ℂ] M (n := n) :=
  (LinearMap.mulRight ℂ B).comp (LinearMap.mulLeft ℂ A)

noncomputable def matrixGram (L : ι → M (n := n)) (γ : ι → ℝ) : M (n := n) :=
  ∑ k, (γ k : ℂ) • ((L k)ᴴ * L k)

noncomputable def matrixGenerator (L : ι → M (n := n)) (γ : ι → ℝ)
    (dual : Bool) : M (n := n) →ₗ[ℂ] M (n := n) :=
  (∑ k, (γ k : ℂ) •
    (if dual then leftRight (L k)ᴴ (L k) else leftRight (L k) (L k)ᴴ)) -
    (1 / 2 : ℂ) •
      (LinearMap.mulLeft ℂ (matrixGram L γ) +
        LinearMap.mulRight ℂ (matrixGram L γ))

private theorem matrixGram_hermitian (L : ι → M (n := n)) (γ : ι → ℝ) :
    (matrixGram L γ)ᴴ = matrixGram L γ := by
  simp [matrixGram, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]

private theorem pairing_adjoint_leftRight (A B Y X : M (n := n)) :
    (Yᴴ * (A * X * B)).trace = ((Aᴴ * Y * Bᴴ)ᴴ * X).trace := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [← Matrix.mul_assoc Yᴴ (A * X) B, Matrix.trace_mul_comm _ B]
  simp only [Matrix.mul_assoc]

private theorem matrixGenerator_trace (L : ι → M (n := n)) (γ : ι → ℝ)
    (Y X : M (n := n)) :
    (Yᴴ * (matrixGenerator L γ false X)).trace =
      ((matrixGenerator L γ true Y)ᴴ * X).trace := by
  have hgram := matrixGram_hermitian L γ
  simp only [matrixGenerator, Bool.false_eq_true, ite_false, ite_true, leftRight,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
    Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hgram, Complex.star_def, Complex.conj_ofReal,
    map_div₀, map_one, map_ofNat, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    rw [pairing_adjoint_leftRight (L k) (L k)ᴴ Y X]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · congr 1
    rw [← Matrix.mul_assoc Yᴴ X (matrixGram L γ), Matrix.trace_mul_comm (Yᴴ * X)]
    simp only [Matrix.mul_assoc]

theorem exists_matrix_dual_eigenpair (L : ι → M (n := n)) (γ : ι → ℝ)
    (lam : ℂ) (X : M (n := n)) (hX : X ≠ 0)
    (he : matrixGenerator L γ false X = lam • X) :
    ∃ Y : M (n := n), Y ≠ 0 ∧ matrixGenerator L γ true Y = (star lam) • Y := by
  let H := matrixGenerator L γ true - (star lam) • (LinearMap.id : M (n := n) →ₗ[ℂ] M (n := n))
  have horth (Y : M (n := n)) : ((H Y)ᴴ * X).trace = 0 := by
    simp only [H, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_star,
      Matrix.sub_mul, Matrix.trace_sub, ← matrixGenerator_trace, he,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, sub_self]
  have hninj : ¬ Function.Injective H := by
    intro hinj
    obtain ⟨Y, hY⟩ := LinearMap.injective_iff_surjective.mp hinj X
    have h := horth Y
    rw [hY] at h
    exact hX (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h)
  obtain ⟨Y, hY⟩ : ∃ Y : M (n := n), Y ≠ 0 ∧ H Y = 0 := by
    by_contra! hh
    apply hninj
    intro U V huv
    apply sub_eq_zero.mp
    by_contra hUV
    exact hh (U - V) hUV (by simp [map_sub, huv])
  exact ⟨Y, hY.1, sub_eq_zero.mp hY.2⟩

end DissipatorDisk
