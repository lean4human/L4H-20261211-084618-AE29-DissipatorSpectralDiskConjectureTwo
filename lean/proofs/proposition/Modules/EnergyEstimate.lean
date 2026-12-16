import Mathlib

open scoped Matrix InnerProductSpace

namespace DissipatorDisk

variable {n : Type*} [Fintype n]

theorem norm_sq_mulVec_bound (A : Matrix n n ℂ) (x : n → ℂ) :
    (∑ i, ‖(A *ᵥ x) i‖ ^ 2) ≤
      (∑ i, ∑ j, ‖A i j‖ ^ 2) * (∑ j, ‖x j‖ ^ 2) := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have habs : ‖(A *ᵥ x) i‖ ≤ ∑ j, ‖A i j‖ * ‖x j‖ := by
    simpa only [Matrix.mulVec, dotProduct, norm_mul] using
      (norm_sum_le Finset.univ (fun j => A i j * x j))
  have hsq := (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg
    fun j (hj : j ∈ (Finset.univ : Finset n)) => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr habs
  exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j => ‖A i j‖) (fun j => ‖x j‖))

theorem trace_gram_as_sum (A : Matrix n n ℂ) :
    (Aᴴ * A).trace = ((∑ i, ∑ j, ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.ofReal_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simpa only [Complex.ofReal_pow, Complex.star_def] using Complex.conj_mul' (A i j)

theorem one_jump_bound (A : Matrix n n ℂ) (hA : (Aᴴ * A).trace = 1)
    (x : n → ℂ) (hx : (∑ j, ‖x j‖ ^ 2) = 1) :
    (∑ i, ‖(A *ᵥ x) i‖ ^ 2) ≤ 1 := by
  have h := norm_sq_mulVec_bound A x
  have hnorm : (∑ i, ∑ j, ‖A i j‖ ^ 2) = (1 : ℝ) := by
    apply Complex.ofReal_injective
    simpa only [trace_gram_as_sum, Complex.ofReal_one] using hA
  simpa [hnorm, hx] using h

end DissipatorDisk
