import Mathlib

open scoped InnerProductSpace

namespace DissipatorDisk

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]
variable {ι : Type*} [Fintype ι]

theorem jump_pairing_bound (Y : E →L[ℂ] E) (L : ι → E →L[ℂ] E)
    (γ : ι → ℝ) (hγ : ∀ k, 0 ≤ γ k) (u v : E) :
    ‖∑ k, (γ k : ℂ) * ⟪L k u, Y (L k v)⟫_ℂ‖ ≤
      ‖Y‖ * (((∑ k, γ k * ‖L k u‖ ^ 2) + (∑ k, γ k * ‖L k v‖ ^ 2)) / 2) := by
  calc
    _ ≤ ∑ k, ‖(γ k : ℂ) * ⟪L k u, Y (L k v)⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ ∑ k, ‖Y‖ * (γ k * ‖L k u‖ ^ 2 + γ k * ‖L k v‖ ^ 2) / 2 := by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hγ k)]
      have hinner := norm_inner_le_norm (𝕜 := ℂ) (L k u) (Y (L k v))
      have happly := Y.le_opNorm (L k v)
      have hbound : ‖⟪L k u, Y (L k v)⟫_ℂ‖ ≤
          ‖L k u‖ * (‖Y‖ * ‖L k v‖) :=
        hinner.trans (mul_le_mul_of_nonneg_left happly (norm_nonneg _))
      refine (mul_le_mul_of_nonneg_left hbound (hγ k)).trans ?_
      calc
        _ = (‖Y‖ * γ k) * (‖L k u‖ * ‖L k v‖) := by ring
        _ ≤ (‖Y‖ * γ k) * ((‖L k u‖ ^ 2 + ‖L k v‖ ^ 2) / 2) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (hγ k))
          nlinarith [sq_nonneg (‖L k u‖ - ‖L k v‖)]
        _ = _ := by ring
    _ = _ := by
      rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib, mul_div_assoc]

end DissipatorDisk
