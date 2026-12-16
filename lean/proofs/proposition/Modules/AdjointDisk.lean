import HilbertDisk
import JumpEstimate

open scoped InnerProductSpace

namespace DissipatorDisk

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [ProperSpace E]
variable {ι : Type*} [Fintype ι]

noncomputable def gram (L : ι → E →L[ℂ] E) (γ : ι → ℝ) : E →L[ℂ] E :=
  ∑ k, (γ k : ℂ) • (L k).adjoint.comp (L k)

noncomputable def dualAction (L : ι → E →L[ℂ] E) (γ : ι → ℝ)
    (Y : E →L[ℂ] E) : E →L[ℂ] E :=
  (∑ k, (γ k : ℂ) • ((L k).adjoint.comp (Y.comp (L k)))) -
    (1 / 2 : ℂ) • ((gram L γ).comp Y + Y.comp (gram L γ))

noncomputable def energy (L : ι → E →L[ℂ] E) (γ : ι → ℝ) (x : E) : ℝ :=
  ∑ k, γ k * ‖L k x‖ ^ 2

theorem inner_gram (L : ι → E →L[ℂ] E) (γ : ι → ℝ) (x : E) :
    ⟪x, gram L γ x⟫_ℂ = (energy L γ x : ℂ) := by
  simp only [gram, energy, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, inner_sum, inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
  rfl

theorem disk_of_dual_eigenpair (L : ι → E →L[ℂ] E) (γ : ι → ℝ)
    (hγ : ∀ k, 0 ≤ γ k) (ν : ℝ) (hν : 0 < ν)
    (henergy : ∀ x : E, ‖x‖ = 1 → energy L γ x ≤ ν)
    (Y : E →L[ℂ] E) (hY : Y ≠ 0) (lam : ℂ) (hlam : dualAction L γ Y = lam • Y) :
    ‖1 + lam / (ν : ℂ)‖ ≤ 1 := by
  obtain ⟨u, v, hu, hv, huv, hvu⟩ := exists_norm_attaining_pair Y hY
  let a : ℝ := (energy L γ u + energy L γ v) / 2
  have hle : a ≤ ν := by dsimp [a]; linarith [henergy u hu, henergy v hv]
  apply normalized_disk_of_shift hν hle
  have hs : 0 < ‖Y‖ := norm_pos_iff.mpr hY
  have hinnerUV : ⟪u, Y v⟫_ℂ = (‖Y‖ : ℂ) := by
    simp [huv, inner_self_eq_norm_sq_to_K, hu]
  have hL : ⟪u, gram L γ (Y v)⟫_ℂ = (‖Y‖ : ℂ) * (energy L γ u : ℂ) := by
    rw [huv, map_smul, inner_smul_right, inner_gram]
  have hR : ⟪u, Y (gram L γ v)⟫_ℂ = (‖Y‖ : ℂ) * (energy L γ v : ℂ) := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hvu, inner_smul_left, inner_gram]
    simp
  have hpair := congrArg (fun T : E →L[ℂ] E => ⟪u, T v⟫_ℂ) hlam
  simp only [dualAction, ContinuousLinearMap.sub_apply, sum_apply,
    smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    inner_sub_right, inner_add_right, inner_sum, inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right, hL, hR, hinnerUV] at hpair
  have hid : (‖Y‖ : ℂ) * (lam + (a : ℂ)) = ∑ k, (γ k : ℂ) * ⟪L k u, Y (L k v)⟫_ℂ := by
    have hsum : (a : ℂ) = ((energy L γ u : ℂ) + (energy L γ v : ℂ)) / 2 := by
      dsimp [a]
      push_cast
      rfl
    rw [hsum]
    linear_combination -hpair
  have hbound := jump_pairing_bound Y L γ hγ u v
  change ‖∑ k, (γ k : ℂ) * ⟪L k u, Y (L k v)⟫_ℂ‖ ≤ ‖Y‖ * a at hbound
  rw [← hid, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] at hbound
  exact le_of_mul_le_mul_left hbound hs

end DissipatorDisk
