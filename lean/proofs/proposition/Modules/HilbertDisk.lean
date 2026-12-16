import Mathlib

open scoped InnerProductSpace
open Set

namespace DissipatorDisk

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [ProperSpace E]

theorem exists_norm_attaining_pair (T : E →L[ℂ] E) (hT : T ≠ 0) :
    ∃ u v : E, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      T v = (‖T‖ : ℂ) • u ∧ T.adjoint u = (‖T‖ : ℂ) • v := by
  have hpos : 0 < ‖T‖ := norm_pos_iff.mpr hT
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : E, T v₀ ≠ 0 := by
    by_contra! h
    exact hT (ContinuousLinearMap.ext h)
  have hne : v₀ ≠ 0 := by
    intro h
    exact hv₀ (by simp [h])
  have hs : (Metric.sphere (0 : E) 1).Nonempty :=
    ⟨(‖v₀‖⁻¹ : ℂ) • v₀, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hne)⟩
  obtain ⟨v, hv, hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn hs
    T.continuous.norm.continuousOn
  have hvn : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
  have heq : ‖T v‖ = ‖T‖ := by
    apply le_antisymm
    · simpa [hvn] using T.le_opNorm v
    · rw [← T.sSup_sphere_eq_norm]
      refine csSup_le (hs.image _) ?_
      rintro _ ⟨w, hw, rfl⟩
      exact hmax hw
  have hTv : T v ≠ 0 := norm_pos_iff.mp (heq ▸ hpos)
  let u : E := (‖T v‖⁻¹ : ℂ) • T v
  have hun : ‖u‖ = 1 := norm_smul_inv_norm hTv
  have hvu : T v = (‖T‖ : ℂ) • u := by
    change T v = (‖T‖ : ℂ) • ((‖T v‖⁻¹ : ℂ) • T v)
    rw [← heq, smul_smul]
    have hnorm : (‖T v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hTv
    rw [mul_inv_cancel₀ hnorm, one_smul]
  refine ⟨u, v, hun, hvn, hvu, ?_⟩
  have hnorm : ‖T.adjoint u‖ ≤ ‖T‖ := by
    simpa only [hun, mul_one, ContinuousLinearMap.adjoint.norm_map] using T.adjoint.le_opNorm u
  have hinner : ⟪T.adjoint u, (‖T‖ : ℂ) • v⟫_ℂ = (‖T‖ : ℂ) ^ 2 := by
    rw [inner_smul_right, ContinuousLinearMap.adjoint_inner_left, hvu, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hun]
    simp [pow_two]
  have hvnorm : ‖(‖T‖ : ℂ) • v‖ = ‖T‖ := by
    simp [norm_smul, hvn]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have hsub := norm_sub_sq (𝕜 := ℂ) (T.adjoint u) ((‖T‖ : ℂ) • v)
  rw [hinner, hvnorm] at hsub
  have hre : RCLike.re ((‖T‖ : ℂ) ^ 2) = ‖T‖ ^ 2 := by
    change ((‖T‖ : ℂ) ^ 2).re = ‖T‖ ^ 2
    simp [pow_two, Complex.mul_re]
  rw [hre] at hsub
  have hsq : ‖T.adjoint u - (‖T‖ : ℂ) • v‖ ^ 2 = 0 := by
    refine le_antisymm ?_ (sq_nonneg _)
    have := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm
    linarith
  exact sq_eq_zero_iff.mp hsq

theorem normalized_disk_of_shift {z : ℂ} {a ν : ℝ}
    (hν : 0 < ν) (ha : a ≤ ν) (hz : ‖z + (a : ℂ)‖ ≤ a) :
    ‖1 + z / (ν : ℂ)‖ ≤ 1 := by
  have hνc : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have hsum : z + (ν : ℂ) = (z + (a : ℂ)) + ((ν - a : ℝ) : ℂ) := by
    push_cast
    ring
  have hνsum : ‖z + (ν : ℂ)‖ ≤ ν := by
    rw [hsum]
    calc
      _ ≤ ‖z + (a : ℂ)‖ + ‖((ν - a : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ ν := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ha)]; linarith
  rw [show 1 + z / (ν : ℂ) = (z + (ν : ℂ)) / (ν : ℂ) by field_simp; ring,
    norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν]
  exact (div_le_one hν).mpr hνsum

end DissipatorDisk
