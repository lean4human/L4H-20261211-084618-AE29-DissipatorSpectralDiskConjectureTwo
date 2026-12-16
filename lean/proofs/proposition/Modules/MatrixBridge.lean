import AdjointDisk
import MatrixDual
import EnergyEstimate

open scoped Matrix InnerProductSpace

namespace DissipatorDisk

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {ι : Type*} [Fintype ι]

private abbrev E := EuclideanSpace ℂ n
private abbrev M := Matrix n n ℂ

private noncomputable abbrev clm :=
  Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)

theorem gram_clm (L : ι → M (n := n)) (γ : ι → ℝ) :
    clm (matrixGram L γ) = gram (fun k => clm (L k)) γ := by
  simp only [matrixGram, gram, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Matrix.star_eq_conjTranspose, map_mul, map_star]
  rfl

theorem matrixGenerator_apply_false (L : ι → M (n := n)) (γ : ι → ℝ) (X : M (n := n)) :
    matrixGenerator L γ false X =
      (∑ k, (γ k : ℂ) • (L k * X * (L k)ᴴ)) -
        (1 / 2 : ℂ) • (matrixGram L γ * X + X * matrixGram L γ) := by
  simp [matrixGenerator, leftRight]

theorem matrixGenerator_apply_true (L : ι → M (n := n)) (γ : ι → ℝ) (X : M (n := n)) :
    matrixGenerator L γ true X =
      (∑ k, (γ k : ℂ) • ((L k)ᴴ * X * L k)) -
        (1 / 2 : ℂ) • (matrixGram L γ * X + X * matrixGram L γ) := by
  simp [matrixGenerator, leftRight]

theorem dualAction_clm (L : ι → M (n := n)) (γ : ι → ℝ) (X : M (n := n)) :
    clm (matrixGenerator L γ true X) = dualAction (fun k => clm (L k)) γ (clm X) := by
  rw [matrixGenerator_apply_true]
  simp only [dualAction, map_sub, map_smul, map_sum, map_add, map_mul, gram_clm]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    rw [← Matrix.star_eq_conjTranspose, map_star]
    ext x
    rfl

theorem energy_eq_rayleigh (L : ι → M (n := n)) (γ : ι → ℝ) (x : E (n := n)) :
    energy (fun k => clm (L k)) γ x =
      Complex.re (∑ i, star (WithLp.ofLp x i) * ((matrixGram L γ) *ᵥ WithLp.ofLp x) i) := by
  have hh := inner_gram (fun k => clm (L k)) γ x
  rw [← gram_clm, EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM] at hh
  have h := congrArg Complex.re hh
  simpa only [dotProduct, Pi.star_apply, mul_comm, Complex.ofReal_re] using h.symm

noncomputable def rayleighValues (A : M (n := n)) : Set ℝ :=
  {r | ∃ x : n → ℂ, (∑ i, ‖x i‖ ^ 2) = 1 ∧
    r = Complex.re (∑ i, star (x i) * (∑ j, A i j * x j))}

private theorem norm_toLp_unit (x : n → ℂ) (hx : (∑ i, ‖x i‖ ^ 2) = 1) :
    ‖(WithLp.toLp 2 x : E (n := n))‖ = 1 := by
  have he : ‖(WithLp.toLp 2 x : E (n := n))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact hx
  nlinarith [norm_nonneg (WithLp.toLp 2 x : E (n := n))]

theorem rayleigh_mem_energy (L : ι → M (n := n)) (γ : ι → ℝ)
    (x : E (n := n)) (hx : ‖x‖ = 1) :
    energy (fun k => clm (L k)) γ x ∈ rayleighValues (matrixGram L γ) := by
  refine ⟨WithLp.ofLp x, ?_, ?_⟩
  · have h := EuclideanSpace.norm_sq_eq x
    rw [hx, one_pow] at h
    exact h.symm
  · exact energy_eq_rayleigh L γ x

theorem rayleigh_bddAbove (A : M (n := n)) : BddAbove (rayleighValues A) := by
  refine ⟨‖clm A‖, ?_⟩
  intro r hr
  obtain ⟨x, hx, rfl⟩ := hr
  let v : E (n := n) := WithLp.toLp 2 x
  have hv : ‖v‖ = 1 := norm_toLp_unit x hx
  have hh : Complex.re (∑ i, star (x i) * ∑ j, A i j * x j) =
      Complex.re ⟪v, clm A v⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM]
    unfold v
    simp only [WithLp.ofLp_toLp, dotProduct, Matrix.mulVec, Pi.star_apply, mul_comm]
  rw [hh]
  calc
    _ ≤ ‖⟪v, clm A v⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖v‖ * ‖clm A v‖ := norm_inner_le_norm _ _
    _ ≤ ‖clm A‖ := by simpa only [hv, one_mul, mul_one] using (clm A).le_opNorm v

theorem disk_of_matrix_eigenpair (L : ι → M (n := n)) (γ : ι → ℝ)
    (hγ : ∀ k, 0 ≤ γ k) (lam : ℂ) (X : M (n := n)) (hX : X ≠ 0)
    (h : matrixGenerator L γ false X = lam • X)
    (hv : 0 < sSup (rayleighValues (matrixGram L γ))) :
    ‖1 + lam / ((sSup (rayleighValues (matrixGram L γ)) : ℝ) : ℂ)‖ ≤ 1 := by
  obtain ⟨Y, hY, he⟩ := exists_matrix_dual_eigenpair L γ lam X hX h
  have hY' : clm Y ≠ 0 := by
    intro hzero
    apply hY
    exact (clm (n := n)).injective (hzero.trans (map_zero clm).symm)
  have he' : dualAction (fun k => clm (L k)) γ (clm Y) = star lam • clm Y := by
    rw [← dualAction_clm, he, map_smul]
  have hbounded (x : E (n := n)) (hx : ‖x‖ = 1) :
      energy (fun k => clm (L k)) γ x ≤ sSup (rayleighValues (matrixGram L γ)) :=
    le_csSup (rayleigh_bddAbove _) (rayleigh_mem_energy L γ x hx)
  have hstar := disk_of_dual_eigenpair (fun k => clm (L k)) γ hγ
    (sSup (rayleighValues (matrixGram L γ))) hv hbounded (clm Y) hY' (star lam) he'
  let ν := sSup (rayleighValues (matrixGram L γ))
  have hconj : star (1 + lam / (ν : ℂ)) = 1 + star lam / (ν : ℂ) := by
    simp only [Complex.star_def, map_add, map_div₀, map_one, Complex.conj_ofReal]
  change ‖1 + star lam / (ν : ℂ)‖ ≤ 1 at hstar
  rw [← hconj, norm_star] at hstar
  exact hstar

theorem rayleigh_csSup_le_sum (L : ι → M (n := n)) (γ : ι → ℝ)
    (hγ : ∀ k, 0 ≤ γ k) (hunit : ∀ k, ((L k)ᴴ * L k).trace = 1)
    (hne : (rayleighValues (matrixGram L γ)).Nonempty) :
    sSup (rayleighValues (matrixGram L γ)) ≤ ∑ k, γ k := by
  apply csSup_le hne
  intro r hr
  obtain ⟨x, hx, rfl⟩ := hr
  let v : E (n := n) := WithLp.toLp 2 x
  have hh := energy_eq_rayleigh L γ v
  change energy (fun k => clm (L k)) γ v =
    Complex.re (∑ i, star (x i) * (∑ j, (matrixGram L γ) i j * x j)) at hh
  rw [← hh]
  apply Finset.sum_le_sum
  intro k hk
  calc
    γ k * ‖clm (L k) v‖ ^ 2 ≤ γ k * 1 := by
      apply mul_le_mul_of_nonneg_left _ (hγ k)
      unfold v
      rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.norm_sq_eq]
      exact one_jump_bound (L k) (hunit k) x hx
    _ = γ k := mul_one _

end DissipatorDisk
