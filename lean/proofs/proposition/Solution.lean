import Target
import MatrixBridge

open scoped Matrix

theorem wishpool_solution : wishpool_target_prop := by
  intro n m hn γ L hγ
  constructor
  · intro hscale lam X hX he
    apply DissipatorDisk.disk_of_matrix_eigenpair L γ hγ lam X hX _ hscale
    simpa only [DissipatorDisk.matrixGenerator_apply_false, DissipatorDisk.matrixGram] using he
  · intro htrace hnormal
    apply DissipatorDisk.rayleigh_csSup_le_sum L γ hγ
      (fun k => by simpa only [ite_true] using hnormal k k)
    let i : Fin n := ⟨0, hn⟩
    let x : Fin n → ℂ := Pi.single i 1
    refine ⟨_, x, ?_, rfl⟩
    simp only [x, Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · simp
