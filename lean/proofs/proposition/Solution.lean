import Target
import GammaKernel

open scoped BigOperators

theorem wishpool_solution : wishpool_target_prop := by
  intro m _
  let rev : Equiv.Perm (Fin m) := Fin.revPerm
  let ε : ℝ := (Equiv.Perm.sign rev : ℤ)
  have hsign : ε = 1 ∨ ε = -1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign rev) with h | h
    · left
      simp [ε, h]
    · right
      simp [ε, h]
  refine ⟨ε, hsign, ?_⟩
  intro x y hx hy hx0 hy0
  let yr := y ∘ rev
  have hyr : StrictAnti yr := by
    intro i j hij
    exact hy (Fin.rev_lt_rev.mpr hij)
  have hp := beta_matrix_det_pos m x yr hx hyr hx0 (fun i => hy0 (rev i))
  let K := Matrix.of fun i j : Fin m => 1 / Real.Gamma (x i + y j)
  let Gx := Matrix.diagonal fun i : Fin m => Real.Gamma (x i)
  let Gy := Matrix.diagonal fun j : Fin m => Real.Gamma (yr j)
  have hmat : Matrix.of (fun i j : Fin m => Real.Gamma (x i) * Real.Gamma (yr j) /
      Real.Gamma (x i + yr j)) = Gx * K.submatrix id rev * Gy := by
    ext i j
    simp [Gx, Gy, K, Matrix.diagonal_mul, Matrix.mul_diagonal, yr, div_eq_mul_inv]
    ring
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_permute'] at hp
  change 0 < Gx.det * (ε * K.det) * Gy.det at hp
  have hxdet : 0 < Gx.det := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ => Real.Gamma_pos_of_pos (hx0 i)
  have hydet : 0 < Gy.det := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ => Real.Gamma_pos_of_pos (hy0 (rev i))
  exact (mul_pos_iff_of_pos_left hxdet).mp ((mul_pos_iff_of_pos_right hydet).mp hp)
