import Mathlib

def wishpool_target_prop : Prop :=
  ∀ m : ℕ, 0 < m →
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ x y : Fin m → ℝ,
        StrictMono x → StrictMono y →
        (∀ i, 0 < x i) → (∀ j, 0 < y j) →
        0 < ε * Matrix.det (Matrix.of (fun i j : Fin m => 1 / Real.Gamma (x i + y j)))
