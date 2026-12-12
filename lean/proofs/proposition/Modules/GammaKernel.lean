import Mathlib

open MeasureTheory

theorem gamma_ratio_eq_real_beta (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Real.Gamma x * Real.Gamma y / Real.Gamma (x+y) =
      ∫ t : ℝ in 0..1, t ^ (x-1) * (1-t) ^ (y-1) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_div, Complex.ofReal_mul, ← Complex.Gamma_ofReal,
    ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, Complex.ofReal_add,
    ← Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using hx) (by simpa using hy)]
  rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  dsimp only
  rw [Complex.ofReal_mul, Complex.ofReal_cpow ht.1, Complex.ofReal_cpow (by linarith [ht.2]),
    Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_one]

open scoped BigOperators

theorem exponential_interpolation_unique (m : ℕ) (a c t : Fin m → ℝ)
    (ha : StrictMono a) (ht : StrictMono t)
    (hz : ∀ j, ∑ i : Fin m, c i * Real.exp (a i * t j) = 0) : c = 0 := by
  induction m with
  | zero => funext i; exact Fin.elim0 i
  | succ m ih =>
    let b (i : Fin (m+1)) := a i - a 0
    let F (x : ℝ) := ∑ i : Fin (m+1), c i * Real.exp (b i * x)
    let G (x : ℝ) := ∑ i : Fin m, (c i.succ * b i.succ) * Real.exp (b i.succ * x)
    have hF (j : Fin (m+1)) : F (t j) = 0 := by
      dsimp only [F, b]
      simp_rw [sub_mul, Real.exp_sub, ← mul_div_assoc]
      rw [← Finset.sum_div, hz j, zero_div]
    have hD (x : ℝ) : HasDerivAt F (G x) x := by
      have h (i : Fin (m+1)) :
          HasDerivAt (fun s => c i * Real.exp (b i * s))
            ((c i * b i) * Real.exp (b i * x)) x := by
        have hlin : HasDerivAt (fun s : ℝ => b i * s) (b i) x := by
          simpa using (hasDerivAt_id x).const_mul (b i)
        convert ((Real.hasDerivAt_exp (b i * x)).comp x hlin).const_mul (c i) using 1
        · rfl
        · ring
      have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)
      convert hs using 1
      rw [Fin.sum_univ_succ]
      simp [G, b]
    have hbetween (i : Fin m) : ∃ u ∈ Set.Ioo (t i.castSucc) (t i.succ), G u = 0 := by
      apply exists_hasDerivAt_eq_zero (ht Fin.castSucc_lt_succ)
        (fun x _ => (hD x).continuousAt.continuousWithinAt)
      · rw [hF, hF]
      · exact fun x _ => hD x
    choose u hu huz using hbetween
    have hmu : StrictMono u := by
      intro i j hij
      have hij' : i.succ ≤ j.castSucc := by
        change i.val + 1 ≤ j.val
        exact Nat.succ_le_of_lt hij
      exact (hu i).2.trans ((ht.monotone hij').trans_lt (hu j).1)
    have hba : StrictMono fun i : Fin m => b i.succ := by
      intro i j hij
      exact sub_lt_sub_right (ha (Fin.succ_lt_succ_iff.mpr hij)) _
    have hcoef := ih (fun i : Fin m => b i.succ) (fun i => c i.succ * b i.succ)
      u hba hmu huz
    have hcs (i : Fin m) : c i.succ = 0 := by
      have hh := congrFun hcoef i
      change c i.succ * b i.succ = 0 at hh
      have hpos : 0 < b i.succ := sub_pos.mpr (ha (show (0 : Fin (m+1)) < i.succ from Nat.succ_pos _))
      exact (mul_eq_zero.mp hh).resolve_right hpos.ne'
    have hc0 := hz 0
    rw [Fin.sum_univ_succ] at hc0
    simp only [hcs, zero_mul, Finset.sum_const_zero, add_zero] at hc0
    have hz0 := (mul_eq_zero.mp hc0).resolve_right (Real.exp_pos _).ne'
    funext i
    exact Fin.cases hz0 hcs i

open Matrix

theorem exponential_matrix_det_ne_zero (m : ℕ) (a t : Fin m → ℝ)
    (ha : StrictMono a) (ht : StrictMono t) :
    (Matrix.of fun j i : Fin m => Real.exp (a i * t j)).det ≠ 0 := by
  intro hz
  obtain ⟨c, hc, hvec⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  apply hc
  apply exponential_interpolation_unique m a c t ha ht
  intro j
  have hh := congrFun hvec j
  simpa [Matrix.mulVec, dotProduct, mul_comm] using hh

open scoped BigOperators

theorem exponential_matrix_det_pos (m : ℕ) (a t : Fin m → ℝ)
    (ha : StrictMono a) (ht : StrictMono t) :
    0 < (Matrix.of fun i j : Fin m => Real.exp (a i * t j)).det := by
  let grid (s : ℝ) (j : Fin m) := (1-s) * t j + s * j.val
  let D (s : ℝ) := (Matrix.of fun i j : Fin m => Real.exp (a i * grid s j)).det
  have hD : Continuous D := by
    unfold D grid
    fun_prop
  have hzero : D 0 = (Matrix.of fun i j : Fin m => Real.exp (a i * t j)).det := by
    simp [D, grid]
  have hone : 0 < D 1 := by
    have he : (Matrix.of fun i j : Fin m => Real.exp (a i * grid 1 j)) =
        Matrix.vandermonde (fun i => Real.exp (a i)) := by
      ext i j
      simp [grid, Matrix.vandermonde, ← Real.exp_nat_mul, mul_comm]
    change 0 < (Matrix.of fun i j : Fin m => Real.exp (a i * grid 1 j)).det
    rw [he, Matrix.det_vandermonde]
    apply Finset.prod_pos
    intro i _
    apply Finset.prod_pos
    intro j hj
    exact sub_pos.mpr (Real.exp_lt_exp.mpr (ha (Finset.mem_Ioi.mp hj)))
  have hstrict (s : ℝ) (hs : s ∈ Set.Icc 0 1) : StrictMono (grid s) := by
    intro i j hij
    have hval : (i.val : ℝ) < j.val := by exact_mod_cast hij
    have hdiff := ht hij
    dsimp [grid]
    by_cases h : s = 0
    · simpa [h] using hdiff
    · have hs0 : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm h)
      exact add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left hdiff.le (sub_nonneg.mpr hs.2))
        (mul_lt_mul_of_pos_left hval hs0)
  by_contra! hn
  have hz : D 0 ≤ 0 := hzero ▸ hn
  obtain ⟨s, hs, hDs⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    hD.continuousOn (show (0 : ℝ) ∈ Set.Icc (D 0) (D 1) from ⟨hz, hone.le⟩)
  have hne := exponential_matrix_det_ne_zero m (grid s) a (hstrict s hs) ha
  apply hne
  simpa [D, mul_comm] using hDs

open MeasureTheory
open scoped BigOperators

theorem andreief_integral {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
    (n : ℕ) (f g : Fin n → α → ℝ)
    (h : ∀ i j, Integrable (fun x => f i x * g j x) μ) :
    Integrable (fun t : Fin n → α => (Matrix.of (fun i k => f i (t k))).det *
      (Matrix.of (fun j k => g j (t k))).det) (Measure.pi fun _ => μ) ∧
    (∫ t : Fin n → α, (Matrix.of (fun i k => f i (t k))).det *
        (Matrix.of (fun j k => g j (t k))).det ∂(Measure.pi fun _ => μ)) =
      (n.factorial : ℝ) * (Matrix.of (fun i j => ∫ x, f i x * g j x ∂μ)).det := by
  classical
  let M := Matrix.of (fun i j : Fin n => ∫ x, f i x * g j x ∂μ)
  let P := Equiv.Perm (Fin n)
  let e (σ : P) : ℝ := (Equiv.Perm.sign σ : ℤ)
  let A (σ τ : P) (t : Fin n → α) :=
    (e σ * e τ) * ∏ k : Fin n, f (σ k) (t k) * g (τ k) (t k)
  have hexp (t : Fin n → α) :
      (Matrix.of (fun i k => f i (t k))).det * (Matrix.of (fun j k => g j (t k))).det =
        ∑ σ : P, ∑ τ : P, A σ τ t := by
    rw [Matrix.det_apply', Matrix.det_apply', Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    dsimp [A, e]
    rw [Finset.prod_mul_distrib]
    ring
  have hA (σ τ : P) : Integrable (A σ τ) (Measure.pi fun _ => μ) := by
    unfold A
    exact (Integrable.fin_nat_prod (μ := fun _ : Fin n => μ)
      (f := fun k x => f (σ k) x * g (τ k) x) (fun k => h (σ k) (τ k))).const_mul _
  have hins (σ : P) :
      (∑ τ : P, e τ * ∏ k : Fin n, M (σ k) (τ k)) = e σ * M.det := by
    have hd := Matrix.det_apply' ((M.submatrix σ id).transpose)
    rw [Matrix.det_transpose, Matrix.det_permute] at hd
    exact hd.symm
  constructor
  · simp_rw [hexp]
    exact integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ => hA σ τ
  simp_rw [hexp]
  rw [integral_finsetSum _ (fun σ _ => integrable_finsetSum _ fun τ _ => hA σ τ)]
  calc
    _ = ∑ σ : P, ∑ τ : P, (e σ * e τ) * ∏ k : Fin n, M (σ k) (τ k) := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [integral_finsetSum _ (fun τ _ => hA σ τ)]
      apply Finset.sum_congr rfl
      intro τ _
      rw [show A σ τ = fun t =>
        (e σ * e τ) * ∏ k : Fin n, f (σ k) (t k) * g (τ k) (t k) from rfl,
        integral_const_mul]
      have hfub := integral_fintype_prod_eq_prod (μ := fun _ : Fin n => μ)
        (fun k x => f (σ k) x * g (τ k) x)
      dsimp [M]
      rw [hfub]
    _ = ∑ σ : P, M.det := by
      apply Finset.sum_congr rfl
      intro σ _
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, hins]
      have hh : e σ * e σ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsgn | hsgn <;> simp [e, hsgn]
      rw [← mul_assoc, hh, one_mul]
    _ = _ := by simp [P,M,Finset.sum_const,nsmul_eq_mul,Fintype.card_perm]

open MeasureTheory Set

theorem real_beta_integrable_Ioo (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    IntegrableOn (fun t : ℝ => t ^ (x-1) * (1-t) ^ (y-1)) (Ioo 0 1) := by
  have hc := Complex.betaIntegral_convergent (u := (x : ℂ)) (v := (y : ℂ))
    (by simpa using hx) (by simpa using hy)
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp hc
  apply hi.norm.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have h1 : 0 ≤ 1-t := sub_nonneg.mpr ht.2.le
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    ← Complex.ofReal_sub, ← Complex.ofReal_cpow ht.1.le, ← Complex.ofReal_cpow h1]
  rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg h1 _)

theorem real_beta_integral_on_Ioo (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (∫ t in Ioo (0 : ℝ) 1, t ^ (x-1) * (1-t) ^ (y-1)) =
      Real.Gamma x * Real.Gamma y / Real.Gamma (x+y) := by
  rw [gamma_ratio_eq_real_beta x y hx hy, intervalIntegral.integral_of_le (by norm_num)]
  rw [restrict_Ioo_eq_restrict_Ioc]

open scoped BigOperators

theorem beta_determinants_pos (m : ℕ) (x y t : Fin m → ℝ)
    (hx : StrictMono x) (hy : StrictAnti y) (ht : StrictMono t)
    (hopen : ∀ i, t i ∈ Set.Ioo 0 1) :
    0 < (Matrix.of (fun i k => t k ^ (x i - 1))).det *
          (Matrix.of (fun j k => (1-t k) ^ (y j - 1))).det := by
  apply mul_pos
  · have hlog : StrictMono (fun k => Real.log (t k)) := by
      intro i j h
      exact Real.log_lt_log (hopen i).1 (ht h)
    have hp := exponential_matrix_det_pos m (fun i => x i - 1)
      (fun k => Real.log (t k)) (fun i j h => sub_lt_sub_right (hx h) _) hlog
    convert hp using 2
    ext i k
    rw [Matrix.of_apply, Matrix.of_apply, Real.rpow_def_of_pos (hopen k).1, mul_comm]
  · have hlog : StrictMono (fun k => -Real.log (1-t k)) := by
      intro i j h
      have hpos : 0 < 1-t j := sub_pos.mpr (hopen j).2
      exact neg_lt_neg (Real.log_lt_log hpos (sub_lt_sub_left (ht h) _))
    have hp := exponential_matrix_det_pos m (fun i => 1-y i)
      (fun k => -Real.log (1-t k)) (fun i j h => sub_lt_sub_left (hy h) _) hlog
    convert hp using 2
    ext j k
    rw [Matrix.of_apply, Matrix.of_apply, Real.rpow_def_of_pos (sub_pos.mpr (hopen k).2)]
    congr 1
    ring

theorem beta_determinants_nonneg (m : ℕ) (x y t : Fin m → ℝ)
    (hx : StrictMono x) (hy : StrictAnti y) (hopen : ∀ i, t i ∈ Set.Ioo 0 1) :
    0 ≤ (Matrix.of (fun i k => t k ^ (x i - 1))).det *
          (Matrix.of (fun j k => (1-t k) ^ (y j - 1))).det := by
  classical
  by_cases hj : Function.Injective t
  · let σ := Tuple.sort t
    have hmono : StrictMono (t ∘ σ) :=
      (Tuple.monotone_sort t).strictMono_of_injective (hj.comp σ.injective)
    have hp := beta_determinants_pos m x y (t ∘ σ) hx hy hmono (fun i => hopen _)
    let A := Matrix.of (fun i k => t k ^ (x i - 1))
    let B := Matrix.of (fun j k => (1-t k) ^ (y j - 1))
    change 0 < (A.submatrix id σ).det * (B.submatrix id σ).det at hp
    rw [Matrix.det_permute', Matrix.det_permute'] at hp
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsgn | hsgn
    · simpa [A, B, hsgn] using hp.le
    · simpa [A, B, hsgn] using hp.le
  · simp only [Function.Injective, not_forall] at hj
    obtain ⟨i, j, hval, hij⟩ := hj
    rw [Matrix.det_zero_of_column_eq hij (fun k => by simp [hval]), zero_mul]

open MeasureTheory Set
open scoped BigOperators

theorem beta_matrix_det_pos (m : ℕ) (x y : Fin m → ℝ) (hx : StrictMono x)
    (hy : StrictAnti y) (hx0 : ∀ i, 0 < x i) (hy0 : ∀ i, 0 < y i) :
    0 < (Matrix.of (fun i j => Real.Gamma (x i) * Real.Gamma (y j) /
      Real.Gamma (x i + y j))).det := by
  classical
  let U := Ioo (0 : ℝ) 1
  let μ := volume.restrict U
  let Ξ := Measure.pi (fun _ : Fin m => μ)
  let f (i : Fin m) (t : ℝ) := t ^ (x i - 1)
  let g (i : Fin m) (t : ℝ) := (1-t) ^ (y i - 1)
  let P (t : Fin m → ℝ) :=
    (Matrix.of (fun i k => f i (t k))).det * (Matrix.of (fun j k => g j (t k))).det
  have hp := andreief_integral μ m f g (fun i j => real_beta_integrable_Ioo _ _ (hx0 i) (hy0 j))
  have hae : ∀ᵐ t ∂Ξ, t ∈ (univ : Set (Fin m)).pi (fun _ => U) := by
    unfold Ξ μ
    rw [← Measure.restrict_pi_pi]
    exact ae_restrict_mem (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo))
  have hnonneg : 0 ≤ᵐ[Ξ] P := by
    filter_upwards [hae] with t ht
    exact beta_determinants_nonneg m x y t hx hy (fun i => ht i (mem_univ i))
  let D : ℝ := (m : ℝ)+1
  have hD : 0 < D := by dsimp [D]; positivity
  let V (i : Fin m) := Ioo ((i.val : ℝ)/D) (((i.val : ℝ)+1)/D)
  have hV (i : Fin m) : V i ⊆ U := by
    intro v hv
    have hlo : 0 ≤ (i.val : ℝ)/D := by positivity
    have hhi : ((i.val : ℝ)+1)/D ≤ 1 := by
      apply (div_le_iff₀ hD).mpr
      have hi : (i.val : ℝ) ≤ m := by exact_mod_cast i.isLt.le
      dsimp [D]
      linarith
    exact ⟨hlo.trans_lt hv.1, hv.2.trans_le hhi⟩
  have hsupport : (univ : Set (Fin m)).pi V ⊆ Function.support P := by
    intro t ht
    have htv (i : Fin m) : t i ∈ V i := ht i (mem_univ i)
    have hstrict : StrictMono t := by
      intro i j hij
      have hval : (i.val : ℝ)+1 ≤ j.val := by
        exact_mod_cast Nat.succ_le_of_lt hij
      exact (htv i).2.trans ((div_le_div_of_nonneg_right hval hD.le).trans_lt (htv j).1)
    exact (beta_determinants_pos m x y t hx hy hstrict (fun i => hV i (htv i))).ne'
  have hpositive : 0 < Ξ (Function.support P) := by
    apply lt_of_lt_of_le _ (measure_mono hsupport)
    unfold Ξ
    rw [Measure.pi_pi]
    rw [pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    have hv : MeasurableSet (V i) := measurableSet_Ioo
    unfold μ
    rw [Measure.restrict_apply hv, inter_eq_left.mpr (hV i)]
    change volume (Ioo ((i.val : ℝ)/D) (((i.val : ℝ)+1)/D)) ≠ 0
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (div_lt_div_of_pos_right (by linarith) hD))).ne'
  have hpi := (integral_pos_iff_support_of_nonneg_ae hnonneg hp.1).mpr hpositive
  rw [hp.2] at hpi
  have hm : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  apply (mul_pos_iff_of_pos_left hm).mp
  have heq : Matrix.of (fun i j : Fin m => ∫ t, f i t * g j t ∂μ) =
      Matrix.of (fun i j : Fin m => Real.Gamma (x i) * Real.Gamma (y j) /
        Real.Gamma (x i + y j)) := by
    ext i j
    exact real_beta_integral_on_Ioo _ _ (hx0 i) (hy0 j)
  rwa [← heq]
