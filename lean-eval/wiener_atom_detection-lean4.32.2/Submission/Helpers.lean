import ChallengeDeps

open LeanEval.Analysis
open MeasureTheory Filter Topology Real Complex
open scoped ComplexConjugate

namespace Submission.Helpers

noncomputable section

local notation "𝕋" => AddCircle (2 * Real.pi)

lemma sum_int_Icc_eq_sum_nat_Icc {M : Type*} [AddCommMonoid M]
    (f : ℤ → M) (N : ℕ) :
    ∑ k ∈ Finset.Icc (1 : ℤ) (N : ℤ), f k =
      ∑ k ∈ Finset.Icc 1 N, f (k : ℤ) := by
  classical
  apply Finset.sum_bij (fun k _ ↦ k.toNat)
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro k₁ hk₁ k₂ hk₂ h
    simp only [Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    refine ⟨(k : ℤ), ?_, ?_⟩
    · simp only [Finset.mem_Icc]
      omega
    · omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    congr
    omega

lemma fourier_natCast (n : ℕ) (x : 𝕋) :
    fourier (n : ℤ) x = fourier 1 x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.cast_succ, fourier_add, ih, pow_succ]

lemma fourier_prod_conj_natCast (n : ℕ) (x y : 𝕋) :
    fourier (n : ℤ) x * conj (fourier (n : ℤ) y) =
      (fourier 1 x * conj (fourier 1 y)) ^ n := by
  rw [fourier_natCast, fourier_natCast, map_pow, mul_pow]

lemma fourier_one_mul_conj_eq_one_iff (x y : 𝕋) :
    fourier 1 x * conj (fourier 1 y) = 1 ↔ x = y := by
  have hT : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  rw [fourier_one, fourier_one, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
    ← Circle.coe_one, Subtype.coe_inj]
  constructor
  · intro h
    apply AddCircle.injective_toCircle hT.ne'
    calc
      x.toCircle =
          (x.toCircle * y.toCircle⁻¹) * y.toCircle := by simp
      _ = y.toCircle := by rw [h]; simp
  · rintro rfl
    simp

lemma norm_fourier_one_mul_conj (x y : 𝕋) :
    ‖fourier 1 x * conj (fourier 1 y)‖ = 1 := by
  rw [norm_mul, norm_conj, fourier_one, fourier_one,
    Circle.norm_coe, Circle.norm_coe, one_mul]

lemma norm_geom_mean_le_one (q : ℂ) (hq : ‖q‖ = 1) (N : ℕ) :
    ‖((1 / (N : ℝ) : ℝ) : ℂ) *
        ∑ k ∈ Finset.Icc 1 N, q ^ k‖ ≤ 1 := by
  by_cases hN : N = 0
  · subst N
    simp
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    (1 / (N : ℝ)) * ‖∑ k ∈ Finset.Icc 1 N, q ^ k‖
        ≤ (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N, ‖q ^ k‖ := by
          gcongr
          exact norm_sum_le _ _
    _ = 1 := by
      simp [norm_pow, hq, Nat.card_Icc, hN]

lemma tendsto_geom_mean (q : ℂ) (hq : ‖q‖ = 1) (hq1 : q ≠ 1) :
    Tendsto
      (fun N : ℕ =>
        (((1 / (N : ℝ) : ℝ) : ℂ) *
          ∑ k ∈ Finset.Icc 1 N, q ^ k))
      atTop (𝓝 0) := by
  have hden : 0 < ‖q - 1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hq1)
  have hlim :
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * (2 / ‖q - 1‖))
        atTop (𝓝 0) := by
    simpa using
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
        (2 / ‖q - 1‖))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    hlim
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    (1 / (N : ℝ)) * ‖∑ k ∈ Finset.Icc 1 N, q ^ k‖
        ≤ (1 / (N : ℝ)) * (2 / ‖q - 1‖) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← Finset.Ico_add_one_right_eq_Icc,
            geom_sum_Ico hq1 (show 1 ≤ N + 1 by omega), norm_div]
          apply (div_le_div_iff_of_pos_right hden).2
          exact (norm_sub_le _ _).trans_eq (by
            simp [norm_pow, hq]
            norm_num)
    _ = (N : ℝ)⁻¹ * (2 / ‖q - 1‖) := by rw [one_div]

/-- The complex character average whose real part is the kernel used below. -/
def complexKernel (N : ℕ) (z : 𝕋 × 𝕋) : ℂ :=
  ((1 / (N : ℝ) : ℝ) : ℂ) *
    ∑ k ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      fourier k z.1 * conj (fourier k z.2)

/-- The real-valued Wiener kernel. -/
def kernel (N : ℕ) (z : 𝕋 × 𝕋) : ℝ :=
  (complexKernel N z).re

/-- The indicator of the diagonal. -/
def diagonalLimit (z : 𝕋 × 𝕋) : ℝ :=
  if z.1 = z.2 then 1 else 0

lemma continuous_complexKernel (N : ℕ) : Continuous (complexKernel N) := by
  unfold complexKernel
  fun_prop

lemma continuous_kernel (N : ℕ) : Continuous (kernel N) :=
  Complex.continuous_re.comp (continuous_complexKernel N)

lemma norm_complexKernel_le_one (N : ℕ) (z : 𝕋 × 𝕋) :
    ‖complexKernel N z‖ ≤ 1 := by
  rw [complexKernel, sum_int_Icc_eq_sum_nat_Icc]
  simp_rw [fourier_prod_conj_natCast]
  exact norm_geom_mean_le_one _ (norm_fourier_one_mul_conj _ _) _

lemma norm_kernel_le_one (N : ℕ) (z : 𝕋 × 𝕋) :
    ‖kernel N z‖ ≤ 1 := by
  simpa only [kernel, Real.norm_eq_abs] using
    (Complex.abs_re_le_norm (complexKernel N z)).trans
      (norm_complexKernel_le_one N z)

lemma tendsto_complexKernel (z : 𝕋 × 𝕋) :
    Tendsto (fun N : ℕ ↦ complexKernel N z) atTop
      (𝓝 (if z.1 = z.2 then 1 else 0)) := by
  by_cases hxy : z.1 = z.2
  · rw [if_pos hxy]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ne_atTop 0] with N hN
    symm
    rw [complexKernel, sum_int_Icc_eq_sum_nat_Icc]
    simp_rw [fourier_prod_conj_natCast,
      (fourier_one_mul_conj_eq_one_iff _ _).2 hxy]
    simp [Nat.card_Icc, hN]
  · rw [if_neg hxy]
    simpa only [complexKernel, sum_int_Icc_eq_sum_nat_Icc,
      fourier_prod_conj_natCast] using
      tendsto_geom_mean
        (fourier 1 z.1 * conj (fourier 1 z.2))
        (norm_fourier_one_mul_conj _ _)
        ((fourier_one_mul_conj_eq_one_iff _ _).not.mpr hxy)

lemma tendsto_kernel (z : 𝕋 × 𝕋) :
    Tendsto (fun N : ℕ ↦ kernel N z) atTop (𝓝 (diagonalLimit z)) := by
  by_cases hxy : z.1 = z.2
  · have hck :
        Tendsto (fun N : ℕ ↦ complexKernel N z) atTop (𝓝 (1 : ℂ)) := by
      simpa [hxy] using tendsto_complexKernel z
    simpa [kernel, diagonalLimit, hxy, Function.comp_def] using
      (Complex.continuous_re.tendsto (1 : ℂ)).comp
        hck
  · have hck :
        Tendsto (fun N : ℕ ↦ complexKernel N z) atTop (𝓝 (0 : ℂ)) := by
      simpa [hxy] using tendsto_complexKernel z
    simpa [kernel, diagonalLimit, hxy, Function.comp_def] using
      (Complex.continuous_re.tendsto (0 : ℂ)).comp
        hck

lemma integrable_fourier_prod (μ : Measure 𝕋) [IsProbabilityMeasure μ]
    (k : ℤ) :
    Integrable
      (fun z : 𝕋 × 𝕋 ↦ fourier k z.1 * conj (fourier k z.2))
      (μ.prod μ) := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  simp [fourier_apply]

lemma integrable_complexKernel (μ : Measure 𝕋) [IsProbabilityMeasure μ]
    (N : ℕ) : Integrable (complexKernel N) (μ.prod μ) := by
  unfold complexKernel
  exact
    (integrable_finsetSum _ fun k _ ↦ integrable_fourier_prod μ k).const_mul
      (((1 / (N : ℝ) : ℝ) : ℂ))

lemma integral_fourier_prod_eq (μ : Measure 𝕋) [SFinite μ] (k : ℤ) :
    ∫ z : 𝕋 × 𝕋, fourier k z.1 * conj (fourier k z.2) ∂μ.prod μ =
      fourierCoeffMeasure μ k * conj (fourierCoeffMeasure μ k) := by
  calc
    ∫ z : 𝕋 × 𝕋, fourier k z.1 * conj (fourier k z.2) ∂μ.prod μ =
        (∫ x, fourier k x ∂μ) * ∫ y, conj (fourier k y) ∂μ :=
      integral_prod_mul (μ := μ) (ν := μ)
        (fun x ↦ fourier k x) (fun y ↦ conj (fourier k y))
    _ = fourierCoeffMeasure μ k * conj (fourierCoeffMeasure μ k) := by
      simp only [fourierCoeffMeasure, integral_conj]

lemma integral_kernel (μ : Measure 𝕋) [IsProbabilityMeasure μ] (N : ℕ) :
    ∫ z, kernel N z ∂μ.prod μ =
      (1 / (N : ℝ)) *
        ∑ k ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ‖fourierCoeffMeasure μ k‖ ^ 2 := by
  rw [show (∫ z, kernel N z ∂μ.prod μ) =
      (∫ z, complexKernel N z ∂μ.prod μ).re by
        simpa [kernel] using
          integral_re (μ := μ.prod μ) (integrable_complexKernel μ N)]
  simp only [complexKernel]
  rw [integral_const_mul]
  rw [integral_finsetSum _ (fun k _ ↦ integrable_fourier_prod μ k)]
  simp_rw [integral_fourier_prod_eq]
  change
    (((1 / (N : ℝ) : ℝ) : ℂ) *
      ∑ k ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        fourierCoeffMeasure μ k * conj (fourierCoeffMeasure μ k)).re = _
  have hsum :
      ∑ k ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          fourierCoeffMeasure μ k * conj (fourierCoeffMeasure μ k) =
        ((∑ k ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ‖fourierCoeffMeasure μ k‖ ^ 2 : ℝ) : ℂ) := by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.re_ofReal_mul, hsum, Complex.ofReal_re]

lemma measurable_diagonal : MeasurableSet (Set.diagonal 𝕋) :=
  measurableSet_diagonal

lemma measurable_measureReal_singleton (μ : Measure 𝕋) [IsProbabilityMeasure μ] :
    Measurable (fun x : 𝕋 ↦ μ.real {x}) := by
  have h :=
    (measurable_measure_prodMk_left (ν := μ) measurable_diagonal).ennreal_toReal
  simpa [Measure.real, Set.diagonal, eq_comm] using h

lemma summable_measureReal_singleton (μ : Measure 𝕋) [IsProbabilityMeasure μ] :
    Summable (fun x : 𝕋 ↦ μ.real {x}) := by
  apply summable_of_sum_le (fun _ ↦ measureReal_nonneg)
  intro s
  rw [sum_measureReal_singleton]
  exact (measureReal_mono (Set.subset_univ (s : Set 𝕋))).trans_eq probReal_univ

lemma integrable_measureReal_singleton (μ : Measure 𝕋) [IsProbabilityMeasure μ] :
    Integrable (fun x : 𝕋 ↦ μ.real {x}) μ := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (measurable_measureReal_singleton μ).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (Set.singleton_subset_iff.mpr (Set.mem_univ x))).trans_eq
    probReal_univ

lemma integral_measureReal_singleton_eq_tsum_sq
    (μ : Measure 𝕋) [IsProbabilityMeasure μ] :
    ∫ x, μ.real {x} ∂μ = ∑' x : 𝕋, (μ.real {x}) ^ 2 := by
  let atoms : Set 𝕋 := Function.support fun x : 𝕋 ↦ μ.real {x}
  have hatoms : atoms.Countable :=
    (summable_measureReal_singleton μ).countable_support
  have hatoms_m : MeasurableSet atoms := hatoms.measurableSet
  calc
    ∫ x, μ.real {x} ∂μ =
        ∫ x in atoms, μ.real {x} ∂μ := by
          rw [← integral_indicator hatoms_m]
          apply integral_congr_ae
          exact ae_of_all _ fun x ↦ by
            by_cases hx : x ∈ atoms
            · simp [Set.indicator, hx]
            · have hx0 : μ.real {x} = 0 := by
                simpa [atoms, Function.mem_support] using hx
              simp [Set.indicator, hx, hx0]
    _ = ∑' x : atoms, μ.real {(x : 𝕋)} • μ.real {(x : 𝕋)} :=
      setIntegral_countable _ hatoms
        (integrable_measureReal_singleton μ).integrableOn
    _ = ∑' x : 𝕋, (μ.real {x}) ^ 2 := by
      simp only [smul_eq_mul, pow_two]
      apply tsum_subtype_eq_of_support_subset
        (f := fun x : 𝕋 ↦ μ.real {x} * μ.real {x})
        (s := atoms)
      intro x hx
      simpa [atoms, Function.mem_support] using hx

lemma integrable_diagonalLimit (μ : Measure 𝕋) [IsProbabilityMeasure μ] :
    Integrable diagonalLimit (μ.prod μ) := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    ?_ (ae_of_all _ fun z ↦ ?_)
  · have h :
        diagonalLimit =
          (Set.diagonal 𝕋).indicator (fun _ : 𝕋 × 𝕋 ↦ (1 : ℝ)) := by
      funext z
      by_cases hxy : z.1 = z.2 <;>
        simp [diagonalLimit, Set.diagonal, hxy]
    rw [h]
    exact (stronglyMeasurable_const.indicator measurable_diagonal).aestronglyMeasurable
  · by_cases hxy : z.1 = z.2 <;> simp [diagonalLimit, hxy]

lemma integral_diagonalLimit (μ : Measure 𝕋) [IsProbabilityMeasure μ] :
    ∫ z, diagonalLimit z ∂μ.prod μ = ∫ x, μ.real {x} ∂μ := by
  rw [integral_prod diagonalLimit (integrable_diagonalLimit μ)]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    have hfun :
        (fun y : 𝕋 ↦ diagonalLimit (x, y)) =
          ({x} : Set 𝕋).indicator (fun _ ↦ (1 : ℝ)) := by
      funext y
      by_cases hyx : y = x
      · subst y
        simp [diagonalLimit]
      · have hxy : x ≠ y := Ne.symm hyx
        simp [diagonalLimit, hyx, hxy]
    change (∫ y, diagonalLimit (x, y) ∂μ) = μ.real {x}
    rw [hfun, integral_indicator (measurableSet_singleton x)]
    simp [Measure.real]

theorem wiener_atom_detection_aux
    (μ : Measure 𝕋) [IsProbabilityMeasure μ] :
    Tendsto
      (fun N : ℕ ↦
        (1 / (N : ℝ)) *
          ∑ k ∈ Finset.Icc (1 : ℤ) N, ‖fourierCoeffMeasure μ k‖ ^ 2)
      atTop
      (𝓝 (∑' x : 𝕋, ((μ {x}).toReal) ^ 2)) := by
  have h :=
    tendsto_integral_of_dominated_convergence
      (μ := μ.prod μ) (F := kernel) (f := diagonalLimit)
      (fun _ : 𝕋 × 𝕋 ↦ (1 : ℝ))
      (fun N ↦ (continuous_kernel N).aestronglyMeasurable)
      (integrable_const (1 : ℝ))
      (fun N ↦ ae_of_all _ fun z ↦ norm_kernel_le_one N z)
      (ae_of_all _ tendsto_kernel)
  have h' :
      Tendsto
        (fun N : ℕ ↦
          (1 / (N : ℝ)) *
            ∑ k ∈ Finset.Icc (1 : ℤ) N, ‖fourierCoeffMeasure μ k‖ ^ 2)
        atTop
        (𝓝 (∑' x : 𝕋, (μ.real {x}) ^ 2)) := by
    simpa only [integral_kernel, integral_diagonalLimit,
      integral_measureReal_singleton_eq_tsum_sq] using h
  simpa only [Measure.real] using h'

end

end Submission.Helpers
