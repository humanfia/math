-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/MaximalRegularity/Spectral/Synthesis.lean, DifferentialGeometry/Analysis/Parabolic/MaximalRegularity/PerMode/L2.lean, DifferentialGeometry/Analysis/Parabolic/MaximalRegularity/Operator/Basic.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Parabolic.MaximalRegularity.Spectral.Plancherel
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Submission.DG.Analysis.Parabolic.MaximalRegularity.PerMode.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/MaximalRegularity/Spectral/Synthesis.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace MaximalRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M} {r s : ℕ}

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_tensorHsBasisVec {σ : ℝ}
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ‖tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ i‖ =
      Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ) := by
  classical
  rw [TensorHs.norm_eq_sqrt_tsum]
  congr 1
  have hfun : (fun j => tensorSobolevWeight (I := I) (M := M) j σ *
        ((tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ i).coeff j) ^ 2)
      = fun j => if j = i then tensorSobolevWeight (I := I) (M := M) j σ else 0 := by
    funext j
    rw [tensorHsBasisVec_coeff]
    by_cases hj : j = i
    · rw [ite_eq_left hj, ite_eq_left hj, one_pow, mul_one]
    · rw [ite_eq_right hj, ite_eq_right hj, zero_pow (by norm_num), mul_zero]
  rw [hfun, tsum_ite_eq i (fun j => tensorSobolevWeight (I := I) (M := M) j σ)]

def singleModeCLM {σ : ℝ}
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ℝ →L[ℝ] TensorHs (I := I) (M := M) g r s σ :=
  LinearMap.mkContinuous
    { toFun := fun c => c • tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ i
      map_add' := fun c d => by rw [add_smul]
      map_smul' := fun a c => by rw [smul_smul]; rfl }
    (Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ))
    (fun c => by
      change ‖c • tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ i‖ ≤ _
      rw [norm_smul, norm_tensorHsBasisVec (I := I) (M := M) i, Real.norm_eq_abs]
      exact le_of_eq (mul_comm _ _))

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem singleModeCLM_apply {σ : ℝ}
    (i : TensorEigenIdx (I := I) (M := M) g r s) (c : ℝ) :
    singleModeCLM (I := I) (M := M) (g := g) (r := r) (s := s) (σ := σ) i c =
      c • tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ i := rfl

open scoped Classical in
omit [NeZero (Module.finrank ℝ E)] in
theorem singleModeCLM_coeff {σ : ℝ}
    (i j : TensorEigenIdx (I := I) (M := M) g r s) (c : ℝ) :
    (singleModeCLM (I := I) (M := M) (g := g) (r := r) (s := s) (σ := σ) i c).coeff j =
      (if j = i then c else 0) := by
  classical
  rw [singleModeCLM_apply]
  simp only [TensorHs.smul_coeff, tensorHsBasisVec_coeff]
  by_cases hj : j = i
  · rw [ite_eq_left hj, ite_eq_left hj, mul_one]
  · rw [ite_eq_right hj, ite_eq_right hj, mul_zero]

variable {σ : ℝ} {T : ℝ}

def singleModeTimeL2 {σ : ℝ}
    {T : ℝ} (i : TensorEigenIdx (I := I) (M := M) g r s) :
    timeL2 ℝ T →L[ℝ] timeL2 (TensorHs (I := I) (M := M) g r s σ) T :=
  (singleModeCLM (I := I) (M := M) (g := g) (r := r) (s := s) (σ := σ) i).compLpL 2 (timeMeasure T)

omit [NeZero (Module.finrank ℝ E)] in
theorem singleModeTimeL2_coeFn (i : TensorEigenIdx (I := I) (M := M) g r s)
    (gf : timeL2 ℝ T) :
    singleModeTimeL2 (I := I) (M := M) (g := g) (r := r) (s := s) (σ := σ) i gf =ᵐ[timeMeasure T]
      fun t => (gf t) • tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ i := by
  have h := (singleModeCLM (I := I) (M := M) (g := g) (r := r) (s := s) (σ := σ) i).coeFn_compLpL
    (p := 2) (μ := timeMeasure T) gf
  exact h.trans (Eventually.of_forall fun t => singleModeCLM_apply (I := I) (M := M) i (gf t))

open scoped Classical in
omit [NeZero (Module.finrank ℝ E)] in
theorem timeModeCoeff_singleModeTimeL2
    (i j : TensorEigenIdx (I := I) (M := M) g r s) (gf : timeL2 ℝ T) :
    timeModeCoeff (I := I) (M := M)
        (singleModeTimeL2 (I := I) (M := M) (σ := σ) i gf) j =
      (if j = i then gf else 0) := by
  classical
  refine Lp.ext ?_
  have hlhs := timeModeCoeff_coeFn (I := I) (M := M)
    (singleModeTimeL2 (I := I) (M := M) (σ := σ) i gf) j
  have hsm := singleModeTimeL2_coeFn (I := I) (M := M)
    (σ := σ) i gf
  have hcoord : ∀ t,
      (((gf t) • tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ i).coeff j)
        = (if j = i then gf t else 0) := by
    intro t
    simp only [TensorHs.smul_coeff, tensorHsBasisVec_coeff]
    by_cases hj : j = i
    · rw [ite_eq_left hj, ite_eq_left hj, mul_one]
    · rw [ite_eq_right hj, ite_eq_right hj, mul_zero]
  by_cases hj : j = i
  · filter_upwards [hlhs, hsm] with t ht hsmt
    rw [ht, hsmt, hcoord t, ite_eq_left hj, ite_eq_left hj]
  · have hzero := Lp.coeFn_zero (E := ℝ) (p := 2) (μ := timeMeasure T)
    filter_upwards [hlhs, hsm, hzero] with t ht hsmt hzt
    rw [ht, hsmt, hcoord t, ite_eq_right hj, ite_eq_right hj, hzt]
    rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_singleModeTimeL2_sq (i : TensorEigenIdx (I := I) (M := M) g r s)
    (gf : timeL2 ℝ T) :
    ‖singleModeTimeL2 (I := I) (M := M) (σ := σ) i gf‖ ^ 2 =
      tensorSobolevWeight (I := I) (M := M) i σ * ‖gf‖ ^ 2 := by
  rw [TimeSobolev.norm_sq_eq_integral, TimeSobolev.norm_sq_eq_integral,
    ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [singleModeTimeL2_coeFn (I := I) (M := M)
    (σ := σ) i gf] with t ht
  rw [ht, norm_smul, mul_pow, norm_tensorHsBasisVec (I := I) (M := M) i,
    Real.sq_sqrt (tensorSobolevWeight_nonneg (I := I) (M := M) i σ),
    Real.norm_eq_abs, sq_abs, mul_comm]

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_singleModeTimeL2 (i : TensorEigenIdx (I := I) (M := M) g r s)
    (gf : timeL2 ℝ T) :
    ‖singleModeTimeL2 (I := I) (M := M) (σ := σ) i gf‖ =
      Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ) * ‖gf‖ := by
  have hsq := norm_singleModeTimeL2_sq (I := I) (M := M)
    (σ := σ) i gf
  have hrhs_nonneg : 0 ≤ Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ) * ‖gf‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have h := Real.sqrt_le_sqrt (le_of_eq hsq)
  have h' := Real.sqrt_le_sqrt (le_of_eq hsq.symm)
  have hsqrt : ‖singleModeTimeL2 (I := I) (M := M) (σ := σ) i gf‖ =
      Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ * ‖gf‖ ^ 2) := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [hsqrt, Real.sqrt_mul (tensorSobolevWeight_nonneg (I := I) (M := M) i σ),
    Real.sqrt_sq (norm_nonneg _)]

omit [NeZero (Module.finrank ℝ E)] in
theorem inner_tensorHsBasisVec_eq_zero {i j : TensorEigenIdx (I := I) (M := M) g r s}
    (hij : i ≠ j) :
    (inner ℝ (tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ i)
      (tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ j) : ℝ) = 0 := by
  classical
  rw [TensorHs.inner_def]
  have hterm : (fun k => tensorSobolevWeight (I := I) (M := M) k σ *
        ((tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ i).coeff k *
          (tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ j).coeff k))
      = fun _ => (0 : ℝ) := by
    funext k
    rw [tensorHsBasisVec_coeff, tensorHsBasisVec_coeff]
    by_cases hki : k = i
    · rw [ite_eq_left hki, ite_eq_right (by rw [hki]; exact hij), mul_zero, mul_zero]
    · rw [ite_eq_right hki, zero_mul, mul_zero]
  rw [hterm, tsum_zero]

omit [NeZero (Module.finrank ℝ E)] in
theorem inner_singleModeTimeL2_eq_zero
    {i j : TensorEigenIdx (I := I) (M := M) g r s} (hij : i ≠ j)
    (gf hf : timeL2 ℝ T) :
    (inner ℝ (singleModeTimeL2 (I := I) (M := M) (σ := σ) i gf)
      (singleModeTimeL2 (I := I) (M := M) (σ := σ) j hf) : ℝ) = 0 := by
  rw [TimeSobolev.inner_def]
  rw [show (∫ t in Set.Icc (0 : ℝ) T,
        inner ℝ (singleModeTimeL2 (I := I) (M := M) (σ := σ) i gf t)
          (singleModeTimeL2 (I := I) (M := M) (σ := σ) j hf t))
      = ∫ t in Set.Icc (0 : ℝ) T, (0 : ℝ) from ?_, integral_zero]
  refine integral_congr_ae ?_
  filter_upwards [singleModeTimeL2_coeFn (I := I) (M := M)
      (σ := σ) i gf,
    singleModeTimeL2_coeFn (I := I) (M := M)
      (σ := σ) j hf] with t hit hjt
  rw [hit, hjt, inner_smul_left, inner_smul_right,
    inner_tensorHsBasisVec_eq_zero (I := I) (M := M) hij, mul_zero, mul_zero]

def singleModeScaledCLM {σ : ℝ}
    {T : ℝ} (i : TensorEigenIdx (I := I) (M := M) g r s) :
    timeL2 ℝ T →L[ℝ]
      timeL2 (TensorHs (I := I) (M := M) g r s σ) T :=
  (Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ))⁻¹ •
    singleModeTimeL2 (I := I) (M := M) (σ := σ) (T := T) i

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem singleModeScaledCLM_apply
    (i : TensorEigenIdx (I := I) (M := M) g r s) (gf : timeL2 ℝ T) :
    singleModeScaledCLM (I := I) (M := M) (g := g) (r := r) (s := s) (σ := σ) i gf =
      (Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ))⁻¹ •
        singleModeTimeL2 (I := I) (M := M) (σ := σ) i gf := by
  rw [singleModeScaledCLM, smul_apply]

def singleModeIsometry {σ : ℝ}
    {T : ℝ} (i : TensorEigenIdx (I := I) (M := M) g r s) :
    timeL2 ℝ T →ₗᵢ[ℝ]
      timeL2 (TensorHs (I := I) (M := M) g r s σ) T :=
  { (singleModeScaledCLM (I := I) (M := M) (g := g) (r := r) (s := s) (σ := σ) i).toLinearMap with
    norm_map' := fun gf => by
      have hsqrt_pos : 0 < Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ) :=
        Real.sqrt_pos.mpr (tensorSobolevWeight_pos (I := I) (M := M) i σ)
      have hval : ((singleModeScaledCLM (I := I) (M := M) (g := g) (r := r) (s := s)
            (σ := σ) i).toLinearMap gf) =
            (Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ))⁻¹ •
              singleModeTimeL2 (I := I) (M := M) (σ := σ) i gf :=
        singleModeScaledCLM_apply (I := I) (M := M) i gf
      rw [hval, norm_smul, norm_singleModeTimeL2 (I := I) (M := M) i, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hsqrt_pos), ← mul_assoc,
        inv_mul_cancel₀ (ne_of_gt hsqrt_pos), one_mul] }

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem singleModeIsometry_apply
    (i : TensorEigenIdx (I := I) (M := M) g r s) (gf : timeL2 ℝ T) :
    singleModeIsometry (I := I) (M := M) (g := g) (r := r) (s := s) (σ := σ) i gf =
      (Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ))⁻¹ •
        singleModeTimeL2 (I := I) (M := M) (σ := σ) i gf :=
  singleModeScaledCLM_apply (I := I) (M := M) i gf

omit [NeZero (Module.finrank ℝ E)] in
theorem orthogonalFamily_singleModeIsometry {σ : ℝ} {T : ℝ} :
    OrthogonalFamily ℝ (fun _ : TensorEigenIdx (I := I) (M := M) g r s => timeL2 ℝ T)
      (fun i => singleModeIsometry (I := I) (M := M) (g := g) (r := r) (s := s)
        (σ := σ) (T := T) i) := by
  intro i j hij gf hf
  rw [singleModeIsometry_apply, singleModeIsometry_apply, inner_smul_left,
    inner_smul_right, inner_singleModeTimeL2_eq_zero (I := I) (M := M) hij,
    mul_zero, mul_zero]

omit [NeZero (Module.finrank ℝ E)] in
theorem singleModeTimeL2_eq_isometry (i : TensorEigenIdx (I := I) (M := M) g r s)
    (gf : timeL2 ℝ T) :
    singleModeTimeL2 (I := I) (M := M) (σ := σ) i gf =
      singleModeIsometry (I := I) (M := M) (g := g) (r := r) (s := s) (σ := σ) i
        ((Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ)) • gf) := by
  have hsqrt_pos : 0 < Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ) :=
    Real.sqrt_pos.mpr (tensorSobolevWeight_pos (I := I) (M := M) i σ)
  rw [singleModeIsometry_apply, map_smul, smul_smul,
    inv_mul_cancel₀ (ne_of_gt hsqrt_pos), one_smul]

omit [NeZero (Module.finrank ℝ E)] in
theorem summable_singleModeTimeL2
    (gFam : TensorEigenIdx (I := I) (M := M) g r s → timeL2 ℝ T)
    (hsum : Summable (fun i => tensorSobolevWeight (I := I) (M := M) i σ *
      ‖gFam i‖ ^ 2)) :
    Summable (fun i => singleModeTimeL2 (I := I) (M := M) (σ := σ) i
      (gFam i)) := by
  have hrw : (fun i => singleModeTimeL2 (I := I) (M := M) (σ := σ) i
        (gFam i))
      = fun i => singleModeIsometry (I := I) (M := M) (g := g) (r := r) (s := s)
          (σ := σ) i
          ((Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ)) • gFam i) := by
    funext i
    exact singleModeTimeL2_eq_isometry (I := I) (M := M) i (gFam i)
  rw [hrw]
  rw [(orthogonalFamily_singleModeIsometry (I := I) (M := M)
    (g := g) (r := r) (s := s) (σ := σ) (T := T)).summable_iff_norm_sq_summable]
  refine hsum.congr (fun i => ?_)
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (tensorSobolevWeight_nonneg (I := I) (M := M) i σ)]

def timeL2OfModes
    (gFam : TensorEigenIdx (I := I) (M := M) g r s → timeL2 ℝ T) :
    timeL2 (TensorHs (I := I) (M := M) g r s σ) T :=
  ∑' i, singleModeTimeL2 (I := I) (M := M) (σ := σ) i (gFam i)

omit [NeZero (Module.finrank ℝ E)] in
theorem timeL2OfModes_timeModeCoeff
    (gFam : TensorEigenIdx (I := I) (M := M) g r s → timeL2 ℝ T)
    (hsum : Summable (fun i => tensorSobolevWeight (I := I) (M := M) i σ *
      ‖gFam i‖ ^ 2))
    (j : TensorEigenIdx (I := I) (M := M) g r s) :
    timeModeCoeff (I := I) (M := M)
        (timeL2OfModes (I := I) (M := M) (σ := σ) gFam) j =
      gFam j := by
  classical
  have hsumm := summable_singleModeTimeL2 (I := I) (M := M) gFam hsum
  have hcomm : timeModeCoeff (I := I) (M := M)
        (timeL2OfModes (I := I) (M := M) (σ := σ) gFam) j =
      ∑' i, timeModeCoeff (I := I) (M := M)
        (singleModeTimeL2 (I := I) (M := M) (σ := σ) i (gFam i)) j := by
    rw [timeL2OfModes]
    exact ContinuousLinearMap.map_tsum
      ((tensorHsCoeffL (I := I) (M := M) j).compLpL 2 (timeMeasure T))
      hsumm
  rw [hcomm]
  have hterm : (fun i => timeModeCoeff (I := I) (M := M)
        (singleModeTimeL2 (I := I) (M := M) (σ := σ) i (gFam i)) j)
      = fun i => if i = j then gFam i else 0 := by
    funext i
    rw [timeModeCoeff_singleModeTimeL2 (I := I) (M := M) i j (gFam i)]
    by_cases hij : i = j
    · rw [ite_eq_left hij, ite_eq_left (by rw [hij])]
    · rw [ite_eq_right hij, ite_eq_right (fun h => hij h.symm)]
  rw [hterm, tsum_ite_eq j gFam]

end MaximalRegularity
end Parabolic
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/MaximalRegularity/Spectral/Synthesis.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/MaximalRegularity/PerMode/L2.lean ======
section


noncomputable section

open Set MeasureTheory Filter intervalIntegral
open scoped Topology ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace MaximalRegularity

open TimeSobolev

section Integrability

variable {T : ℝ}

theorem integrableOn_bdd_mul_timeL2 {k : ℝ → ℝ} (hk : Continuous k)
    (f : timeL2 ℝ T) :
    IntegrableOn (fun s => k s * f s) (Set.Icc (0 : ℝ) T) volume := by
  rcases le_or_gt 0 T with hT | hT
  · obtain ⟨s₀, _, hs₀max⟩ :=
      isCompact_Icc.exists_isMaxOn (s := Set.Icc (0 : ℝ) T)
        ⟨0, ⟨le_refl 0, hT⟩⟩ hk.norm.continuousOn
    have hfint : Integrable (fun s => f s) (timeMeasure T) := TimeSobolev.integrable f
    have hbound : ∀ᵐ s ∂(timeMeasure T), ‖k s‖ ≤ ‖k s₀‖ := by
      unfold timeMeasure
      refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun s hs => ?_)
      exact hs₀max hs
    exact hfint.bdd_mul hk.aestronglyMeasurable hbound
  · rw [Icc_eq_empty (by linarith)]
    exact integrableOn_empty

theorem intervalIntegrable_exp_mul_timeL2 (lam : ℝ) (f : timeL2 ℝ T) (hT : 0 ≤ T) :
    IntervalIntegrable (fun s => Real.exp (lam * s) * f s) volume 0 T := by
  refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hT]
  exact integrableOn_bdd_mul_timeL2 (by fun_prop) f

theorem intervalIntegrable_kernel_mul_timeL2 (lam t : ℝ) (f : timeL2 ℝ T)
    (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) T) (hb : b ∈ Set.Icc (0 : ℝ) T) :
    IntervalIntegrable (fun s => Real.exp (-(lam * (t - s))) * f s) volume a b := by
  refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
  have hsub : Set.uIcc a b ⊆ Set.Icc (0 : ℝ) T := Set.uIcc_subset_Icc ha hb
  exact (integrableOn_bdd_mul_timeL2 (k := fun s => Real.exp (-(lam * (t - s))))
    (by fun_prop) f).mono_set hsub

theorem continuousOn_exp_primitive_timeL2 (lam : ℝ) (f : timeL2 ℝ T) (hT : 0 ≤ T) :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * f s)
      (Set.Icc (0 : ℝ) T) := by
  have h := continuousOn_primitive_interval (a := (0 : ℝ)) (b := T)
    (f := fun s => Real.exp (lam * s) * f s) (μ := volume)
    (by rw [Set.uIcc_of_le hT]; exact integrableOn_bdd_mul_timeL2 (by fun_prop) f)
  rwa [Set.uIcc_of_le hT] at h

end Integrability

section Factoring

variable {T : ℝ}

theorem perModeConvolution_timeL2_factor (lam : ℝ) (f : timeL2 ℝ T) (t : ℝ) :
    perModeConvolution lam (fun s => f s) t
      = Real.exp (-(lam * t)) * ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * f s := by
  rw [perModeConvolution, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun s _ => ?_)
  rw [show Real.exp (-(lam * (t - s))) = Real.exp (-(lam * t)) * Real.exp (lam * s) from by
        rw [← Real.exp_add]; ring_nf, mul_assoc]

theorem continuousOn_perModeConvolution_timeL2 (lam : ℝ) (f : timeL2 ℝ T) (hT : 0 ≤ T) :
    ContinuousOn (perModeConvolution lam (fun s => f s)) (Set.Icc (0 : ℝ) T) := by
  have hfun : perModeConvolution lam (fun s => f s)
      = fun t => Real.exp (-(lam * t)) * ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * f s := by
    funext t; exact perModeConvolution_timeL2_factor lam f t
  rw [hfun]
  exact (Continuous.continuousOn (by fun_prop)).mul
    (continuousOn_exp_primitive_timeL2 lam f hT)

end Factoring

section LiftedConvergence

variable {T : ℝ}

def perModeConvolutionL2Fun (lam : ℝ) {T : ℝ} (hT : 0 ≤ T) (f : timeL2 ℝ T) :
    timeL2 ℝ T :=
  TimeSobolev.ofContinuousOn (continuousOn_perModeConvolution_timeL2 lam f hT)

theorem perModeConvolutionL2Fun_coeFn (lam : ℝ) (hT : 0 ≤ T) (f : timeL2 ℝ T) :
    perModeConvolutionL2Fun lam hT f =ᵐ[timeMeasure T] perModeConvolution lam (fun s => f s) :=
  TimeSobolev.coeFn_ofContinuousOn _

theorem perModeConvolution_timeL2_congr (lam : ℝ) {f₁ f₂ : ℝ → ℝ}
    (h : f₁ =ᵐ[volume.restrict (Set.Icc (0 : ℝ) T)] f₂)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    perModeConvolution lam f₁ t = perModeConvolution lam f₂ t := by
  refine intervalIntegral.integral_congr_ae ?_
  have himp : ∀ᵐ x ∂volume, x ∈ Set.Icc (0 : ℝ) T → f₁ x = f₂ x :=
    (ae_restrict_iff' measurableSet_Icc).1 h
  filter_upwards [himp] with x hx
  intro hxI
  have hxIcc : x ∈ Set.Icc (0 : ℝ) T := by
    rw [Set.uIoc, min_eq_left ht.1, max_eq_right ht.1] at hxI
    exact ⟨le_of_lt hxI.1, le_trans hxI.2 ht.2⟩
  rw [hx hxIcc]

theorem perModeConvolutionL2Fun_ofContinuousOn (lam : ℝ) (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) T)) :
    perModeConvolutionL2Fun lam hT (TimeSobolev.ofContinuousOn hf)
      =ᵐ[timeMeasure T] perModeConvolution lam f := by
  refine (perModeConvolutionL2Fun_coeFn lam hT (TimeSobolev.ofContinuousOn hf)).trans ?_
  have hrep : ((TimeSobolev.ofContinuousOn hf : timeL2 ℝ T) : ℝ → ℝ)
      =ᵐ[timeMeasure T] f := TimeSobolev.coeFn_ofContinuousOn hf
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact perModeConvolution_timeL2_congr lam hrep ht

theorem perModeConvolutionL2Fun_add (lam : ℝ) (hT : 0 ≤ T) (f₁ f₂ : timeL2 ℝ T) :
    perModeConvolutionL2Fun lam hT (f₁ + f₂)
      = perModeConvolutionL2Fun lam hT f₁ + perModeConvolutionL2Fun lam hT f₂ := by
  refine Lp.ext ?_
  have h12 := perModeConvolutionL2Fun_coeFn lam hT (f₁ + f₂)
  have h1 := perModeConvolutionL2Fun_coeFn lam hT f₁
  have h2 := perModeConvolutionL2Fun_coeFn lam hT f₂
  have hadd := Lp.coeFn_add (perModeConvolutionL2Fun lam hT f₁) (perModeConvolutionL2Fun lam hT f₂)
  have hfadd := Lp.coeFn_add f₁ f₂
  filter_upwards [h12, h1, h2, hadd, hfadd, ae_restrict_mem measurableSet_Icc]
    with t ht1 ht2 ht3 htadd htfadd htmem
  rw [ht1, htadd, Pi.add_apply, ht2, ht3]
  have hcongr : perModeConvolution lam (fun s => (f₁ + f₂) s) t
      = perModeConvolution lam (fun s => f₁ s + f₂ s) t :=
    perModeConvolution_timeL2_congr lam
      (h := by filter_upwards [hfadd] with r hr using hr) htmem
  rw [hcongr]
  unfold perModeConvolution
  rw [← intervalIntegral.integral_add
        (intervalIntegrable_kernel_mul_timeL2 lam t f₁ 0 t
          ⟨le_rfl, le_trans htmem.1 htmem.2⟩ htmem)
        (intervalIntegrable_kernel_mul_timeL2 lam t f₂ 0 t
          ⟨le_rfl, le_trans htmem.1 htmem.2⟩ htmem)]
  refine intervalIntegral.integral_congr (fun s _ => ?_)
  ring

theorem perModeConvolutionL2Fun_smul (lam : ℝ) (hT : 0 ≤ T) (c : ℝ) (f : timeL2 ℝ T) :
    perModeConvolutionL2Fun lam hT (c • f) = c • perModeConvolutionL2Fun lam hT f := by
  refine Lp.ext ?_
  have hcf := perModeConvolutionL2Fun_coeFn lam hT (c • f)
  have hf := perModeConvolutionL2Fun_coeFn lam hT f
  have hsmul := Lp.coeFn_smul c (perModeConvolutionL2Fun lam hT f)
  have hfsmul := Lp.coeFn_smul c f
  filter_upwards [hcf, hf, hsmul, hfsmul, ae_restrict_mem measurableSet_Icc]
    with t htcf htf htsmul htfsmul htmem
  rw [htcf, htsmul, Pi.smul_apply, htf, smul_eq_mul]
  have hcongr : perModeConvolution lam (fun s => (c • f) s) t
      = perModeConvolution lam (fun s => c * f s) t :=
    perModeConvolution_timeL2_congr lam
      (by filter_upwards [hfsmul] with r hr using by rw [hr]; rfl) htmem
  rw [hcongr]
  unfold perModeConvolution
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun s _ => ?_)
  ring

theorem abs_perModeConvolution_timeL2_le (lam : ℝ) (hlam : 0 ≤ lam) (f : timeL2 ℝ T)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    |perModeConvolution lam (fun s => f s) t| ≤ Real.sqrt T * ‖f‖ := by
  obtain ⟨ht0, htT⟩ := ht
  have hkernel_le : ∀ s ∈ Set.Ioc (0 : ℝ) t,
      ‖Real.exp (-(lam * (t - s))) * f s‖ ≤ ‖f s‖ := by
    intro s hs
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-(lam * (t - s))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hs.1, hs.2])
    nlinarith [norm_nonneg (f s), hexp]
  have hint_kernel : IntegrableOn (fun s => Real.exp (-(lam * (t - s))) * f s)
      (Set.Ioc (0 : ℝ) t) volume := by
    have hsub : Set.Ioc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
      Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl htT)
    exact (integrableOn_bdd_mul_timeL2 (k := fun s => Real.exp (-(lam * (t - s))))
      (by fun_prop) f).mono_set hsub
  have hint_f : IntegrableOn (fun s => f s) (Set.Ioc (0 : ℝ) t) volume :=
    (TimeSobolev.integrableOn f).mono_set
      (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl htT))
  have hconv_le : |perModeConvolution lam (fun s => f s) t|
      ≤ ∫ s in Set.Ioc (0 : ℝ) t, ‖f s‖ := by
    rw [perModeConvolution, intervalIntegral.integral_of_le ht0, ← Real.norm_eq_abs]
    refine le_trans (norm_integral_le_integral_norm _) ?_
    refine setIntegral_mono_on hint_kernel.norm hint_f.norm measurableSet_Ioc ?_
    intro s hs
    exact hkernel_le s hs
  have hmono : (∫ s in Set.Ioc (0 : ℝ) t, ‖f s‖)
      ≤ ∫ s in Set.Icc (0 : ℝ) T, ‖f s‖ := by
    have hintT : IntegrableOn (fun s => ‖f s‖) (Set.Icc (0 : ℝ) T) volume :=
      (TimeSobolev.integrableOn f).norm
    refine setIntegral_mono_set hintT (Eventually.of_forall fun s => norm_nonneg _) ?_
    exact LE.le.eventuallySubset
      (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl htT))
  calc |perModeConvolution lam (fun s => f s) t|
      ≤ ∫ s in Set.Ioc (0 : ℝ) t, ‖f s‖ := hconv_le
    _ ≤ ∫ s in Set.Icc (0 : ℝ) T, ‖f s‖ := hmono
    _ ≤ Real.sqrt T * ‖f‖ := TimeSobolev.integral_norm_le f

theorem norm_perModeConvolutionL2Fun_le (lam : ℝ) (hlam : 0 ≤ lam) (hT : 0 ≤ T)
    (f : timeL2 ℝ T) :
    ‖perModeConvolutionL2Fun lam hT f‖ ≤ T * ‖f‖ := by
  have hbound : ‖perModeConvolutionL2Fun lam hT f‖ ≤ Real.sqrt T * (Real.sqrt T * ‖f‖) := by
    rw [perModeConvolutionL2Fun]
    refine TimeSobolev.norm_ofContinuousOn_le_of_bound _ (fun t ht => ?_)
    rw [Real.norm_eq_abs]
    exact abs_perModeConvolution_timeL2_le lam hlam f ht
  rwa [← mul_assoc, Real.mul_self_sqrt hT] at hbound

def perModeConvolutionL2 (lam : ℝ) (hlam : 0 ≤ lam) {T : ℝ} (hT : 0 ≤ T) :
    timeL2 ℝ T →L[ℝ] timeL2 ℝ T :=
  LinearMap.mkContinuous
    { toFun := perModeConvolutionL2Fun lam hT
      map_add' := perModeConvolutionL2Fun_add lam hT
      map_smul' := fun c f => perModeConvolutionL2Fun_smul lam hT c f }
    T
    (fun f => norm_perModeConvolutionL2Fun_le lam hlam hT f)

@[simp] theorem perModeConvolutionL2_apply (lam : ℝ) (hlam : 0 ≤ lam) (hT : 0 ≤ T)
    (f : timeL2 ℝ T) :
    perModeConvolutionL2 lam hlam hT f = perModeConvolutionL2Fun lam hT f := rfl

theorem perModeConvolutionL2_coeFn (lam : ℝ) (hlam : 0 ≤ lam) (hT : 0 ≤ T) (f : timeL2 ℝ T) :
    perModeConvolutionL2 lam hlam hT f =ᵐ[timeMeasure T] perModeConvolution lam (fun s => f s) :=
  perModeConvolutionL2Fun_coeFn lam hT f

end LiftedConvergence

section DensityExtension

variable {T : ℝ}

theorem norm_perModeConvolutionL2_sq_eq (lam : ℝ) (hlam : 0 ≤ lam) (hT : 0 ≤ T)
    (f : timeL2 ℝ T) :
    ‖perModeConvolutionL2 lam hlam hT f‖ ^ 2 =
      ∫ t in Set.Icc (0 : ℝ) T, (perModeConvolution lam (fun s => f s) t) ^ 2 := by
  rw [TimeSobolev.norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [perModeConvolutionL2_coeFn lam hlam hT f] with t ht
  rw [ht, Real.norm_eq_abs, sq_abs]

theorem perModeConvolution_boundedContinuous_eq (lam : ℝ)
    (F : BoundedContinuousFunction ℝ ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    perModeConvolution lam (fun s => (BoundedContinuousFunction.toLp 2 (timeMeasure T) ℝ F) s) t
      = perModeConvolution lam F t := by
  refine perModeConvolution_timeL2_congr lam ?_ ht
  exact BoundedContinuousFunction.coeFn_toLp 2 (timeMeasure T) ℝ F

theorem norm_boundedContinuous_toLp_sq_eq (F : BoundedContinuousFunction ℝ ℝ) :
    ‖BoundedContinuousFunction.toLp 2 (timeMeasure T) ℝ F‖ ^ 2 =
      ∫ t in Set.Icc (0 : ℝ) T, (F t) ^ 2 := by
  rw [TimeSobolev.norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 (timeMeasure T) ℝ F] with t ht
  rw [ht, Real.norm_eq_abs, sq_abs]

theorem timeL2_le_of_boundedContinuous {T : ℝ} {φ ψ : timeL2 ℝ T → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ)
    (hbc : ∀ F : BoundedContinuousFunction ℝ ℝ,
      φ (BoundedContinuousFunction.toLp 2 (timeMeasure T) ℝ F) ≤
        ψ (BoundedContinuousFunction.toLp 2 (timeMeasure T) ℝ F))
    (f : timeL2 ℝ T) :
    φ f ≤ ψ f := by
  set C : Set (timeL2 ℝ T) := {g | φ g ≤ ψ g} with hC_def
  have hC_closed : IsClosed C := isClosed_le hφ hψ
  have hrange : Set.range (BoundedContinuousFunction.toLp 2 (timeMeasure T) ℝ) ⊆ C := by
    rintro g ⟨F, rfl⟩
    exact hbc F
  have hdense :
      Dense (Set.range (BoundedContinuousFunction.toLp 2 (timeMeasure T) ℝ)) :=
    BoundedContinuousFunction.toLp_denseRange ℝ (timeMeasure T) ℝ (by norm_num)
  have huniv : C = Set.univ := by
    refine Set.eq_univ_of_univ_subset ?_
    rw [← hdense.closure_eq]
    exact (hC_closed.closure_subset_iff).mpr hrange
  have : f ∈ C := by rw [huniv]; exact Set.mem_univ f
  exact this

private theorem integral_zero_to_T_eq_Icc {T : ℝ} (hT : 0 ≤ T) (h : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..T, h t) = ∫ t in Set.Icc (0 : ℝ) T, h t := by
  rw [intervalIntegral.integral_of_le hT, ← MeasureTheory.integral_Icc_eq_integral_Ioc]

theorem perModeConvolutionL2_sq_le (lam : ℝ) (hlam : 0 ≤ lam) (hT : 0 ≤ T)
    (f : timeL2 ℝ T) :
    ‖(lam : ℝ) • perModeConvolutionL2 lam hlam hT f‖ ≤ ‖f‖ := by
  refine timeL2_le_of_boundedContinuous
    (φ := fun f => ‖(lam : ℝ) • perModeConvolutionL2 lam hlam hT f‖)
    (ψ := fun f => ‖f‖) (by fun_prop) (by fun_prop) (fun F => ?_) f
  set Ffun : timeL2 ℝ T := BoundedContinuousFunction.toLp 2 (timeMeasure T) ℝ F
  have hsq : ‖(lam : ℝ) • perModeConvolutionL2 lam hlam hT Ffun‖ ^ 2 ≤ ‖Ffun‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      norm_perModeConvolutionL2_sq_eq lam hlam hT Ffun]
    have hcongr : ∫ t in Set.Icc (0 : ℝ) T,
          (perModeConvolution lam (fun s => Ffun s) t) ^ 2
        = ∫ t in Set.Icc (0 : ℝ) T, (perModeConvolution lam (fun s => F s) t) ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
      rw [perModeConvolution_boundedContinuous_eq lam F ht]
    rw [hcongr]
    have hbase := perModeConvolution_sq_integral_le lam hlam F.continuous hT
    have hlhs : ∫ t in (0 : ℝ)..T, (lam * perModeConvolution lam (fun s => F s) t) ^ 2
        = ∫ t in Set.Icc (0 : ℝ) T, (lam * perModeConvolution lam (fun s => F s) t) ^ 2 :=
      integral_zero_to_T_eq_Icc hT _
    have hrhs : (∫ t in (0 : ℝ)..T, (fun s => F s) t ^ 2)
        = ∫ t in Set.Icc (0 : ℝ) T, (F t) ^ 2 :=
      integral_zero_to_T_eq_Icc hT _
    rw [hlhs, hrhs] at hbase
    have hpull : lam ^ 2 * ∫ t in Set.Icc (0 : ℝ) T,
          (perModeConvolution lam (fun s => F s) t) ^ 2
        = ∫ t in Set.Icc (0 : ℝ) T, (lam * perModeConvolution lam (fun s => F s) t) ^ 2 := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc (fun t _ => ?_)
      ring
    rw [hpull, norm_boundedContinuous_toLp_sq_eq F]
    exact hbase
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h

def perModeConvolutionDerivL2 (lam : ℝ) (hlam : 0 ≤ lam) {T : ℝ} (hT : 0 ≤ T) :
    timeL2 ℝ T →L[ℝ] timeL2 ℝ T :=
  ContinuousLinearMap.id ℝ (timeL2 ℝ T) - (lam : ℝ) • perModeConvolutionL2 lam hlam hT

@[simp] theorem perModeConvolutionDerivL2_apply (lam : ℝ) (hlam : 0 ≤ lam) (hT : 0 ≤ T)
    (f : timeL2 ℝ T) :
    perModeConvolutionDerivL2 lam hlam hT f = f - (lam : ℝ) • perModeConvolutionL2 lam hlam hT f := rfl

theorem perModeConvolutionDerivL2_coeFn (lam : ℝ) (hlam : 0 ≤ lam) (hT : 0 ≤ T)
    (f : timeL2 ℝ T) :
    perModeConvolutionDerivL2 lam hlam hT f =ᵐ[timeMeasure T]
      fun t => f t - lam * perModeConvolution lam (fun s => f s) t := by
  rw [perModeConvolutionDerivL2_apply]
  have hsub := Lp.coeFn_sub f ((lam : ℝ) • perModeConvolutionL2 lam hlam hT f)
  have hsmul := Lp.coeFn_smul (lam : ℝ) (perModeConvolutionL2 lam hlam hT f)
  have hconv := perModeConvolutionL2_coeFn lam hlam hT f
  filter_upwards [hsub, hsmul, hconv] with t ht1 ht2 ht3
  rw [ht1, Pi.sub_apply, ht2, Pi.smul_apply, ht3, smul_eq_mul]

theorem perModeConvolutionDerivL2_sq_le (lam : ℝ) (hlam : 0 ≤ lam) (hT : 0 ≤ T)
    (f : timeL2 ℝ T) :
    ‖perModeConvolutionDerivL2 lam hlam hT f‖ ≤ 2 * ‖f‖ := by
  refine timeL2_le_of_boundedContinuous
    (φ := fun f => ‖perModeConvolutionDerivL2 lam hlam hT f‖)
    (ψ := fun f => 2 * ‖f‖) (by fun_prop) (by fun_prop) (fun F => ?_) f
  set Ffun : timeL2 ℝ T := BoundedContinuousFunction.toLp 2 (timeMeasure T) ℝ F
  have hsq : ‖perModeConvolutionDerivL2 lam hlam hT Ffun‖ ^ 2 ≤ (2 * ‖Ffun‖) ^ 2 := by
    have hnormsq : ‖perModeConvolutionDerivL2 lam hlam hT Ffun‖ ^ 2
        = ∫ t in Set.Icc (0 : ℝ) T,
            (F t - lam * perModeConvolution lam (fun s => F s) t) ^ 2 := by
      rw [TimeSobolev.norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [perModeConvolutionDerivL2_coeFn lam hlam hT Ffun,
        BoundedContinuousFunction.coeFn_toLp 2 (timeMeasure T) ℝ F,
        ae_restrict_mem measurableSet_Icc] with t ht htF htmem
      rw [ht, Real.norm_eq_abs, sq_abs, htF,
        perModeConvolution_boundedContinuous_eq lam F htmem]
    rw [hnormsq]
    have hbase := perModeConvolution_deriv_sq_integral_le lam hlam F.continuous hT
    have hlhs : ∫ t in (0 : ℝ)..T, (F t - lam * perModeConvolution lam (fun s => F s) t) ^ 2
        = ∫ t in Set.Icc (0 : ℝ) T,
            (F t - lam * perModeConvolution lam (fun s => F s) t) ^ 2 :=
      integral_zero_to_T_eq_Icc hT _
    have hrhs : (∫ t in (0 : ℝ)..T, F t ^ 2)
        = ∫ t in Set.Icc (0 : ℝ) T, F t ^ 2 :=
      integral_zero_to_T_eq_Icc hT _
    rw [hlhs, hrhs] at hbase
    calc ∫ t in Set.Icc (0 : ℝ) T,
          (F t - lam * perModeConvolution lam (fun s => F s) t) ^ 2
        ≤ 4 * ∫ t in Set.Icc (0 : ℝ) T, F t ^ 2 := hbase
      _ = (2 * ‖Ffun‖) ^ 2 := by
          rw [show (2 * ‖Ffun‖) ^ 2 = 4 * ‖Ffun‖ ^ 2 from by ring,
            norm_boundedContinuous_toLp_sq_eq F]
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (by norm_num) (norm_nonneg _))] at h

end DensityExtension

section FTC

variable {T : ℝ}

open TimeSobolev.timeH1

theorem continuous_timeH1_mk_zero :
    Continuous (fun v : timeL2 ℝ T => TimeSobolev.timeH1.mk (0 : ℝ) v) := by
  have heq : (fun v : timeL2 ℝ T => TimeSobolev.timeH1.mk (0 : ℝ) v)
      = fun v => (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (timeL2 ℝ T)).symm
          (0, v) := by
    funext v; rfl
  rw [heq]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (timeL2 ℝ T)).symm.continuous.comp
    (continuous_const.prodMk continuous_id)

theorem continuous_toFunL2_mk_zero_deriv (lam : ℝ) (hlam : 0 ≤ lam) (hT : 0 ≤ T) :
    Continuous (fun f : timeL2 ℝ T => TimeSobolev.timeH1.toFunL2
      (TimeSobolev.timeH1.mk (0 : ℝ) (perModeConvolutionDerivL2 lam hlam hT f))) := by
  have hcomp : (fun f : timeL2 ℝ T => TimeSobolev.timeH1.toFunL2
        (TimeSobolev.timeH1.mk (0 : ℝ) (perModeConvolutionDerivL2 lam hlam hT f)))
      = (fun u => TimeSobolev.timeH1.toTimeL2 ℝ T u) ∘
          (fun v => TimeSobolev.timeH1.mk (0 : ℝ) v) ∘
          (fun f => perModeConvolutionDerivL2 lam hlam hT f) := by
    funext f; rw [Function.comp_apply, Function.comp_apply,
      TimeSobolev.timeH1.toTimeL2_apply]
  rw [hcomp]
  exact (TimeSobolev.timeH1.toTimeL2 ℝ T).continuous.comp
    (continuous_timeH1_mk_zero.comp (perModeConvolutionDerivL2 lam hlam hT).continuous)

theorem perModeConvolution_eq_integral_deriv (lam : ℝ) (F : BoundedContinuousFunction ℝ ℝ)
    (t : ℝ) :
    perModeConvolution lam (fun s => F s) t
      = ∫ s in (0 : ℝ)..t, (F s - lam * perModeConvolution lam (fun s => F s) s) := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (perModeConvolution lam (fun s => F s))
        (F s - lam * perModeConvolution lam (fun s => F s) s) s :=
    fun s _ => perModeConvolution_hasDerivAt lam F.continuous s
  have hint : IntervalIntegrable
      (fun s => F s - lam * perModeConvolution lam (fun s => F s) s) volume 0 t :=
    (continuous_perModeConvolution_deriv lam F.continuous).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    perModeConvolution_zero_left, sub_zero]

theorem perModeConvolutionL2_eq_toFunL2_boundedContinuous (lam : ℝ) (hlam : 0 ≤ lam)
    (hT : 0 ≤ T) (F : BoundedContinuousFunction ℝ ℝ) :
    perModeConvolutionL2 lam hlam hT
        (BoundedContinuousFunction.toLp 2 (timeMeasure T) ℝ F) =
      TimeSobolev.timeH1.toFunL2 (TimeSobolev.timeH1.mk (0 : ℝ)
        (perModeConvolutionDerivL2 lam hlam hT
          (BoundedContinuousFunction.toLp 2 (timeMeasure T) ℝ F))) := by
  set Ffun : timeL2 ℝ T := BoundedContinuousFunction.toLp 2 (timeMeasure T) ℝ F
  refine Lp.ext ?_
  have hlhs := perModeConvolutionL2_coeFn lam hlam hT Ffun
  set v : timeL2 ℝ T := perModeConvolutionDerivL2 lam hlam hT Ffun with hv_def
  have hrhs : ⇑(TimeSobolev.timeH1.toFunL2 (TimeSobolev.timeH1.mk (0 : ℝ) v))
      =ᵐ[timeMeasure T] (TimeSobolev.timeH1.mk (0 : ℝ) v).toFun :=
    TimeSobolev.coeFn_ofContinuousOn _
  have hvcoe := perModeConvolutionDerivL2_coeFn lam hlam hT Ffun
  have hFcoe := BoundedContinuousFunction.coeFn_toLp 2 (timeMeasure T) ℝ F
  filter_upwards [hlhs, hrhs, ae_restrict_mem measurableSet_Icc]
    with t ht hrt htmem
  rw [ht, hrt, TimeSobolev.timeH1.toFun_apply, TimeSobolev.timeH1.initial_mk, zero_add]
  have hintcongr : (∫ s in (0 : ℝ)..t, (TimeSobolev.timeH1.mk (0 : ℝ) v).deriv s)
      = ∫ s in (0 : ℝ)..t, (F s - lam * perModeConvolution lam (fun r => F r) s) := by
    rw [TimeSobolev.timeH1.deriv_mk]
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ s ∂volume, s ∈ Set.Icc (0 : ℝ) T →
        (v s) = F s - lam * perModeConvolution lam (fun r => F r) s := by
      have h1 : ∀ᵐ s ∂volume, s ∈ Set.Icc (0 : ℝ) T →
          (v s) = Ffun s - lam * perModeConvolution lam (fun r => Ffun r) s :=
        (ae_restrict_iff' measurableSet_Icc).1 hvcoe
      have h2 : ∀ᵐ s ∂volume, s ∈ Set.Icc (0 : ℝ) T → Ffun s = F s :=
        (ae_restrict_iff' measurableSet_Icc).1 hFcoe
      filter_upwards [h1, h2] with s hs1 hs2 hsmem
      rw [hs1 hsmem, hs2 hsmem, perModeConvolution_boundedContinuous_eq lam F hsmem]
    filter_upwards [hae] with s hs hsI
    have hsmem : s ∈ Set.Icc (0 : ℝ) T := by
      rw [Set.uIoc, min_eq_left htmem.1, max_eq_right htmem.1] at hsI
      exact ⟨le_of_lt hsI.1, le_trans hsI.2 htmem.2⟩
    rw [hs hsmem]
  rw [hintcongr, ← perModeConvolution_eq_integral_deriv lam F t,
    perModeConvolution_boundedContinuous_eq lam F htmem]

theorem perModeConvolutionL2_eq_toFunL2 (lam : ℝ) (hlam : 0 ≤ lam) (hT : 0 ≤ T)
    (f : timeL2 ℝ T) :
    perModeConvolutionL2 lam hlam hT f =
      TimeSobolev.timeH1.toFunL2
        (TimeSobolev.timeH1.mk (0 : ℝ) (perModeConvolutionDerivL2 lam hlam hT f)) := by
  have hkey : ‖perModeConvolutionL2 lam hlam hT f -
      TimeSobolev.timeH1.toFunL2
        (TimeSobolev.timeH1.mk (0 : ℝ) (perModeConvolutionDerivL2 lam hlam hT f))‖ ≤ 0 := by
    refine timeL2_le_of_boundedContinuous
      (φ := fun f => ‖perModeConvolutionL2 lam hlam hT f -
        TimeSobolev.timeH1.toFunL2
          (TimeSobolev.timeH1.mk (0 : ℝ) (perModeConvolutionDerivL2 lam hlam hT f))‖)
      (ψ := fun _ => 0)
      (((perModeConvolutionL2 lam hlam hT).continuous.sub
        (continuous_toFunL2_mk_zero_deriv lam hlam hT)).norm)
      continuous_const (fun F => ?_) f
    simp only [perModeConvolutionL2_eq_toFunL2_boundedContinuous lam hlam hT F, sub_self,
      norm_zero, le_refl]
  have hzero : ‖perModeConvolutionL2 lam hlam hT f -
      TimeSobolev.timeH1.toFunL2
        (TimeSobolev.timeH1.mk (0 : ℝ) (perModeConvolutionDerivL2 lam hlam hT f))‖ = 0 :=
    le_antisymm hkey (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

end FTC

end MaximalRegularity
end Parabolic
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/MaximalRegularity/PerMode/L2.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/MaximalRegularity/Operator/Basic.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace MaximalRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M} {r s : ℕ}
variable {a : ℝ} {T : ℝ}

def solutionModeCoeff (hT : 0 ≤ T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) : timeL2 ℝ T :=
  perModeConvolutionL2 (TensorEigenIdx.lambda (I := I) (M := M) i)
    (tensor_lambda_nonneg (I := I) (M := M) i) hT
    (timeModeCoeff (I := I) (M := M) f i)

def derivModeCoeff (hT : 0 ≤ T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) : timeL2 ℝ T :=
  perModeConvolutionDerivL2 (TensorEigenIdx.lambda (I := I) (M := M) i)
    (tensor_lambda_nonneg (I := I) (M := M) i) hT
    (timeModeCoeff (I := I) (M := M) f i)

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_solutionModeCoeff_le (hT : 0 ≤ T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ‖solutionModeCoeff (I := I) (M := M) (a := a) hT f i‖ ≤
      T * ‖timeModeCoeff (I := I) (M := M) f i‖ := by
  rw [solutionModeCoeff, perModeConvolutionL2_apply]
  exact norm_perModeConvolutionL2Fun_le (TensorEigenIdx.lambda (I := I) (M := M) i)
    (tensor_lambda_nonneg (I := I) (M := M) i) hT _

omit [NeZero (Module.finrank ℝ E)] in
theorem lambda_mul_norm_solutionModeCoeff_le (hT : 0 ≤ T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    TensorEigenIdx.lambda (I := I) (M := M) i *
        ‖solutionModeCoeff (I := I) (M := M) (a := a) hT f i‖ ≤
      ‖timeModeCoeff (I := I) (M := M) f i‖ := by
  have hbase := perModeConvolutionL2_sq_le (TensorEigenIdx.lambda (I := I) (M := M) i)
    (tensor_lambda_nonneg (I := I) (M := M) i) hT
    (timeModeCoeff (I := I) (M := M) f i)
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (tensor_lambda_nonneg (I := I) (M := M) i)] at hbase
  exact hbase

omit [NeZero (Module.finrank ℝ E)] in
theorem one_add_lambda_mul_norm_solutionModeCoeff_le (hT : 0 ≤ T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    (1 + TensorEigenIdx.lambda (I := I) (M := M) i) *
        ‖solutionModeCoeff (I := I) (M := M) (a := a) hT f i‖ ≤
      (1 + T) * ‖timeModeCoeff (I := I) (M := M) f i‖ := by
  have h1 := norm_solutionModeCoeff_le (I := I) (M := M) (a := a) hT f i
  have h2 := lambda_mul_norm_solutionModeCoeff_le (I := I) (M := M) (a := a) hT f i
  have hexpand : (1 + TensorEigenIdx.lambda (I := I) (M := M) i) *
        ‖solutionModeCoeff (I := I) (M := M) (a := a) hT f i‖
      = ‖solutionModeCoeff (I := I) (M := M) (a := a) hT f i‖ +
        TensorEigenIdx.lambda (I := I) (M := M) i *
          ‖solutionModeCoeff (I := I) (M := M) (a := a) hT f i‖ := by ring
  rw [hexpand]
  calc ‖solutionModeCoeff (I := I) (M := M) (a := a) hT f i‖ +
        TensorEigenIdx.lambda (I := I) (M := M) i *
          ‖solutionModeCoeff (I := I) (M := M) (a := a) hT f i‖
      ≤ T * ‖timeModeCoeff (I := I) (M := M) f i‖ +
          ‖timeModeCoeff (I := I) (M := M) f i‖ := by gcongr
    _ = (1 + T) * ‖timeModeCoeff (I := I) (M := M) f i‖ := by ring

omit [NeZero (Module.finrank ℝ E)] in
theorem sqrt_lambda_mul_norm_solutionModeCoeff_le (hT : 0 ≤ T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    Real.sqrt (TensorEigenIdx.lambda (I := I) (M := M) i) *
        ‖solutionModeCoeff (I := I) (M := M) (a := a) hT f i‖ ≤
      Real.sqrt T * ‖timeModeCoeff (I := I) (M := M) f i‖ := by
  set lam := TensorEigenIdx.lambda (I := I) (M := M) i with hlam_def
  have hlam_nn : 0 ≤ lam := tensor_lambda_nonneg (I := I) (M := M) i
  set φ := ‖solutionModeCoeff (I := I) (M := M) (a := a) hT f i‖ with hφ_def
  set ff := ‖timeModeCoeff (I := I) (M := M) f i‖ with hff_def
  have hφ_nn : 0 ≤ φ := norm_nonneg _
  have hff_nn : 0 ≤ ff := norm_nonneg _
  have h1 : φ ≤ T * ff := norm_solutionModeCoeff_le (I := I) (M := M) (a := a) hT f i
  have h2 : lam * φ ≤ ff :=
    lambda_mul_norm_solutionModeCoeff_le (I := I) (M := M) (a := a) hT f i
  have hlhs_nn : 0 ≤ Real.sqrt lam * φ :=
    mul_nonneg (Real.sqrt_nonneg _) hφ_nn
  have hrhs_nn : 0 ≤ Real.sqrt T * ff :=
    mul_nonneg (Real.sqrt_nonneg _) hff_nn
  have hsqL : (Real.sqrt lam * φ) ^ 2 = lam * φ * φ := by
    rw [mul_pow, Real.sq_sqrt hlam_nn]; ring
  have hsqR : (Real.sqrt T * ff) ^ 2 = T * ff * ff := by
    rw [mul_pow, Real.sq_sqrt hT]; ring
  have hsq_le : (Real.sqrt lam * φ) ^ 2 ≤ (Real.sqrt T * ff) ^ 2 := by
    rw [hsqL, hsqR]
    calc lam * φ * φ ≤ ff * φ := mul_le_mul_of_nonneg_right h2 hφ_nn
      _ ≤ ff * (T * ff) := mul_le_mul_of_nonneg_left h1 hff_nn
      _ = T * ff * ff := by ring
  nlinarith [hsq_le, hlhs_nn, hrhs_nn]

omit [NeZero (Module.finrank ℝ E)] in
theorem one_add_lambda_sqrt_mul_norm_solutionModeCoeff_le (hT : 0 < T) (hT1 : T ≤ 1)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (1 / 2 : ℝ) *
        ‖solutionModeCoeff (I := I) (M := M) (a := a) hT.le f i‖ ≤
      2 * Real.sqrt T * ‖timeModeCoeff (I := I) (M := M) f i‖ := by
  set lam := TensorEigenIdx.lambda (I := I) (M := M) i with hlam_def
  have hlam_nn : 0 ≤ lam := tensor_lambda_nonneg (I := I) (M := M) i
  have hbase_nn : (0 : ℝ) ≤ 1 + lam := by linarith
  set φ := ‖solutionModeCoeff (I := I) (M := M) (a := a) hT.le f i‖ with hφ_def
  set ff := ‖timeModeCoeff (I := I) (M := M) f i‖ with hff_def
  have hφ_nn : 0 ≤ φ := norm_nonneg _
  have hff_nn : 0 ≤ ff := norm_nonneg _
  have hsqrt_le : (1 + lam) ^ (1 / 2 : ℝ) ≤ 1 + Real.sqrt lam := by
    have hrw : (1 + lam) ^ (1 / 2 : ℝ) = Real.sqrt (1 + lam) := by
      rw [Real.sqrt_eq_rpow]
    rw [hrw]
    have hsl_nn : 0 ≤ Real.sqrt lam := Real.sqrt_nonneg _
    have hrhs_nn : 0 ≤ 1 + Real.sqrt lam := by linarith
    have hsl_sq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam_nn
    rw [show (1 + Real.sqrt lam) = Real.sqrt ((1 + Real.sqrt lam) ^ 2) from
      (Real.sqrt_sq hrhs_nn).symm]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [hsl_nn, hsl_sq]
  have hconv : φ ≤ Real.sqrt T * ff := by
    have hTle : T ≤ Real.sqrt T := by
      have hsqrt_ge : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT.le
      have hsqrt_le_one : Real.sqrt T ≤ 1 :=
        Real.sqrt_le_one.mpr hT1
      nlinarith [Real.sqrt_nonneg T, hsqrt_ge, hsqrt_le_one]
    calc φ ≤ T * ff := norm_solutionModeCoeff_le (I := I) (M := M) (a := a) hT.le f i
      _ ≤ Real.sqrt T * ff := mul_le_mul_of_nonneg_right hTle hff_nn
  have hhalf : Real.sqrt lam * φ ≤ Real.sqrt T * ff :=
    sqrt_lambda_mul_norm_solutionModeCoeff_le (I := I) (M := M) (a := a) hT.le f i
  calc (1 + lam) ^ (1 / 2 : ℝ) * φ
      ≤ (1 + Real.sqrt lam) * φ := mul_le_mul_of_nonneg_right hsqrt_le hφ_nn
    _ = φ + Real.sqrt lam * φ := by ring
    _ ≤ Real.sqrt T * ff + Real.sqrt T * ff := by gcongr
    _ = 2 * Real.sqrt T * ff := by ring

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_derivModeCoeff_le (hT : 0 ≤ T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ‖derivModeCoeff (I := I) (M := M) (a := a) hT f i‖ ≤
      2 * ‖timeModeCoeff (I := I) (M := M) f i‖ :=
  perModeConvolutionDerivL2_sq_le (TensorEigenIdx.lambda (I := I) (M := M) i)
    (tensor_lambda_nonneg (I := I) (M := M) i) hT
    (timeModeCoeff (I := I) (M := M) f i)

omit [NeZero (Module.finrank ℝ E)] in
private theorem tensorSobolevWeight_add_two
    (i : TensorEigenIdx (I := I) (M := M) g r s) (σ : ℝ) :
    tensorSobolevWeight (I := I) (M := M) i (σ + 2) =
      tensorSobolevWeight (I := I) (M := M) i σ *
        (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ 2 := by
  have hbase_pos : (0 : ℝ) < 1 + TensorEigenIdx.lambda (I := I) (M := M) i :=
    lt_of_lt_of_le one_pos (one_le_one_add_lambda (I := I) (M := M) i)
  rw [tensorSobolevWeight, tensorSobolevWeight, Real.rpow_add hbase_pos,
    show ((2 : ℝ)) = ((2 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast]

omit [NeZero (Module.finrank ℝ E)] in
theorem weighted_solutionModeCoeff_le (hT : 0 ≤ T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    tensorSobolevWeight (I := I) (M := M) i (a + 2) *
        ‖solutionModeCoeff (I := I) (M := M) (a := a) hT f i‖ ^ 2 ≤
      (1 + T) ^ 2 * (tensorSobolevWeight (I := I) (M := M) i a *
        ‖timeModeCoeff (I := I) (M := M) f i‖ ^ 2) := by
  have hperMode := one_add_lambda_mul_norm_solutionModeCoeff_le (I := I) (M := M)
    (a := a) hT f i
  have hwa_nonneg : 0 ≤ tensorSobolevWeight (I := I) (M := M) i a :=
    tensorSobolevWeight_nonneg (I := I) (M := M) i a
  have hlam_nonneg : 0 ≤ 1 + TensorEigenIdx.lambda (I := I) (M := M) i := by
    have := tensor_lambda_nonneg (I := I) (M := M) i; linarith
  have hsol_nonneg : 0 ≤ ‖solutionModeCoeff (I := I) (M := M) (a := a) hT f i‖ :=
    norm_nonneg _
  have hsq : ((1 + TensorEigenIdx.lambda (I := I) (M := M) i) *
        ‖solutionModeCoeff (I := I) (M := M) (a := a) hT f i‖) ^ 2 ≤
      ((1 + T) * ‖timeModeCoeff (I := I) (M := M) f i‖) ^ 2 := by
    have hrhs_nonneg : 0 ≤ (1 + T) * ‖timeModeCoeff (I := I) (M := M) f i‖ :=
      mul_nonneg (by linarith) (norm_nonneg _)
    have hlhs_nonneg : 0 ≤ (1 + TensorEigenIdx.lambda (I := I) (M := M) i) *
        ‖solutionModeCoeff (I := I) (M := M) (a := a) hT f i‖ :=
      mul_nonneg hlam_nonneg hsol_nonneg
    nlinarith [hperMode, hlhs_nonneg, hrhs_nonneg]
  calc tensorSobolevWeight (I := I) (M := M) i (a + 2) *
          ‖solutionModeCoeff (I := I) (M := M) (a := a) hT f i‖ ^ 2
      = tensorSobolevWeight (I := I) (M := M) i a *
          (((1 + TensorEigenIdx.lambda (I := I) (M := M) i) *
            ‖solutionModeCoeff (I := I) (M := M) (a := a) hT f i‖) ^ 2) := by
        rw [tensorSobolevWeight_add_two (I := I) (M := M) i a]; ring
    _ ≤ tensorSobolevWeight (I := I) (M := M) i a *
          (((1 + T) * ‖timeModeCoeff (I := I) (M := M) f i‖) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hwa_nonneg
    _ = (1 + T) ^ 2 * (tensorSobolevWeight (I := I) (M := M) i a *
          ‖timeModeCoeff (I := I) (M := M) f i‖ ^ 2) := by ring

omit [NeZero (Module.finrank ℝ E)] in
private theorem tensorSobolevWeight_add_one
    (i : TensorEigenIdx (I := I) (M := M) g r s) (σ : ℝ) :
    tensorSobolevWeight (I := I) (M := M) i (σ + 1) =
      tensorSobolevWeight (I := I) (M := M) i σ *
        (1 + TensorEigenIdx.lambda (I := I) (M := M) i) := by
  have hbase_pos : (0 : ℝ) < 1 + TensorEigenIdx.lambda (I := I) (M := M) i :=
    lt_of_lt_of_le one_pos (one_le_one_add_lambda (I := I) (M := M) i)
  rw [tensorSobolevWeight, tensorSobolevWeight, Real.rpow_add hbase_pos,
    Real.rpow_one]

omit [NeZero (Module.finrank ℝ E)] in
theorem weighted_solutionModeCoeff_Ha1_le (hT : 0 < T) (hT1 : T ≤ 1)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    tensorSobolevWeight (I := I) (M := M) i (a + 1) *
        ‖solutionModeCoeff (I := I) (M := M) (a := a) hT.le f i‖ ^ 2 ≤
      (2 * Real.sqrt T) ^ 2 * (tensorSobolevWeight (I := I) (M := M) i a *
        ‖timeModeCoeff (I := I) (M := M) f i‖ ^ 2) := by
  set lam := TensorEigenIdx.lambda (I := I) (M := M) i with hlam_def
  have hlam_nn : 0 ≤ lam := tensor_lambda_nonneg (I := I) (M := M) i
  have hbase_nn : (0 : ℝ) ≤ 1 + lam := by linarith
  have hperMode := one_add_lambda_sqrt_mul_norm_solutionModeCoeff_le (I := I) (M := M)
    (a := a) hT hT1 f i
  have hwa_nonneg : 0 ≤ tensorSobolevWeight (I := I) (M := M) i a :=
    tensorSobolevWeight_nonneg (I := I) (M := M) i a
  have hsol_nonneg : 0 ≤ ‖solutionModeCoeff (I := I) (M := M) (a := a) hT.le f i‖ :=
    norm_nonneg _
  have hweight_sq : (1 + lam) = ((1 + lam) ^ (1 / 2 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast ((1 + lam) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hbase_nn]
    norm_num
  have hsq : ((1 + lam) ^ (1 / 2 : ℝ) *
        ‖solutionModeCoeff (I := I) (M := M) (a := a) hT.le f i‖) ^ 2 ≤
      (2 * Real.sqrt T * ‖timeModeCoeff (I := I) (M := M) f i‖) ^ 2 := by
    have hlhs_nonneg : 0 ≤ (1 + lam) ^ (1 / 2 : ℝ) *
        ‖solutionModeCoeff (I := I) (M := M) (a := a) hT.le f i‖ :=
      mul_nonneg (Real.rpow_nonneg hbase_nn _) hsol_nonneg
    have hrhs_nonneg : 0 ≤ 2 * Real.sqrt T *
        ‖timeModeCoeff (I := I) (M := M) f i‖ :=
      mul_nonneg (by positivity) (norm_nonneg _)
    nlinarith [hperMode, hlhs_nonneg, hrhs_nonneg]
  calc tensorSobolevWeight (I := I) (M := M) i (a + 1) *
          ‖solutionModeCoeff (I := I) (M := M) (a := a) hT.le f i‖ ^ 2
      = tensorSobolevWeight (I := I) (M := M) i a *
          (((1 + lam) ^ (1 / 2 : ℝ) *
            ‖solutionModeCoeff (I := I) (M := M) (a := a) hT.le f i‖) ^ 2) := by
        rw [tensorSobolevWeight_add_one (I := I) (M := M) i a, hlam_def]
        rw [mul_pow]
        rw [← hweight_sq]; ring
    _ ≤ tensorSobolevWeight (I := I) (M := M) i a *
          ((2 * Real.sqrt T *
            ‖timeModeCoeff (I := I) (M := M) f i‖) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hwa_nonneg
    _ = (2 * Real.sqrt T) ^ 2 * (tensorSobolevWeight (I := I) (M := M) i a *
          ‖timeModeCoeff (I := I) (M := M) f i‖ ^ 2) := by ring

omit [NeZero (Module.finrank ℝ E)] in
theorem summable_solutionModeCoeff_Ha1 (hT : 0 < T) (hT1 : T ≤ 1)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    Summable (fun i => tensorSobolevWeight (I := I) (M := M) i (a + 1) *
      ‖solutionModeCoeff (I := I) (M := M) (a := a) hT.le f i‖ ^ 2) := by
  have hdom : Summable (fun i => (2 * Real.sqrt T) ^ 2 *
      (tensorSobolevWeight (I := I) (M := M) i a *
        ‖timeModeCoeff (I := I) (M := M) f i‖ ^ 2)) :=
    (summable_weight_mul_norm_timeModeCoeff_sq
      (I := I) (M := M) h_compact (f := f)).mul_left _
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hdom
  · exact mul_nonneg (tensorSobolevWeight_nonneg (I := I) (M := M) i (a + 1))
      (sq_nonneg _)
  · exact weighted_solutionModeCoeff_Ha1_le (I := I) (M := M) (a := a) hT hT1 f i

omit [NeZero (Module.finrank ℝ E)] in
theorem summable_solutionModeCoeff (hT : 0 ≤ T)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    Summable (fun i => tensorSobolevWeight (I := I) (M := M) i (a + 2) *
      ‖solutionModeCoeff (I := I) (M := M) (a := a) hT f i‖ ^ 2) := by
  have hdom : Summable (fun i => (1 + T) ^ 2 *
      (tensorSobolevWeight (I := I) (M := M) i a *
        ‖timeModeCoeff (I := I) (M := M) f i‖ ^ 2)) :=
    (summable_weight_mul_norm_timeModeCoeff_sq
      (I := I) (M := M) h_compact (f := f)).mul_left _
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hdom
  · exact mul_nonneg (tensorSobolevWeight_nonneg (I := I) (M := M) i (a + 2))
      (sq_nonneg _)
  · exact weighted_solutionModeCoeff_le (I := I) (M := M) (a := a) hT f i

omit [NeZero (Module.finrank ℝ E)] in
theorem weighted_derivModeCoeff_le (hT : 0 ≤ T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    tensorSobolevWeight (I := I) (M := M) i a *
        ‖derivModeCoeff (I := I) (M := M) (a := a) hT f i‖ ^ 2 ≤
      2 ^ 2 * (tensorSobolevWeight (I := I) (M := M) i a *
        ‖timeModeCoeff (I := I) (M := M) f i‖ ^ 2) := by
  have hbase := norm_derivModeCoeff_le (I := I) (M := M) (a := a) hT f i
  have hwa_nonneg : 0 ≤ tensorSobolevWeight (I := I) (M := M) i a :=
    tensorSobolevWeight_nonneg (I := I) (M := M) i a
  have hsq : ‖derivModeCoeff (I := I) (M := M) (a := a) hT f i‖ ^ 2 ≤
      2 ^ 2 * ‖timeModeCoeff (I := I) (M := M) f i‖ ^ 2 := by
    nlinarith [hbase, norm_nonneg (derivModeCoeff (I := I) (M := M) (a := a) hT f i),
      norm_nonneg (timeModeCoeff (I := I) (M := M) f i)]
  calc tensorSobolevWeight (I := I) (M := M) i a *
          ‖derivModeCoeff (I := I) (M := M) (a := a) hT f i‖ ^ 2
      ≤ tensorSobolevWeight (I := I) (M := M) i a *
          (2 ^ 2 * ‖timeModeCoeff (I := I) (M := M) f i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hwa_nonneg
    _ = 2 ^ 2 * (tensorSobolevWeight (I := I) (M := M) i a *
          ‖timeModeCoeff (I := I) (M := M) f i‖ ^ 2) := by ring

omit [NeZero (Module.finrank ℝ E)] in
theorem summable_derivModeCoeff (hT : 0 ≤ T)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    Summable (fun i => tensorSobolevWeight (I := I) (M := M) i a *
      ‖derivModeCoeff (I := I) (M := M) (a := a) hT f i‖ ^ 2) := by
  have hdom : Summable (fun i => 2 ^ 2 *
      (tensorSobolevWeight (I := I) (M := M) i a *
        ‖timeModeCoeff (I := I) (M := M) f i‖ ^ 2)) :=
    (summable_weight_mul_norm_timeModeCoeff_sq
      (I := I) (M := M) h_compact (f := f)).mul_left _
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hdom
  · exact mul_nonneg (tensorSobolevWeight_nonneg (I := I) (M := M) i a)
      (sq_nonneg _)
  · exact weighted_derivModeCoeff_le (I := I) (M := M) (a := a) hT f i

def maximalRegularityDerivField (a : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    timeL2 (TensorHs (I := I) (M := M) g r s a) T :=
  timeL2OfModes (I := I) (M := M)
    (fun i => derivModeCoeff (I := I) (M := M) (a := a) hT f i)

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityDerivField_timeModeCoeff (hT : 0 ≤ T)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    timeModeCoeff (I := I) (M := M)
        (maximalRegularityDerivField (I := I) (M := M) a hT f) i =
      derivModeCoeff (I := I) (M := M) (a := a) hT f i :=
  timeL2OfModes_timeModeCoeff (I := I) (M := M) _
    (summable_derivModeCoeff (I := I) (M := M) (a := a) hT h_compact f) i

def maximalRegularitySolutionField (a : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    timeL2 (TensorHs (I := I) (M := M) g r s (a + 2)) T :=
  timeL2OfModes (I := I) (M := M)
    (fun i => solutionModeCoeff (I := I) (M := M) (a := a) hT f i)

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularitySolutionField_timeModeCoeff (hT : 0 ≤ T)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    timeModeCoeff (I := I) (M := M)
        (maximalRegularitySolutionField (I := I) (M := M) a hT f) i =
      solutionModeCoeff (I := I) (M := M) (a := a) hT f i :=
  timeL2OfModes_timeModeCoeff (I := I) (M := M) _
    (summable_solutionModeCoeff (I := I) (M := M) (a := a) hT h_compact f) i

def maximalRegularitySolutionFieldHa1 (a : ℝ) {T : ℝ} (hT : 0 < T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    timeL2 (TensorHs (I := I) (M := M) g r s (a + 1)) T :=
  timeL2OfModes (I := I) (M := M) (σ := a + 1)
    (fun i => solutionModeCoeff (I := I) (M := M) (a := a) hT.le f i)

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularitySolutionFieldHa1_timeModeCoeff (hT : 0 < T)
    (hT1 : T ≤ 1)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    timeModeCoeff (I := I) (M := M)
        (maximalRegularitySolutionFieldHa1 (I := I) (M := M) a hT f) i =
      solutionModeCoeff (I := I) (M := M) (a := a) hT.le f i :=
  timeL2OfModes_timeModeCoeff (I := I) (M := M) (σ := a + 1) _
    (summable_solutionModeCoeff_Ha1 (I := I) (M := M) (a := a) hT hT1
      h_compact f) i

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularitySolutionFieldHa1_norm_le
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hT : 0 < T) (hT1 : T ≤ 1)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    ‖maximalRegularitySolutionFieldHa1 (I := I) (M := M) a hT f‖ ≤
      2 * Real.sqrt T * ‖f‖ := by
  refine norm_le_of_weighted_perMode_le (I := I) (M := M) (b := a + 1)
    h_compact (C := 2 * Real.sqrt T)
    (by positivity) _ f (fun i => ?_)
  rw [maximalRegularitySolutionFieldHa1_timeModeCoeff (I := I) (M := M)
    (h_compact := h_compact) (a := a) hT hT1 f i]
  exact weighted_solutionModeCoeff_Ha1_le (I := I) (M := M) (a := a) hT hT1 f i

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularitySolutionFieldHa1_add (hT : 0 < T) (hT1 : T ≤ 1)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (f f' : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    maximalRegularitySolutionFieldHa1 (I := I) (M := M) a hT (f + f') =
      maximalRegularitySolutionFieldHa1 (I := I) (M := M) a hT f +
        maximalRegularitySolutionFieldHa1 (I := I) (M := M) a hT f' := by
  refine timeModeCoeff_injective (I := I) (M := M) h_compact
    (fun i => ?_)
  rw [maximalRegularitySolutionFieldHa1_timeModeCoeff (I := I) (M := M)
      (h_compact := h_compact) (a := a) hT hT1 (f + f') i,
    timeModeCoeff_add (I := I) (M := M),
    maximalRegularitySolutionFieldHa1_timeModeCoeff (I := I) (M := M)
      (h_compact := h_compact) (a := a) hT hT1 f i,
    maximalRegularitySolutionFieldHa1_timeModeCoeff (I := I) (M := M)
      (h_compact := h_compact) (a := a) hT hT1 f' i]
  rw [solutionModeCoeff, solutionModeCoeff, solutionModeCoeff,
    timeModeCoeff_add (I := I) (M := M), map_add]

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularitySolutionFieldHa1_sub (hT : 0 < T) (hT1 : T ≤ 1)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (f f' : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    maximalRegularitySolutionFieldHa1 (I := I) (M := M) a hT (f - f') =
      maximalRegularitySolutionFieldHa1 (I := I) (M := M) a hT f -
        maximalRegularitySolutionFieldHa1 (I := I) (M := M) a hT f' := by
  have hadd := maximalRegularitySolutionFieldHa1_add (I := I) (M := M)
    (h_compact := h_compact) (a := a) hT hT1 (f - f') f'
  rw [sub_add_cancel] at hadd
  rw [hadd, add_sub_cancel_right]

def maximalRegularityOp (a : ℝ) {T : ℝ} (hT : 0 < T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    timeH1 (TensorHs (I := I) (M := M) g r s a) T :=
  TimeSobolev.timeH1.mk (0 : TensorHs (I := I) (M := M) g r s a)
    (maximalRegularityDerivField (I := I) (M := M) a hT.le f)

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityOp_trace0_eq
    (hT : 0 < T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    TimeSobolev.timeH1.trace0 _ T
        (maximalRegularityOp (I := I) (M := M) a hT f) =
      0 :=
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityOp_timeDeriv
    (hT : 0 < T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    TimeSobolev.timeH1.timeDeriv _ T
        (maximalRegularityOp (I := I) (M := M) a hT f) =
      maximalRegularityDerivField (I := I) (M := M) a hT.le f :=
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityOp_trace0 (hT : 0 < T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    TimeSobolev.timeH1.trace0 _ T
        (maximalRegularityOp (I := I) (M := M) a hT f) = 0 :=
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityOp_norm_Ha2_le
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hT : 0 < T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    ‖maximalRegularitySolutionField (I := I) (M := M) a hT.le f‖ ≤
      (1 + T) * ‖f‖ := by
  refine norm_le_of_weighted_perMode_le (I := I) (M := M) (b := a + 2)
    h_compact (C := 1 + T) (by linarith [hT.le]) _ f (fun i => ?_)
  rw [maximalRegularitySolutionField_timeModeCoeff (I := I) (M := M)
    (h_compact := h_compact) (a := a) hT.le f i]
  exact weighted_solutionModeCoeff_le (I := I) (M := M) (a := a) hT.le f i

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityOp_norm_deriv_le
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hT : 0 < T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    ‖maximalRegularityDerivField (I := I) (M := M) a hT.le f‖ ≤
      2 * ‖f‖ := by
  refine norm_le_of_weighted_perMode_le (I := I) (M := M) (b := a)
    h_compact (C := 2) (by norm_num) _ f (fun i => ?_)
  rw [maximalRegularityDerivField_timeModeCoeff (I := I) (M := M)
    (h_compact := h_compact) (a := a) hT.le f i]
  exact weighted_derivModeCoeff_le (I := I) (M := M) (a := a) hT.le f i

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityOp_norm_le
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hT : 0 < T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    ‖maximalRegularityOp (I := I) (M := M) a hT f‖ ≤ 2 * ‖f‖ := by
  have hnormsq := TimeSobolev.timeH1.norm_sq_eq
    (maximalRegularityOp (I := I) (M := M) a hT f)
  have hinit : (maximalRegularityOp (I := I) (M := M) a hT f).initial = 0 :=
    rfl
  have hderiv : (maximalRegularityOp (I := I) (M := M) a hT f).deriv =
      maximalRegularityDerivField (I := I) (M := M) a hT.le f := rfl
  have hderiv_le := maximalRegularityOp_norm_deriv_le (I := I) (M := M)
    (h_compact := h_compact) (a := a) hT f
  have hsq : ‖maximalRegularityOp (I := I) (M := M) a hT f‖ ^ 2 ≤
      (2 * ‖f‖) ^ 2 := by
    rw [hnormsq, hinit, hderiv, norm_zero]
    have h2f_nonneg : 0 ≤ 2 * ‖f‖ := mul_nonneg (by norm_num) (norm_nonneg _)
    nlinarith [hderiv_le, norm_nonneg
      (maximalRegularityDerivField (I := I) (M := M) a hT.le f)]
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (by norm_num) (norm_nonneg _))] at h

end MaximalRegularity
end Parabolic
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/MaximalRegularity/Operator/Basic.lean ======
