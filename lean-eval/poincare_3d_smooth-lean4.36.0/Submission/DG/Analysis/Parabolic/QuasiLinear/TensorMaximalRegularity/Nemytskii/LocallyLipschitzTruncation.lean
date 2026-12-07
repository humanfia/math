-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Nemytskii/SubcriticalSmallTime.lean, DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Nemytskii/LocallyLipschitzTruncation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.FixedPoint.Forcing
import Submission.DG.Analysis.Calculus.Retraction.Ball

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Nemytskii/SubcriticalSmallTime.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace QuasiLinear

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
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M} {r s : ℕ}
variable {a : ℝ} {T : ℝ}

section Nemytskii

variable {L : ℝ≥0}
  {N : TensorHs (I := I) (M := M) g r s (a + 1) →
    TensorHs (I := I) (M := M) g r s a}

omit [NeZero (Module.finrank ℝ E)] in
theorem memLp_comp_nemytskiiHa1 (hN : LipschitzWith L N)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s (a + 1)) T) :
    MemLp (fun t => N (f t)) 2 (timeMeasure T) := by
  have hshift : LipschitzWith L (fun x => N x - N 0) := by
    have hsubL := hN.sub (LipschitzWith.const (N 0))
    rwa [add_zero] at hsubL
  have hshift0 : (fun x => N x - N 0) (0 : TensorHs (I := I) (M := M) g r s
      (a + 1)) = 0 := by simp
  have hcomp : MemLp ((fun x => N x - N 0) ∘ fun t => f t) 2 (timeMeasure T) :=
    hshift.comp_memLp hshift0 (Lp.memLp f)
  have hconst : MemLp (fun _ : ℝ => N 0) 2 (timeMeasure T) :=
    memLp_const (N 0)
  have hsum : MemLp (fun t => (N (f t) - N 0) + N 0) 2 (timeMeasure T) :=
    hcomp.add hconst
  have hfun : (fun t => N (f t)) =
      fun t => (N (f t) - N 0) + N 0 := by
    funext t; abel
  rw [hfun]
  exact hsum

def nemytskiiHa1 (hN : LipschitzWith L N) :
    timeL2 (TensorHs (I := I) (M := M) g r s (a + 1)) T →
      timeL2 (TensorHs (I := I) (M := M) g r s a) T :=
  fun f => (memLp_comp_nemytskiiHa1 (I := I) (M := M) hN f).toLp (fun t => N (f t))

omit [NeZero (Module.finrank ℝ E)] in
theorem nemytskiiHa1_coeFn (hN : LipschitzWith L N)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s (a + 1)) T) :
    nemytskiiHa1 (I := I) (M := M) hN f =ᵐ[timeMeasure T] fun t => N (f t) :=
  (memLp_comp_nemytskiiHa1 (I := I) (M := M) hN f).coeFn_toLp

omit [NeZero (Module.finrank ℝ E)] in
theorem nemytskiiHa1_dist_sq_le (hN : LipschitzWith L N)
    (f f' : timeL2 (TensorHs (I := I) (M := M) g r s (a + 1)) T) :
    ‖nemytskiiHa1 (I := I) (M := M) hN f -
        nemytskiiHa1 (I := I) (M := M) hN f'‖ ^ 2 ≤
      (L : ℝ) ^ 2 * ‖f - f'‖ ^ 2 := by
  rw [TimeSobolev.norm_sq_eq_integral, TimeSobolev.norm_sq_eq_integral,
    ← MeasureTheory.integral_const_mul]
  have hdiff : ⇑(nemytskiiHa1 (I := I) (M := M) hN f -
        nemytskiiHa1 (I := I) (M := M) hN f') =ᵐ[timeMeasure T]
      fun t => N (f t) - N (f' t) := by
    have hsub := Lp.coeFn_sub (nemytskiiHa1 (I := I) (M := M) hN f)
      (nemytskiiHa1 (I := I) (M := M) hN f')
    have hf := nemytskiiHa1_coeFn (I := I) (M := M) hN f
    have hf' := nemytskiiHa1_coeFn (I := I) (M := M) hN f'
    filter_upwards [hsub, hf, hf'] with t ht htf htf'
    rw [ht, Pi.sub_apply, htf, htf']
  have hfdiff : ⇑(f - f') =ᵐ[timeMeasure T] fun t => f t - f' t :=
    Lp.coeFn_sub f f'
  have hint_fdiff : Integrable (fun t => ‖(f - f') t‖ ^ 2) (timeMeasure T) :=
    (memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable (f - f'))).mp (Lp.memLp (f - f'))
  refine integral_mono_ae ?_ ?_ ?_
  · exact (memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable (nemytskiiHa1 (I := I) (M := M) hN f -
        nemytskiiHa1 (I := I) (M := M) hN f'))).mp
      (Lp.memLp (nemytskiiHa1 (I := I) (M := M) hN f -
        nemytskiiHa1 (I := I) (M := M) hN f'))
  · exact hint_fdiff.const_mul ((L : ℝ) ^ 2)
  · filter_upwards [hdiff, hfdiff] with t ht htf
    rw [ht]
    have hlip : ‖N (f t) - N (f' t)‖ ≤ (L : ℝ) * ‖f t - f' t‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact hN.dist_le_mul (f t) (f' t)
    have hnn : 0 ≤ ‖N (f t) - N (f' t)‖ := norm_nonneg _
    have hsq : ‖N (f t) - N (f' t)‖ ^ 2 ≤ ((L : ℝ) * ‖f t - f' t‖) ^ 2 := by
      have hrhs_nn : 0 ≤ (L : ℝ) * ‖f t - f' t‖ :=
        mul_nonneg L.coe_nonneg (norm_nonneg _)
      nlinarith [hlip, hnn, hrhs_nn]
    calc ‖N (f t) - N (f' t)‖ ^ 2
        ≤ ((L : ℝ) * ‖f t - f' t‖) ^ 2 := hsq
      _ = (L : ℝ) ^ 2 * ‖(f - f') t‖ ^ 2 := by rw [htf, mul_pow]

omit [NeZero (Module.finrank ℝ E)] in
theorem nemytskiiHa1_lipschitzWith (hN : LipschitzWith L N) :
    LipschitzWith L (nemytskiiHa1 (I := I) (M := M) (T := T) hN) := by
  refine LipschitzWith.of_dist_le_mul (fun f f' => ?_)
  rw [dist_eq_norm, dist_eq_norm]
  have hsq := nemytskiiHa1_dist_sq_le (I := I) (M := M) hN f f'
  have hrhs_nn : 0 ≤ (L : ℝ) * ‖f - f'‖ := mul_nonneg L.coe_nonneg (norm_nonneg _)
  have hsq' : ‖nemytskiiHa1 (I := I) (M := M) hN f -
        nemytskiiHa1 (I := I) (M := M) hN f'‖ ^ 2 ≤
      ((L : ℝ) * ‖f - f'‖) ^ 2 := by
    rw [mul_pow]; exact hsq
  have h := Real.sqrt_le_sqrt hsq'
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hrhs_nn] at h

end Nemytskii

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityDuhamelSolutionFieldHa1_sub (hT : 0 < T) (hT1 : T ≤ 1)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce gforce' : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce -
        maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce' =
      maximalRegularitySolutionFieldHa1 (I := I) (M := M) a hT
        (gforce - gforce') := by
  rw [maximalRegularitySolutionFieldHa1_sub (I := I) (M := M)
    (h_compact := h_compact) (a := a) hT hT1 gforce gforce']
  rw [maximalRegularityDuhamelSolutionFieldHa1, maximalRegularityDuhamelSolutionFieldHa1]
  abel

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityDuhamelSolutionFieldHa1_dist_le (hT : 0 < T) (hT1 : T ≤ 1)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce gforce' : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    ‖maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce -
        maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce'‖ ≤
      2 * Real.sqrt T * ‖gforce - gforce'‖ := by
  rw [maximalRegularityDuhamelSolutionFieldHa1_sub (I := I) (M := M)
    (h_compact := h_compact) (a := a) hT hT1 u₀ gforce gforce']
  exact maximalRegularitySolutionFieldHa1_norm_le (I := I) (M := M)
    (h_compact := h_compact) (a := a) hT hT1 (gforce - gforce')

section FixedPoint

def quasilinearDuhamelMapHa1 (a : ℝ) {T : ℝ} (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    {L : ℝ≥0}
    {N : TensorHs (I := I) (M := M) g r s (a + 1) →
      TensorHs (I := I) (M := M) g r s a}
    (hN : LipschitzWith L N) :
    timeL2 (TensorHs (I := I) (M := M) g r s a) T →
      timeL2 (TensorHs (I := I) (M := M) g r s a) T :=
  fun gforce => nemytskiiHa1 (I := I) (M := M) hN
    (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem quasilinearDuhamelMapHa1_apply (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    {L : ℝ≥0}
    {N : TensorHs (I := I) (M := M) g r s (a + 1) →
      TensorHs (I := I) (M := M) g r s a}
    (hN : LipschitzWith L N)
    (gforce : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    quasilinearDuhamelMapHa1 (I := I) (M := M) a hT u₀ hN gforce =
      nemytskiiHa1 (I := I) (M := M) hN
        (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce) :=
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem quasilinearDuhamelMapHa1_dist_le (hT : 0 < T) (hT1 : T ≤ 1)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    {L : ℝ≥0}
    {N : TensorHs (I := I) (M := M) g r s (a + 1) →
      TensorHs (I := I) (M := M) g r s a}
    (hN : LipschitzWith L N)
    (gforce gforce' : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    dist (quasilinearDuhamelMapHa1 (I := I) (M := M) a hT u₀ hN gforce)
        (quasilinearDuhamelMapHa1 (I := I) (M := M) a hT u₀ hN gforce') ≤
      (L : ℝ) * (2 * Real.sqrt T) * dist gforce gforce' := by
  have hnem := (nemytskiiHa1_lipschitzWith (I := I) (M := M) hN).dist_le_mul
    (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce)
    (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce')
  have hfield : dist
      (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce)
      (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce') ≤
        (2 * Real.sqrt T) * dist gforce gforce' := by
    rw [dist_eq_norm, dist_eq_norm]
    exact maximalRegularityDuhamelSolutionFieldHa1_dist_le (I := I) (M := M)
      (h_compact := h_compact) (a := a) hT hT1 u₀ gforce gforce'
  calc dist
        (quasilinearDuhamelMapHa1 (I := I) (M := M) a hT u₀ hN gforce)
        (quasilinearDuhamelMapHa1 (I := I) (M := M) a hT u₀ hN gforce')
      ≤ (L : ℝ) * dist
          (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce)
          (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀
            gforce') := hnem
    _ ≤ (L : ℝ) * ((2 * Real.sqrt T) * dist gforce gforce') :=
        mul_le_mul_of_nonneg_left hfield L.coe_nonneg
    _ = (L : ℝ) * (2 * Real.sqrt T) * dist gforce gforce' := by ring

def smallTimeHorizon (L : ℝ≥0) : ℝ :=
  min 1 (1 / (4 * ((L : ℝ) + 1) ^ 2))

theorem smallTimeHorizon_pos (L : ℝ≥0) : 0 < smallTimeHorizon L := by
  refine lt_min one_pos ?_
  have hpos : (0 : ℝ) < 4 * ((L : ℝ) + 1) ^ 2 := by positivity
  positivity

theorem smallTimeHorizon_le_one (L : ℝ≥0) : smallTimeHorizon L ≤ 1 :=
  min_le_left _ _

theorem smallTime_contraction_const_lt_one {L : ℝ≥0} {T : ℝ}
    (hTL : T ≤ smallTimeHorizon L) :
    (L : ℝ) * (2 * Real.sqrt T) < 1 := by
  have hLnn : (0 : ℝ) ≤ (L : ℝ) := L.coe_nonneg
  have hLp1_pos : (0 : ℝ) < (L : ℝ) + 1 := by linarith
  have hTbd : T ≤ 1 / (4 * ((L : ℝ) + 1) ^ 2) :=
    le_trans hTL (min_le_right _ _)
  have hden_pos : (0 : ℝ) < 2 * ((L : ℝ) + 1) := by linarith
  have hsqrtT_le : Real.sqrt T ≤ 1 / (2 * ((L : ℝ) + 1)) := by
    rw [show (1 : ℝ) / (2 * ((L : ℝ) + 1)) =
      Real.sqrt ((1 / (2 * ((L : ℝ) + 1))) ^ 2) from
        (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt (le_trans hTbd ?_)
    have heq : (1 : ℝ) / (4 * ((L : ℝ) + 1) ^ 2) =
        (1 / (2 * ((L : ℝ) + 1))) ^ 2 := by
      rw [div_pow, one_pow, mul_pow]
      norm_num
    rw [heq]
  have hsqrtT_nn : 0 ≤ Real.sqrt T := Real.sqrt_nonneg _
  calc (L : ℝ) * (2 * Real.sqrt T)
      = 2 * (L : ℝ) * Real.sqrt T := by ring
    _ ≤ 2 * (L : ℝ) * (1 / (2 * ((L : ℝ) + 1))) := by
        apply mul_le_mul_of_nonneg_left hsqrtT_le (by positivity)
    _ = (L : ℝ) / ((L : ℝ) + 1) := by
        rw [mul_one_div, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    _ < 1 := by
        rw [div_lt_one hLp1_pos]; linarith

omit [NeZero (Module.finrank ℝ E)] in
theorem quasilinearDuhamelMapHa1_contracting (hT : 0 < T)
    {L : ℝ≥0} (hTL : T ≤ smallTimeHorizon L)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    {N : TensorHs (I := I) (M := M) g r s (a + 1) →
      TensorHs (I := I) (M := M) g r s a}
    (hN : LipschitzWith L N) :
    ContractingWith
      (NNReal.mk ((L : ℝ) * (2 * Real.sqrt T))
        (mul_nonneg L.coe_nonneg (by positivity)))
      (quasilinearDuhamelMapHa1 (I := I) (M := M) a hT
        u₀ hN) := by
  refine ⟨?_, ?_⟩
  · exact NNReal.coe_lt_coe.mp (by
      simpa only [NNReal.coe_mk, NNReal.coe_one] using
        smallTime_contraction_const_lt_one (L := L) (T := T) hTL)
  · refine LipschitzWith.of_dist_le_mul (fun gforce gforce' => ?_)
    have h := quasilinearDuhamelMapHa1_dist_le (I := I) (M := M)
      (h_compact := h_compact) (a := a) hT
      (le_trans hTL (smallTimeHorizon_le_one L)) u₀ hN gforce gforce'
    simpa only [NNReal.coe_mk] using h

end FixedPoint

omit [NeZero (Module.finrank ℝ E)] in
theorem quasilinear_strong_existence_smallTime {L : ℝ≥0}
    {N : TensorHs (I := I) (M := M) g r s (a + 1) →
      TensorHs (I := I) (M := M) g r s a}
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (hN : LipschitzWith L N) :
    ∃ T_L : ℝ, 0 < T_L ∧ ∀ {T : ℝ} (hT : 0 < T) (_hTL : T ≤ T_L),
      ∃ (u : MaximalRegularitySolutionSpace (I := I) (M := M) a T)
        (gforce : timeL2 (TensorHs (I := I) (M := M) g r s a) T),
        u = maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce ∧
          gforce = nemytskiiHa1 (I := I) (M := M) hN
              (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce) ∧
          TimeSobolev.timeH1.trace0 _ T u =
              tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
                (show a ≤ a + 2 by linarith) u₀ ∧
          TimeSobolev.timeH1.timeDeriv _ T u =
            timeScaleLaplacian (I := I) (M := M) a
                (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ gforce) +
              nemytskiiHa1 (I := I) (M := M) hN
                (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀
                  gforce) := by
  refine ⟨smallTimeHorizon L, smallTimeHorizon_pos L, ?_⟩
  intro T hT hTL
  have hcontr := quasilinearDuhamelMapHa1_contracting (I := I) (M := M)
    (h_compact := h_compact) (a := a) hT hTL u₀ hN
  set gStar := ContractingWith.fixedPoint
    (quasilinearDuhamelMapHa1 (I := I) (M := M) a hT u₀ hN) hcontr
    with hgStar_def
  have hgStar_fix :
      quasilinearDuhamelMapHa1 (I := I) (M := M) a hT u₀ hN gStar =
        gStar :=
    ContractingWith.fixedPoint_isFixedPt hcontr
  have hgStar_eq : gStar = nemytskiiHa1 (I := I) (M := M) hN
      (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gStar) := by
    rw [← quasilinearDuhamelMapHa1_apply (I := I) (M := M) (a := a) hT u₀ hN
      gStar, hgStar_fix]
  refine ⟨maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gStar,
    gStar, rfl, hgStar_eq, ?_, ?_⟩
  · exact maximalRegularityDuhamelMap_trace0 (I := I) (M := M) (a := a) (T := T)
      hT u₀ gStar
  · rw [maximalRegularityDuhamelMap_timeDeriv_eq (I := I) (M := M)
      (h_compact := h_compact) (a := a) (T := T) hT u₀ gStar]
    exact congrArg₂ (· + ·) rfl hgStar_eq

end QuasiLinear
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Nemytskii/SubcriticalSmallTime.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Nemytskii/LocallyLipschitzTruncation.lean ======
section

open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace QuasiLinear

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
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M} {r s : ℕ}
variable {a : ℝ} {T : ℝ}

section RecentreNormed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

noncomputable def recenteredBallRetraction (c : X) (R : ℝ) (v : X) : X :=
  c + ballRetraction R (v - c)

theorem recenteredBallRetraction_lipschitzWith
    {R : ℝ} (hR : 0 ≤ R) (c : X) :
    LipschitzWith 2 (recenteredBallRetraction c R) := by
  have hshift : LipschitzWith 1 (fun v : X => v - c) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul, dist_sub_right]
  have hadd : LipschitzWith 1 (fun w : X => c + w) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul, dist_add_left]
  have hcomp :
      LipschitzWith (1 * (2 * 1))
        (fun v : X => c + ballRetraction R (v - c)) :=
    hadd.comp ((lipschitzWith_ballRetraction (X := X) hR).comp hshift)
  change LipschitzWith 2 (fun v : X => c + ballRetraction R (v - c))
  simpa only [one_mul, mul_one] using hcomp

end RecentreNormed

section RecentreHilbert

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

theorem recenteredBallRetraction_lipschitzWith_one
    {R : ℝ} (hR : 0 ≤ R) (c : X) :
    LipschitzWith 1 (recenteredBallRetraction c R) := by
  have hshift : LipschitzWith 1 (fun v : X => v - c) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul, dist_sub_right]
  have hadd : LipschitzWith 1 (fun w : X => c + w) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul, dist_add_left]
  have hcomp :
      LipschitzWith (1 * (1 * 1))
        (fun v : X => c + ballRetraction R (v - c)) :=
    hadd.comp ((lipschitzWith_one_ballRetraction (X := X) hR).comp hshift)
  change LipschitzWith 1 (fun v : X => c + ballRetraction R (v - c))
  simpa only [one_mul, mul_one] using hcomp

end RecentreHilbert

section RecentreNormed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem recenteredBallRetraction_mapsTo {R : ℝ} (hR : 0 ≤ R) (c : X) :
    Set.MapsTo (recenteredBallRetraction c R) Set.univ (Metric.closedBall c R) := by
  intro v _
  rw [Metric.mem_closedBall, dist_eq_norm, recenteredBallRetraction,
    add_comm c _, add_sub_cancel_right]
  exact ballRetraction_mem_closedBall hR (v - c)

theorem recenteredBallRetraction_eq_self_of_mem {R : ℝ} {c v : X}
    (hv : v ∈ Metric.closedBall c R) :
    recenteredBallRetraction c R v = v := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hv
  rw [recenteredBallRetraction, ballRetraction_eq_self_of_mem hv, add_sub_cancel]

end RecentreNormed

section Truncation

variable {N : TensorHs (I := I) (M := M) g r s (a + 1) →
    TensorHs (I := I) (M := M) g r s a}

def truncatedNonlin (N : TensorHs (I := I) (M := M) g r s (a + 1) →
      TensorHs (I := I) (M := M) g r s a)
    (u₀' : TensorHs (I := I) (M := M) g r s (a + 1)) (R : ℝ) :
    TensorHs (I := I) (M := M) g r s (a + 1) →
      TensorHs (I := I) (M := M) g r s a :=
  fun v => N (recenteredBallRetraction u₀' R v)

omit [NeZero (Module.finrank ℝ E)] in
theorem truncatedNonlin_eq_of_mem
    {u₀' : TensorHs (I := I) (M := M) g r s (a + 1)} {R : ℝ}
    {v : TensorHs (I := I) (M := M) g r s (a + 1)}
    (hv : v ∈ Metric.closedBall u₀' R) :
    truncatedNonlin (I := I) (M := M) N u₀' R v = N v := by
  rw [truncatedNonlin, recenteredBallRetraction_eq_self_of_mem hv]

omit [NeZero (Module.finrank ℝ E)] in
theorem truncatedNonlin_lipschitzWith {L_R : ℝ≥0}
    {u₀' : TensorHs (I := I) (M := M) g r s (a + 1)} {R : ℝ} (hR : 0 ≤ R)
    (hN : LipschitzOnWith L_R N (Metric.closedBall u₀' R)) :
    LipschitzWith L_R (truncatedNonlin (I := I) (M := M) N u₀' R) := by
  have hρ : LipschitzOnWith 1 (recenteredBallRetraction u₀' R) Set.univ :=
    lipschitzOnWith_univ.mpr
      (recenteredBallRetraction_lipschitzWith_one (X := _) hR u₀')
  have hmaps := recenteredBallRetraction_mapsTo (X := _) hR u₀'
  have hcomp : LipschitzOnWith (L_R * 1)
      (N ∘ recenteredBallRetraction u₀' R) Set.univ :=
    hN.comp hρ hmaps
  rw [mul_one] at hcomp
  have : LipschitzWith L_R (N ∘ recenteredBallRetraction u₀' R) :=
    lipschitzOnWith_univ.mp hcomp
  exact this

end Truncation

omit [NeZero (Module.finrank ℝ E)] in
theorem quasilinear_strong_existence_truncated_smallTime_ofCompact
    {N : TensorHs (I := I) (M := M) g r s (a + 1) →
      TensorHs (I := I) (M := M) g r s a}
    {L_R : ℝ≥0} {R : ℝ} (hR : 0 ≤ R)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (hN : LipschitzOnWith L_R N (Metric.closedBall
      (tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show (a + 1) ≤ a + 2 by linarith) u₀) R)) :
    ∃ T_R : ℝ, 0 < T_R ∧ ∀ {T : ℝ} (hT : 0 < T) (_hTR : T ≤ T_R),
      ∃ (u : MaximalRegularitySolutionSpace (I := I) (M := M) a T)
        (gforce : timeL2 (TensorHs (I := I) (M := M) g r s a) T),
        u = maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce ∧
          gforce = nemytskiiHa1 (I := I) (M := M)
              (truncatedNonlin_lipschitzWith (I := I) (M := M) hR hN)
              (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce) ∧
          TimeSobolev.timeH1.trace0 _ T u =
              tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
                (show a ≤ a + 2 by linarith) u₀ ∧
          TimeSobolev.timeH1.timeDeriv _ T u =
            timeScaleLaplacian (I := I) (M := M) a
                (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ gforce) +
              nemytskiiHa1 (I := I) (M := M)
                (truncatedNonlin_lipschitzWith (I := I) (M := M) hR hN)
                (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀
                  gforce) :=
  quasilinear_strong_existence_smallTime (I := I) (M := M)
    (h_compact := h_compact) u₀
    (truncatedNonlin_lipschitzWith (I := I) (M := M) hR hN)

omit [NeZero (Module.finrank ℝ E)] in
theorem nemytskiiHa1_truncated_eqOn_ball
    {N : TensorHs (I := I) (M := M) g r s (a + 1) →
      TensorHs (I := I) (M := M) g r s a}
    {L_R : ℝ≥0} {R : ℝ} (hR : 0 ≤ R)
    {u₀' : TensorHs (I := I) (M := M) g r s (a + 1)}
    (hN : LipschitzOnWith L_R N (Metric.closedBall u₀' R))
    (field : timeL2 (TensorHs (I := I) (M := M) g r s (a + 1)) T)
    (hball : ∀ᵐ t ∂(timeMeasure T), field t ∈ Metric.closedBall u₀' R) :
    nemytskiiHa1 (I := I) (M := M)
        (truncatedNonlin_lipschitzWith (I := I) (M := M) hR hN) field =ᵐ[timeMeasure T]
      fun t => N (field t) := by
  have hcoe := nemytskiiHa1_coeFn (I := I) (M := M)
    (truncatedNonlin_lipschitzWith (I := I) (M := M) hR hN) field
  filter_upwards [hcoe, hball] with t ht htmem
  rw [ht, truncatedNonlin_eq_of_mem (I := I) (M := M) htmem]

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_duhamel_solution_of_fixed_point_of_ae_mem_closedBall
    {N : TensorHs (I := I) (M := M) g r s (a + 1) →
      TensorHs (I := I) (M := M) g r s a}
    {L_R : ℝ≥0} {R : ℝ} (hR : 0 ≤ R)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (hN : LipschitzOnWith L_R N (Metric.closedBall
      (tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show (a + 1) ≤ a + 2 by linarith) u₀) R))
    {T : ℝ} (hT : 0 < T)
    (gforce : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (hfix : gforce = nemytskiiHa1 (I := I) (M := M)
        (truncatedNonlin_lipschitzWith (I := I) (M := M) hR hN)
        (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce))
    (hstay : ∀ᵐ t ∂(timeMeasure T),
        maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce t ∈
          Metric.closedBall
            (tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
              (show (a + 1) ≤ a + 2 by linarith) u₀) R) :
    ∃ u : MaximalRegularitySolutionSpace (I := I) (M := M) a T,
      u = maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce ∧
        gforce =ᵐ[timeMeasure T]
          (fun t => N (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M)
            a hT u₀ gforce t)) ∧
        TimeSobolev.timeH1.trace0 _ T u =
            tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
              (show a ≤ a + 2 by linarith) u₀ ∧
        TimeSobolev.timeH1.timeDeriv _ T u =
          timeScaleLaplacian (I := I) (M := M) a
              (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ gforce) + gforce := by
  refine ⟨maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce, rfl, ?_, ?_, ?_⟩
  · conv_lhs => rw [hfix]
    exact nemytskiiHa1_truncated_eqOn_ball (I := I) (M := M) hR hN
      (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce) hstay
  · exact maximalRegularityDuhamelMap_trace0 (I := I) (M := M) (a := a) (T := T)
      hT u₀ gforce
  · exact maximalRegularityDuhamelMap_timeDeriv_eq (I := I) (M := M)
      (h_compact := h_compact) (a := a) (T := T) hT u₀ gforce

end QuasiLinear
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Nemytskii/LocallyLipschitzTruncation.lean ======
