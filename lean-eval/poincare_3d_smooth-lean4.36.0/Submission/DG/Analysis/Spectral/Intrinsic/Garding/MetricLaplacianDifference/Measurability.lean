-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/MetricLaplacianDifference/Pairing.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/MetricLaplacianDifference/Measurability.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Spectral.Intrinsic.Garding.Pairing.CrossMetricEnergy
import Submission.DG.Analysis.Spectral.Intrinsic.Garding.MetricLaplacianDifference.Core
import Submission.DG.Analysis.Spectral.Intrinsic.Garding.MetricLaplacianDifference.L2Bound
import Submission.DG.Analysis.Parabolic.TimeSobolev.Bochner.L2

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/MetricLaplacianDifference/Pairing.lean ======
section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete Real E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem toRS0_sub {x : M} (A B : Tensor0SSpace 0 I x) :
    Tensor0SSpace.toRS0 (A - B) =
      Tensor0SSpace.toRS0 A - Tensor0SSpace.toRS0 B := by
  apply ContinuousLinearMap.ext
  intro c
  change (tensor0SSpaceEvalScalar (𝕜 := Real) (I := I) (M := M) x) c • (A - B) =
    (tensor0SSpaceEvalScalar (𝕜 := Real) (I := I) (M := M) x) c • A -
      (tensor0SSpaceEvalScalar (𝕜 := Real) (I := I) (M := M) x) c • B
  exact smul_sub _ _ _

omit [NeZero (Module.finrank Real E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem normSq0S_nonneg
    (g : SmoothRiemannianMetric I M) (x : M) (s : Nat)
    (A : Tensor0SSpace s I x) :
    0 <= normSq0S (I := I) g x s A := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) g x
  have hinv : MetricInverseInBasis (I := I) g x basis
      (identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    intro i j
    constructor <;> simp [identityInvMetric, diagonalInvMetric, hON]
  rw [normSq0S_identity_eq_sum_sq (I := I) g x s basis hinv A]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem lapDiffCore_pair_sq
    (q h k : SmoothRiemannianMetric I M)
    (v : ScalarH2Core (I := I) (M := M) q) :
    ‖lapDiffCore (I := I) (M := M) q h v -
        lapDiffCore (I := I) (M := M) q k v‖ ^ 2 =
      ∫ x, (ΔG (I := I) h ⟨_, (reprScalar0_smooth (I := I) (M := M) v.1 v.2)⟩ x -
            ΔG (I := I) k ⟨_, (reprScalar0_smooth (I := I) (M := M) v.1 v.2)⟩ x) ^ 2
        ∂(riemannianVolumeMeasure (I := I) (M := M) q) := by
  change ‖SmoothCcTensor.toL2
      (lapDiffSec (I := I) (M := M) q h v) -
        SmoothCcTensor.toL2
          (lapDiffSec (I := I) (M := M) q k v)‖ ^ 2 = _
  rw [← map_sub]
  rw [SmoothCcTensor.norm_toL2, SmoothCcTensor.norm_def,
    tensorL2Norm_sq_toFun (I := I) (M := M) q 0 0
      (lapDiffSec (I := I) (M := M) q h v -
        lapDiffSec (I := I) (M := M) q k v)]
  unfold tensorL2Inner
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [SmoothCcTensor.toFun_apply, SmoothCcTensor.toSection_sub,
    ContMDiffSection.coe_sub, Pi.sub_apply]
  rw [lapDiffSec_apply (I := I) (M := M) q h v x,
    lapDiffSec_apply (I := I) (M := M) q k v x]
  rw [← toRS0_sub]
  rw [← map_sub]
  rw [inner_toRS0_scalar (I := I) (M := M) q x]
  ring

theorem lapDiff_pair_energy
    (q k : SmoothRiemannianMetric I M) :
    ∃ C : Real, 0 <= C ∧
      ∀ (h : SmoothRiemannianMetric I M)
        (v : TensorHs (I := I) (M := M) q 0 0 2)
        (hv : (Function.support v.coeff).Finite),
        (Module.finrank Real E : Real) *
            CheegerGromovCompactness.metricDerivNormSupOn
              (I := I) Set.univ 1 h k k <= (1 / 2 : Real) →
          ∫ x, (ΔG (I := I) h ⟨_, (reprScalar0_smooth (I := I) (M := M) v hv)⟩ x -
                ΔG (I := I) k ⟨_, (reprScalar0_smooth (I := I) (M := M) v hv)⟩ x) ^ 2
              ∂(riemannianVolumeMeasure (I := I) (M := M) q) <=
            C *
              (CheegerGromovCompactness.metricDerivNormSupOn
                (I := I) Set.univ 1 h k k) ^ 2 * ‖v‖ ^ 2 := by
  obtain ⟨CX, hCX, hcross⟩ := cross_energy_le (I := I) (M := M) q k
  let n : Real := Module.finrank Real E
  let Kc : Real := 8 * n ^ 2 + 72 * n
  let C : Real := Kc * CX
  have hKc : 0 <= Kc := by
    dsimp only [Kc, n]
    positivity
  refine ⟨C, mul_nonneg hKc hCX, ?_⟩
  intro h v hv hsmall
  let f : M → Real := reprScalar0 (I := I) (M := M) v hv
  let hf : ContMDiff I 𝓘(Real, Real) ∞ f :=
    reprScalar0_smooth (I := I) (M := M) v hv
  let rho : Real :=
    CheegerGromovCompactness.metricDerivNormSupOn (I := I) Set.univ 1 h k k
  let A : Real := 8 * n ^ 2 * rho ^ 2
  let B : Real := 72 * n * rho ^ 2
  let P : Real := A + B
  let HessNorm : M → Real := fun x =>
    normSq0S (I := I) k x 2 (leviHessSec (I := I) k f hf x)
  let duNorm : M → Real := fun x =>
    normSq0S (I := I) k x 1 (duSec (I := I) f hf x)
  let lhs : M → Real := fun x =>
    (ΔG (I := I) h ⟨_, hf⟩ x - ΔG (I := I) k ⟨_, hf⟩ x) ^ 2
  let energy : M → Real := fun x => HessNorm x + duNorm x
  have hHessEq : HessNorm = fun x =>
      chartHessFrobeniusSq (I := I) k f x := by
    funext x
    exact hessSec_normSq (I := I) k hf x
  have hduEq : duNorm = fun x => normGradSqFun (I := I) k f x := by
    funext x
    simp only [duNorm, duSec_apply, normSq0S_eq_inner,
      inner0S_differential1FormFun_pair_eq_grad_inner, normGradSqFun_def]
    rfl
  have hHessCont : Continuous HessNorm := by
    rw [hHessEq]
    exact chartHessFrobeniusSq_continuous (I := I) k hf
  have hduCont : Continuous duNorm := by
    rw [hduEq]
    exact normGradSqFun_continuous (I := I) k hf
  have hlhsCont : Continuous lhs := by
    exact (((Δ_g_contMDiff (I := I) h ⟨_, hf⟩).continuous.sub
      (Δ_g_contMDiff (I := I) k ⟨_, hf⟩).continuous).pow 2)
  have henergyCont : Continuous energy := hHessCont.add hduCont
  have hlhsInt : Integrable lhs
      (riemannianVolumeMeasure (I := I) (M := M) q) :=
    integrable_of_continuous_compactSpace (I := I) (M := M) q hlhsCont
  have henergyInt : Integrable energy
      (riemannianVolumeMeasure (I := I) (M := M) q) :=
    integrable_of_continuous_compactSpace (I := I) (M := M) q henergyCont
  have hA0 : 0 <= A := by
    dsimp only [A, n, rho]
    positivity
  have hB0 : 0 <= B := by
    dsimp only [B, n, rho]
    positivity
  have hP0 : 0 <= P := add_nonneg hA0 hB0
  have hpoint : ∀ x : M, lhs x <= P * energy x := by
    intro x
    have hbase := CheegerGromovCompactness.lapDiff_sq_le
      (I := I) k h hf x hsmall
    have hH0 : 0 <= HessNorm x := by
      exact normSq0S_nonneg (I := I) k x 2 _
    have hD0 : 0 <= duNorm x := by
      exact normSq0S_nonneg (I := I) k x 1 _
    have hAP : A <= P := by
      dsimp only [P]
      exact le_add_of_nonneg_right hB0
    have hBP : B <= P := by
      dsimp only [P]
      exact le_add_of_nonneg_left hA0
    calc
      lhs x <= A * HessNorm x + B * duNorm x := by
        simpa only [lhs, A, B, n, rho, HessNorm, duNorm, f, hf] using hbase
      _ <= P * HessNorm x + P * duNorm x :=
        add_le_add
          (mul_le_mul_of_nonneg_right hAP hH0)
          (mul_le_mul_of_nonneg_right hBP hD0)
      _ = P * energy x := by
        simp only [energy]
        ring
  have hint :
      (∫ x, lhs x ∂(riemannianVolumeMeasure (I := I) (M := M) q)) <=
        ∫ x, P * energy x
          ∂(riemannianVolumeMeasure (I := I) (M := M) q) :=
    integral_mono_ae hlhsInt (henergyInt.const_mul P)
      (Filter.Eventually.of_forall hpoint)
  have henergy :
      (∫ x, energy x ∂(riemannianVolumeMeasure (I := I) (M := M) q)) <=
        CX * ‖v‖ ^ 2 := by
    simpa only [energy, HessNorm, duNorm, f, hf] using hcross v hv
  calc
    (∫ x, (ΔG (I := I) h ⟨_, (reprScalar0_smooth (I := I) (M := M) v hv)⟩ x -
          ΔG (I := I) k ⟨_, (reprScalar0_smooth (I := I) (M := M) v hv)⟩ x) ^ 2
        ∂(riemannianVolumeMeasure (I := I) (M := M) q)) =
        ∫ x, lhs x ∂(riemannianVolumeMeasure (I := I) (M := M) q) := by
      rfl
    _ <= ∫ x, P * energy x
        ∂(riemannianVolumeMeasure (I := I) (M := M) q) := hint
    _ = P * (∫ x, energy x
        ∂(riemannianVolumeMeasure (I := I) (M := M) q)) := by
      rw [integral_const_mul]
    _ <= P * (CX * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left henergy hP0
    _ = C * rho ^ 2 * ‖v‖ ^ 2 := by
      simp only [P, A, B, C, Kc]
      ring
    _ = C *
        (CheegerGromovCompactness.metricDerivNormSupOn
          (I := I) Set.univ 1 h k k) ^ 2 * ‖v‖ ^ 2 := by
      rfl

theorem exists_lapDiffCore_norm_sub_le
    (q k : SmoothRiemannianMetric I M) :
    ∃ C : Real, 0 <= C ∧
      ∀ (h : SmoothRiemannianMetric I M)
        (v : ScalarH2Core (I := I) (M := M) q),
        (Module.finrank Real E : Real) *
            CheegerGromovCompactness.metricDerivNormSupOn
              (I := I) Set.univ 1 h k k <= (1 / 2 : Real) →
          ‖lapDiffCore (I := I) (M := M) q h v -
              lapDiffCore (I := I) (M := M) q k v‖ <=
            Real.sqrt C *
              |CheegerGromovCompactness.metricDerivNormSupOn
                (I := I) Set.univ 1 h k k| * ‖v‖ := by
  obtain ⟨C, hC, henergy⟩ := lapDiff_pair_energy (I := I) (M := M) q k
  refine ⟨C, hC, ?_⟩
  intro h v hsmall
  let rho : Real :=
    CheegerGromovCompactness.metricDerivNormSupOn (I := I) Set.univ 1 h k k
  have hsq :
      ‖lapDiffCore (I := I) (M := M) q h v -
          lapDiffCore (I := I) (M := M) q k v‖ ^ 2 <=
        C * rho ^ 2 * ‖v‖ ^ 2 := by
    rw [lapDiffCore_pair_sq (I := I) (M := M) q h k v]
    simpa only [rho, Submodule.norm_coe] using henergy h v.1 v.2 hsmall
  have hrhs :
      (Real.sqrt C * |rho| * ‖v‖) ^ 2 =
        C * rho ^ 2 * ‖v‖ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hC, sq_abs]
  have hrhs0 : 0 <= Real.sqrt C * |rho| * ‖v‖ := by positivity
  rw [← hrhs] at hsq
  nlinarith [norm_nonneg
    (lapDiffCore (I := I) (M := M) q h v -
      lapDiffCore (I := I) (M := M) q k v)]

theorem lapDiff_pair_norm
    (q k : SmoothRiemannianMetric I M) :
    ∃ C : Real, 0 <= C ∧
      ∀ (h : SmoothRiemannianMetric I M),
        (Module.finrank Real E : Real) *
            CheegerGromovCompactness.metricDerivNormSupOn
              (I := I) Set.univ 1 h q q <= (1 / 2 : Real) →
        (Module.finrank Real E : Real) *
            CheegerGromovCompactness.metricDerivNormSupOn
              (I := I) Set.univ 1 k q q <= (1 / 2 : Real) →
        (Module.finrank Real E : Real) *
            CheegerGromovCompactness.metricDerivNormSupOn
              (I := I) Set.univ 1 h k k <= (1 / 2 : Real) →
          ‖lapDiffOp (I := I) (M := M) q h -
              lapDiffOp (I := I) (M := M) q k‖ <=
            Real.sqrt C *
              |CheegerGromovCompactness.metricDerivNormSupOn
                (I := I) Set.univ 1 h k k| := by
  obtain ⟨C, hC, hcore⟩ := exists_lapDiffCore_norm_sub_le (I := I) (M := M) q k
  refine ⟨C, hC, ?_⟩
  intro h hqh hqk hkh
  let rho : Real :=
    CheegerGromovCompactness.metricDerivNormSupOn (I := I) Set.univ 1 h k k
  let B : Real := Real.sqrt C * |rho|
  have hB : 0 <= B := by positivity
  have hdense :
      DenseRange (ScalarH2Core (I := I) (M := M) q).subtype :=
    (tensorHsFiniteSupportSubmodule_dense
      (I := I) (M := M) (g := q) (r := 0) (s := 0) (σ := 2)).denseRange_val
  apply (lapDiffOp (I := I) (M := M) q h -
    lapDiffOp (I := I) (M := M) q k).opNorm_le_bound hB
  intro u
  refine hdense.induction_on u ?_ ?_
  · exact isClosed_le
      (lapDiffOp (I := I) (M := M) q h -
        lapDiffOp (I := I) (M := M) q k).continuous.norm
      (continuous_const.mul continuous_norm)
  · intro v
    rw [sub_apply]
    simp only [Submodule.coe_subtype]
    rw [lapDiffOp_apply_scalarH2Core (I := I) (M := M) q h v hqh,
      lapDiffOp_apply_scalarH2Core (I := I) (M := M) q k v hqk]
    simpa only [B, rho, Submodule.norm_coe] using hcore h v hkh

end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/MetricLaplacianDifference/Pairing.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/MetricLaplacianDifference/Measurability.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete Real E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem lapDiffA2_cont
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (T : D.RegularTime) {S : Set Real}
    (hreg : ∀ s ∈ S, (T : Real) - s ∈ D.regular)
    (hsmall : ∀ s ∈ S,
      (Module.finrank Real E : Real) *
          CheegerGromovCompactness.metricDerivNormSupOn (I := I) Set.univ 1
            (g_fam ((T : Real) - s))
            (g_fam (T : Real)) (g_fam (T : Real)) ≤
        (1 / 2 : Real)) :
    ContinuousOn
      (fun s : Real => lapDiffA2 (I := I) (M := M) g_fam T s) S := by
  let : SeminormedAddCommGroup
      (TensorHs (I := I) (M := M) (g_fam (T : Real)) 0 0 2 →L[Real]
        TensorL2 0 0 (g_fam (T : Real))) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  intro s0 hs0
  let q : SmoothRiemannianMetric I M := g_fam (T : Real)
  let K : D.RegularTime := ⟨(T : Real) - s0, hreg s0 hs0⟩
  let k : SmoothRiemannianMetric I M := g_fam (K : Real)
  let rhoK : Real → Real := fun s =>
    CheegerGromovCompactness.metricDerivNormSupOn (I := I) Set.univ 1
      (g_fam ((T : Real) - s)) k k
  have hshiftK :
      Tendsto (fun s : Real => (T : Real) - s)
        (nhds s0) (nhds (K : Real)) := by
    dsimp only [K]
    simpa only [id_eq] using
      (tendsto_const_nhds.sub
        (tendsto_id : Tendsto (fun s : Real => s) (nhds s0) (nhds s0)))
  have hrhoK : Tendsto rhoK (nhds s0) (nhds 0) := by
    refine Filter.Tendsto.congr' (Filter.Eventually.of_forall fun _ => rfl) ?_
    exact (CheegerGromovCompactness.metric_c1_tendsto (I := I) g_fam hG K).comp hshiftK
  obtain ⟨C, hC, hpair⟩ :=
    lapDiff_pair_norm (I := I) (M := M) q k
  change Tendsto
    (fun s : Real => lapDiffA2 (I := I) (M := M) g_fam T s)
    (nhdsWithin s0 S)
    (nhds (lapDiffA2 (I := I) (M := M) g_fam T s0))
  rw [Metric.tendsto_nhds]
  intro eta heta
  have hKsmall :
      ∀ᶠ s in nhds s0,
        (Module.finrank Real E : Real) * rhoK s < (1 / 2 : Real) :=
    (hrhoK.const_mul (Module.finrank Real E : Real)).eventually_lt_const
      (by norm_num)
  have hupperLim :
      Tendsto (fun s => Real.sqrt C * |rhoK s|)
        (nhds s0) (nhds 0) := by
    simpa only [abs_zero, mul_zero] using
      hrhoK.abs.const_mul (Real.sqrt C)
  have hupper :
      ∀ᶠ s in nhds s0, Real.sqrt C * |rhoK s| < eta :=
    hupperLim.eventually_lt_const heta
  filter_upwards [hKsmall.filter_mono inf_le_left,
    hupper.filter_mono inf_le_left, self_mem_nhdsWithin]
      with s hks hu hs
  have hqh := hsmall s hs
  have hqk := hsmall s0 hs0
  have hkh :
      (Module.finrank Real E : Real) *
          CheegerGromovCompactness.metricDerivNormSupOn (I := I) Set.univ 1
            (g_fam ((T : Real) - s)) k k ≤
        (1 / 2 : Real) := by
    simpa only [rhoK] using hks.le
  rw [dist_eq_norm]
  simpa only [lapDiffA2, q, k, K, rhoK] using
    lt_of_le_of_lt
      (hpair (g_fam ((T : Real) - s)) hqh hqk hkh) hu

theorem lapDiffA20_short
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (T : D.RegularTime) {epsilon : Real} (hepsilon : 0 < epsilon) :
    ∃ tau : Real, 0 < tau ∧ tau ≤ 1 ∧
      ContinuousOn
        (fun s : Real => lapDiffA20 (I := I) (M := M) g_fam T s)
        (Set.Icc 0 tau) ∧
      AEStronglyMeasurable
        (fun s : Real => lapDiffA20 (I := I) (M := M) g_fam T s)
        (timeMeasure tau) ∧
      (∀ s ∈ Set.Icc 0 tau,
        ‖lapDiffA20 (I := I) (M := M) g_fam T s‖ ≤ epsilon) ∧
      ∀ᵐ s ∂timeMeasure tau,
        ‖lapDiffA20 (I := I) (M := M) g_fam T s‖ ≤ epsilon := by
  let : SeminormedAddCommGroup
      (TensorHs (I := I) (M := M) (g_fam (T : Real)) 0 0 2 →L[Real]
        TensorHs (I := I) (M := M) (g_fam (T : Real)) 0 0 0) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  let q : SmoothRiemannianMetric I M := g_fam (T : Real)
  let rhoQ : Real → Real := fun s =>
    CheegerGromovCompactness.metricDerivNormSupOn (I := I) Set.univ 1
      (g_fam ((T : Real) - s)) q q
  have hshift :
      Tendsto (fun s : Real => (T : Real) - s)
        (nhds 0) (nhds (T : Real)) := by
    simpa only [id_eq, sub_zero] using
      (tendsto_const_nhds.sub
        (tendsto_id : Tendsto (fun s : Real => s) (nhds 0) (nhds 0)))
  have hrhoQ : Tendsto rhoQ (nhds 0) (nhds 0) := by
    refine Filter.Tendsto.congr' (Filter.Eventually.of_forall fun _ => rfl) ?_
    exact (CheegerGromovCompactness.metric_c1_tendsto (I := I) g_fam hG T).comp hshift
  have hreg :
      ∀ᶠ s in nhds (0 : Real), (T : Real) - s ∈ D.regular :=
    hshift.eventually (D.regular_isOpen.mem_nhds T.2)
  have hqsmall :
      ∀ᶠ s in nhds (0 : Real),
        (Module.finrank Real E : Real) * rhoQ s < (1 / 2 : Real) :=
    (hrhoQ.const_mul (Module.finrank Real E : Real)).eventually_lt_const
      (by norm_num)
  have heps :
      ∀ᶠ s in nhds (0 : Real),
        ‖lapDiffA2 (I := I) (M := M) g_fam T s‖ < epsilon :=
    (lapDiffA2_zero (I := I) (M := M) g_fam hG T).eventually_lt_const
      hepsilon
  let U : Set Real := {s |
    (T : Real) - s ∈ D.regular ∧
      (Module.finrank Real E : Real) * rhoQ s ≤ (1 / 2 : Real) ∧
      ‖lapDiffA2 (I := I) (M := M) g_fam T s‖ ≤ epsilon}
  have hU : U ∈ nhds (0 : Real) := by
    change ∀ᶠ s in nhds (0 : Real),
      (T : Real) - s ∈ D.regular ∧
        (Module.finrank Real E : Real) * rhoQ s ≤ (1 / 2 : Real) ∧
        ‖lapDiffA2 (I := I) (M := M) g_fam T s‖ ≤ epsilon
    filter_upwards [hreg, hqsmall, heps] with s hs hr he
    exact ⟨hs, hr.le, he.le⟩
  obtain ⟨delta, hdelta, hball⟩ := Metric.mem_nhds_iff.mp hU
  let tau : Real := min 1 (delta / 2)
  have htaupos : 0 < tau := by
    dsimp only [tau]
    exact lt_min zero_lt_one (half_pos hdelta)
  have htauone : tau ≤ 1 := by
    exact min_le_left _ _
  have htaudelta : tau < delta := by
    exact (min_le_right (1 : Real) (delta / 2)).trans_lt
      (half_lt_self hdelta)
  have hIccU : Set.Icc (0 : Real) tau ⊆ U := by
    intro s hs
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans_lt htaudelta
  have hgood (s : Real) (hs : s ∈ Set.Icc (0 : Real) tau) :
      (T : Real) - s ∈ D.regular ∧
        (Module.finrank Real E : Real) * rhoQ s ≤ (1 / 2 : Real) ∧
        ‖lapDiffA2 (I := I) (M := M) g_fam T s‖ ≤ epsilon := by
    change s ∈ U
    exact hIccU hs
  have hA2cont :
      ContinuousOn
        (fun s : Real => lapDiffA2 (I := I) (M := M) g_fam T s)
        (Set.Icc 0 tau) := by
    apply lapDiffA2_cont (I := I) (M := M) g_fam hG T
    · intro s hs
      exact (hgood s hs).1
    · intro s hs
      simpa only [rhoQ, q] using (hgood s hs).2.1
  have hA20cont :
      ContinuousOn
        (fun s : Real => lapDiffA20 (I := I) (M := M) g_fam T s)
        (Set.Icc 0 tau) :=
    lapDiffA20_cont_of (I := I) (M := M) g_fam T hA2cont
  have hA20meas :
      AEStronglyMeasurable
        (fun s : Real => lapDiffA20 (I := I) (M := M) g_fam T s)
        (timeMeasure tau) := by
    unfold timeMeasure
    exact hA20cont.aestronglyMeasurable measurableSet_Icc
  have hboundOn :
      ∀ s ∈ Set.Icc (0 : Real) tau,
        ‖lapDiffA20 (I := I) (M := M) g_fam T s‖ ≤ epsilon := by
    intro s hs
    rw [lapDiffA20_norm]
    exact (hgood s hs).2.2
  have hboundAE :
      ∀ᵐ s ∂timeMeasure tau,
        ‖lapDiffA20 (I := I) (M := M) g_fam T s‖ ≤ epsilon := by
    unfold timeMeasure
    exact (ae_restrict_iff' measurableSet_Icc).2
      (Eventually.of_forall hboundOn)
  exact ⟨tau, htaupos, htauone, hA20cont, hA20meas, hboundOn,
    hboundAE⟩

end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/MetricLaplacianDifference/Measurability.lean ======
