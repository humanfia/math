-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Complex/RadialVariation.lean, DifferentialGeometry/Analysis/Integration/Integral/WeightedDerivativePairing.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/BoundaryRecovery.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/WeakPullback.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/StressCoordinates.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/StressConvergence.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/Attainment.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Submission.DG.Topology.LoopSpace.RadialExtension
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.RadialStationarity
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Submission.DG.Analysis.Integration.Lp.Bilinear
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.LocalComparison
import Submission.DG.Topology.LoopSpace.AffineLift
import Submission.DG.Topology.LoopSpace.WeaklyMonotone
import Submission.DG.Analysis.Sobolev.Interpolation.BoundaryRecovery
import Submission.DG.Analysis.Calculus.SmoothExtension.BoundedDerivative
import Submission.DG.Geometry.Metric.Pullback.Continuity
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Integrability
import Submission.DG.Analysis.Sobolev.Euclidean.WitnessCongruence
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.Lipschitz
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.MinimizingSequence
import Submission.DG.Geometry.Metric.CompactSourceLipschitz
import Submission.DG.Geometry.Metric.Pullback.Coefficients
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.Retraction
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.Composition
import Submission.DG.Topology.Manifold.Embedding.CompactRetraction
import Submission.DG.Topology.LoopSpace.Regular
import Submission.DG.Analysis.Calculus.Periodic.Affine
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Metrizable.Urysohn
import Submission.DG.Geometry.MinimalSurface.Plateau.DiskDifferential
import Submission.DG.Analysis.Integration.Integral.ComplexDerivative
import Submission.DG.Analysis.Sobolev.Euclidean.Gradient.Complex
import Submission.DG.Geometry.Metric.Pullback.Retraction
import Mathlib.Analysis.Calculus.Rademacher
import Submission.DG.Geometry.Metric.SmoothLipschitz
import Submission.DG.Analysis.Sobolev.Euclidean.Gradient.QuadraticConvergence
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.Coordinates
import Submission.DG.Geometry.Measure.Area.ManifoldRademacherSource
import Submission.DG.Analysis.Sobolev.Euclidean.Gradient.QuadraticLowerSemicontinuity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Complex/RadialVariation.lean ======
section


noncomputable section

open MeasureTheory Set Filter
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

local notation "V" => EuclideanSpace ℝ (Fin 2)

def radialDiskStressCoefficient (ψ : ℝ → ℝ) (z : ℂ) (i j : Fin 2) : ℝ :=
  deriv ψ (Complex.arg z / (2 * Real.pi)) / 2 *
    ((Complex.orthonormalBasisOneI.repr (radialDirection z : ℂ)) i *
        (Complex.orthonormalBasisOneI.repr (radialDirection z : ℂ)) j -
      (Complex.orthonormalBasisOneI.repr (Complex.I * (radialDirection z : ℂ))) i *
        (Complex.orthonormalBasisOneI.repr (Complex.I * (radialDirection z : ℂ))) j)

theorem measurable_radialDiskStressCoefficient (ψ : ℝ → ℝ) (i j : Fin 2) :
    Measurable (fun z => radialDiskStressCoefficient ψ z i j) := by
  have hR (k : Fin 2) : Measurable (fun z : ℂ =>
      (Complex.orthonormalBasisOneI.repr (radialDirection z : ℂ)) k) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) k).measurable.comp
      (Complex.orthonormalBasisOneI.repr.continuous.measurable.comp
        measurable_coe_radialDirection)
  have hT (k : Fin 2) : Measurable (fun z : ℂ =>
      (Complex.orthonormalBasisOneI.repr (Complex.I * (radialDirection z : ℂ))) k) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) k).measurable.comp
      (Complex.orthonormalBasisOneI.repr.continuous.measurable.comp
        (measurable_coe_radialDirection.const_mul Complex.I))
  exact (((measurable_deriv ψ).comp
    (Complex.measurable_arg.div_const (2 * Real.pi))).div_const 2).mul
      ((hR i).mul (hR j) |>.sub ((hT i).mul (hT j)))

theorem norm_radialDiskStressCoefficient_le {ψ : ℝ → ℝ} {C : ℝ≥0}
    (hψ : LipschitzWith C ψ) (z : ℂ) (i j : Fin 2) :
    ‖radialDiskStressCoefficient ψ z i j‖ ≤ C := by
  let R := Complex.orthonormalBasisOneI.repr (radialDirection z : ℂ)
  let T := Complex.orthonormalBasisOneI.repr (Complex.I * (radialDirection z : ℂ))
  have hR (k : Fin 2) : |R k| ≤ 1 := by
    have h := PiLp.norm_apply_le R k
    simpa only [R, Real.norm_eq_abs, LinearIsometryEquiv.norm_map,
      Circle.norm_coe] using h
  have hT (k : Fin 2) : |T k| ≤ 1 := by
    have h := PiLp.norm_apply_le T k
    simpa only [T, Real.norm_eq_abs, LinearIsometryEquiv.norm_map,
      norm_mul, Complex.norm_I, Circle.norm_coe, one_mul] using h
  have hRmul : |R i * R j| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (R i), abs_nonneg (R j), hR i, hR j,
      mul_le_mul (hR i) (hR j) (abs_nonneg (R j)) (by norm_num)]
  have hTmul : |T i * T j| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (T i), abs_nonneg (T j), hT i, hT j,
      mul_le_mul (hT i) (hT j) (abs_nonneg (T j)) (by norm_num)]
  have hdiff : |R i * R j - T i * T j| ≤ 2 :=
    (abs_sub (R i * R j) (T i * T j)).trans (by linarith)
  have ha : |deriv ψ (Complex.arg z / (2 * Real.pi))| ≤ (C : ℝ) :=
    norm_deriv_le_of_lipschitz hψ
  change |deriv ψ (Complex.arg z / (2 * Real.pi)) / 2 *
    (R i * R j - T i * T j)| ≤ C
  rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ ((C : ℝ) / 2) * 2 :=
      mul_le_mul (div_le_div_of_nonneg_right ha (by norm_num)) hdiff
        (abs_nonneg _) (by positivity)
    _ = C := by ring

theorem radial_quadratic_variation_eq_sum (ψ : ℝ → ℝ) (z : ℂ)
    (Q : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :
    deriv ψ (Complex.arg z / (2 * Real.pi)) *
      (Q (radialDirection z) (radialDirection z) -
        Q (Complex.I * (radialDirection z : ℂ))
          (Complex.I * (radialDirection z : ℂ))) / 2 =
      ∑ i : Fin 2, ∑ j : Fin 2, radialDiskStressCoefficient ψ z i j *
        Q (Complex.orthonormalBasisOneI i) (Complex.orthonormalBasisOneI j) := by
  rw [bilinear_quadratic_sub_quarter_turn]
  simp only [Fin.sum_univ_two, radialDiskStressCoefficient,
    Complex.orthonormalBasisOneI_repr_apply, Complex.coe_orthonormalBasisOneI,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.I_mul_re, Complex.I_mul_im]
  ring

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Analysis/Complex/RadialVariation.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Integral/WeightedDerivativePairing.lean ======
section


noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] [SecondCountableTopology F]

theorem integrableOn_bilinear_fderiv_of_lipschitz
    {f : ℂ → F} {L : ℝ≥0} (hf : LipschitzWith L f)
    {D : Set ℂ} (hD : MeasurableSet D) (hDfinite : volume D ≠ ∞)
    {K : Set F} (hK : IsCompact K) (hfK : MapsTo f D K)
    (A : F → F →L[ℝ] F →L[ℝ] ℝ) (hA : ContinuousOn A K) (v w : ℂ) :
    IntegrableOn (fun z => A (f z) (fderiv ℝ f z v) (fderiv ℝ f z w)) D := by
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDfinite
  have hder (d : ℂ) : MemLp (fun z => fderiv ℝ f z d) 2 (volume.restrict D) := by
    apply MemLp.of_bound (measurable_fderiv_apply_const ℝ f d).aestronglyMeasurable
      ((L : ℝ) * ‖d‖)
    exact Eventually.of_forall fun z => ((fderiv ℝ f z).le_opNorm d).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg d))
  have hAf : ContinuousOn (fun z => A (f z)) D :=
    hA.comp hf.continuous.continuousOn hfK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hA
  apply integrable_bilinear_of_apply_aestronglyMeasurable (fun z => A (f z))
    (fun a b => ((hAf.clm_apply continuousOn_const).clm_apply
      continuousOn_const).aestronglyMeasurable hD) (C := C) _ (hder v) (hder w)
  filter_upwards [ae_restrict_mem hD] with z hz
  exact hC (f z) (hfK hz)

theorem integrableOn_weighted_bilinear_fderiv_of_lipschitz
    {f : ℂ → F} {L : ℝ≥0} (hf : LipschitzWith L f)
    {D : Set ℂ} (hD : MeasurableSet D) (hDfinite : volume D ≠ ∞)
    {K : Set F} (hK : IsCompact K) (hfK : MapsTo f D K)
    (A : F → F →L[ℝ] F →L[ℝ] ℝ) (hA : ContinuousOn A K)
    {weight : ℂ → ℝ} (hweight : AEStronglyMeasurable weight (volume.restrict D))
    {C : ℝ} (hbound : ∀ᵐ z ∂volume.restrict D, ‖weight z‖ ≤ C) (v w : ℂ) :
    IntegrableOn (fun z => weight z *
      A (f z) (fderiv ℝ f z v) (fderiv ℝ f z w)) D := by
  exact (integrableOn_bilinear_fderiv_of_lipschitz hf hD hDfinite hK hfK A hA v w).bdd_mul
    hweight hbound

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Integral/WeightedDerivativePairing.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/BoundaryRecovery.lean ======
section


section

noncomputable section

open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

theorem exists_disk_competitors_of_eventually_target_valued_recovery
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F} (hΦ : Continuous Φ)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ)
    (γ : freeLoop M) (f : ℕ → ℂ → F) (K : ℕ → ℝ≥0)
    (hf : ∀ n, LipschitzWith (K n) (f n))
    (hfK : ∀ᶠ n in atTop, MapsTo (f n) (Metric.closedBall (0 : ℂ) 1) (range Φ))
    (ψ : ℕ → CircleDeg1Lift) (hψ : ∀ n, Continuous (ψ n))
    (htrace : ∀ n t, f n (circleMap 0 1 (2 * Real.pi * t)) =
      Φ (γ ((ψ n t : ℝ) : loopCircle)))
    {I : ℝ} (henergy : Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) 1,
      (pullbackMetricCoefficients g r (f n z) (fderiv ℝ (f n) z 1) (fderiv ℝ (f n) z 1) +
        pullbackMetricCoefficients g r (f n z)
          (fderiv ℝ (f n) z Complex.I) (fderiv ℝ (f n) z Complex.I)) / 2) atTop (𝓝 I)) :
    ∃ (N : ℕ) (w : ℕ → C(closedDisk, M)) (τ : ℕ → C(loopCircle, loopCircle)),
      (∀ k, τ k = affineCircleMap (ψ (k + N)) (hψ (k + N)) (ψ (k + N)).map_add_one) ∧
      (∀ k (t : ℝ), τ k (t : loopCircle) = ((ψ (k + N) t : ℝ) : loopCircle)) ∧
      (∀ k z, w k z = r (f (k + N) z)) ∧
      (∀ k z, Φ (w k z) = f (k + N) z) ∧
      (∀ k, IsWeaklyMonotoneOnce (τ k)) ∧
      (∀ k, diskTrace (w k) = γ.comp (τ k)) ∧
      (∀ k, w k ∈ weaklyMonotoneDiskCompetitors g γ) ∧
      Tendsto (fun k => riemannianDiskEnergy g (w k)) atTop (𝓝 I) ∧
      sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
        weaklyMonotoneDiskCompetitors g γ) ≤ I := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp hfK
  let τ (k : ℕ) := affineCircleMap (ψ (k + N)) (hψ (k + N)) (ψ (k + N)).map_add_one
  have hτ (k : ℕ) : IsWeaklyMonotoneOnce (τ k) :=
    ⟨ψ (k + N), hψ (k + N), fun _ => rfl,
      Or.inl ⟨(ψ (k + N)).monotone, (ψ (k + N)).map_add_one⟩⟩
  have htr (k : ℕ) (θ : loopCircle) : f (k + N) (diskBoundary θ) = Φ (γ (τ k θ)) := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    simpa only [τ, affineCircleMap_coe, diskBoundary_coe, circleMap_zero,
      Complex.ofReal_one, one_mul] using htrace (k + N) t
  obtain ⟨C, hC⟩ := exists_riemannian_lipschitz_disk_of_lipschitz_retraction
    g hΦ hU hr hΦU hleft
  have hproduce (k : ℕ) := hC (f (k + N)) (K (k + N)) (hf (k + N))
    (hN (k + N) (Nat.le_add_left _ _)) γ (τ k) (htr k)
  choose w hwr hΦw hwLip hwTrace hwInt hfInt hwEnergy using hproduce
  have hwmem (k : ℕ) : w k ∈ weaklyMonotoneDiskCompetitors g γ :=
    ⟨⟨τ k, hτ k, hwTrace k⟩, C * K (k + N), hwLip k⟩
  have hlim : Tendsto (fun k => riemannianDiskEnergy g (w k)) atTop (𝓝 I) := by
    have h := henergy.comp (tendsto_add_atTop_nat N)
    have heq (k : ℕ) : riemannianDiskEnergy g (w k) =
        ∫ z in Metric.closedBall (0 : ℂ) 1,
          (pullbackMetricCoefficients g r (f (k + N) z)
              (fderiv ℝ (f (k + N)) z 1) (fderiv ℝ (f (k + N)) z 1) +
            pullbackMetricCoefficients g r (f (k + N) z)
              (fderiv ℝ (f (k + N)) z Complex.I) (fderiv ℝ (f (k + N)) z Complex.I)) / 2 :=
      hwEnergy k
    apply h.congr'
    exact Eventually.of_forall fun k => (heq k).symm
  have hbound : BddBelow ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
      weaklyMonotoneDiskCompetitors g γ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨v, _, rfl⟩
    exact riemannianDiskEnergy_nonneg g v
  have hInf (k : ℕ) : sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
      weaklyMonotoneDiskCompetitors g γ) ≤ riemannianDiskEnergy g (w k) :=
    csInf_le hbound (mem_image_of_mem _ (hwmem k))
  exact ⟨N, w, τ, fun _ => rfl, fun _ _ => rfl, hwr, hΦw, hτ, hwTrace, hwmem, hlim,
    ge_of_tendsto hlim (Eventually.of_forall hInf)⟩

end DifferentialGeometry.Geometry

end

noncomputable section

open Manifold Set Metric Filter MeasureTheory
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

theorem exists_weakly_monotone_disks_tendsto_energy_of_continuous_disk
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ)
    (γ : freeLoop M) {KΓ : ℝ≥0}
    (hΓ : LipschitzWith KΓ (fun t : ℝ => Φ (γ (t : loopCircle))))
    (q : C(closedDisk, M))
    (hq : ContDiffOn ℝ 1 (Φ ∘ diskExtension q) (ball (0 : ℂ) 1))
    (hE : IntegrableOn (fun z => ‖fderiv ℝ (Φ ∘ diskExtension q) z‖ ^ 2) (ball (0 : ℂ) 1))
    (τ : C(loopCircle, loopCircle)) (hτ : IsWeaklyMonotoneOnce τ)
    (hτ0 : τ 0 = 0) (hτ1 : τ ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle))
    (hτ2 : τ ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle))
    (htrace : diskTrace q = γ.comp τ) :
    ∃ (qn : ℕ → C(closedDisk, M)) (τn : ℕ → C(loopCircle, loopCircle)),
      (∀ n, qn n ∈ weaklyMonotoneDiskCompetitors g γ) ∧
      (∀ n, IsWeaklyMonotoneOnce (τn n) ∧ τn n 0 = 0 ∧
        τn n ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle) ∧
        τn n ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle)) ∧
      (∀ n, diskTrace (qn n) = γ.comp (τn n)) ∧
      TendstoUniformly (fun n (z : closedDisk) => Φ (qn n z)) (fun z => Φ (q z)) atTop ∧
      TendstoUniformly (fun n t => τn n t) τ atTop ∧
      Tendsto (fun n => riemannianDiskEnergy g (qn n)) atTop (𝓝 (riemannianDiskEnergy g q)) ∧
      sInf ((fun u : C(closedDisk, M) => riemannianDiskEnergy g u) ''
        weaklyMonotoneDiskCompetitors g γ) ≤ riemannianDiskEnergy g q := by
  let f : ℂ → F := Φ ∘ diskExtension q
  have hfc : Continuous f :=
    hΦ.continuous.comp (q.continuous.comp diskRetraction_lipschitz.continuous)
  have hfK : MapsTo f (closedBall (0 : ℂ) 1) (range Φ) := fun z _ => mem_range_self _
  have hK : IsCompact (range Φ) := isCompact_range hΦ.continuous
  have hret : ContDiffOn ℝ ∞ (Φ ∘ r) U := (hΦ.comp_contMDiffOn hr).contDiffOn
  have hretK : MapsTo (Φ ∘ r) U (range Φ) := fun y _ => mem_range_self _
  have hretfix : ∀ y ∈ range Φ, (Φ ∘ r) y = y := by
    rintro y ⟨x, rfl⟩
    exact congrArg Φ (hleft x)
  obtain ⟨V, T, L, hV, hKV, _, _, hT, _, hL0, hL, hTK, hfix⟩ :=
    exists_contDiff_retraction_extension_fderiv_bound hK hU hΦU (Φ ∘ r) hret hretK hretfix
  obtain ⟨ψ₀, hψc, hψlift, hψmono, hψper, hψ0, hψ1, hψ2⟩ :=
    hτ.exists_monotone_lift_of_three_fixed_points (by norm_num : (0 : ℝ) < 1 / 3)
      (by norm_num : (1 / 3 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)
      hτ0 hτ1 hτ2
  let ψ : CircleDeg1Lift := ⟨⟨ψ₀, hψmono⟩, hψper⟩
  let Γ : ℝ → F := fun t => Φ (γ (t : loopCircle))
  have hΓper : Function.Periodic Γ 1 := by
    intro t
    dsimp only [Γ]
    rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
  have htr (s : ℝ) : f (circleMap 0 1 (2 * Real.pi * s)) = Γ (ψ s) := by
    have hc : circleMap 0 1 (2 * Real.pi * s) = (diskBoundary (s : loopCircle) : ℂ) := by
      simp only [circleMap_zero, diskBoundary_coe, Complex.ofReal_one, one_mul]
    change Φ (diskExtension q _) = Φ (γ (ψ s : loopCircle))
    rw [hc, diskExtension_coe]
    change Φ (q (diskBoundary (s : loopCircle))) = Φ (γ (ψ₀ s : loopCircle))
    rw [hψlift]
    exact congrArg Φ (congrArg (fun u : C(loopCircle, M) => u (s : loopCircle)) htrace)
  obtain ⟨fn, ψn, a, hfnLip, hψnLip, _, hmarks, hψnconv, hfnTrace, _, _, _,
      hfnK, hfnUniform, hfnEnergy⟩ :=
    exists_periodic_boundary_energy_recovery hK hV hKV f hfc.continuousOn hq hfK hE
      Γ hΓ hΓper ψ hψc htr T
      (hT.differentiable (by simp)) (LT := Real.toNNReal L)
      (fun y => (hL y).trans (Real.le_coe_toNNReal L)) hfix hTK
  let A := pullbackMetricCoefficients g r
  have hA : ContinuousOn A (range Φ) :=
    (continuousOn_pullback_metric_coefficients_of_contMDiffOn_one g hU
      (hr.of_le (by simp))).mono hΦU
  have hvalue : (∫ z in closedBall (0 : ℂ) 1,
      (A (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
        A (f z) (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2) =
        riemannianDiskEnergy g q := by
    apply integral_congr_ae
    filter_upwards [ae_disk_interior] with z hz
    have hd : DifferentiableAt ℝ f z :=
      (hq.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
    have hdr : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) r (f z) :=
      (hr.contMDiffAt (hU.mem_nhds (hΦU (mem_range_self (diskExtension q z))))).mdifferentiableAt
        (by simp)
    have heq : r ∘ f = diskExtension q := by
      funext x
      exact hleft (diskExtension q x)
    have hchain := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, F))
      (I'' := 𝓘(ℝ, E)) z hdr hd.mdifferentiableAt
    rw [mfderiv_eq_fderiv, heq] at hchain
    dsimp only [A, diskMapEnergyDensity, diskMapPartial, pullbackMetricCoefficients_apply]
    rw [hchain]
    have hp : r (f z) = diskExtension q z := hleft (diskExtension q z)
    rw [hp]
    rfl
  have henergy := hfnEnergy A hA
  rw [hvalue] at henergy
  choose Kn hKn using hfnLip
  obtain ⟨N, qn, τn, _, hτnLift, _, hΦqn, hτn, hqnTrace, hqn, hqnEnergy, hInf⟩ :=
    exists_disk_competitors_of_eventually_target_valued_recovery g hΦ.continuous hU
      (hr.of_le (by simp)) hΦU hleft γ fn Kn hKn hfnK ψn
      (fun n => (hψnLip n).continuous) hfnTrace henergy
  have hqUniform : TendstoUniformly (fun n (z : closedDisk) => Φ (qn n z))
      (fun z => Φ (q z)) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have he := (Metric.tendstoUniformlyOn_iff.mp hfnUniform) ε hε
    filter_upwards [(tendsto_add_atTop_nat N).eventually he] with n hn z
    have h := hn z z.property
    simpa only [hΦqn, f, Function.comp_apply, diskExtension_coe] using h
  have hτUniform : TendstoUniformly (fun n t => τn n t) τ atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have he := (Metric.tendstoUniformly_iff.mp hψnconv) ε hε
    filter_upwards [(tendsto_add_atTop_nat N).eventually he] with n hn θ
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [hτnLift, ← hψlift]
    have hdist := loopCircle_projection_lipschitz.dist_le_mul (ψ t) (ψn (n + N) t)
    have hdist' : dist (ψ t : loopCircle) (ψn (n + N) t : loopCircle) ≤
        dist (ψ t) (ψn (n + N) t) := by
      simpa only [NNReal.coe_one, one_mul] using hdist
    exact hdist'.trans_lt (hn t)
  refine ⟨qn, τn, hqn, ?_, hqnTrace, hqUniform, hτUniform, hqnEnergy, hInf⟩
  intro n
  refine ⟨hτn n, ?_, ?_, ?_⟩
  · have h := hτnLift n 0
    rw [(hmarks (n + N)).1] at h
    change τn n ((0 : ℝ) : loopCircle) = (ψ₀ 0 : loopCircle) at h
    simpa only [hψ0, AddCircle.coe_zero] using h
  · rw [hτnLift n (1 / 3), (hmarks (n + N)).2.1]
    change (ψ₀ (1 / 3) : loopCircle) = ((1 / 3 : ℝ) : loopCircle)
    rw [hψ1]
  · rw [hτnLift n (2 / 3), (hmarks (n + N)).2.2]
    change (ψ₀ (2 / 3) : loopCircle) = ((2 / 3 : ℝ) : loopCircle)
    rw [hψ2]

end DifferentialGeometry.Geometry

end

noncomputable section

open Manifold Set Metric Filter MeasureTheory
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι

theorem exists_weakly_monotone_disks_tendsto_energy_of_weak_representative
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ)
    (γ : freeLoop M) {KΓ : ℝ≥0}
    (hΓ : LipschitzWith KΓ (fun t : ℝ => Φ (γ (t : loopCircle))))
    (w : V → F) (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (ball (0 : V) 1))
    (v : V → F) (hvc : ContDiffOn ℝ 1 v (ball (0 : V) 1))
    (hvw : v =ᵐ[volume.restrict (ball (0 : V) 1)] w)
    (hvK : MapsTo v (ball (0 : V) 1) (range Φ))
    (q : C(closedDisk, M))
    (hq : ∀ z ∈ ball (0 : ℂ) 1, diskExtension q z = r (v (Complex.orthonormalBasisOneI.repr z)))
    (τ : C(loopCircle, loopCircle)) (hτ : IsWeaklyMonotoneOnce τ)
    (hτ0 : τ 0 = 0) (hτ1 : τ ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle))
    (hτ2 : τ ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle))
    (htrace : diskTrace q = γ.comp τ) :
    ∃ (qn : ℕ → C(closedDisk, M)) (τn : ℕ → C(loopCircle, loopCircle)),
      (∀ n, qn n ∈ weaklyMonotoneDiskCompetitors g γ) ∧
      (∀ n, IsWeaklyMonotoneOnce (τn n) ∧ τn n 0 = 0 ∧
        τn n ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle) ∧
        τn n ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle)) ∧
      (∀ n, diskTrace (qn n) = γ.comp (τn n)) ∧
      TendstoUniformly (fun n (z : closedDisk) => Φ (qn n z)) (fun z => Φ (q z)) atTop ∧
      TendstoUniformly (fun n t => τn n t) τ atTop ∧
      Tendsto (fun n => riemannianDiskEnergy g (qn n)) atTop (𝓝 (riemannianDiskEnergy g q)) ∧
      sInf ((fun u : C(closedDisk, M) => riemannianDiskEnergy g u) ''
        weaklyMonotoneDiskCompetitors g γ) ≤ riemannianDiskEnergy g q := by
  let e := Complex.orthonormalBasisOneI.repr
  let f : ℂ → F := Φ ∘ diskExtension q
  have hemap : MapsTo e (ball (0 : ℂ) 1) (ball (0 : V) 1) := by
    intro z hz
    simpa only [mem_ball, dist_zero_right, e.norm_map] using hz
  have heq : EqOn f (v ∘ e) (ball (0 : ℂ) 1) := by
    intro z hz
    change Φ (diskExtension q z) = v (e z)
    rw [hq z hz]
    obtain ⟨p, hp⟩ := hvK (hemap hz)
    rw [← hp, hleft]
  have hvce : ContDiffOn ℝ 1 (v ∘ e) (ball (0 : ℂ) 1) :=
    hvc.comp e.contDiff.contDiffOn hemap
  have hfc : ContDiffOn ℝ 1 f (ball (0 : ℂ) 1) := hvce.congr heq
  let hv (i : ι) : DeGiorgi.MemW1pWitness 2 (fun x => v x i) (ball (0 : V) 1) :=
    (hw i).congr (hvw.symm.mono fun x hx => congrArg (fun z : F => z i) hx)
  have hi :=
    Analysis.Sobolev.Euclidean.integrableOn_norm_fderiv_comp_complex_repr_sq_of_contDiffOn_of_memW12
    hv hvc
  have hfi : IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) (ball (0 : ℂ) 1) := by
    apply hi.congr
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
    have hgerm : f =ᶠ[𝓝 z] v ∘ e := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      exact heq hy
    rw [hgerm.fderiv_eq]
  exact exists_weakly_monotone_disks_tendsto_energy_of_continuous_disk
    g hΦ hU hr hΦU hleft γ hΓ q hfc hfi τ hτ hτ0 hτ1 hτ2 htrace

end DifferentialGeometry.Geometry

end

end

section

noncomputable section

open Manifold Filter Set MeasureTheory
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T3Space M] [PreconnectedSpace M]

theorem exists_disk_competitors_of_eventually_compact_source_recovery
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {r : F → M} {U K : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 r U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (γ : freeLoop M) (f : ℕ → ℂ → F) (L : ℕ → ℝ≥0)
    (hf : ∀ n, LipschitzWith (L n) (f n))
    (hfK : ∀ᶠ n in atTop, MapsTo (f n) (Metric.closedBall (0 : ℂ) 1) K)
    (ψ : ℕ → CircleDeg1Lift) (hψ : ∀ n, Continuous (ψ n))
    (htrace : ∀ n t, r (f n (circleMap 0 1 (2 * Real.pi * t))) =
      γ ((ψ n t : ℝ) : loopCircle))
    {I : ℝ} (henergy : Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) 1,
      (pullbackMetricCoefficients g r (f n z) (fderiv ℝ (f n) z 1) (fderiv ℝ (f n) z 1) +
        pullbackMetricCoefficients g r (f n z)
          (fderiv ℝ (f n) z Complex.I) (fderiv ℝ (f n) z Complex.I)) / 2) atTop (𝓝 I)) :
    ∃ (N : ℕ) (w : ℕ → C(closedDisk, M)) (τ : ℕ → C(loopCircle, loopCircle)),
      (∀ k, MapsTo (f (k + N)) (Metric.closedBall (0 : ℂ) 1) K) ∧
      (∀ k (t : ℝ), τ k (t : loopCircle) = ((ψ (k + N) t : ℝ) : loopCircle)) ∧
      (∀ k z, w k z = r (f (k + N) z)) ∧
      (∀ k, IsWeaklyMonotoneOnce (τ k)) ∧
      (∀ k, diskTrace (w k) = γ.comp (τ k)) ∧
      (∀ k, w k ∈ weaklyMonotoneDiskCompetitors g γ) ∧
      Tendsto (fun k => riemannianDiskEnergy g (w k)) atTop (𝓝 I) ∧
      sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
        weaklyMonotoneDiskCompetitors g γ) ≤ I := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp hfK
  let τ (k : ℕ) := affineCircleMap (ψ (k + N)) (hψ (k + N)) (ψ (k + N)).map_add_one
  have hτ (k : ℕ) : IsWeaklyMonotoneOnce (τ k) :=
    ⟨ψ (k + N), hψ (k + N), fun _ => rfl,
      Or.inl ⟨(ψ (k + N)).monotone, (ψ (k + N)).map_add_one⟩⟩
  have htr (k : ℕ) (θ : loopCircle) : r (f (k + N) (diskBoundary θ)) = γ (τ k θ) := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    simpa only [τ, affineCircleMap_coe, diskBoundary_coe, circleMap_zero,
      Complex.ofReal_one, one_mul] using htrace (k + N) t
  obtain ⟨C, hC⟩ := exists_riemannian_lipschitz_disk_of_compact_source g hU hr hK hKU
  have hproduce (k : ℕ) := hC (f (k + N)) (L (k + N)) (hf (k + N))
    (hN (k + N) (Nat.le_add_left _ _)) γ (τ k) (htr k)
  choose w hwr hwLip hwTrace hwInt hfInt hwEnergy using hproduce
  have hwmem (k : ℕ) : w k ∈ weaklyMonotoneDiskCompetitors g γ :=
    ⟨⟨τ k, hτ k, hwTrace k⟩, C * L (k + N), hwLip k⟩
  have hlim : Tendsto (fun k => riemannianDiskEnergy g (w k)) atTop (𝓝 I) := by
    have h := henergy.comp (tendsto_add_atTop_nat N)
    apply h.congr'
    exact Eventually.of_forall fun k => (hwEnergy k).symm
  have hbound : BddBelow ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
      weaklyMonotoneDiskCompetitors g γ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨v, _, rfl⟩
    exact riemannianDiskEnergy_nonneg g v
  have hInf (k : ℕ) : sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
      weaklyMonotoneDiskCompetitors g γ) ≤ riemannianDiskEnergy g (w k) :=
    csInf_le hbound (mem_image_of_mem _ (hwmem k))
  exact ⟨N, w, τ, (fun k => hN (k + N) (Nat.le_add_left _ _)),
    fun _ _ => rfl, hwr, hτ, hwTrace, hwmem, hlim,
    ge_of_tendsto hlim (Eventually.of_forall hInf)⟩

end DifferentialGeometry.Geometry

end

end

section

noncomputable section

open Manifold Set Metric Filter MeasureTheory
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M] [PreconnectedSpace M]

theorem exists_weakly_monotone_disks_tendsto_energy_in_embedding_neighborhood
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {N : Set M} (hN : IsOpen N)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r U)
    (hΦU : Φ '' N ⊆ U) (hleft : ∀ x ∈ N, r (Φ x) = x)
    (γ : freeLoop M) {KΓ : ℝ≥0}
    (hΓ : LipschitzWith KΓ (fun t : ℝ => Φ (γ (t : loopCircle))))
    (q : C(closedDisk, M)) (hqN : range q ⊆ N)
    (hq : ContDiffOn ℝ 1 (Φ ∘ diskExtension q) (ball (0 : ℂ) 1))
    (hE : IntegrableOn (fun z => ‖fderiv ℝ (Φ ∘ diskExtension q) z‖ ^ 2) (ball (0 : ℂ) 1))
    (τ : C(loopCircle, loopCircle)) (hτ : IsWeaklyMonotoneOnce τ)
    (hτ0 : τ 0 = 0) (hτ1 : τ ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle))
    (hτ2 : τ ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle))
    (htrace : diskTrace q = γ.comp τ) :
    ∃ (qn : ℕ → C(closedDisk, M)) (τn : ℕ → C(loopCircle, loopCircle)) (a : ℕ → ℝ),
      (∀ n, qn n ∈ weaklyMonotoneDiskCompetitors g γ) ∧
      (∀ n, IsWeaklyMonotoneOnce (τn n) ∧ τn n 0 = 0 ∧
        τn n ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle) ∧
        τn n ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle)) ∧
      (∀ n, diskTrace (qn n) = γ.comp (τn n)) ∧
      (∀ n, a n ∈ Ioo (0 : ℝ) 1) ∧ Tendsto a atTop (𝓝 1) ∧
      (∀ n, EqOn (diskExtension (qn n)) (diskExtension q) (closedBall (0 : ℂ) (a n))) ∧
      TendstoUniformly (fun n (z : closedDisk) => Φ (qn n z)) (fun z => Φ (q z)) atTop ∧
      TendstoUniformly (fun n t => τn n t) τ atTop ∧
      Tendsto (fun n => riemannianDiskEnergy g (qn n)) atTop (𝓝 (riemannianDiskEnergy g q)) ∧
      sInf ((fun u : C(closedDisk, M) => riemannianDiskEnergy g u) ''
        weaklyMonotoneDiskCompetitors g γ) ≤ riemannianDiskEnergy g q := by
  let f : ℂ → F := Φ ∘ diskExtension q
  let K : Set F := range (fun z : closedDisk => Φ (q z))
  have hfc : Continuous f :=
    hΦ.continuous.comp (q.continuous.comp diskRetraction_lipschitz.continuous)
  have hfK : MapsTo f (closedBall (0 : ℂ) 1) K := by
    intro z hz
    exact ⟨diskRetraction z, rfl⟩
  have hK : IsCompact K := isCompact_range (hΦ.continuous.comp q.continuous)
  let U₀ := U ∩ r ⁻¹' N
  have hU₀ : IsOpen U₀ := hr.continuousOn.isOpen_inter_preimage hU hN
  have hKU₀ : K ⊆ U₀ := by
    rintro y ⟨z, rfl⟩
    have hzN := hqN (mem_range_self z)
    exact ⟨hΦU (mem_image_of_mem Φ hzN), by simpa only [mem_preimage, hleft _ hzN] using hzN⟩
  have hret : ContDiffOn ℝ ∞ (Φ ∘ r) U₀ :=
    ((hΦ.comp_contMDiffOn hr).contDiffOn).mono inter_subset_left
  have hretfix : ∀ y ∈ K, (Φ ∘ r) y = y := by
    rintro y ⟨z, rfl⟩
    exact congrArg Φ (hleft _ (hqN (mem_range_self z)))
  obtain ⟨V, K', T, L, hV, hKV, _, _, hT, _, _, hL, hK', hK'U₀, hK'R, hTK', hfix⟩ :=
    exists_contDiff_extension_compact_image_fderiv_bound hK hU₀ hKU₀ (Φ ∘ r) hret hretfix
  have hK'U : K' ⊆ U := fun y hy => (hK'U₀ hy).1
  have hright (y : F) (hy : y ∈ K') : Φ (r y) = y := by
    obtain ⟨x, hx, rfl⟩ := hK'R hy
    change Φ (r (Φ (r x))) = Φ (r x)
    rw [hleft _ hx.2]
  have hqleft (z : ℂ) : r (f z) = diskExtension q z :=
    hleft _ (hqN (mem_range_self (diskRetraction z)))
  obtain ⟨ψ₀, hψc, hψlift, hψmono, hψper, hψ0, hψ1, hψ2⟩ :=
    hτ.exists_monotone_lift_of_three_fixed_points (by norm_num : (0 : ℝ) < 1 / 3)
      (by norm_num : (1 / 3 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)
      hτ0 hτ1 hτ2
  let ψ : CircleDeg1Lift := ⟨⟨ψ₀, hψmono⟩, hψper⟩
  let Γ : ℝ → F := fun t => Φ (γ (t : loopCircle))
  have hΓper : Function.Periodic Γ 1 := by
    intro t
    dsimp only [Γ]
    rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
  have htr (s : ℝ) : f (circleMap 0 1 (2 * Real.pi * s)) = Γ (ψ s) := by
    have hc : circleMap 0 1 (2 * Real.pi * s) = (diskBoundary (s : loopCircle) : ℂ) := by
      simp only [circleMap_zero, diskBoundary_coe, Complex.ofReal_one, one_mul]
    change Φ (diskExtension q _) = Φ (γ (ψ s : loopCircle))
    rw [hc, diskExtension_coe]
    change Φ (q (diskBoundary (s : loopCircle))) = Φ (γ (ψ₀ s : loopCircle))
    rw [hψlift]
    exact congrArg Φ (congrArg (fun u : C(loopCircle, M) => u (s : loopCircle)) htrace)
  have hγN (t : ℝ) : γ (t : loopCircle) ∈ N := by
    obtain ⟨s, hs⟩ := (ψ.continuous_iff_surjective.mp hψc) t
    have hqs : q (diskBoundary (s : loopCircle)) = γ (ψ s : loopCircle) := by
      have ht := congrArg (fun u : C(loopCircle, M) => u (s : loopCircle)) htrace
      change q (diskBoundary (s : loopCircle)) = γ (τ (s : loopCircle)) at ht
      rw [← hψlift s] at ht
      exact ht
    rw [hs] at hqs
    rw [← hqs]
    exact hqN (mem_range_self _)
  obtain ⟨fn, ψn, a, hfnLip, hψnLip, _, hmarks, hψnconv, hfnTrace, ha, halim, hcore,
      hfnK, hfnUniform, hfnEnergy⟩ :=
    exists_periodic_boundary_energy_recovery_in_compact_neighborhood hK hK' hV hKV
      f hfc.continuousOn hq hfK hE Γ hΓ hΓper ψ hψc htr T
      (hT.differentiable (by simp)) (LT := Real.toNNReal L)
      (fun y => (hL y).trans (Real.le_coe_toNNReal L)) hfix hTK'
  let A := pullbackMetricCoefficients g r
  have hA : ContinuousOn A K' :=
    (continuousOn_pullback_metric_coefficients_of_contMDiffOn_one g hU
      (hr.of_le (by simp))).mono hK'U
  have hvalue : (∫ z in closedBall (0 : ℂ) 1,
      (A (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
        A (f z) (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2) =
        riemannianDiskEnergy g q := by
    apply integral_congr_ae
    filter_upwards [ae_disk_interior] with z hz
    have hd : DifferentiableAt ℝ f z :=
      (hq.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
    have hdr : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) r (f z) :=
      (hr.contMDiffAt (hU.mem_nhds (hKU₀ (hfK (ball_subset_closedBall hz))).1)).mdifferentiableAt
        (by simp)
    have heq : r ∘ f = diskExtension q := funext hqleft
    have hchain := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, F))
      (I'' := 𝓘(ℝ, E)) z hdr hd.mdifferentiableAt
    rw [mfderiv_eq_fderiv, heq] at hchain
    dsimp only [A, diskMapEnergyDensity, diskMapPartial, pullbackMetricCoefficients_apply]
    rw [hchain, hqleft]
    rfl
  have henergy := hfnEnergy A hA
  rw [hvalue] at henergy
  have hfnTraceM (n : ℕ) (t : ℝ) :
      r (fn n (circleMap 0 1 (2 * Real.pi * t))) = γ (ψn n t : loopCircle) := by
    rw [hfnTrace]
    exact hleft _ (hγN _)
  choose Kn hKn using hfnLip
  obtain ⟨k, qn, τn, hfnkK, hτnLift, hqnval, hτn, hqnTrace, hqn, hqnEnergy, hInf⟩ :=
    exists_disk_competitors_of_eventually_compact_source_recovery g hU
      (hr.of_le (by simp)) hK' hK'U γ fn Kn hKn hfnK ψn
      (fun n => (hψnLip n).continuous) hfnTraceM henergy
  have hΦqn (n : ℕ) (z : closedDisk) : Φ (qn n z) = fn (n + k) z := by
    rw [hqnval]
    exact hright _ (hfnkK n z.property)
  have hqncore (n : ℕ) : EqOn (diskExtension (qn n)) (diskExtension q)
      (closedBall (0 : ℂ) (a (n + k))) := by
    intro z hz
    have hzD : z ∈ closedBall (0 : ℂ) 1 :=
      closedBall_subset_closedBall (ha (n + k)).2.le hz
    calc
      diskExtension (qn n) z = qn n ⟨z, hzD⟩ := diskExtension_coe (qn n) ⟨z, hzD⟩
      _ = r (fn (n + k) z) := hqnval n ⟨z, hzD⟩
      _ = r (f z) := congrArg r (hcore (n + k) hz)
      _ = diskExtension q z := hqleft z
  have hqUniform : TendstoUniformly (fun n (z : closedDisk) => Φ (qn n z))
      (fun z => Φ (q z)) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have he := (Metric.tendstoUniformlyOn_iff.mp hfnUniform) ε hε
    filter_upwards [(tendsto_add_atTop_nat k).eventually he] with n hn z
    have h := hn z z.property
    simpa only [hΦqn, f, Function.comp_apply, diskExtension_coe] using h
  have hτUniform : TendstoUniformly (fun n t => τn n t) τ atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have he := (Metric.tendstoUniformly_iff.mp hψnconv) ε hε
    filter_upwards [(tendsto_add_atTop_nat k).eventually he] with n hn θ
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [hτnLift, ← hψlift]
    have hdist := loopCircle_projection_lipschitz.dist_le_mul (ψ t) (ψn (n + k) t)
    have hdist' : dist (ψ t : loopCircle) (ψn (n + k) t : loopCircle) ≤
        dist (ψ t) (ψn (n + k) t) := by
      simpa only [NNReal.coe_one, one_mul] using hdist
    exact hdist'.trans_lt (hn t)
  refine ⟨qn, τn, (fun n => a (n + k)), hqn, ?_, hqnTrace,
    (fun n => ha (n + k)), halim.comp (tendsto_add_atTop_nat k), hqncore,
    hqUniform, hτUniform, hqnEnergy, hInf⟩
  intro n
  refine ⟨hτn n, ?_, ?_, ?_⟩
  · have h := hτnLift n 0
    rw [(hmarks (n + k)).1] at h
    change τn n ((0 : ℝ) : loopCircle) = (ψ₀ 0 : loopCircle) at h
    simpa only [hψ0, AddCircle.coe_zero] using h
  · rw [hτnLift n (1 / 3), (hmarks (n + k)).2.1]
    change (ψ₀ (1 / 3) : loopCircle) = ((1 / 3 : ℝ) : loopCircle)
    rw [hψ1]
  · rw [hτnLift n (2 / 3), (hmarks (n + k)).2.2]
    change (ψ₀ (2 / 3) : loopCircle) = ((2 / 3 : ℝ) : loopCircle)
    rw [hψ2]


end DifferentialGeometry.Geometry

end

end

section

noncomputable section

open Manifold Set Metric Filter MeasureTheory
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M] [PreconnectedSpace M]

theorem exists_weakly_monotone_disks_tendsto_energy_of_contMDiffOn
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : freeLoop M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (fun t : ℝ => γ (t : loopCircle)))
    (q : C(closedDisk, M))
    (hq : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (diskExtension q) (ball (0 : ℂ) 1))
    (hE : IntegrableOn (diskMapEnergyDensity g (diskExtension q)) (closedBall (0 : ℂ) 1))
    (τ : C(loopCircle, loopCircle)) (hτ : IsWeaklyMonotoneOnce τ)
    (hτ0 : τ 0 = 0) (hτ1 : τ ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle))
    (hτ2 : τ ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle))
    (htrace : diskTrace q = γ.comp τ) :
    ∃ (qn : ℕ → C(closedDisk, M)) (τn : ℕ → C(loopCircle, loopCircle)) (a : ℕ → ℝ),
      (∀ n, qn n ∈ weaklyMonotoneDiskCompetitors g γ) ∧
      (∀ n, IsWeaklyMonotoneOnce (τn n) ∧ τn n 0 = 0 ∧
        τn n ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle) ∧
        τn n ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle)) ∧
      (∀ n, diskTrace (qn n) = γ.comp (τn n)) ∧
      (∀ n, a n ∈ Ioo (0 : ℝ) 1) ∧ Tendsto a atTop (𝓝 1) ∧
      (∀ n, EqOn (diskExtension (qn n)) (diskExtension q) (closedBall (0 : ℂ) (a n))) ∧
      TendstoUniformly (fun n t => τn n t) τ atTop ∧
      Tendsto (fun n => riemannianDiskEnergy g (qn n)) atTop (𝓝 (riemannianDiskEnergy g q)) ∧
      sInf ((fun u : C(closedDisk, M) => riemannianDiskEnergy g u) ''
        weaklyMonotoneDiskCompetitors g γ) ≤ riemannianDiskEnergy g q := by
  obtain ⟨N, m, Φ, r, U, hqN, hΦ, hΦsupp, _, _, hU, hΦU, hr, hleft⟩ :=
    exists_contMDiff_embedding_retraction_near_isCompact (I := 𝓘(ℝ, E))
      (isCompact_range q.continuous) (range_nonempty q)
  let Γ : ℝ → EuclideanSpace ℝ (Fin m) := fun t => Φ (γ (t : loopCircle))
  have hΓs : ContDiff ℝ 1 Γ := ((hΦ.of_le (by simp)).comp hγ).contDiff
  have hΓper : Function.Periodic Γ 1 := by
    intro t
    simp only [Γ, AddCircle.coe_add, AddCircle.coe_period, add_zero]
  have hΓdper : Function.Periodic (deriv Γ) 1 := by
    simpa only [iteratedDeriv_one] using periodic_iteratedDeriv hΓper 1
  obtain ⟨B, hB, hBd⟩ := exists_bound_of_continuous_unit_periodic
    (hΓs.continuous_deriv (by simp)) hΓdper
  have hΓLip : LipschitzWith (Real.toNNReal B) Γ :=
    lipschitzWith_of_nnnorm_deriv_le (hΓs.differentiable one_ne_zero)
      (fun t => (hBd t).trans (Real.le_coe_toNNReal B))
  have hqΦ : ContDiffOn ℝ 1 (Φ ∘ diskExtension q) (ball (0 : ℂ) 1) :=
    (((hΦ.of_le (by simp)).comp_contMDiffOn hq)).contDiffOn
  have hEΦ := integrableOn_norm_fderiv_comp_of_hasCompactSupport_of_disk_energy g
    (hΦ.of_le (by simp)) hΦsupp hq (hE.mono_set ball_subset_closedBall)
  obtain ⟨qn, τn, a, hqn, hτn, htr, ha, halim, hcore, _, hτlim, helim, hinf⟩ :=
    exists_weakly_monotone_disks_tendsto_energy_in_embedding_neighborhood g hΦ N.isOpen
      hU hr hΦU hleft γ hΓLip q hqN hqΦ hEΦ τ hτ hτ0 hτ1 hτ2 htrace
  exact ⟨qn, τn, a, hqn, hτn, htr, ha, halim, hcore, hτlim, helim, hinf⟩

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/BoundaryRecovery.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/WeakPullback.lean ======
section


noncomputable section
open Set Filter MeasureTheory Manifold
open scoped ENNReal Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [Fintype ι] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι

theorem integral_diskMapEnergyDensity_comp_eq_weak_pullback_energy
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {r : F → M} {U K : Set F}
    (hU : IsOpen U) (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 r U)
    (hK : IsCompact K) (hKU : K ⊆ U) {R : ℝ} {v : V → F}
    (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) (Metric.ball 0 R))
    (hvc : ContDiffOn ℝ 1 v (Metric.ball 0 R)) (hvK : MapsTo v (Metric.ball 0 R) K) :
    IntegrableOn (diskMapEnergyDensity g (fun z => r (v (Complex.orthonormalBasisOneI.repr z))))
        (Metric.ball (0 : ℂ) R) ∧
      (∫ z in Metric.ball (0 : ℂ) R,
        diskMapEnergyDensity g (fun z => r (v (Complex.orthonormalBasisOneI.repr z))) z) =
        (∑ j : Fin 2, ∫ x in Metric.ball (0 : V) R, pullbackMetricCoefficients g r (v x)
          (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))) / 2 := by
  let e := Complex.orthonormalBasisOneI.repr
  let A : F → (F →L[ℝ] F →L[ℝ] ℝ) := pullbackMetricCoefficients g r
  let G (j : Fin 2) (x : V) : F := WithLp.toLp 2 fun i => (hv i).weakGrad x j
  have hpre : e ⁻¹' Metric.ball (0 : V) R = Metric.ball (0 : ℂ) R := by
    ext x
    simp only [mem_preimage, Metric.mem_ball, dist_zero_right, e.norm_map]
  have hmp : MeasurePreserving e (volume.restrict (Metric.ball (0 : ℂ) R))
      (volume.restrict (Metric.ball (0 : V) R)) := by
    have hh := e.measurePreserving.restrict_preimage (s := Metric.ball (0 : V) R)
      Metric.isOpen_ball.measurableSet
    rwa [hpre] at hh
  have hgrad (i : ι) : (hv i).weakGrad =ᵐ[volume.restrict (Metric.ball (0 : V) R)]
      DeGiorgi.smoothGradField (fun x => v x i) :=
    (hv i).weakGrad_ae_eq_smoothGradField (by norm_num) Metric.isOpen_ball
      ((contDiff_piLp_apply (p := 2) (i := i)).comp_contDiffOn hvc)
  have hcols : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) R), ∀ j,
      G j x = fderiv ℝ v x (EuclideanSpace.single j 1) := by
    filter_upwards [ae_all_iff.mpr hgrad, ae_restrict_mem Metric.isOpen_ball.measurableSet]
      with x hx hxB
    intro j
    ext i
    have hd : DifferentiableAt ℝ v x :=
      (hvc.contDiffAt (Metric.isOpen_ball.mem_nhds hxB)).differentiableAt one_ne_zero
    let L : F →L[ℝ] ℝ := PiLp.proj 2 (fun _ : ι => ℝ) i
    have hh := L.hasFDerivAt.comp x hd.hasFDerivAt
    change (hv i).weakGrad x j = (fderiv ℝ v x (EuclideanSpace.single j 1)) i
    rw [hx i]
    change fderiv ℝ (L ∘ v) x (EuclideanSpace.single j 1) = _
    rw [hh.fderiv]
    rfl
  have hA : ContinuousOn A K :=
    (continuousOn_pullback_metric_coefficients_of_contMDiffOn_one g hU hr).mono hKU
  have hAv : ContinuousOn (fun x => A (v x)) (Metric.ball (0 : V) R) :=
    hA.comp hvc.continuousOn hvK
  have hnorm : ContinuousOn (fun y => ‖A y‖) K :=
    (@continuous_norm (F →L[ℝ] F →L[ℝ] ℝ) inferInstance).comp_continuousOn hA
  obtain ⟨C, hC⟩ := hK.bddAbove_image hnorm
  have hbound : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) R), ‖A (v x)‖ ≤ C :=
    (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono
      fun x hx => hC (mem_image_of_mem _ (hvK hx))
  have hG (j : Fin 2) : MemLp (G j) 2 (volume.restrict (Metric.ball (0 : V) R)) :=
    MemLp.of_eval_piLp fun i => (hv i).weakGrad_component_memLp j
  let B := F →L[ℝ] F →L[ℝ] ℝ
  have hPM : TopologicalSpace.PseudoMetrizableSpace B := by
    dsimp [B]
    let hT2 : T2Space (F →L[ℝ] F →L[ℝ] ℝ) := ContinuousLinearMap.instT2Space
    let hT1 : T1Space (F →L[ℝ] F →L[ℝ] ℝ) := @T2Space.t1Space _ _ hT2
    let hT0 : T0Space (F →L[ℝ] F →L[ℝ] ℝ) := @T1Space.t0Space _ _ hT1
    let hReg : RegularSpace (F →L[ℝ] F →L[ℝ] ℝ) :=
      IsTopologicalAddGroup.regularSpace _
    let hT3 : T3Space (F →L[ℝ] F →L[ℝ] ℝ) := @T3Space.mk _ _ hT0 hReg
    exact @TopologicalSpace.MetrizableSpace.toPseudoMetrizableSpace _ _
      (@TopologicalSpace.metrizableSpace_of_t3_secondCountable _ _ hT3 inferInstance)
  have hAm : AEStronglyMeasurable (fun x => A (v x))
      (volume.restrict (Metric.ball (0 : V) R)) :=
    @ContinuousOn.aestronglyMeasurable V B _ _ inferInstance inferInstance inferInstance hPM
      (f := fun x : V => A (v x)) (s := Metric.ball (0 : V) R) (μ := volume)
      hAv Metric.isOpen_ball.measurableSet
  have hI (j : Fin 2) :
      IntegrableOn (fun x => A (v x) (G j x) (G j x)) (Metric.ball (0 : V) R) :=
    integrable_bilinear_of_apply_aestronglyMeasurable (fun x => A (v x))
      (fun a b => (hAm.apply_continuousLinearMap a).apply_continuousLinearMap b)
      hbound (hG j) (hG j)
  let Q (x : V) := (∑ j : Fin 2, A (v x) (G j x) (G j x)) / 2
  have hQI : Integrable Q (volume.restrict (Metric.ball (0 : V) R)) :=
    (integrable_finsetSum _ fun j _ => hI j).div_const 2
  have hQcomp : Integrable (fun z => Q (e z)) (volume.restrict (Metric.ball (0 : ℂ) R)) :=
    hmp.integrable_comp_of_integrable hQI
  have heq : diskMapEnergyDensity g (fun z => r (v (e z))) =ᵐ[
      volume.restrict (Metric.ball (0 : ℂ) R)] (fun z => Q (e z)) := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hcols,
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz hzB
    have hx : e z ∈ Metric.ball (0 : V) R := by
      simpa only [Metric.mem_ball, dist_zero_right, e.norm_map] using hzB
    have hdv : DifferentiableAt ℝ v (e z) :=
      (hvc.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero
    have hdr : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) r (v (e z)) :=
      (hr.contMDiffAt (hU.mem_nhds (hKU (hvK hx)))).mdifferentiableAt (by simp)
    have hd (j : Fin 2) : diskMapPartial (fun z => r (v (e z))) z (Complex.orthonormalBasisOneI j) =
        mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) r (v (e z)) (G j (e z)) := by
      have he : DifferentiableAt ℝ (v ∘ e) z := hdv.comp z e.differentiableAt
      change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (r ∘ (v ∘ e)) z (Complex.orthonormalBasisOneI j) = _
      have hchain := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, F)) (I'' := 𝓘(ℝ, E))
        z hdr he.mdifferentiableAt
      have hvd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, F) (v ∘ e) z (Complex.orthonormalBasisOneI j) =
          G j (e z) := by
        rw [mfderiv_eq_fderiv, fderiv_comp z hdv e.differentiableAt]
        change fderiv ℝ v (e z) (fderiv ℝ e z (Complex.orthonormalBasisOneI j)) = _
        rw [e.hasFDerivAt.fderiv]
        change fderiv ℝ v (e z) (e (Complex.orthonormalBasisOneI j)) = _
        rw [Complex.orthonormalBasisOneI.repr_self, hz j]
      exact (congrArg (fun L : ℂ →L[ℝ] E => L (Complex.orthonormalBasisOneI j)) hchain).trans
        (congrArg (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) r (v (e z))) hvd)
    have h0 := hd 0
    have h1 := hd 1
    simp only [Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    simp only [diskMapEnergyDensity, h0, h1, Q, Fin.sum_univ_two, A,
      pullbackMetricCoefficients_apply]
  refine ⟨hQcomp.congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, hmp.integral_comp e.toMeasurableEquiv.measurableEmbedding Q]
  rw [show Q = fun x => (∑ j : Fin 2, A (v x) (G j x) (G j x)) / 2 from rfl,
    integral_div, integral_finsetSum _ (fun j _ => hI j)]

end DifferentialGeometry.Geometry

end

noncomputable section

open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι

theorem sum_integral_pullback_gradient_eq_two_mul_riemannianDiskEnergy
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 Φ)
    {r : F → M} {N : Set F} (hN : IsOpen N)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 r N)
    (hΦN : range Φ ⊆ N) (hleft : Function.LeftInverse r Φ)
    (u : closedDisk → M) {L : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (L : ℝ≥0∞) * edist x y) :
    (∑ j : Fin 2, ∫ x in Metric.ball (0 : V) 1,
      pullbackMetricCoefficients g r (Φ (diskExtension u (Complex.orthonormalBasisOneI.repr.symm x)))
        (fderiv ℝ (fun y => Φ (diskExtension u (Complex.orthonormalBasisOneI.repr.symm y)))
          x (EuclideanSpace.single j 1))
        (fderiv ℝ (fun y => Φ (diskExtension u (Complex.orthonormalBasisOneI.repr.symm y)))
          x (EuclideanSpace.single j 1))) = 2 * riemannianDiskEnergy g u := by
  obtain ⟨C, _, hC⟩ := exists_lipschitzWith_comp_and_ae_norm_fderiv_sq_le g hΦ
  have hf := (hC (diskExtension u) L (diskExtension_riemannian_lipschitz g hu)).1
  have hA := (continuousOn_pullback_metric_coefficients_of_contMDiffOn_one g hN hr).mono hΦN
  have h := sum_integral_target_energy_comp_complex_repr_symm hf
    (isCompact_range hΦ.continuous) (pullbackMetricCoefficients g r) hA
    (a := 1) (fun z _ => mem_range_self _)
  change _ = 2 * _ at h
  rw [restrict_ball_eq_restrict_closedBall_complex (1 : ℝ)] at h
  apply h.trans
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (s := Metric.closedBall (0 : ℂ) 1)
    (ae_mdifferentiableAt_of_riemannian_lipschitz g (diskExtension_riemannian_lipschitz g hu))]
    with z hz
  have hp (a : ℂ) := pullbackMetricCoefficients_comp_fderiv_of_leftInverse g
    (hΦ.mdifferentiableAt one_ne_zero)
    ((hr.contMDiffAt (hN.mem_nhds (hΦN (mem_range_self _)))).mdifferentiableAt one_ne_zero)
    hleft hz a a
  change _ = diskMapEnergyDensity g (diskExtension u) z
  simp only [Function.comp_apply]
  rw [hp 1, hp Complex.I]
  rfl

end DifferentialGeometry.Geometry

end

noncomputable section

open Manifold MeasureTheory Set Filter
open DifferentialGeometry.Topology DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι

omit [CompactSpace M] in
theorem integrable_diskMapEnergyDensity_and_energy_eq_of_contDiffOn_representative
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {r : F → M} {N K : Set F}
    (hN : IsOpen N) (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 r N)
    (hK : IsCompact K) (hKN : K ⊆ N)
    (q : C(closedDisk, M)) (w : V → F)
    (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (v : V → F) (hvc : ContDiffOn ℝ 1 v (Metric.ball (0 : V) 1))
    (hvw : v =ᵐ[volume.restrict (Metric.ball (0 : V) 1)] w)
    (hvK : MapsTo v (Metric.ball (0 : V) 1) K)
    (hq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      diskExtension q z = r (v (Complex.orthonormalBasisOneI.repr z))) :
    IntegrableOn (diskMapEnergyDensity g (diskExtension q)) (Metric.closedBall (0 : ℂ) 1) ∧
      riemannianDiskEnergy g q =
        (∑ j : Fin 2, ∫ x in Metric.ball (0 : V) 1, pullbackMetricCoefficients g r (w x)
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))) / 2 := by
  let hv (i : ι) : DeGiorgi.MemW1pWitness 2 (fun x => v x i) (Metric.ball 0 1) :=
    (hw i).congr (hvw.symm.mono fun x hx => congrArg (fun a : F => a i) hx)
  have hmain := integral_diskMapEnergyDensity_comp_eq_weak_pullback_energy
    g hN hr hK hKN hv hvc hvK
  have henergy : (∑ j : Fin 2, ∫ x in Metric.ball (0 : V) 1,
      pullbackMetricCoefficients g r (v x) (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))) =
      ∑ j : Fin 2, ∫ x in Metric.ball (0 : V) 1,
        pullbackMetricCoefficients g r (w x) (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j)) := by
    apply Finset.sum_congr rfl
    intro j _
    apply integral_congr_ae
    filter_upwards [hvw] with x hx
    rw [hx]
    rfl
  rw [henergy] at hmain
  have hμ := restrict_ball_eq_restrict_closedBall_complex (1 : ℝ)
  have hclosed : IntegrableOn
      (diskMapEnergyDensity g (fun z => r (v (Complex.orthonormalBasisOneI.repr z))))
      (Metric.closedBall (0 : ℂ) 1) := by
    simpa only [IntegrableOn, ← hμ] using hmain.1
  have heq : diskMapEnergyDensity g (diskExtension q) =ᵐ[
      volume.restrict (Metric.closedBall (0 : ℂ) 1)]
      diskMapEnergyDensity g (fun z => r (v (Complex.orthonormalBasisOneI.repr z))) := by
    filter_upwards [ae_disk_interior] with z hz
    have hgerm : diskExtension q =ᶠ[𝓝 z]
        (fun z => r (v (Complex.orthonormalBasisOneI.repr z))) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
      exact hq y hy
    unfold diskMapEnergyDensity diskMapPartial
    rw [hgerm.mfderiv_eq, hgerm.self_of_nhds]
    have hcast :
        (tangentSpaceCast 𝓘(ℝ, E)
            (r (v (Complex.orthonormalBasisOneI.repr z)))
            (r (v (Complex.orthonormalBasisOneI.repr z))) :
          TangentSpace 𝓘(ℝ, E) (r (v (Complex.orthonormalBasisOneI.repr z))) →L[ℝ]
            TangentSpace 𝓘(ℝ, E) (r (v (Complex.orthonormalBasisOneI.repr z)))) =
        ContinuousLinearMap.id ℝ _ := by
      ext w
      rfl
    rw [hcast]
    simp
  refine ⟨hclosed.congr heq.symm, ?_⟩
  change (∫ z in Metric.closedBall (0 : ℂ) 1, diskMapEnergyDensity g (diskExtension q) z) = _
  rw [integral_congr_ae heq, ← hμ]
  exact hmain.2

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/WeakPullback.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/StressCoordinates.lean ======
section


noncomputable section

open Manifold MeasureTheory Set Filter
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

local notation "V" => EuclideanSpace ℝ (Fin 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem integral_diskMapPartial_pair_eq_pullback
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 Φ)
    {r : F → M} {N : Set F} (hN : IsOpen N)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 r N)
    (hΦN : range Φ ⊆ N) (hleft : Function.LeftInverse r Φ)
    {U : ℂ → M} {R : ℝ}
    (hdiff : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : ℂ) R),
      MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z)
    (weight : ℂ → ℝ) (i j : Fin 2) :
    (∫ z in Metric.closedBall (0 : ℂ) R, weight z *
      g.inner (U z) (diskMapPartial U z (Complex.orthonormalBasisOneI i))
        (diskMapPartial U z (Complex.orthonormalBasisOneI j))) =
      ∫ x in Metric.ball (0 : V) R, weight (Complex.orthonormalBasisOneI.repr.symm x) *
        pullbackMetricCoefficients g r (Φ (U (Complex.orthonormalBasisOneI.repr.symm x)))
          (fderiv ℝ (fun y => Φ (U (Complex.orthonormalBasisOneI.repr.symm y))) x
            (EuclideanSpace.single i 1))
          (fderiv ℝ (fun y => Φ (U (Complex.orthonormalBasisOneI.repr.symm y))) x
            (EuclideanSpace.single j 1)) := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let f := Φ ∘ U
  let A := pullbackMetricCoefficients g r
  have hpair : (fun z => weight z *
      g.inner (U z) (diskMapPartial U z (Complex.orthonormalBasisOneI i))
        (diskMapPartial U z (Complex.orthonormalBasisOneI j))) =ᵐ[
      volume.restrict (Metric.ball (0 : ℂ) R)] (fun z => weight z *
        A (f z) (fderiv ℝ f z (Complex.orthonormalBasisOneI i))
          (fderiv ℝ f z (Complex.orthonormalBasisOneI j))) := by
    filter_upwards [hdiff] with z hz
    congr 1
    exact (pullbackMetricCoefficients_comp_fderiv_of_leftInverse g
      (hΦ.mdifferentiableAt one_ne_zero)
      ((hr.contMDiffAt (hN.mem_nhds (hΦN (mem_range_self (U z))))).mdifferentiableAt
        one_ne_zero) hleft hz _ _).symm
  have hpre : e ⁻¹' Metric.ball (0 : ℂ) R = Metric.ball (0 : V) R := by
    ext x
    simp only [mem_preimage, Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
  have hd (k : Fin 2) (x : V) :
      fderiv ℝ (fun y => f (e y)) x (EuclideanSpace.single k 1) =
        fderiv ℝ f (e x) (Complex.orthonormalBasisOneI k) := by
    rw [show (fun y => f (e y)) = f ∘ e.toContinuousLinearEquiv by rfl,
      e.toContinuousLinearEquiv.comp_right_fderiv]
    change fderiv ℝ f (e x) (e (EuclideanSpace.single k 1)) = _
    congr 1
    exact Complex.orthonormalBasisOneI.repr_symm_single k
  rw [← DifferentialGeometry.Analysis.Sobolev.Euclidean.restrict_ball_eq_restrict_closedBall_complex R, integral_congr_ae hpair]
  change _ = ∫ x in Metric.ball (0 : V) R, weight (e x) * A (f (e x))
    (fderiv ℝ (fun y => f (e y)) x (EuclideanSpace.single i 1))
    (fderiv ℝ (fun y => f (e y)) x (EuclideanSpace.single j 1))
  simp_rw [hd]
  have h := e.measurePreserving.setIntegral_preimage_emb
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun z => weight z *
      A (f z) (fderiv ℝ f z (Complex.orthonormalBasisOneI i))
        (fderiv ℝ f z (Complex.orthonormalBasisOneI j))) (Metric.ball (0 : ℂ) R)
  rw [hpre] at h
  exact h.symm

theorem radialDiskEnergyFirstVariation_eq_sum_integral_pullback
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 Φ)
    {r : F → M} {N : Set F} (hN : IsOpen N)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 r N)
    (hΦN : range Φ ⊆ N) (hleft : Function.LeftInverse r Φ)
    (u : closedDisk → M)
    (hdiff : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : ℂ) 1),
      MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) z)
    (hpair : ∀ i j : Fin 2, IntegrableOn (fun z =>
      pullbackMetricCoefficients g r (Φ (diskExtension u z))
        (fderiv ℝ (Φ ∘ diskExtension u) z (Complex.orthonormalBasisOneI i))
        (fderiv ℝ (Φ ∘ diskExtension u) z (Complex.orthonormalBasisOneI j)))
      (Metric.ball (0 : ℂ) 1))
    {ψ : ℝ → ℝ} {C : ℝ≥0} (hψ : LipschitzWith C ψ) :
    radialDiskEnergyFirstVariation g u ψ =
      ∑ i : Fin 2, ∑ j : Fin 2, ∫ x in Metric.ball (0 : V) 1,
        radialDiskStressCoefficient ψ (Complex.orthonormalBasisOneI.repr.symm x) i j *
          pullbackMetricCoefficients g r (Φ (diskExtension u
            (Complex.orthonormalBasisOneI.repr.symm x)))
            (fderiv ℝ (fun y => Φ (diskExtension u
              (Complex.orthonormalBasisOneI.repr.symm y))) x (EuclideanSpace.single i 1))
            (fderiv ℝ (fun y => Φ (diskExtension u
              (Complex.orthonormalBasisOneI.repr.symm y))) x (EuclideanSpace.single j 1)) := by
  let U := diskExtension u
  let P (i j : Fin 2) (z : ℂ) := g.inner (U z)
    (diskMapPartial U z (Complex.orthonormalBasisOneI i))
    (diskMapPartial U z (Complex.orthonormalBasisOneI j))
  have hP (i j : Fin 2) : IntegrableOn (P i j) (Metric.closedBall (0 : ℂ) 1) := by
    rw [IntegrableOn, ← DifferentialGeometry.Analysis.Sobolev.Euclidean.restrict_ball_eq_restrict_closedBall_complex (1 : ℝ)]
    apply (hpair i j).congr
    filter_upwards [hdiff] with z hz
    exact pullbackMetricCoefficients_comp_fderiv_of_leftInverse g
      (hΦ.mdifferentiableAt one_ne_zero)
      ((hr.contMDiffAt (hN.mem_nhds (hΦN (mem_range_self (U z))))).mdifferentiableAt
        one_ne_zero) hleft hz _ _
  have hint (i j : Fin 2) : IntegrableOn
      (fun z => radialDiskStressCoefficient ψ z i j * P i j z)
      (Metric.closedBall (0 : ℂ) 1) :=
    (hP i j).bdd_mul (measurable_radialDiskStressCoefficient ψ i j).aestronglyMeasurable
      (Eventually.of_forall fun z => norm_radialDiskStressCoefficient_le hψ z i j)
  have heq (z : ℂ) : deriv ψ (Complex.arg z / (2 * Real.pi)) *
      (diskMapDirectionalEnergyDensity g U (fun z => radialDirection z) z -
        diskMapDirectionalEnergyDensity g U (fun z => Complex.I * (radialDirection z : ℂ)) z) / 2 =
      ∑ i : Fin 2, ∑ j : Fin 2, radialDiskStressCoefficient ψ z i j * P i j z :=
    radial_quadratic_variation_eq_sum ψ z
      ((g.inner (U z)).bilinearComp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z))
  unfold radialDiskEnergyFirstVariation
  change (∫ z in Metric.closedBall (0 : ℂ) 1, deriv ψ (Complex.arg z / (2 * Real.pi)) *
    (diskMapDirectionalEnergyDensity g U (fun z => radialDirection z) z -
      diskMapDirectionalEnergyDensity g U (fun z => Complex.I * (radialDirection z : ℂ)) z) / 2) = _
  simp_rw [heq]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (fun j _ => hint i j)]
  apply Finset.sum_congr rfl
  intro j hj
  exact integral_diskMapPartial_pair_eq_pullback g hΦ hN hr hΦN hleft hdiff
    (fun z => radialDiskStressCoefficient ψ z i j) i j

end DifferentialGeometry.Geometry

end

noncomputable section

open Manifold MeasureTheory Set Filter
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem radialDiskEnergyFirstVariation_eq_sum_integral_pullback_of_lipschitz
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 Φ)
    {r : F → M} {N : Set F} (hN : IsOpen N)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 r N)
    (hΦN : range Φ ⊆ N) (hleft : Function.LeftInverse r Φ)
    (u : closedDisk → M) {L : ℝ≥0}
    (hu : ∀ z w, riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w)
    {ψ : ℝ → ℝ} {C : ℝ≥0} (hψ : LipschitzWith C ψ) :
    radialDiskEnergyFirstVariation g u ψ =
      ∑ i : Fin 2, ∑ j : Fin 2, ∫ x in Metric.ball (0 : V) 1,
        radialDiskStressCoefficient ψ (Complex.orthonormalBasisOneI.repr.symm x) i j *
          pullbackMetricCoefficients g r (Φ (diskExtension u
            (Complex.orthonormalBasisOneI.repr.symm x)))
            (fderiv ℝ (fun y => Φ (diskExtension u
              (Complex.orthonormalBasisOneI.repr.symm y))) x (EuclideanSpace.single i 1))
            (fderiv ℝ (fun y => Φ (diskExtension u
              (Complex.orthonormalBasisOneI.repr.symm y))) x (EuclideanSpace.single j 1)) := by
  obtain ⟨B, _, hB⟩ := exists_riemannian_lipschitz_of_contMDiff g hΦ
  have hf : LipschitzWith (B * L) (Φ ∘ diskExtension u) := by
    apply diskExtension_lipschitz (u := fun z : closedDisk => Φ (u z))
    intro z w
    calc
      edist (Φ (u z)) (Φ (u w)) ≤
          (B : ℝ≥0∞) * riemannianEDistOf g (u z) (u w) := hB _ _
      _ ≤ (B : ℝ≥0∞) * ((L : ℝ≥0∞) * edist z w) :=
        mul_le_mul_of_nonneg_left (hu z w) (by positivity)
      _ = _ := by rw [ENNReal.coe_mul, mul_assoc]
  have hdiff : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : ℂ) 1),
      MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) z := by
    filter_upwards [ae_restrict_of_ae hf.ae_differentiableAt] with z hz
    have hrz : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) r (Φ (diskExtension u z)) :=
      ((hr.contMDiffAt (hN.mem_nhds (hΦN (mem_range_self _)))).mdifferentiableAt
        one_ne_zero)
    have hh := hrz.comp z hz.mdifferentiableAt
    rw [show r ∘ (Φ ∘ diskExtension u) = diskExtension u from
      funext fun y => hleft _] at hh
    exact hh
  have hpair (i j : Fin 2) : IntegrableOn (fun z =>
      pullbackMetricCoefficients g r (Φ (diskExtension u z))
        (fderiv ℝ (Φ ∘ diskExtension u) z (Complex.orthonormalBasisOneI i))
        (fderiv ℝ (Φ ∘ diskExtension u) z (Complex.orthonormalBasisOneI j)))
      (Metric.ball (0 : ℂ) 1) := by
    apply integrableOn_bilinear_fderiv_of_lipschitz hf Metric.isOpen_ball.measurableSet
      measure_ball_lt_top.ne (isCompact_range hΦ.continuous)
      (fun z _ => mem_range_self _) (pullbackMetricCoefficients g r)
      ((continuousOn_pullback_metric_coefficients_of_contMDiffOn_one g hN hr).mono hΦN)
  exact radialDiskEnergyFirstVariation_eq_sum_integral_pullback
    g hΦ hN hr hΦN hleft u hdiff hpair hψ

end DifferentialGeometry.Geometry

end

noncomputable section

open Manifold MeasureTheory Set Filter
open DifferentialGeometry.Topology DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι

theorem radialDiskEnergyFirstVariation_eq_sum_integral_weak_pullback
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 Φ)
    {r : F → M} {N : Set F} (hN : IsOpen N)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 r N)
    (hΦN : range Φ ⊆ N) (hleft : Function.LeftInverse r Φ)
    (q : C(closedDisk, M)) (w : V → F)
    (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (v : V → F)
    (hvc : ContDiffOn ℝ 1 v (Metric.ball (0 : V) 1))
    (hvw : v =ᵐ[volume.restrict (Metric.ball (0 : V) 1)] w)
    (hvK : MapsTo v (Metric.ball (0 : V) 1) (range Φ))
    (hq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      diskExtension q z = r (v (Complex.orthonormalBasisOneI.repr z)))
    {ψ : ℝ → ℝ} {C : ℝ≥0} (hψ : LipschitzWith C ψ) :
    radialDiskEnergyFirstVariation g q ψ =
      ∑ i : Fin 2, ∑ j : Fin 2, ∫ x in Metric.ball (0 : V) 1,
        radialDiskStressCoefficient ψ (Complex.orthonormalBasisOneI.repr.symm x) i j *
          pullbackMetricCoefficients g r (w x)
            (WithLp.toLp 2 (fun k => (hw k).weakGrad x i))
            (WithLp.toLp 2 (fun k => (hw k).weakGrad x j)) := by
  let e := Complex.orthonormalBasisOneI.repr
  let f : ℂ → F := Φ ∘ diskExtension q
  let A := pullbackMetricCoefficients g r
  let hv (i : ι) : DeGiorgi.MemW1pWitness 2 (fun x => v x i) (Metric.ball 0 1) :=
    (hw i).congr (hvw.symm.mono fun x hx => congrArg (fun a : F => a i) hx)
  let G (j : Fin 2) (x : V) : F := WithLp.toLp 2 fun i => (hv i).weakGrad x j
  have heBall {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
      e z ∈ Metric.ball (0 : V) 1 := by
    simpa only [Metric.mem_ball, dist_zero_right, e.norm_map] using hz
  have heSymmBall {x : V} (hx : x ∈ Metric.ball (0 : V) 1) :
      e.symm x ∈ Metric.ball (0 : ℂ) 1 := by
    simpa only [Metric.mem_ball, dist_zero_right, e.symm.norm_map] using hx
  have hpre : e ⁻¹' Metric.ball (0 : V) 1 = Metric.ball (0 : ℂ) 1 := by
    ext z
    simp only [mem_preimage, Metric.mem_ball, dist_zero_right, e.norm_map]
  have hmp : MeasurePreserving e (volume.restrict (Metric.ball (0 : ℂ) 1))
      (volume.restrict (Metric.ball (0 : V) 1)) := by
    have h := e.measurePreserving.restrict_preimage (s := Metric.ball (0 : V) 1)
      Metric.isOpen_ball.measurableSet
    rwa [hpre] at h
  have hfe : EqOn (fun x => f (e.symm x)) v (Metric.ball (0 : V) 1) := by
    intro x hx
    change Φ (diskExtension q (e.symm x)) = v x
    rw [hq _ (heSymmBall hx), e.apply_symm_apply]
    obtain ⟨p, hp⟩ := hvK hx
    rw [← hp, hleft]
  have hf : EqOn f (v ∘ e) (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    simpa only [e.symm_apply_apply, Function.comp_apply] using hfe (heBall hz)
  have hdiff : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : ℂ) 1),
      MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) z := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
    have hdv : DifferentiableAt ℝ v (e z) :=
      (hvc.contDiffAt (Metric.isOpen_ball.mem_nhds (heBall hz))).differentiableAt one_ne_zero
    have hdr : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) r (v (e z)) :=
      (hr.contMDiffAt (hN.mem_nhds (hΦN (hvK (heBall hz))))).mdifferentiableAt one_ne_zero
    have hgerm : diskExtension q =ᶠ[𝓝 z] r ∘ (v ∘ e) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
      exact hq y hy
    exact (hdr.comp z (hdv.comp z e.differentiableAt).mdifferentiableAt).congr_of_eventuallyEq
      hgerm
  have hgradient (i : ι) : (hv i).weakGrad =ᵐ[volume.restrict (Metric.ball (0 : V) 1)]
      DeGiorgi.smoothGradField (fun x => v x i) :=
    (hv i).weakGrad_ae_eq_smoothGradField (by norm_num) Metric.isOpen_ball
      ((contDiff_piLp_apply (p := 2) (i := i)).comp_contDiffOn hvc)
  have hcols : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1), ∀ j,
      G j x = fderiv ℝ v x (EuclideanSpace.single j 1) := by
    filter_upwards [ae_all_iff.mpr hgradient, ae_restrict_mem Metric.isOpen_ball.measurableSet]
      with x hx hxB
    intro j
    ext i
    have hd : DifferentiableAt ℝ v x :=
      (hvc.contDiffAt (Metric.isOpen_ball.mem_nhds hxB)).differentiableAt one_ne_zero
    let L : F →L[ℝ] ℝ := PiLp.proj 2 (fun _ : ι => ℝ) i
    have hh := L.hasFDerivAt.comp x hd.hasFDerivAt
    change (hv i).weakGrad x j = (fderiv ℝ v x (EuclideanSpace.single j 1)) i
    rw [hx i]
    change fderiv ℝ (L ∘ v) x (EuclideanSpace.single j 1) = _
    rw [hh.fderiv]
    rfl
  have hA : ContinuousOn A (range Φ) :=
    (continuousOn_pullback_metric_coefficients_of_contMDiffOn_one g hN hr).mono hΦN
  have hAv : ContinuousOn (fun x => A (v x)) (Metric.ball (0 : V) 1) :=
    hA.comp hvc.continuousOn hvK
  have hnorm : ContinuousOn (fun y => ‖A y‖) (range Φ) :=
    (@continuous_norm (F →L[ℝ] F →L[ℝ] ℝ) inferInstance).comp_continuousOn hA
  obtain ⟨D, hD⟩ := (isCompact_range hΦ.continuous).bddAbove_image hnorm
  have hbound : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1), ‖A (v x)‖ ≤ D :=
    (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono
      fun x hx => hD (mem_image_of_mem _ (hvK hx))
  have hG (j : Fin 2) : MemLp (G j) 2 (volume.restrict (Metric.ball (0 : V) 1)) :=
    MemLp.of_eval_piLp fun i => (hv i).weakGrad_component_memLp j
  have hAm : AEStronglyMeasurable (fun x => A (v x))
      (volume.restrict (Metric.ball (0 : V) 1)) :=
    hAv.aestronglyMeasurable Metric.isOpen_ball.measurableSet
  have hI (i j : Fin 2) :
      IntegrableOn (fun x => A (v x) (G i x) (G j x)) (Metric.ball (0 : V) 1) :=
    integrable_bilinear_of_apply_aestronglyMeasurable (fun x => A (v x))
      (fun a b => (hAm.apply_continuousLinearMap a).apply_continuousLinearMap b)
      hbound (hG i) (hG j)
  have hfcol : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : ℂ) 1), ∀ j,
      fderiv ℝ f z (Complex.orthonormalBasisOneI j) = G j (e z) := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hcols,
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz hzB
    intro j
    have heq : f =ᶠ[𝓝 z] v ∘ e := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hzB] with y hy
      exact hf hy
    have hdv : DifferentiableAt ℝ v (e z) :=
      (hvc.contDiffAt (Metric.isOpen_ball.mem_nhds (heBall hzB))).differentiableAt one_ne_zero
    rw [heq.fderiv_eq, fderiv_comp z hdv e.differentiableAt, e.hasFDerivAt.fderiv]
    change fderiv ℝ v (e z) (e (Complex.orthonormalBasisOneI j)) = _
    rw [Complex.orthonormalBasisOneI.repr_self, hz j]
  have hpair (i j : Fin 2) : IntegrableOn (fun z =>
      A (f z) (fderiv ℝ f z (Complex.orthonormalBasisOneI i))
        (fderiv ℝ f z (Complex.orthonormalBasisOneI j))) (Metric.ball (0 : ℂ) 1) := by
    apply (hmp.integrable_comp_of_integrable (hI i j)).congr
    filter_upwards [hfcol, ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz hzB
    rw [hf hzB, Function.comp_apply, hz i, hz j]
    rfl
  rw [radialDiskEnergyFirstVariation_eq_sum_integral_pullback
    g hΦ hN hr hΦN hleft q hdiff hpair hψ]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply integral_congr_ae
  filter_upwards [hcols, hvw, ae_restrict_mem Metric.isOpen_ball.measurableSet]
    with x hx hvwx hxB
  have heq : (fun y => f (e.symm y)) =ᶠ[𝓝 x] v := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hxB] with y hy
    exact hfe hy
  have hvals : f (e.symm x) = w x := (hfe hxB).trans hvwx
  change radialDiskStressCoefficient ψ (e.symm x) i j *
      A (f (e.symm x))
        (fderiv ℝ (fun y => f (e.symm y)) x (EuclideanSpace.single i 1))
        (fderiv ℝ (fun y => f (e.symm y)) x (EuclideanSpace.single j 1)) = _
  rw [hvals, heq.fderiv_eq, ← hx i, ← hx j]
  rfl

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/StressCoordinates.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/StressConvergence.lean ======
section


noncomputable section

open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι
local notation "μ" => volume.restrict (Metric.ball (0 : V) 1)

theorem tendsto_integral_pullback_gradient_pair_of_disk_energy_tendsto
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 Φ)
    {r : F → M} {N : Set F} (hN : IsOpen N)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 r N)
    (hΦN : range Φ ⊆ N) (hleft : Function.LeftInverse r Φ)
    (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, ∃ L : ℝ≥0, ∀ x y,
      riemannianEDistOf g (u n x) (u n y) ≤ (L : ℝ≥0∞) * edist x y)
    (w : V → F)
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (Metric.ball 0 1))
    (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[μ]
      (fun x => fderiv ℝ (fun y => Φ (diskExtension (u n)
        (Complex.orthonormalBasisOneI.repr.symm y)) i) x (EuclideanSpace.single j 1)))
    (hweak : ∀ i (z : Lp V 2 μ),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    (hae : ∀ᵐ x ∂μ,
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (henergy : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 ((∑ j : Fin 2, ∫ x in Metric.ball (0 : V) 1,
        pullbackMetricCoefficients g r (w x)
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))) / 2)))
    (c : V → ℝ) (hcm : AEStronglyMeasurable c μ) {D : ℝ≥0}
    (hc : ∀ᵐ x ∂μ, |c x| ≤ D) (j k : Fin 2) :
    Tendsto (fun n => ∫ x in Metric.ball (0 : V) 1,
      c x * pullbackMetricCoefficients g r
        (Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        (fderiv ℝ (fun y => Φ (diskExtension (u n)
          (Complex.orthonormalBasisOneI.repr.symm y))) x (EuclideanSpace.single j 1))
        (fderiv ℝ (fun y => Φ (diskExtension (u n)
          (Complex.orthonormalBasisOneI.repr.symm y))) x (EuclideanSpace.single k 1))) atTop
      (𝓝 (∫ x in Metric.ball (0 : V) 1, c x * pullbackMetricCoefficients g r (w x)
        (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hw i).weakGrad x k)))) := by
  classical
  let e := Complex.orthonormalBasisOneI.repr.symm
  let f : ℕ → V → F := fun n x => Φ (diskExtension (u n) (e x))
  let A := pullbackMetricCoefficients g r
  have hA : ContinuousOn A (range Φ) :=
    (continuousOn_pullback_metric_coefficients_of_contMDiffOn_one g hN hr).mono hΦN
  have hK : IsCompact (range Φ) := isCompact_range hΦ.continuous
  have hwK : ∀ᵐ x ∂μ, w x ∈ range Φ := by
    filter_upwards [hae] with x hx
    exact hK.isClosed.mem_of_tendsto hx (Eventually.of_forall fun n => mem_range_self _)
  obtain ⟨CΦ, _, hCΦ⟩ := exists_lipschitzWith_comp_and_ae_norm_fderiv_sq_le
    g hΦ
  choose L hL using hu
  have hf (n : ℕ) : LipschitzWith (CΦ * L n) (f n) := by
    have h := (hCΦ (diskExtension (u n)) (L n)
      (diskExtension_riemannian_lipschitz g (hL n))).1
    intro x y
    simpa only [f, Function.comp_apply, e.isometry.edist_eq] using! h (e x) (e y)
  have heq (n : ℕ) : (∑ j : Fin 2, ∫ x in Metric.ball (0 : V) 1,
      A (f n x) (fderiv ℝ (f n) x (EuclideanSpace.single j 1))
        (fderiv ℝ (f n) x (EuclideanSpace.single j 1))) =
      2 * riemannianDiskEnergy g (u n) :=
    sum_integral_pullback_gradient_eq_two_mul_riemannianDiskEnergy
      g hΦ hN hr hΦN hleft (u n) (hL n)
  have hEt : Tendsto (fun n => ∑ j : Fin 2, ∫ x in Metric.ball (0 : V) 1,
      A (f n x) (fderiv ℝ (f n) x (EuclideanSpace.single j 1))
        (fderiv ℝ (f n) x (EuclideanSpace.single j 1))) atTop
      (𝓝 (∑ j : Fin 2, ∫ x in Metric.ball (0 : V) 1,
        A (w x) (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j)))) := by
    simpa only [heq, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using henergy.const_mul 2
  exact tendsto_integral_weighted_gradient_pair_of_weak_of_energy_tendsto
    measurableSet_ball f w hs hw (fun n => CΦ * L n) hf hrep hweak hK A hA
    (fun _ _ => pullbackMetricCoefficients_isPosSemidef g r _) (fun _ _ _ => mem_range_self _)
    hwK hae hEt c hcm hc j k

end DifferentialGeometry.Geometry

end

noncomputable section

open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι
local notation "μ" => volume.restrict (Metric.ball (0 : V) 1)

theorem tendsto_radialDiskEnergyFirstVariation_to_weak_stress_of_energy_tendsto
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 Φ)
    {r : F → M} {N : Set F} (hN : IsOpen N)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 r N)
    (hΦN : range Φ ⊆ N) (hleft : Function.LeftInverse r Φ)
    (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, ∃ L : ℝ≥0, ∀ x y,
      riemannianEDistOf g (u n x) (u n y) ≤ (L : ℝ≥0∞) * edist x y)
    (w : V → F)
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (Metric.ball 0 1))
    (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[μ]
      (fun x => fderiv ℝ (fun y => Φ (diskExtension (u n)
        (Complex.orthonormalBasisOneI.repr.symm y)) i) x (EuclideanSpace.single j 1)))
    (hweak : ∀ i (z : Lp V 2 μ),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    (hae : ∀ᵐ x ∂μ,
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (henergy : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 ((∑ j : Fin 2, ∫ x in Metric.ball (0 : V) 1,
        pullbackMetricCoefficients g r (w x)
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))) / 2)))
    {ψ : ℝ → ℝ} {C : ℝ≥0} (hψ : LipschitzWith C ψ) :
    Tendsto (fun n => radialDiskEnergyFirstVariation g (u n) ψ) atTop
      (𝓝 (∑ i : Fin 2, ∑ j : Fin 2, ∫ x in Metric.ball (0 : V) 1,
        radialDiskStressCoefficient ψ (Complex.orthonormalBasisOneI.repr.symm x) i j *
          pullbackMetricCoefficients g r (w x)
          (WithLp.toLp 2 (fun k => (hw k).weakGrad x i))
          (WithLp.toLp 2 (fun k => (hw k).weakGrad x j)))) := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  have ht (i j : Fin 2) := tendsto_integral_pullback_gradient_pair_of_disk_energy_tendsto
    g hΦ hN hr hΦN hleft u hu w hs hw hrep hweak hae henergy
    (fun x => radialDiskStressCoefficient ψ (e x) i j)
    (((measurable_radialDiskStressCoefficient ψ i j).comp e.continuous.measurable).aestronglyMeasurable)
    (Eventually.of_forall fun x => norm_radialDiskStressCoefficient_le hψ (e x) i j) i j
  have hsum := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => ht i j
  have heq (n : ℕ) : radialDiskEnergyFirstVariation g (u n) ψ =
      ∑ i : Fin 2, ∑ j : Fin 2, ∫ x in Metric.ball (0 : V) 1,
        radialDiskStressCoefficient ψ (e x) i j *
          pullbackMetricCoefficients g r (Φ (diskExtension (u n) (e x)))
            (fderiv ℝ (fun y => Φ (diskExtension (u n) (e y))) x (EuclideanSpace.single i 1))
            (fderiv ℝ (fun y => Φ (diskExtension (u n) (e y))) x (EuclideanSpace.single j 1)) := by
    obtain ⟨L, hL⟩ := hu n
    exact radialDiskEnergyFirstVariation_eq_sum_integral_pullback_of_lipschitz
      g hΦ hN hr hΦN hleft (u n) hL hψ
  exact hsum.congr' (Eventually.of_forall fun n => (heq n).symm)

end DifferentialGeometry.Geometry

end

noncomputable section

open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι
local notation "μ" => volume.restrict (Metric.ball (0 : V) 1)

theorem tendsto_radialDiskEnergyFirstVariation_of_energy_tendsto
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 Φ)
    {r : F → M} {N : Set F} (hN : IsOpen N)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 r N)
    (hΦN : range Φ ⊆ N) (hleft : Function.LeftInverse r Φ)
    (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, ∃ L : ℝ≥0, ∀ x y,
      riemannianEDistOf g (u n x) (u n y) ≤ (L : ℝ≥0∞) * edist x y)
    (w : V → F)
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (Metric.ball 0 1))
    (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[μ]
      (fun x => fderiv ℝ (fun y => Φ (diskExtension (u n)
        (Complex.orthonormalBasisOneI.repr.symm y)) i) x (EuclideanSpace.single j 1)))
    (hweak : ∀ i (z : Lp V 2 μ),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    (hae : ∀ᵐ x ∂μ,
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (v : V → F) (hvc : ContDiffOn ℝ 1 v (Metric.ball (0 : V) 1))
    (hvw : v =ᵐ[μ] w) (hvK : MapsTo v (Metric.ball (0 : V) 1) (range Φ))
    (q : C(closedDisk, M))
    (hq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      diskExtension q z = r (v (Complex.orthonormalBasisOneI.repr z)))
    (henergy : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (riemannianDiskEnergy g q)))
    {ψ : ℝ → ℝ} {C : ℝ≥0} (hψ : LipschitzWith C ψ) :
    Tendsto (fun n => radialDiskEnergyFirstVariation g (u n) ψ) atTop
      (𝓝 (radialDiskEnergyFirstVariation g q ψ)) := by
  have he := (integrable_diskMapEnergyDensity_and_energy_eq_of_contDiffOn_representative
    g hN hr (isCompact_range hΦ.continuous) hΦN
    q w hw v hvc hvw hvK hq).2
  have hstress := radialDiskEnergyFirstVariation_eq_sum_integral_weak_pullback
    g hΦ hN hr hΦN hleft q w hw v hvc hvw hvK hq hψ
  rw [hstress]
  apply tendsto_radialDiskEnergyFirstVariation_to_weak_stress_of_energy_tendsto
    g hΦ hN hr hΦN hleft u hu w hs hw hrep hweak hae
  · rwa [← he]
  · exact hψ

theorem radialDiskEnergyFirstVariation_eq_zero_of_energy_attainment
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 Φ)
    {r : F → M} {N : Set F} (hN : IsOpen N)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 r N)
    (hΦN : range Φ ⊆ N) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun p : C(closedDisk, M) => riemannianDiskEnergy g p) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (w : V → F)
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (Metric.ball 0 1))
    (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[μ]
      (fun x => fderiv ℝ (fun y => Φ (diskExtension (u n)
        (Complex.orthonormalBasisOneI.repr.symm y)) i) x (EuclideanSpace.single j 1)))
    (hweak : ∀ i (z : Lp V 2 μ),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    (hae : ∀ᵐ x ∂μ,
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (v : V → F) (hvc : ContDiffOn ℝ 1 v (Metric.ball (0 : V) 1))
    (hvw : v =ᵐ[μ] w) (hvK : MapsTo v (Metric.ball (0 : V) 1) (range Φ))
    (q : C(closedDisk, M))
    (hq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      diskExtension q z = r (v (Complex.orthonormalBasisOneI.repr z)))
    (hattain : riemannianDiskEnergy g q =
      sInf ((fun p : C(closedDisk, M) => riemannianDiskEnergy g p) ''
        weaklyMonotoneDiskCompetitors g γ))
    {ψ : ℝ → ℝ} {C : ℝ≥0} (hψ : Differentiable ℝ ψ)
    (hψLip : LipschitzWith C ψ) (hper : Function.Periodic ψ 1) :
    radialDiskEnergyFirstVariation g q ψ = 0 := by
  have henergy : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (riemannianDiskEnergy g q)) := by rwa [hattain]
  have htransfer := tendsto_radialDiskEnergyFirstVariation_of_energy_tendsto
    g hΦ hN hr hΦN hleft u (fun n => (hu n).2) w hs hw hrep hweak hae
    v hvc hvw hvK q hq henergy hψLip
  have horiginal := tendsto_radialDiskEnergyFirstVariation_of_minimizing_sequence
    g hu hmin hψ hψLip hper
  exact tendsto_nhds_unique htransfer horiginal

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/StressConvergence.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/Attainment.lean ======
section


noncomputable section

open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι
local notation "μ" => volume.restrict (Metric.ball (0 : V) 1)

theorem riemannianDiskEnergy_le_inf_of_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 Φ)
    {r : F → M} {N : Set F} (hN : IsOpen N)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 r N)
    (hΦN : range Φ ⊆ N) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun p : C(closedDisk, M) => riemannianDiskEnergy g p) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (w : V → F)
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (Metric.ball 0 1))
    (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[μ]
      (fun x => fderiv ℝ (fun y => Φ (diskExtension (u n)
        (Complex.orthonormalBasisOneI.repr.symm y)) i) x (EuclideanSpace.single j 1)))
    (hweak : ∀ i (z : Lp V 2 μ),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    (hae : ∀ᵐ x ∂μ,
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (v : V → F) (hvc : ContDiffOn ℝ 1 v (Metric.ball (0 : V) 1))
    (hvw : v =ᵐ[μ] w) (hvK : MapsTo v (Metric.ball (0 : V) 1) (range Φ))
    (q : C(closedDisk, M))
    (hq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      diskExtension q z = r (v (Complex.orthonormalBasisOneI.repr z)))
    : riemannianDiskEnergy g q ≤
      sInf ((fun p : C(closedDisk, M) => riemannianDiskEnergy g p) ''
        weaklyMonotoneDiskCompetitors g γ) := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let f : ℕ → V → F := fun n x => Φ (diskExtension (u n) (e x))
  let A := pullbackMetricCoefficients g r
  have hA : ContinuousOn A (range Φ) :=
    (continuousOn_pullback_metric_coefficients_of_contMDiffOn_one g hN hr).mono hΦN
  have hK : IsCompact (range Φ) := isCompact_range hΦ.continuous
  have hwK : ∀ᵐ x ∂μ, w x ∈ range Φ := by
    filter_upwards [hae] with x hx
    exact hK.isClosed.mem_of_tendsto hx (Eventually.of_forall fun n => mem_range_self _)
  obtain ⟨CΦ, _, hCΦ⟩ := exists_lipschitzWith_comp_and_ae_norm_fderiv_sq_le g hΦ
  choose L hL using fun n => (hu n).2
  have hf (n : ℕ) : LipschitzWith (CΦ * L n) (f n) := by
    have h := (hCΦ (diskExtension (u n)) (L n)
      (diskExtension_riemannian_lipschitz g (hL n))).1
    intro x y
    simpa only [f, Function.comp_apply, e.isometry.edist_eq] using! h (e x) (e y)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hA
  have hBm (n : ℕ) : AEStronglyMeasurable (fun x => A (f n x)) μ :=
    (hA.comp_continuous (hf n).continuous (fun x => mem_range_self _)).aestronglyMeasurable
  have hBC (n : ℕ) : ∀ᵐ x ∂μ, ‖A (f n x)‖ ≤ C :=
    Eventually.of_forall fun x => hC _ (mem_range_self _)
  have hBlim : ∀ᵐ x ∂μ, Tendsto (fun n => A (f n x)) atTop (𝓝 (A (w x))) := by
    filter_upwards [hae, hwK] with x hx hxK
    exact (hA (w x) hxK).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hx, Eventually.of_forall (fun n => mem_range_self _)⟩)
  have hpos (n : ℕ) : ∀ᵐ x ∂μ, ∀ z, 0 ≤ A (f n x) z z :=
    Eventually.of_forall fun x z => (pullbackMetricCoefficients_isPosSemidef g r _).nonneg z
  have hlsc := Analysis.Sobolev.Euclidean.sum_integral_quadratic_gradient_column_le_liminf_of_tendsto_inner
    f w hs hw (fun n => CΦ * L n) hf hrep hweak (fun n x => A (f n x)) (fun x => A (w x))
    hBm C hBC hBlim hpos
  have heq (n : ℕ) : (∑ j : Fin 2, ∫ x in Metric.ball (0 : V) 1,
      A (f n x) (fderiv ℝ (f n) x (EuclideanSpace.single j 1))
        (fderiv ℝ (f n) x (EuclideanSpace.single j 1))) = 2 * riemannianDiskEnergy g (u n) := by
    exact sum_integral_pullback_gradient_eq_two_mul_riemannianDiskEnergy
      g hΦ hN hr hΦN hleft (u n) (hL n)
  simp only [heq] at hlsc
  rw [(hmin.const_mul 2).liminf_eq] at hlsc
  have hqEnergy := (integrable_diskMapEnergyDensity_and_energy_eq_of_contDiffOn_representative
    g hN hr hK hΦN q w hw v hvc hvw hvK hq).2
  rw [hqEnergy]
  change _ / 2 ≤ _
  change (∑ j : Fin 2, ∫ x in Metric.ball (0 : V) 1,
    pullbackMetricCoefficients g r (w x)
      (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
      (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))) ≤ _ at hlsc
  linarith

end DifferentialGeometry.Geometry

end

noncomputable section

open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι
local notation "μ" => volume.restrict (Metric.ball (0 : V) 1)

theorem riemannianDiskEnergy_eq_inf_of_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {N : Set F} (hN : IsOpen N)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r N)
    (hΦN : range Φ ⊆ N) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun p : C(closedDisk, M) => riemannianDiskEnergy g p) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (w : V → F)
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (Metric.ball 0 1))
    (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[μ]
      (fun x => fderiv ℝ (fun y => Φ (diskExtension (u n)
        (Complex.orthonormalBasisOneI.repr.symm y)) i) x (EuclideanSpace.single j 1)))
    (hweak : ∀ i (z : Lp V 2 μ),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    (hae : ∀ᵐ x ∂μ,
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (v : V → F) (hvc : ContDiffOn ℝ 1 v (Metric.ball (0 : V) 1))
    (hvw : v =ᵐ[μ] w) (hvK : MapsTo v (Metric.ball (0 : V) 1) (range Φ))
    (q : C(closedDisk, M))
    (hq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      diskExtension q z = r (v (Complex.orthonormalBasisOneI.repr z)))
    {KΓ : ℝ≥0} (hΓ : LipschitzWith KΓ (fun t : ℝ => Φ (γ (t : loopCircle))))
    (τ : C(loopCircle, loopCircle)) (hτ : IsWeaklyMonotoneOnce τ)
    (hτ0 : τ 0 = 0) (hτ1 : τ ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle))
    (hτ2 : τ ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle))
    (htrace : diskTrace q = γ.comp τ)
    : riemannianDiskEnergy g q =
      sInf ((fun p : C(closedDisk, M) => riemannianDiskEnergy g p) ''
        weaklyMonotoneDiskCompetitors g γ) := by
  have hlo := riemannianDiskEnergy_le_inf_of_minimizing_sequence
    g (hΦ.of_le (by simp)) hN (hr.of_le (by simp)) hΦN hleft
    u hu hmin w hs hw hrep hweak hae v hvc hvw hvK q hq
  obtain ⟨qn, τn, hqn, hτn, hqnTrace, hqnUniform, hτnUniform, hqnEnergy, hhi⟩ :=
    exists_weakly_monotone_disks_tendsto_energy_of_weak_representative
      g hΦ hN hr hΦN hleft γ hΓ w hw v hvc hvw hvK q hq τ hτ hτ0 hτ1 hτ2 htrace
  exact le_antisymm hlo hhi

theorem radialDiskEnergyFirstVariation_eq_zero_of_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {N : Set F} (hN : IsOpen N)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r N)
    (hΦN : range Φ ⊆ N) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun p : C(closedDisk, M) => riemannianDiskEnergy g p) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (w : V → F)
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (Metric.ball 0 1))
    (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[μ]
      (fun x => fderiv ℝ (fun y => Φ (diskExtension (u n)
        (Complex.orthonormalBasisOneI.repr.symm y)) i) x (EuclideanSpace.single j 1)))
    (hweak : ∀ i (z : Lp V 2 μ),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    (hae : ∀ᵐ x ∂μ,
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (v : V → F) (hvc : ContDiffOn ℝ 1 v (Metric.ball (0 : V) 1))
    (hvw : v =ᵐ[μ] w) (hvK : MapsTo v (Metric.ball (0 : V) 1) (range Φ))
    (q : C(closedDisk, M))
    (hq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      diskExtension q z = r (v (Complex.orthonormalBasisOneI.repr z)))
    {KΓ : ℝ≥0} (hΓ : LipschitzWith KΓ (fun t : ℝ => Φ (γ (t : loopCircle))))
    (τ : C(loopCircle, loopCircle)) (hτ : IsWeaklyMonotoneOnce τ)
    (hτ0 : τ 0 = 0) (hτ1 : τ ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle))
    (hτ2 : τ ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle))
    (htrace : diskTrace q = γ.comp τ)
    {ψ : ℝ → ℝ} {C : ℝ≥0} (hψ : Differentiable ℝ ψ)
    (hψLip : LipschitzWith C ψ) (hper : Function.Periodic ψ 1) :
    radialDiskEnergyFirstVariation g q ψ = 0 := by
  have he := riemannianDiskEnergy_eq_inf_of_minimizing_sequence
    g hΦ hN hr hΦN hleft u hu hmin w hs hw hrep hweak hae v hvc hvw hvK q hq
    hΓ τ hτ hτ0 hτ1 hτ2 htrace
  exact radialDiskEnergyFirstVariation_eq_zero_of_energy_attainment
    g (hΦ.of_le (by simp)) hN (hr.of_le (by simp)) hΦN hleft
    u hu hmin w hs hw hrep hweak hae v hvc hvw hvK q hq he hψ hψLip hper

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/Attainment.lean ======
