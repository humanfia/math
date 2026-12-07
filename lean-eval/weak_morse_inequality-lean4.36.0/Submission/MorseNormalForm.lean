import Submission.MorseCongruence
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

open LeanEval.Geometry.WeakMorseInequality
open scoped ContDiff Manifold Topology

namespace Submission

noncomputable section

namespace MorseNormalForm

def inverseCongruenceFamily
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : E → E ≃L[ℝ] E) (v : E) : E →L[ℝ] E :=
  (R v).symm

def displacementMap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : E → E ≃L[ℝ] E) (v : E) : E :=
  inverseCongruenceFamily R v v

theorem contDiffOn_inverseCongruenceFamily
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {R : E → E ≃L[ℝ] E} {s : Set E}
    (hR : ContDiffOn ℝ ∞ (fun v => (R v : E →L[ℝ] E)) s) :
    ContDiffOn ℝ ∞ (inverseCongruenceFamily R) s := by
  intro v hv
  have hinverse := (contDiffAt_map_inverse (R v)).comp_contDiffWithinAt v (hR v hv)
  have hinverseEq : inverseCongruenceFamily R =
      fun y => ContinuousLinearMap.inverse (R y : E →L[ℝ] E) := by
    funext y
    exact (ContinuousLinearMap.inverse_equiv (R y)).symm
  rw [hinverseEq]
  exact hinverse

theorem contDiffOn_displacementMap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {R : E → E ≃L[ℝ] E} {s : Set E}
    (hR : ContDiffOn ℝ ∞ (fun v => (R v : E →L[ℝ] E)) s) :
    ContDiffOn ℝ ∞ (displacementMap R) s := by
  exact (contDiffOn_inverseCongruenceFamily hR).clm_apply contDiffOn_id

theorem displacementMap_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : E → E ≃L[ℝ] E}
    (hR0 : R 0 = ContinuousLinearEquiv.refl ℝ E) :
    displacementMap R 0 = 0 := by
  simp [displacementMap, inverseCongruenceFamily, hR0]

theorem hasFDerivAt_displacementMap_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {R : E → E ≃L[ℝ] E}
    (hR0 : R 0 = ContinuousLinearEquiv.refl ℝ E)
    (hR : ContDiffAt ℝ 1 (fun v => (R v : E →L[ℝ] E)) 0) :
    HasFDerivAt (displacementMap R) (ContinuousLinearMap.id ℝ E) 0 := by
  have hinverse : ContDiffAt ℝ 1 (inverseCongruenceFamily R) 0 := by
    have h := (contDiffAt_map_inverse (R 0)).comp 0 hR
    have hinverseEq : inverseCongruenceFamily R =
        fun y => ContinuousLinearMap.inverse (R y : E →L[ℝ] E) := by
      funext y
      exact (ContinuousLinearMap.inverse_equiv (R y)).symm
    rw [hinverseEq]
    exact h
  let inverseDerivative := fderiv ℝ (inverseCongruenceFamily R) 0
  have hinverseDerivative : HasFDerivAt (inverseCongruenceFamily R) inverseDerivative 0 :=
    hinverse.differentiableAt one_ne_zero |>.hasFDerivAt
  have happ := hinverseDerivative.clm_apply (hasFDerivAt_id (x := (0 : E)))
  have hderivative :
      inverseCongruenceFamily R 0 ∘SL ContinuousLinearMap.id ℝ E +
          inverseDerivative.flip (id (0 : E)) =
        ContinuousLinearMap.id ℝ E := by
    apply ContinuousLinearMap.ext
    intro z
    simp [inverseCongruenceFamily, hR0]
  rw [hderivative] at happ
  change HasFDerivAt (fun y => inverseCongruenceFamily R y y)
    (ContinuousLinearMap.id ℝ E) 0
  simpa only [id_eq] using happ

theorem exists_smooth_localEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : E → E} {s : Set E}
    (hs : IsOpen s) (hzero : 0 ∈ s)
    (hφ : ContDiffOn ℝ ∞ φ s) (hφzero : φ 0 = 0)
    (hφ' : HasFDerivAt φ (ContinuousLinearMap.id ℝ E) 0) :
    ∃ coordinates : OpenPartialHomeomorph E E,
      0 ∈ coordinates.source ∧
      coordinates.source ⊆ s ∧
      (coordinates : E → E) = φ ∧
      coordinates 0 = 0 ∧
      ContDiffOn ℝ ∞ coordinates coordinates.source ∧
      ContDiffOn ℝ ∞ coordinates.symm coordinates.target := by
  let derivativeGoodSet : Set E :=
    s ∩ (fderiv ℝ φ) ⁻¹' Metric.ball (1 : E →L[ℝ] E) 1
  have hderivativeContinuous : ContinuousOn (fderiv ℝ φ) s :=
    hφ.continuousOn_fderiv_of_isOpen hs (by simp)
  have hgoodOpen : IsOpen derivativeGoodSet := by
    exact hderivativeContinuous.isOpen_inter_preimage hs Metric.isOpen_ball
  have hgoodZero : 0 ∈ derivativeGoodSet := by
    refine ⟨hzero, ?_⟩
    change fderiv ℝ φ 0 ∈ Metric.ball (1 : E →L[ℝ] E) 1
    rw [hφ'.fderiv]
    simpa only [ContinuousLinearMap.one_def] using
      (Metric.mem_ball_self (x := (1 : E →L[ℝ] E)) zero_lt_one)
  have hφAt : ContDiffAt ℝ ∞ φ 0 := hφ.contDiffAt (hs.mem_nhds hzero)
  have hφEquiv : HasFDerivAt φ
      (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) 0 := by
    simpa using hφ'
  let localCoordinates := hφAt.toOpenPartialHomeomorph φ hφEquiv (by simp)
  let coordinates := localCoordinates.restrOpen derivativeGoodSet hgoodOpen
  have hlocalZero : 0 ∈ localCoordinates.source := by
    exact hφAt.mem_toOpenPartialHomeomorph_source hφEquiv (by simp)
  have hcoordinatesZero : 0 ∈ coordinates.source := by
    change 0 ∈ localCoordinates.source ∩ derivativeGoodSet
    exact ⟨hlocalZero, hgoodZero⟩
  have hsourceSubset : coordinates.source ⊆ s := by
    intro y hy
    change y ∈ localCoordinates.source ∩ derivativeGoodSet at hy
    exact hy.2.1
  have hcoe : (coordinates : E → E) = φ := by
    rfl
  have hmapZero : coordinates 0 = 0 := by
    change φ 0 = 0
    exact hφzero
  have hsmooth : ContDiffOn ℝ ∞ coordinates coordinates.source := by
    change ContDiffOn ℝ ∞ φ coordinates.source
    exact hφ.mono hsourceSubset
  have hsmoothSymm : ContDiffOn ℝ ∞ coordinates.symm coordinates.target := by
    intro y hy
    let v := coordinates.symm y
    have hvSource : v ∈ coordinates.source := coordinates.symm.map_source hy
    have hvGood : v ∈ derivativeGoodSet := by
      change v ∈ localCoordinates.source ∩ derivativeGoodSet at hvSource
      exact hvSource.2
    change v ∈ s ∧ fderiv ℝ φ v ∈ Metric.ball (1 : E →L[ℝ] E) 1 at hvGood
    have hvAt : ContDiffAt ℝ ∞ φ v := hφ.contDiffAt (hs.mem_nhds hvGood.1)
    have hnorm : ‖1 - fderiv ℝ φ v‖ < 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hvGood
      simpa [norm_sub_rev] using hvGood.2
    have hunit : IsUnit (fderiv ℝ φ v) := by
      have hu := isUnit_one_sub_of_norm_lt_one hnorm
      simpa using hu
    let derivativeEquiv : E ≃L[ℝ] E := ContinuousLinearEquiv.ofUnit hunit.unit
    have hderivativeEquiv : (derivativeEquiv : E →L[ℝ] E) = fderiv ℝ φ v := by
      change (hunit.unit : E →L[ℝ] E) = fderiv ℝ φ v
      exact hunit.unit_spec
    have hφDeriv : HasFDerivAt φ (derivativeEquiv : E →L[ℝ] E) v := by
      rw [hderivativeEquiv]
      exact (hvAt.differentiableAt (by simp)).hasFDerivAt
    have hcoordinatesDeriv :
        HasFDerivAt coordinates (derivativeEquiv : E →L[ℝ] E) v := by
      change HasFDerivAt φ (derivativeEquiv : E →L[ℝ] E) v
      exact hφDeriv
    have hcoordinatesAt : ContDiffAt ℝ ∞ coordinates v := by
      change ContDiffAt ℝ ∞ φ v
      exact hvAt
    exact (coordinates.contDiffAt_symm hy hcoordinatesDeriv hcoordinatesAt).contDiffWithinAt
  exact ⟨coordinates, hcoordinatesZero, hsourceSubset, hcoe, hmapZero, hsmooth, hsmoothSymm⟩

end MorseNormalForm

theorem exists_morseNormalFormAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) {x : M}
    (hx : IsCriticalPoint I f x) :
    Nonempty (MorseNormalFormAt I f x) := by
  obtain ⟨splitting⟩ := exists_morseHessianSplitting hf hx
  obtain ⟨congruenceRadius, hcongruenceRadius, _hcongruenceChart, R,
      hRZero, hRSmooth, hcongruence⟩ :=
    MorseCongruence.exists_chartBall_smooth_signedCongruence hf x splitting
  obtain ⟨factorRadius, hfactorRadius, hfactorChart, hfactor⟩ :=
    exists_local_normalized_secondOrder_factorization hf hx
  let localSet : Set E := Metric.ball 0 congruenceRadius ∩ Metric.ball 0 factorRadius
  have hlocalOpen : IsOpen localSet := Metric.isOpen_ball.inter Metric.isOpen_ball
  have hlocalZero : 0 ∈ localSet := by
    exact ⟨Metric.mem_ball_self hcongruenceRadius,
      Metric.mem_ball_self hfactorRadius⟩
  have hRSmoothLocal : ContDiffOn ℝ ∞ (fun v => (R v : E →L[ℝ] E)) localSet :=
    hRSmooth.mono Set.inter_subset_left
  have hdisplacementSmooth : ContDiffOn ℝ ∞ (MorseNormalForm.displacementMap R) localSet :=
    MorseNormalForm.contDiffOn_displacementMap hRSmoothLocal
  have hRAt : ContDiffAt ℝ ∞ (fun v => (R v : E →L[ℝ] E)) 0 :=
    hRSmooth.contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hcongruenceRadius))
  have hdisplacementZero : MorseNormalForm.displacementMap R 0 = 0 :=
    MorseNormalForm.displacementMap_zero hRZero
  have hdisplacementDerivative : HasFDerivAt (MorseNormalForm.displacementMap R)
      (ContinuousLinearMap.id ℝ E) 0 :=
    MorseNormalForm.hasFDerivAt_displacementMap_zero hRZero (hRAt.of_le (by simp))
  obtain ⟨displacementCoordinates, hdisplacementSourceZero, hdisplacementSource,
      hdisplacementCoe, hdisplacementMapZero, hdisplacementCoordinatesSmooth,
      hdisplacementCoordinatesSymmSmooth⟩ :=
    MorseNormalForm.exists_smooth_localEquiv hlocalOpen hlocalZero hdisplacementSmooth
      hdisplacementZero hdisplacementDerivative
  let center : E := extChartAt I x x
  let coordinates : OpenPartialHomeomorph E E :=
    (Homeomorph.subRight center).transOpenPartialHomeomorph displacementCoordinates
  have hcenterSource : center ∈ coordinates.source := by
    change center - center ∈ displacementCoordinates.source
    simpa using hdisplacementSourceZero
  have hsourceChart : coordinates.source ⊆ (extChartAt I x).target := by
    intro y hy
    have hvSource : y - center ∈ displacementCoordinates.source := by
      change y - center ∈ displacementCoordinates.source at hy
      exact hy
    have hvLocal := hdisplacementSource hvSource
    apply hfactorChart
    simpa [center, Metric.mem_ball, dist_eq_norm] using hvLocal.2
  have hcenterZero : coordinates center = 0 := by
    change displacementCoordinates (center - center) = 0
    simpa using hdisplacementMapZero
  have hcoordinatesSmooth : ContDiffOn ℝ ∞ coordinates coordinates.source := by
    have htranslationSmooth : ContDiffOn ℝ ∞ (fun y : E => y - center) coordinates.source :=
      contDiffOn_id.sub contDiffOn_const
    have hmaps : Set.MapsTo (fun y : E => y - center) coordinates.source
        displacementCoordinates.source := by
      intro y hy
      change y - center ∈ displacementCoordinates.source at hy
      exact hy
    have hcomp := hdisplacementCoordinatesSmooth.comp htranslationSmooth hmaps
    change ContDiffOn ℝ ∞
      (fun y : E => displacementCoordinates (y - center)) coordinates.source
    exact hcomp
  have hcoordinatesSymmSmooth :
      ContDiffOn ℝ ∞ coordinates.symm coordinates.target := by
    change ContDiffOn ℝ ∞ (fun u : E => displacementCoordinates.symm u + center)
      displacementCoordinates.target
    exact hdisplacementCoordinatesSymmSmooth.add contDiffOn_const
  have hnormalForm : ∀ y ∈ coordinates.source,
      f ((extChartAt I x).symm y) =
        f x + (2 : ℝ)⁻¹ * QuadraticMap.weightedSumSquares ℝ splitting.weights
          (splitting.isometry (coordinates y)) := by
    intro y hy
    let v : E := y - center
    let u : E := coordinates y
    have hvSource : v ∈ displacementCoordinates.source := by
      change y - center ∈ displacementCoordinates.source at hy
      simpa [v] using hy
    have hvLocal := hdisplacementSource hvSource
    have hu : u = MorseNormalForm.displacementMap R v := by
      change coordinates y = MorseNormalForm.displacementMap R v
      change displacementCoordinates (y - center) = MorseNormalForm.displacementMap R v
      rw [hdisplacementCoe]
    have hRv : R v u = v := by
      rw [hu]
      simp [MorseNormalForm.displacementMap, MorseNormalForm.inverseCongruenceFamily]
    have hfactorAt := hfactor v (by
      simpa [Metric.mem_ball, dist_zero_right] using hvLocal.2)
    have haverage :
        normalizedHessianAverage (f ∘ (extChartAt I x).symm) center v ![v, v] =
          localHessian I f x ![u, u] := by
      simpa only [hRv] using hcongruence v hvLocal.1 u u
    calc
      f ((extChartAt I x).symm y) =
          f x + (2 : ℝ)⁻¹ *
            normalizedHessianAverage (f ∘ (extChartAt I x).symm) center v ![v, v] := by
        simpa [center, v] using hfactorAt
      _ = f x + (2 : ℝ)⁻¹ * localHessian I f x ![u, u] := by
        rw [haverage]
      _ = f x + (2 : ℝ)⁻¹ * QuadraticMap.weightedSumSquares ℝ splitting.weights
          (splitting.isometry (coordinates y)) := by
        rw [← localHessianQuadratic_apply, ← splitting.isometry_quadratic]
  exact ⟨{
    critical := hx
    splitting := splitting
    coordinates := coordinates
    center_mem_source := hcenterSource
    source_subset_chart_target := hsourceChart
    center_to_zero := hcenterZero
    smooth_coordinates := hcoordinatesSmooth
    smooth_coordinates_symm := hcoordinatesSymmSmooth
    normal_form := hnormalForm
  }⟩

end

end Submission
