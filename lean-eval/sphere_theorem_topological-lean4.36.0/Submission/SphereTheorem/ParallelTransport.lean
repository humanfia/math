import Submission.SphereTheorem.GlobalGeodesic
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Topology.UnitInterval

open scoped Bundle ContDiff Manifold NNReal Topology
open Bundle Set

namespace Submission.SphereTheorem

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
  [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

noncomputable def covariantCoordinateDerivative
    (p : M) (position velocity fieldValue fieldDerivative : E) : E :=
  fieldDerivative + Submission.GeodesicODE.christoffel I M p
    position velocity fieldValue

noncomputable abbrev FieldAlong (curve : ℝ → M) :=
  (time : ℝ) → TangentSpace I (curve time)

noncomputable def curveCoordinate (p : M) (curve : ℝ → M) (time : ℝ) : E :=
  extChartAt I p (curve time)

noncomputable def fieldAlongCoordinate
    (p : M) (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ) : E :=
  ((trivializationAt E (TangentSpace I) p) ⟨curve time, field time⟩).2

noncomputable def covariantDerivativeAlongInChart
    (p : M) (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ) :
    TangentSpace I (curve time) :=
  Submission.GeodesicODE.modelToTangent I p (curve time)
    (covariantCoordinateDerivative (I := I) (M := M) p
      (curveCoordinate (I := I) p curve time)
      (deriv (curveCoordinate (I := I) p curve) time)
      (fieldAlongCoordinate (I := I) p curve field time)
      (deriv (fieldAlongCoordinate (I := I) p curve field) time))

noncomputable def covariantDerivativeAlong
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ) :
    TangentSpace I (curve time) :=
  covariantDerivativeAlongInChart (I := I) (M := M) (curve time) curve field time

noncomputable def FieldAlongDifferentiableAt
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ) : Prop :=
  ∃ p : M,
    curve time ∈ (extChartAt I p).source ∧
      DifferentiableAt ℝ (fieldAlongCoordinate (I := I) p curve field) time

noncomputable def CurveDifferentiableAt (curve : ℝ → M) (time : ℝ) : Prop :=
  ContinuousAt curve time ∧
    ∃ p : M,
      curve time ∈ (extChartAt I p).source ∧
        DifferentiableAt ℝ (curveCoordinate (I := I) p curve) time

noncomputable def IsParallelAt
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ) : Prop :=
  CurveDifferentiableAt (I := I) curve time ∧
    FieldAlongDifferentiableAt (I := I) curve field time ∧
      covariantDerivativeAlong (I := I) (M := M) curve field time = 0

noncomputable def IsParallelAlongOn
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) (times : Set ℝ) : Prop :=
  ∀ time ∈ times,
    CurveDifferentiableAt (I := I) curve time ∧
      FieldAlongDifferentiableAt (I := I) curve field time ∧
        covariantDerivativeAlong (I := I) (M := M) curve field time = 0

noncomputable def IsLocallyParallelAlongOn
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) (times : Set ℝ) : Prop :=
  ∀ time ∈ times,
    ∀ᶠ nearby in 𝓝 time,
      IsParallelAt (I := I) (M := M) curve field nearby

noncomputable def IsParallelAlong
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) : Prop :=
  IsParallelAlongOn (I := I) (M := M) curve field Set.univ

omit [CompleteSpace E] [I.Boundaryless] in
theorem isParallelAlong_iff
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) :
    IsParallelAlong (I := I) (M := M) curve field ↔
      ∀ time,
        CurveDifferentiableAt (I := I) curve time ∧
          FieldAlongDifferentiableAt (I := I) curve field time ∧
            covariantDerivativeAlong (I := I) (M := M) curve field time = 0 := by
  simp [IsParallelAlong, IsParallelAlongOn]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem coordinate_modelToTangent
    (p x : M) (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (value : E) :
    ((trivializationAt E (TangentSpace I) p)
      ⟨x, Submission.GeodesicODE.modelToTangent I p x value⟩).2 = value := by
  let trivialization := trivializationAt E (TangentSpace I) p
  change (trivialization.linearEquivAt ℝ x hx)
    ((trivialization.linearEquivAt ℝ x hx).symm value) = value
  exact (trivialization.linearEquivAt ℝ x hx).apply_symm_apply value

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem modelToTangent_injective
    (p x : M) (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet) :
    Function.Injective (Submission.GeodesicODE.modelToTangent I p x) := by
  intro first second heq
  rw [← coordinate_modelToTangent (I := I) p x hx first,
    ← coordinate_modelToTangent (I := I) p x hx second, heq]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem modelToTangent_add
    (p x : M) (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (first second : E) :
    Submission.GeodesicODE.modelToTangent I p x (first + second) =
      Submission.GeodesicODE.modelToTangent I p x first +
        Submission.GeodesicODE.modelToTangent I p x second := by
  let trivialization := trivializationAt E (TangentSpace I) p
  change trivialization.symm x (first + second) =
    trivialization.symm x first + trivialization.symm x second
  rw [← trivialization.symmL_apply (R := ℝ) hx,
    map_add, trivialization.symmL_apply hx, trivialization.symmL_apply hx]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem modelToTangent_smul
    (p x : M) (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (scalar : ℝ) (value : E) :
    Submission.GeodesicODE.modelToTangent I p x (scalar • value) =
      scalar • Submission.GeodesicODE.modelToTangent I p x value := by
  let trivialization := trivializationAt E (TangentSpace I) p
  change trivialization.symm x (scalar • value) = scalar • trivialization.symm x value
  rw [← trivialization.symmL_apply (R := ℝ) hx,
    map_smul, trivialization.symmL_apply hx]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem modelToTangent_zero
    (p x : M) (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet) :
    Submission.GeodesicODE.modelToTangent I p x 0 = 0 := by
  simpa using modelToTangent_smul (I := I) p x hx 0 (0 : E)

omit [CompleteSpace E] [I.Boundaryless] in
theorem fieldAlongCoordinate_covariantDerivativeAlongInChart
    (p : M) (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ)
    (hcurve : curve time ∈ (trivializationAt E (TangentSpace I) p).baseSet) :
    fieldAlongCoordinate (I := I) p curve
        (fun time => covariantDerivativeAlongInChart
          (I := I) (M := M) p curve field time) time =
      covariantCoordinateDerivative (I := I) (M := M) p
        (curveCoordinate (I := I) p curve time)
        (deriv (curveCoordinate (I := I) p curve) time)
        (fieldAlongCoordinate (I := I) p curve field time)
        (deriv (fieldAlongCoordinate (I := I) p curve field) time) := by
  exact coordinate_modelToTangent (I := I) p (curve time) hcurve _

omit [CompleteSpace E] in
theorem covariantCoordinateDerivative_coordinateChange
    (p q : M) {position : E}
    (hposition : position ∈ Submission.GeodesicODE.coordinateChangeSource I p q)
    (velocity fieldValue fieldDerivative : E) :
    fderiv ℝ (Submission.GeodesicODE.coordinateChange I p q) position
        (covariantCoordinateDerivative (I := I) (M := M) p position velocity
          fieldValue fieldDerivative) =
      covariantCoordinateDerivative (I := I) (M := M) q
        (Submission.GeodesicODE.coordinateChange I p q position)
        (fderiv ℝ (Submission.GeodesicODE.coordinateChange I p q) position velocity)
        (fderiv ℝ (Submission.GeodesicODE.coordinateChange I p q) position fieldValue)
        (fderiv ℝ (Submission.GeodesicODE.coordinateChange I p q) position fieldDerivative +
          fderiv ℝ (fderiv ℝ (Submission.GeodesicODE.coordinateChange I p q))
            position velocity fieldValue) := by
  unfold covariantCoordinateDerivative
  rw [map_add, Submission.GeodesicODE.christoffel_coordinateChange
    I M p q hposition velocity fieldValue]
  abel

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem curveCoordinate_coordinateChange
    (p q : M) (curve : ℝ → M) (time : ℝ)
    (hcurveP : curve time ∈ (extChartAt I p).source) :
    curveCoordinate (I := I) q curve time =
      Submission.GeodesicODE.coordinateChange I p q
        (curveCoordinate (I := I) p curve time) := by
  change extChartAt I q (curve time) =
    extChartAt I q ((extChartAt I p).symm (extChartAt I p (curve time)))
  rw [(extChartAt I p).left_inv hcurveP]

omit [FiniteDimensional ℝ E] [CompleteSpace E]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem fieldAlongCoordinate_coordinateChange
    (p q : M) (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ)
    (hcurveP : curve time ∈ (extChartAt I p).source)
    (hcurveQ : curve time ∈ (extChartAt I q).source) :
    fieldAlongCoordinate (I := I) q curve field time =
      fderiv ℝ (Submission.GeodesicODE.coordinateChange I p q)
        (curveCoordinate (I := I) p curve time)
        (fieldAlongCoordinate (I := I) p curve field time) := by
  have hbaseP : curve time ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    simpa [extChartAt_source] using hcurveP
  have hbaseQ : curve time ∈ (trivializationAt E (TangentSpace I) q).baseSet := by
    simpa [extChartAt_source] using hcurveQ
  have hsource := Submission.GeodesicODE.extChartAt_mem_coordinateChangeSource
    I p q hcurveP hcurveQ
  apply modelToTangent_injective (I := I) q (curve time) hbaseQ
  dsimp only [fieldAlongCoordinate, curveCoordinate]
  rw [modelToTangent_coordinate q (curve time) hbaseQ (field time)]
  rw [Submission.GeodesicODE.fderiv_coordinateChange_eq_tangentCoordChange
    I p q hsource, (extChartAt I p).left_inv hcurveP]
  rw [Submission.GeodesicODE.modelToTangent_tangentCoordChange
    I p q (curve time) hcurveP hcurveQ]
  exact (modelToTangent_coordinate p (curve time) hbaseP (field time)).symm

omit [FiniteDimensional ℝ E] [CompleteSpace E]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem curveDifferentiableAt_iff_inChart
    (p : M) (curve : ℝ → M) (time : ℝ)
    (hcurve : Continuous curve)
    (hsource : curve time ∈ (extChartAt I p).source) :
    CurveDifferentiableAt (I := I) curve time ↔
      DifferentiableAt ℝ (curveCoordinate (I := I) p curve) time := by
  constructor
  · rintro ⟨_, q, hsourceQ, hpositionQ⟩
    let positionQ := curveCoordinate (I := I) q curve
    let coordinateChange := Submission.GeodesicODE.coordinateChange I q p
    let times := curve ⁻¹' (extChartAt I q).source ∩ curve ⁻¹' (extChartAt I p).source
    have htimesOpen : IsOpen times :=
      ((isOpen_extChartAt_source q).preimage hcurve).inter
        ((isOpen_extChartAt_source p).preimage hcurve)
    have htime : time ∈ times := ⟨hsourceQ, hsource⟩
    have hcoordinateChange : DifferentiableAt ℝ coordinateChange (positionQ time) :=
      (Submission.GeodesicODE.coordinateChange_contDiffAt I q p
        (Submission.GeodesicODE.extChartAt_mem_coordinateChangeSource
          I q p hsourceQ hsource)).differentiableAt (by norm_num)
    have heq : curveCoordinate (I := I) p curve =ᶠ[𝓝 time]
        coordinateChange ∘ positionQ := by
      filter_upwards [htimesOpen.mem_nhds htime] with s hs
      exact curveCoordinate_coordinateChange (I := I) q p curve s hs.1
    apply heq.differentiableAt_iff.mpr
    exact hcoordinateChange.comp time hpositionQ
  · exact fun hposition => ⟨hcurve.continuousAt, p, hsource, hposition⟩

omit [FiniteDimensional ℝ E] [CompleteSpace E]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem fieldAlongDifferentiableAt_iff_inChart
    (p : M) (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ)
    (hcurve : Continuous curve)
    (hsource : curve time ∈ (extChartAt I p).source)
    (hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time) :
    FieldAlongDifferentiableAt (I := I) curve field time ↔
      DifferentiableAt ℝ (fieldAlongCoordinate (I := I) p curve field) time := by
  constructor
  · rintro ⟨q, hsourceQ, hfieldQ⟩
    let positionQ := curveCoordinate (I := I) q curve
    let fieldQ := fieldAlongCoordinate (I := I) q curve field
    let coordinateChange := Submission.GeodesicODE.coordinateChange I q p
    let times := curve ⁻¹' (extChartAt I q).source ∩ curve ⁻¹' (extChartAt I p).source
    have htimesOpen : IsOpen times :=
      ((isOpen_extChartAt_source q).preimage hcurve).inter
        ((isOpen_extChartAt_source p).preimage hcurve)
    have htime : time ∈ times := ⟨hsourceQ, hsource⟩
    have hpositionQ : DifferentiableAt ℝ positionQ time :=
      (curveDifferentiableAt_iff_inChart (I := I) q curve time hcurve hsourceQ).mp
        hcurveDifferentiable
    have hcoordinateChange : ContDiffAt ℝ 2 coordinateChange (positionQ time) :=
      (Submission.GeodesicODE.coordinateChange_contDiffAt I q p
        (Submission.GeodesicODE.extChartAt_mem_coordinateChangeSource
          I q p hsourceQ hsource)).of_le (WithTop.coe_le_coe.2 le_top)
    have heq : fieldAlongCoordinate (I := I) p curve field =ᶠ[𝓝 time]
        (fun s => fderiv ℝ coordinateChange (positionQ s) (fieldQ s)) := by
      filter_upwards [htimesOpen.mem_nhds htime] with s hs
      exact fieldAlongCoordinate_coordinateChange
        (I := I) q p curve field s hs.1 hs.2
    apply heq.differentiableAt_iff.mpr
    have hderivative : DifferentiableAt ℝ
        (fderiv ℝ coordinateChange) (positionQ time) :=
      (hcoordinateChange.fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)
    exact (hderivative.comp time hpositionQ).clm_apply hfieldQ
  · exact fun hfield => ⟨p, hsource, hfield⟩

omit [FiniteDimensional ℝ E] [CompleteSpace E]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem fieldAlongDifferentiableAt_add
    (curve : ℝ → M) (first second : FieldAlong (I := I) curve) (time : ℝ)
    (hcurve : Continuous curve)
    (hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time)
    (hfirst : FieldAlongDifferentiableAt (I := I) curve first time)
    (hsecond : FieldAlongDifferentiableAt (I := I) curve second time) :
    FieldAlongDifferentiableAt (I := I) curve
      (fun s => first s + second s) time := by
  let p := curve time
  let trivialization := trivializationAt E (TangentSpace I) p
  let firstCoordinate := fieldAlongCoordinate (I := I) p curve first
  let secondCoordinate := fieldAlongCoordinate (I := I) p curve second
  let sumCoordinate := fieldAlongCoordinate (I := I) p curve
    (fun s => first s + second s)
  have hp : p ∈ trivialization.baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) p
  have hsource : curve time ∈ (extChartAt I p).source := mem_extChartAt_source p
  have hfirstCoordinate : DifferentiableAt ℝ firstCoordinate time :=
    (fieldAlongDifferentiableAt_iff_inChart
      (I := I) p curve first time hcurve hsource hcurveDifferentiable).mp hfirst
  have hsecondCoordinate : DifferentiableAt ℝ secondCoordinate time :=
    (fieldAlongDifferentiableAt_iff_inChart
      (I := I) p curve second time hcurve hsource hcurveDifferentiable).mp hsecond
  have hnear : ∀ᶠ s in 𝓝 time, curve s ∈ trivialization.baseSet :=
    hcurve.continuousAt (trivialization.open_baseSet.mem_nhds hp)
  have hsum : sumCoordinate =ᶠ[𝓝 time]
      (fun s => firstCoordinate s + secondCoordinate s) := by
    filter_upwards [hnear] with s hs
    change (trivialization.linearEquivAt ℝ (curve s) hs) (first s + second s) =
      (trivialization.linearEquivAt ℝ (curve s) hs) (first s) +
        (trivialization.linearEquivAt ℝ (curve s) hs) (second s)
    exact map_add _ _ _
  apply (fieldAlongDifferentiableAt_iff_inChart
    (I := I) p curve (fun s => first s + second s) time
      hcurve hsource hcurveDifferentiable).mpr
  apply hsum.differentiableAt_iff.mpr
  exact hfirstCoordinate.add hsecondCoordinate

omit [FiniteDimensional ℝ E] [CompleteSpace E]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem fieldAlongDifferentiableAt_const_smul
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (scalar : ℝ) (time : ℝ) (hcurve : Continuous curve)
    (hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time)
    (hfield : FieldAlongDifferentiableAt (I := I) curve field time) :
    FieldAlongDifferentiableAt (I := I) curve
      (fun s => scalar • field s) time := by
  let p := curve time
  let trivialization := trivializationAt E (TangentSpace I) p
  let fieldCoordinate := fieldAlongCoordinate (I := I) p curve field
  let scaledCoordinate := fieldAlongCoordinate (I := I) p curve
    (fun s => scalar • field s)
  have hp : p ∈ trivialization.baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) p
  have hsource : curve time ∈ (extChartAt I p).source := mem_extChartAt_source p
  have hfieldCoordinate : DifferentiableAt ℝ fieldCoordinate time :=
    (fieldAlongDifferentiableAt_iff_inChart
      (I := I) p curve field time hcurve hsource hcurveDifferentiable).mp hfield
  have hnear : ∀ᶠ s in 𝓝 time, curve s ∈ trivialization.baseSet :=
    hcurve.continuousAt (trivialization.open_baseSet.mem_nhds hp)
  have hscaled : scaledCoordinate =ᶠ[𝓝 time]
      (fun s => scalar • fieldCoordinate s) := by
    filter_upwards [hnear] with s hs
    change (trivialization.linearEquivAt ℝ (curve s) hs) (scalar • field s) =
      scalar • (trivialization.linearEquivAt ℝ (curve s) hs) (field s)
    exact map_smul _ _ _
  apply (fieldAlongDifferentiableAt_iff_inChart
    (I := I) p curve (fun s => scalar • field s) time
      hcurve hsource hcurveDifferentiable).mpr
  apply hscaled.differentiableAt_iff.mpr
  exact (differentiableAt_const scalar).smul hfieldCoordinate

omit [FiniteDimensional ℝ E] [CompleteSpace E]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem fieldAlongDifferentiableAt_smul
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (scalar : ℝ → ℝ) (time : ℝ) (hcurve : Continuous curve)
    (hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time)
    (hfield : FieldAlongDifferentiableAt (I := I) curve field time)
    (hscalar : DifferentiableAt ℝ scalar time) :
    FieldAlongDifferentiableAt (I := I) curve
      (fun s => scalar s • field s) time := by
  let p := curve time
  let trivialization := trivializationAt E (TangentSpace I) p
  let fieldCoordinate := fieldAlongCoordinate (I := I) p curve field
  let scaledCoordinate := fieldAlongCoordinate (I := I) p curve
    (fun s => scalar s • field s)
  have hp : p ∈ trivialization.baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) p
  have hsource : curve time ∈ (extChartAt I p).source := mem_extChartAt_source p
  have hfieldCoordinate : DifferentiableAt ℝ fieldCoordinate time :=
    (fieldAlongDifferentiableAt_iff_inChart
      (I := I) p curve field time hcurve hsource hcurveDifferentiable).mp hfield
  have hnear : ∀ᶠ s in 𝓝 time, curve s ∈ trivialization.baseSet :=
    hcurve.continuousAt (trivialization.open_baseSet.mem_nhds hp)
  have hscaled : scaledCoordinate =ᶠ[𝓝 time]
      (fun s => scalar s • fieldCoordinate s) := by
    filter_upwards [hnear] with s hs
    change (trivialization.linearEquivAt ℝ (curve s) hs) (scalar s • field s) =
      scalar s • (trivialization.linearEquivAt ℝ (curve s) hs) (field s)
    exact map_smul _ _ _
  apply (fieldAlongDifferentiableAt_iff_inChart
    (I := I) p curve (fun s => scalar s • field s) time
      hcurve hsource hcurveDifferentiable).mpr
  apply hscaled.differentiableAt_iff.mpr
  exact hscalar.smul hfieldCoordinate

omit [FiniteDimensional ℝ E] [CompleteSpace E]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem fieldAlongDifferentiableAt_zero
    (curve : ℝ → M) (time : ℝ) (hcurve : Continuous curve)
    (hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time) :
    FieldAlongDifferentiableAt (I := I) curve (fun _ => 0) time := by
  let p := curve time
  let trivialization := trivializationAt E (TangentSpace I) p
  let zeroCoordinate := fieldAlongCoordinate (I := I) p curve (fun _ => 0)
  have hp : p ∈ trivialization.baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) p
  have hsource : curve time ∈ (extChartAt I p).source := mem_extChartAt_source p
  have hnear : ∀ᶠ s in 𝓝 time, curve s ∈ trivialization.baseSet :=
    hcurve.continuousAt (trivialization.open_baseSet.mem_nhds hp)
  have hzero : zeroCoordinate =ᶠ[𝓝 time] (fun _ => 0) := by
    filter_upwards [hnear] with s hs
    change (trivialization.linearEquivAt ℝ (curve s) hs) 0 = 0
    exact map_zero _
  apply (fieldAlongDifferentiableAt_iff_inChart
    (I := I) p curve (fun _ => 0) time hcurve hsource hcurveDifferentiable).mpr
  exact hzero.differentiableAt_iff.mpr (differentiableAt_const 0)

omit [FiniteDimensional ℝ E] [CompleteSpace E]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem fieldAlongDifferentiableAt_finset_sum
    {ι : Type*} (indices : Finset ι) (curve : ℝ → M)
    (fields : ι → FieldAlong (I := I) curve) (time : ℝ)
    (hcurve : Continuous curve)
    (hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time)
    (hfields : ∀ index ∈ indices,
      FieldAlongDifferentiableAt (I := I) curve (fields index) time) :
    FieldAlongDifferentiableAt (I := I) curve
      (fun current => ∑ index ∈ indices, fields index current) time := by
  classical
  induction indices using Finset.induction_on with
  | empty =>
      simpa using fieldAlongDifferentiableAt_zero
        (I := I) curve time hcurve hcurveDifferentiable
  | @insert index indices hindex ih =>
      have hfirst := hfields index (Finset.mem_insert_self index indices)
      have hrest := ih (fun current hcurrent =>
        hfields current (Finset.mem_insert_of_mem hcurrent))
      simpa only [Finset.sum_insert hindex] using fieldAlongDifferentiableAt_add
        (I := I) curve (fields index)
          (fun current => ∑ currentIndex ∈ indices, fields currentIndex current)
          time hcurve hcurveDifferentiable hfirst hrest

omit [CompleteSpace E] in
theorem covariantDerivativeAlongInChart_eq_of_coordinateChange
    (p q : M) (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ)
    (hcurveP : curve time ∈ (extChartAt I p).source)
    (hcurveQ : curve time ∈ (extChartAt I q).source)
    (hvelocity :
      deriv (curveCoordinate (I := I) q curve) time =
        fderiv ℝ (Submission.GeodesicODE.coordinateChange I p q)
          (curveCoordinate (I := I) p curve time)
          (deriv (curveCoordinate (I := I) p curve) time))
    (hfieldValue :
      fieldAlongCoordinate (I := I) q curve field time =
        fderiv ℝ (Submission.GeodesicODE.coordinateChange I p q)
          (curveCoordinate (I := I) p curve time)
          (fieldAlongCoordinate (I := I) p curve field time))
    (hfieldDerivative :
      deriv (fieldAlongCoordinate (I := I) q curve field) time =
        fderiv ℝ (Submission.GeodesicODE.coordinateChange I p q)
            (curveCoordinate (I := I) p curve time)
            (deriv (fieldAlongCoordinate (I := I) p curve field) time) +
          fderiv ℝ (fderiv ℝ (Submission.GeodesicODE.coordinateChange I p q))
            (curveCoordinate (I := I) p curve time)
            (deriv (curveCoordinate (I := I) p curve) time)
            (fieldAlongCoordinate (I := I) p curve field time)) :
    covariantDerivativeAlongInChart (I := I) (M := M) p curve field time =
      covariantDerivativeAlongInChart (I := I) (M := M) q curve field time := by
  let position := curveCoordinate (I := I) p curve time
  let velocity := deriv (curveCoordinate (I := I) p curve) time
  let fieldValue := fieldAlongCoordinate (I := I) p curve field time
  let fieldDerivative := deriv (fieldAlongCoordinate (I := I) p curve field) time
  let coordinateChange := Submission.GeodesicODE.coordinateChange I p q
  let A := fderiv ℝ coordinateChange position
  let derivativeP := covariantCoordinateDerivative (I := I) (M := M) p
    position velocity fieldValue fieldDerivative
  have hsource : position ∈ Submission.GeodesicODE.coordinateChangeSource I p q :=
    Submission.GeodesicODE.extChartAt_mem_coordinateChangeSource I p q hcurveP hcurveQ
  have hposition : curveCoordinate (I := I) q curve time = coordinateChange position := by
    change extChartAt I q (curve time) =
      extChartAt I q ((extChartAt I p).symm (extChartAt I p (curve time)))
    rw [(extChartAt I p).left_inv hcurveP]
  have hcoordinate := covariantCoordinateDerivative_coordinateChange
    (I := I) (M := M) p q hsource velocity fieldValue fieldDerivative
  have hderivativeQ :
      covariantCoordinateDerivative (I := I) (M := M) q
          (curveCoordinate (I := I) q curve time)
          (deriv (curveCoordinate (I := I) q curve) time)
          (fieldAlongCoordinate (I := I) q curve field time)
          (deriv (fieldAlongCoordinate (I := I) q curve field) time) =
        A derivativeP := by
    rw [hposition, hvelocity, hfieldValue, hfieldDerivative]
    exact hcoordinate.symm
  unfold covariantDerivativeAlongInChart
  change Submission.GeodesicODE.modelToTangent I p (curve time) derivativeP = _
  rw [hderivativeQ]
  rw [show A = tangentCoordChange I p q (curve time) by
    dsimp only [A, coordinateChange, position, curveCoordinate]
    have hs : extChartAt I p (curve time) ∈
        Submission.GeodesicODE.coordinateChangeSource I p q :=
      Submission.GeodesicODE.extChartAt_mem_coordinateChangeSource
        I p q hcurveP hcurveQ
    rw [Submission.GeodesicODE.fderiv_coordinateChange_eq_tangentCoordChange
      I p q hs, (extChartAt I p).left_inv hcurveP]]
  exact (Submission.GeodesicODE.modelToTangent_tangentCoordChange
    I p q (curve time) hcurveP hcurveQ derivativeP).symm

omit [CompleteSpace E] in
theorem covariantDerivativeAlongInChart_eq
    (p q : M) (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ)
    (hcurve : Continuous curve)
    (hcurveP : curve time ∈ (extChartAt I p).source)
    (hcurveQ : curve time ∈ (extChartAt I q).source)
    (hposition : DifferentiableAt ℝ (curveCoordinate (I := I) p curve) time)
    (hfield : DifferentiableAt ℝ
      (fieldAlongCoordinate (I := I) p curve field) time) :
    covariantDerivativeAlongInChart (I := I) (M := M) p curve field time =
      covariantDerivativeAlongInChart (I := I) (M := M) q curve field time := by
  let position := curveCoordinate (I := I) p curve
  let fieldCoordinate := fieldAlongCoordinate (I := I) p curve field
  let coordinateChange := Submission.GeodesicODE.coordinateChange I p q
  let times := curve ⁻¹' (extChartAt I p).source ∩ curve ⁻¹' (extChartAt I q).source
  have htimesOpen : IsOpen times :=
    ((isOpen_extChartAt_source p).preimage hcurve).inter
      ((isOpen_extChartAt_source q).preimage hcurve)
  have htime : time ∈ times := ⟨hcurveP, hcurveQ⟩
  have hsource : position time ∈ Submission.GeodesicODE.coordinateChangeSource I p q :=
    Submission.GeodesicODE.extChartAt_mem_coordinateChangeSource I p q hcurveP hcurveQ
  have hcoordinateChange : ContDiffAt ℝ 2 coordinateChange (position time) :=
    (Submission.GeodesicODE.coordinateChange_contDiffAt I p q hsource).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hpositionEq : curveCoordinate (I := I) q curve =ᶠ[𝓝 time]
      (fun s => coordinateChange (position s)) := by
    filter_upwards [htimesOpen.mem_nhds htime] with s hs
    exact curveCoordinate_coordinateChange (I := I) p q curve s hs.1
  have hfieldEq : fieldAlongCoordinate (I := I) q curve field =ᶠ[𝓝 time]
      (fun s => fderiv ℝ coordinateChange (position s) (fieldCoordinate s)) := by
    filter_upwards [htimesOpen.mem_nhds htime] with s hs
    exact fieldAlongCoordinate_coordinateChange (I := I) p q curve field s hs.1 hs.2
  have hvelocity :
      deriv (curveCoordinate (I := I) q curve) time =
        fderiv ℝ coordinateChange (position time) (deriv position time) := by
    rw [hpositionEq.deriv_eq]
    have hcomp := HasFDerivAt.comp_hasDerivAt
      (f := position) (l := coordinateChange) time
      (hcoordinateChange.differentiableAt (by norm_num)).hasFDerivAt hposition.hasDerivAt
    change deriv (coordinateChange ∘ position) time = _
    exact hcomp.deriv
  have hfieldValue :
      fieldAlongCoordinate (I := I) q curve field time =
        fderiv ℝ coordinateChange (position time) (fieldCoordinate time) :=
    hfieldEq.self_of_nhds
  have hfieldDerivative :
      deriv (fieldAlongCoordinate (I := I) q curve field) time =
        fderiv ℝ coordinateChange (position time) (deriv fieldCoordinate time) +
          fderiv ℝ (fderiv ℝ coordinateChange) (position time)
            (deriv position time) (fieldCoordinate time) := by
    rw [hfieldEq.deriv_eq]
    have hderivative : DifferentiableAt ℝ (fderiv ℝ coordinateChange) (position time) :=
      (hcoordinateChange.fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)
    have hderivativeCurve := HasFDerivAt.comp_hasDerivAt
      (f := position) (l := fderiv ℝ coordinateChange) time
      hderivative.hasFDerivAt hposition.hasDerivAt
    have happly := hderivativeCurve.clm_apply hfield.hasDerivAt
    simpa only [Function.comp_apply, add_comm] using happly.deriv
  exact covariantDerivativeAlongInChart_eq_of_coordinateChange
    (I := I) (M := M) p q curve field time hcurveP hcurveQ
      (by simpa only [position, coordinateChange] using hvelocity)
      (by simpa only [position, fieldCoordinate, coordinateChange] using hfieldValue)
      (by simpa only [position, fieldCoordinate, coordinateChange] using hfieldDerivative)

omit [CompleteSpace E] in
theorem fieldAlongCoordinate_covariantDerivativeAlong
    (p : M) (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ)
    (hcurve : Continuous curve)
    (hsource : curve time ∈ (extChartAt I p).source)
    (hposition : DifferentiableAt ℝ (curveCoordinate (I := I) p curve) time)
    (hfield : DifferentiableAt ℝ
      (fieldAlongCoordinate (I := I) p curve field) time) :
    fieldAlongCoordinate (I := I) p curve
        (fun s => covariantDerivativeAlong (I := I) (M := M) curve field s) time =
      covariantCoordinateDerivative (I := I) (M := M) p
        (curveCoordinate (I := I) p curve time)
        (deriv (curveCoordinate (I := I) p curve) time)
        (fieldAlongCoordinate (I := I) p curve field time)
        (deriv (fieldAlongCoordinate (I := I) p curve field) time) := by
  have hchart := covariantDerivativeAlongInChart_eq
    (I := I) (M := M) p (curve time) curve field time hcurve hsource
      (mem_extChartAt_source (curve time)) hposition hfield
  have hbase : curve time ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    simpa [extChartAt_source] using hsource
  change ((trivializationAt E (TangentSpace I) p)
      ⟨curve time, covariantDerivativeAlong (I := I) (M := M) curve field time⟩).2 = _
  rw [show covariantDerivativeAlong (I := I) (M := M) curve field time =
      covariantDerivativeAlongInChart (I := I) (M := M) p curve field time by
    unfold covariantDerivativeAlong
    exact hchart.symm]
  exact fieldAlongCoordinate_covariantDerivativeAlongInChart
    (I := I) (M := M) p curve field time hbase

omit [CompleteSpace E] [I.Boundaryless] in
theorem covariantCoordinateDerivative_zero
    (p : M) (position velocity : E) :
    covariantCoordinateDerivative (I := I) (M := M) p position velocity 0 0 = 0 := by
  simp [covariantCoordinateDerivative]

omit [CompleteSpace E] [I.Boundaryless] in
theorem covariantCoordinateDerivative_add
    (p : M) (position velocity fieldValue₁ fieldDerivative₁ fieldValue₂ fieldDerivative₂ : E) :
    covariantCoordinateDerivative (I := I) (M := M) p position velocity
        (fieldValue₁ + fieldValue₂) (fieldDerivative₁ + fieldDerivative₂) =
      covariantCoordinateDerivative (I := I) (M := M) p position velocity
          fieldValue₁ fieldDerivative₁ +
        covariantCoordinateDerivative (I := I) (M := M) p position velocity
          fieldValue₂ fieldDerivative₂ := by
  simp only [covariantCoordinateDerivative, map_add]
  abel

omit [CompleteSpace E] [I.Boundaryless] in
theorem covariantDerivativeAlong_add
    (curve : ℝ → M) (first second : FieldAlong (I := I) curve) (time : ℝ)
    (hcurve : ContinuousAt curve time)
    (hfirst : DifferentiableAt ℝ
      (fieldAlongCoordinate (I := I) (curve time) curve first) time)
    (hsecond : DifferentiableAt ℝ
      (fieldAlongCoordinate (I := I) (curve time) curve second) time) :
    covariantDerivativeAlong (I := I) (M := M) curve
        (fun s => first s + second s) time =
      covariantDerivativeAlong (I := I) (M := M) curve first time +
        covariantDerivativeAlong (I := I) (M := M) curve second time := by
  let p := curve time
  let trivialization := trivializationAt E (TangentSpace I) p
  let firstCoordinate := fieldAlongCoordinate (I := I) p curve first
  let secondCoordinate := fieldAlongCoordinate (I := I) p curve second
  let sumCoordinate := fieldAlongCoordinate (I := I) p curve
    (fun s => first s + second s)
  have hp : p ∈ trivialization.baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) p
  have hnear : ∀ᶠ s in 𝓝 time, curve s ∈ trivialization.baseSet :=
    hcurve (trivialization.open_baseSet.mem_nhds hp)
  have hsum : sumCoordinate =ᶠ[𝓝 time]
      (fun s => firstCoordinate s + secondCoordinate s) := by
    filter_upwards [hnear] with s hs
    change (trivialization.linearEquivAt ℝ (curve s) hs) (first s + second s) =
      (trivialization.linearEquivAt ℝ (curve s) hs) (first s) +
        (trivialization.linearEquivAt ℝ (curve s) hs) (second s)
    rw [map_add]
  have hfirst' : DifferentiableAt ℝ firstCoordinate time := by simpa [firstCoordinate, p] using hfirst
  have hsecond' : DifferentiableAt ℝ secondCoordinate time := by
    simpa [secondCoordinate, p] using hsecond
  have hsumDerivative : deriv sumCoordinate time =
      deriv firstCoordinate time + deriv secondCoordinate time := by
    rw [hsum.deriv_eq]
    change deriv (firstCoordinate + secondCoordinate) time = _
    exact deriv_add hfirst' hsecond'
  have hsumValue : sumCoordinate time =
      firstCoordinate time + secondCoordinate time := hsum.self_of_nhds
  unfold covariantDerivativeAlong covariantDerivativeAlongInChart
  change Submission.GeodesicODE.modelToTangent I p p
      (covariantCoordinateDerivative (I := I) (M := M) p _ _
        (sumCoordinate time) (deriv sumCoordinate time)) = _
  rw [hsumValue, hsumDerivative,
    covariantCoordinateDerivative_add (I := I) (M := M),
    modelToTangent_add (I := I) p p hp]

omit [CompleteSpace E] [I.Boundaryless] in
theorem covariantCoordinateDerivative_smul
    (p : M) (position velocity fieldValue fieldDerivative : E)
    (scalar scalarDerivative : ℝ) :
    covariantCoordinateDerivative (I := I) (M := M) p position velocity
        (scalar • fieldValue) (scalarDerivative • fieldValue + scalar • fieldDerivative) =
      scalarDerivative • fieldValue + scalar •
        covariantCoordinateDerivative (I := I) (M := M) p position velocity
          fieldValue fieldDerivative := by
  simp only [covariantCoordinateDerivative, map_smul]
  module

omit [CompleteSpace E] [I.Boundaryless] in
theorem covariantDerivativeAlong_smul
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (scalar : ℝ → ℝ) (time : ℝ)
    (hcurve : ContinuousAt curve time)
    (hfield : DifferentiableAt ℝ
      (fieldAlongCoordinate (I := I) (curve time) curve field) time)
    (hscalar : DifferentiableAt ℝ scalar time) :
    covariantDerivativeAlong (I := I) (M := M) curve
        (fun s => scalar s • field s) time =
      deriv scalar time • field time + scalar time •
        covariantDerivativeAlong (I := I) (M := M) curve field time := by
  let p := curve time
  let trivialization := trivializationAt E (TangentSpace I) p
  let fieldCoordinate := fieldAlongCoordinate (I := I) p curve field
  let scaledCoordinate := fieldAlongCoordinate (I := I) p curve
    (fun s => scalar s • field s)
  have hp : p ∈ trivialization.baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) p
  have hnear : ∀ᶠ s in 𝓝 time, curve s ∈ trivialization.baseSet :=
    hcurve (trivialization.open_baseSet.mem_nhds hp)
  have hscaled : scaledCoordinate =ᶠ[𝓝 time]
      (fun s => scalar s • fieldCoordinate s) := by
    filter_upwards [hnear] with s hs
    change (trivialization.linearEquivAt ℝ (curve s) hs) (scalar s • field s) =
      scalar s • (trivialization.linearEquivAt ℝ (curve s) hs) (field s)
    rw [map_smul]
  have hfield' : DifferentiableAt ℝ fieldCoordinate time := by
    simpa [fieldCoordinate, p] using hfield
  have hscaledDerivative : deriv scaledCoordinate time =
      deriv scalar time • fieldCoordinate time +
        scalar time • deriv fieldCoordinate time := by
    rw [hscaled.deriv_eq]
    change deriv (scalar • fieldCoordinate) time = _
    rw [deriv_smul hscalar hfield']
    abel
  have hscaledValue : scaledCoordinate time =
      scalar time • fieldCoordinate time := hscaled.self_of_nhds
  have hfieldValue : Submission.GeodesicODE.modelToTangent I p p
      (fieldCoordinate time) = field time := by
    exact modelToTangent_coordinate p p hp (field time)
  unfold covariantDerivativeAlong covariantDerivativeAlongInChart
  change Submission.GeodesicODE.modelToTangent I p p
      (covariantCoordinateDerivative (I := I) (M := M) p _ _
        (scaledCoordinate time) (deriv scaledCoordinate time)) = _
  rw [hscaledValue, hscaledDerivative,
    covariantCoordinateDerivative_smul (I := I) (M := M),
    modelToTangent_add (I := I) p p hp,
    modelToTangent_smul (I := I) p p hp,
    modelToTangent_smul (I := I) p p hp,
    hfieldValue]

omit [CompleteSpace E] [I.Boundaryless] in
theorem covariantDerivativeAlong_zero
    (curve : ℝ → M) (time : ℝ) (hcurve : ContinuousAt curve time) :
    covariantDerivativeAlong (I := I) (M := M) curve (fun _ => 0) time = 0 := by
  let p := curve time
  let trivialization := trivializationAt E (TangentSpace I) p
  let zeroCoordinate := fieldAlongCoordinate (I := I) p curve (fun _ => 0)
  have hp : p ∈ trivialization.baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) p
  have hnear : ∀ᶠ s in 𝓝 time, curve s ∈ trivialization.baseSet :=
    hcurve (trivialization.open_baseSet.mem_nhds hp)
  have hzero : zeroCoordinate =ᶠ[𝓝 time] (fun _ => 0) := by
    filter_upwards [hnear] with s hs
    change (trivialization.linearEquivAt ℝ (curve s) hs) 0 = 0
    exact map_zero _
  have hzeroValue : zeroCoordinate time = 0 := hzero.self_of_nhds
  have hzeroDerivative : deriv zeroCoordinate time = 0 := by
    rw [hzero.deriv_eq]
    simp only [deriv_const]
  unfold covariantDerivativeAlong covariantDerivativeAlongInChart
  change Submission.GeodesicODE.modelToTangent I p p
    (covariantCoordinateDerivative (I := I) (M := M) p _ _
      (zeroCoordinate time) (deriv zeroCoordinate time)) = 0
  rw [hzeroValue, hzeroDerivative,
    covariantCoordinateDerivative_zero (I := I) (M := M)]
  exact modelToTangent_zero (I := I) p p hp

omit [CompleteSpace E] in
theorem covariantDerivativeAlong_finset_sum
    {ι : Type*} (indices : Finset ι) (curve : ℝ → M)
    (fields : ι → FieldAlong (I := I) curve) (time : ℝ)
    (hcurve : Continuous curve)
    (hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time)
    (hfields : ∀ index ∈ indices,
      FieldAlongDifferentiableAt (I := I) curve (fields index) time) :
    covariantDerivativeAlong (I := I) (M := M) curve
        (fun current => ∑ index ∈ indices, fields index current) time =
      ∑ index ∈ indices,
        covariantDerivativeAlong (I := I) (M := M) curve (fields index) time := by
  classical
  induction indices using Finset.induction_on with
  | empty =>
      simpa using covariantDerivativeAlong_zero
        (I := I) (M := M) curve time hcurve.continuousAt
  | @insert index indices hindex ih =>
      have hfirst := hfields index (Finset.mem_insert_self index indices)
      have hrestFields : ∀ current ∈ indices,
          FieldAlongDifferentiableAt (I := I) curve (fields current) time :=
        fun current hcurrent => hfields current (Finset.mem_insert_of_mem hcurrent)
      have hrest := fieldAlongDifferentiableAt_finset_sum
        (I := I) indices curve fields time hcurve hcurveDifferentiable hrestFields
      have hderivativeRest := ih hrestFields
      have hsource : curve time ∈ (extChartAt I (curve time)).source :=
        mem_extChartAt_source (curve time)
      have hfirstCoordinate := (fieldAlongDifferentiableAt_iff_inChart
        (I := I) (curve time) curve (fields index) time hcurve hsource
          hcurveDifferentiable).mp hfirst
      have hrestCoordinate := (fieldAlongDifferentiableAt_iff_inChart
        (I := I) (curve time) curve
          (fun current => ∑ currentIndex ∈ indices, fields currentIndex current)
          time hcurve hsource hcurveDifferentiable).mp hrest
      simpa only [Finset.sum_insert hindex, hderivativeRest] using
        covariantDerivativeAlong_add
        (I := I) (M := M) curve (fields index)
          (fun current => ∑ currentIndex ∈ indices, fields currentIndex current)
          time hcurve.continuousAt hfirstCoordinate hrestCoordinate

omit [CompleteSpace E] in
theorem isParallelAt_add
    (curve : ℝ → M) (first second : FieldAlong (I := I) curve) (time : ℝ)
    (hcurve : Continuous curve)
    (hfirst : IsParallelAt (I := I) (M := M) curve first time)
    (hsecond : IsParallelAt (I := I) (M := M) curve second time) :
    IsParallelAt (I := I) (M := M) curve
      (fun s => first s + second s) time := by
  have hsource : curve time ∈ (extChartAt I (curve time)).source :=
    mem_extChartAt_source (curve time)
  have hfirstCoordinate := (fieldAlongDifferentiableAt_iff_inChart
    (I := I) (curve time) curve first time hcurve hsource hfirst.1).mp hfirst.2.1
  have hsecondCoordinate := (fieldAlongDifferentiableAt_iff_inChart
    (I := I) (curve time) curve second time hcurve hsource hsecond.1).mp hsecond.2.1
  refine ⟨hfirst.1,
    fieldAlongDifferentiableAt_add
      (I := I) curve first second time hcurve hfirst.1 hfirst.2.1 hsecond.2.1, ?_⟩
  simpa [hfirst.2.2, hsecond.2.2] using covariantDerivativeAlong_add
    (I := I) (M := M) curve first second time hcurve.continuousAt
      hfirstCoordinate hsecondCoordinate

omit [CompleteSpace E] in
theorem isParallelAt_const_smul
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (scalar : ℝ) (time : ℝ) (hcurve : Continuous curve)
    (hfield : IsParallelAt (I := I) (M := M) curve field time) :
    IsParallelAt (I := I) (M := M) curve
      (fun s => scalar • field s) time := by
  have hsource : curve time ∈ (extChartAt I (curve time)).source :=
    mem_extChartAt_source (curve time)
  have hfieldCoordinate := (fieldAlongDifferentiableAt_iff_inChart
    (I := I) (curve time) curve field time hcurve hsource hfield.1).mp hfield.2.1
  refine ⟨hfield.1,
    fieldAlongDifferentiableAt_const_smul
      (I := I) curve field scalar time hcurve hfield.1 hfield.2.1, ?_⟩
  simpa [hfield.2.2] using covariantDerivativeAlong_smul
    (I := I) (M := M) curve field (fun _ => scalar) time
      hcurve.continuousAt hfieldCoordinate (differentiableAt_const scalar)

omit [CompleteSpace E] in
theorem isParallelAt_finset_sum
    {ι : Type*} [DecidableEq ι]
    (curve : ℝ → M) (fields : ι → FieldAlong (I := I) curve)
    (coefficient : ι → ℝ) (indices : Finset ι) (time : ℝ)
    (hcurve : Continuous curve)
    (hzero : IsParallelAt (I := I) (M := M) curve (fun _ => 0) time)
    (hfields : ∀ index ∈ indices,
      IsParallelAt (I := I) (M := M) curve (fields index) time) :
    IsParallelAt (I := I) (M := M) curve
      (fun s => ∑ index ∈ indices, coefficient index • fields index s) time := by
  induction indices using Finset.induction with
  | empty => simpa
  | @insert index indices hindex inductionHypothesis =>
      have hscaled := isParallelAt_const_smul
        (I := I) (M := M) curve (fields index) (coefficient index) time hcurve
          (hfields index (Finset.mem_insert_self index indices))
      have hrest := inductionHypothesis (fun current hcurrent =>
        hfields current (Finset.mem_insert_of_mem hcurrent))
      simpa [Finset.sum_insert hindex] using isParallelAt_add
        (I := I) (M := M) curve
          (fun s => coefficient index • fields index s)
          (fun s => ∑ current ∈ indices, coefficient current • fields current s)
          time hcurve hscaled hrest

omit [CompleteSpace E] [I.Boundaryless] in
theorem isParallelAt_congr_of_eventuallyEq
    (curve : ℝ → M) (first second : FieldAlong (I := I) curve) (time : ℝ)
    (hfields : first =ᶠ[𝓝 time] second)
    (hfirst : IsParallelAt (I := I) (M := M) curve first time) :
    IsParallelAt (I := I) (M := M) curve second time := by
  rcases hfirst.2.1 with ⟨p, hsource, hfirstDifferentiable⟩
  have hcoordinate : fieldAlongCoordinate (I := I) p curve first =ᶠ[𝓝 time]
      fieldAlongCoordinate (I := I) p curve second := by
    filter_upwards [hfields] with current hcurrent
    unfold fieldAlongCoordinate
    rw [hcurrent]
  have hsecondDifferentiable : DifferentiableAt ℝ
      (fieldAlongCoordinate (I := I) p curve second) time :=
    hcoordinate.differentiableAt_iff.mp hfirstDifferentiable
  have hcovariant : covariantDerivativeAlong (I := I) (M := M) curve first time =
      covariantDerivativeAlong (I := I) (M := M) curve second time := by
    have hcovariantCoordinate :
        fieldAlongCoordinate (I := I) (curve time) curve first =ᶠ[𝓝 time]
          fieldAlongCoordinate (I := I) (curve time) curve second := by
      filter_upwards [hfields] with current hcurrent
      unfold fieldAlongCoordinate
      rw [hcurrent]
    unfold covariantDerivativeAlong covariantDerivativeAlongInChart
    rw [hcovariantCoordinate.self_of_nhds, hcovariantCoordinate.deriv_eq]
  exact ⟨hfirst.1, ⟨p, hsource, hsecondDifferentiable⟩,
    hcovariant.symm.trans hfirst.2.2⟩

omit [CompleteSpace E] in
theorem coordMetric_christoffel_metric
    (p : M) (position : E) (hposition : position ∈ (extChartAt I p).target)
    (velocity first second : E) :
    fderiv ℝ (Submission.GeodesicODE.coordMetric I M p) position velocity first second =
      Submission.GeodesicODE.coordMetric I M p position
          (Submission.GeodesicODE.christoffel I M p position velocity first) second +
        Submission.GeodesicODE.coordMetric I M p position first
          (Submission.GeodesicODE.christoffel I M p position velocity second) := by
  rw [Submission.GeodesicODE.coordMetric_christoffel I M p position hposition]
  rw [Submission.GeodesicODE.coordMetric_symm I M p hposition first,
    Submission.GeodesicODE.coordMetric_christoffel I M p position hposition]
  rw [Submission.GeodesicODE.koszulOperator_apply,
    Submission.GeodesicODE.koszulOperator_apply]
  have hav := fderiv_coordMetric_symm (I := I) (M := M)
    p position hposition velocity first second
  have hva := fderiv_coordMetric_symm (I := I) (M := M)
    p position hposition first velocity second
  have hwa := fderiv_coordMetric_symm (I := I) (M := M)
    p position hposition second velocity first
  rw [hav, hva, hwa]
  ring

omit [CompleteSpace E] in
theorem coordMetric_covariantCoordinateDerivative
    (p : M) (position : E) (hposition : position ∈ (extChartAt I p).target)
    (velocity first firstDerivative second secondDerivative : E) :
    fderiv ℝ (Submission.GeodesicODE.coordMetric I M p) position velocity first second +
        Submission.GeodesicODE.coordMetric I M p position firstDerivative second +
        Submission.GeodesicODE.coordMetric I M p position first secondDerivative =
      Submission.GeodesicODE.coordMetric I M p position
          (covariantCoordinateDerivative (I := I) (M := M) p position velocity
            first firstDerivative) second +
        Submission.GeodesicODE.coordMetric I M p position first
          (covariantCoordinateDerivative (I := I) (M := M) p position velocity
            second secondDerivative) := by
  rw [coordMetric_christoffel_metric (I := I) (M := M) p position hposition]
  simp only [covariantCoordinateDerivative, map_add, add_apply]
  abel

set_option synthInstance.maxHeartbeats 500000 in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] in
theorem deriv_coordMetric_along
    (metric : E → E →L[ℝ] E →L[ℝ] ℝ)
    (position first second : ℝ → E) (time : ℝ)
    (hmetric : DifferentiableAt ℝ metric (position time))
    (hposition : DifferentiableAt ℝ position time)
    (hfirst : DifferentiableAt ℝ first time)
    (hsecond : DifferentiableAt ℝ second time) :
    deriv (fun s => metric (position s) (first s) (second s)) time =
      fderiv ℝ metric (position time) (deriv position time) (first time) (second time) +
      metric (position time) (deriv first time) (second time) +
      metric (position time) (first time) (deriv second time) := by
  have hmetricCurve := HasFDerivAt.comp_hasDerivAt
    (f := position) (l := metric) time hmetric.hasFDerivAt hposition.hasDerivAt
  have hfirstApplied := hmetricCurve.clm_apply hfirst.hasDerivAt
  have hsecondApplied := hfirstApplied.clm_apply hsecond.hasDerivAt
  simpa only [Function.comp_apply, add_apply] using hsecondApplied.deriv

omit [CompleteSpace E] in
theorem covariantDerivativeAlong_metric
    (curve : ℝ → M) (first second : FieldAlong (I := I) curve) (time : ℝ)
    (hcurve : ContinuousAt curve time)
    (hposition : DifferentiableAt ℝ
      (curveCoordinate (I := I) (curve time) curve) time)
    (hfirst : DifferentiableAt ℝ
      (fieldAlongCoordinate (I := I) (curve time) curve first) time)
    (hsecond : DifferentiableAt ℝ
      (fieldAlongCoordinate (I := I) (curve time) curve second) time) :
    deriv (fun s => inner ℝ (first s) (second s)) time =
      inner ℝ (covariantDerivativeAlong (I := I) (M := M) curve first time)
          (second time) +
        inner ℝ (first time)
          (covariantDerivativeAlong (I := I) (M := M) curve second time) := by
  let p := curve time
  let trivialization := trivializationAt E (TangentSpace I) p
  let position := curveCoordinate (I := I) p curve
  let firstCoordinate := fieldAlongCoordinate (I := I) p curve first
  let secondCoordinate := fieldAlongCoordinate (I := I) p curve second
  let metric := Submission.GeodesicODE.coordMetric I M p
  have hp : p ∈ trivialization.baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) p
  have hpSource : p ∈ (extChartAt I p).source := by
    exact mem_extChartAt_source p
  have hnear : ∀ᶠ s in 𝓝 time, curve s ∈ (extChartAt I p).source := by
    apply hcurve
    exact (isOpen_extChartAt_source p).mem_nhds hpSource
  have hinner : (fun s => inner ℝ (first s) (second s)) =ᶠ[𝓝 time]
      (fun s => metric (position s) (firstCoordinate s) (secondCoordinate s)) := by
    filter_upwards [hnear] with s hs
    dsimp only [metric, position, firstCoordinate, secondCoordinate,
      curveCoordinate, fieldAlongCoordinate]
    rw [Submission.GeodesicODE.coordMetric_apply I M p
        ((extChartAt I p).map_source hs),
      (extChartAt I p).left_inv hs,
      ← Submission.GeodesicODE.inner_eq_metricCoefficients]
    congr 2
    · exact (modelToTangent_coordinate p (curve s)
        (by simpa [extChartAt_source] using hs) (first s)).symm
    · exact (modelToTangent_coordinate p (curve s)
        (by simpa [extChartAt_source] using hs) (second s)).symm
  have hposition' : DifferentiableAt ℝ position time := by
    simpa [position, p] using hposition
  have hfirst' : DifferentiableAt ℝ firstCoordinate time := by
    simpa [firstCoordinate, p] using hfirst
  have hsecond' : DifferentiableAt ℝ secondCoordinate time := by
    simpa [secondCoordinate, p] using hsecond
  have hpositionTarget : position time ∈ (extChartAt I p).target := by
    simpa only [position, curveCoordinate, p] using mem_extChartAt_target p
  have hmetric : DifferentiableAt ℝ metric (position time) :=
    (((Submission.GeodesicODE.coordMetric_contDiffOn I M p)
      (position time) hpositionTarget).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hpositionTarget)).differentiableAt (by norm_num)
  have hmodelInner (a b : E) :
      inner ℝ (Submission.GeodesicODE.modelToTangent I p p a)
          (Submission.GeodesicODE.modelToTangent I p p b) =
        metric (position time) a b := by
    dsimp only [metric, position, curveCoordinate]
    rw [Submission.GeodesicODE.coordMetric_apply I M p (mem_extChartAt_target p)]
    rw [(extChartAt I p).left_inv (mem_extChartAt_source p),
      ← Submission.GeodesicODE.inner_eq_metricCoefficients]
  have hfirstValue : Submission.GeodesicODE.modelToTangent I p p
      (firstCoordinate time) = first time := by
    exact modelToTangent_coordinate p p hp (first time)
  have hsecondValue : Submission.GeodesicODE.modelToTangent I p p
      (secondCoordinate time) = second time := by
    exact modelToTangent_coordinate p p hp (second time)
  rw [hinner.deriv_eq,
    deriv_coordMetric_along (metric := metric) position firstCoordinate secondCoordinate time
      hmetric hposition' hfirst' hsecond',
    coordMetric_covariantCoordinateDerivative (I := I) (M := M)
      p (position time) hpositionTarget]
  unfold covariantDerivativeAlong covariantDerivativeAlongInChart
  change _ = inner ℝ
      (Submission.GeodesicODE.modelToTangent I p p
        (covariantCoordinateDerivative (I := I) (M := M) p _ _
          (firstCoordinate time) (deriv firstCoordinate time))) (second time) +
      inner ℝ (first time)
        (Submission.GeodesicODE.modelToTangent I p p
          (covariantCoordinateDerivative (I := I) (M := M) p _ _
            (secondCoordinate time) (deriv secondCoordinate time)))
  rw [← hsecondValue, ← hfirstValue, hmodelInner, hmodelInner]

set_option synthInstance.maxHeartbeats 500000 in
omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem fieldAlong_inner_differentiableAt
    (curve : ℝ → M) (first second : FieldAlong (I := I) curve) (time : ℝ)
    (hcurve : ContinuousAt curve time)
    (hposition : DifferentiableAt ℝ
      (curveCoordinate (I := I) (curve time) curve) time)
    (hfirst : DifferentiableAt ℝ
      (fieldAlongCoordinate (I := I) (curve time) curve first) time)
    (hsecond : DifferentiableAt ℝ
      (fieldAlongCoordinate (I := I) (curve time) curve second) time) :
    DifferentiableAt ℝ (fun s => inner ℝ (first s) (second s)) time := by
  let p := curve time
  let position := curveCoordinate (I := I) p curve
  let firstCoordinate := fieldAlongCoordinate (I := I) p curve first
  let secondCoordinate := fieldAlongCoordinate (I := I) p curve second
  let metric := Submission.GeodesicODE.coordMetric I M p
  have hpSource : p ∈ (extChartAt I p).source := mem_extChartAt_source p
  have hnear : ∀ᶠ s in 𝓝 time, curve s ∈ (extChartAt I p).source := by
    apply hcurve
    exact (isOpen_extChartAt_source p).mem_nhds hpSource
  have hinner : (fun s => inner ℝ (first s) (second s)) =ᶠ[𝓝 time]
      (fun s => metric (position s) (firstCoordinate s) (secondCoordinate s)) := by
    filter_upwards [hnear] with s hs
    dsimp only [metric, position, firstCoordinate, secondCoordinate,
      curveCoordinate, fieldAlongCoordinate]
    rw [Submission.GeodesicODE.coordMetric_apply I M p
        ((extChartAt I p).map_source hs),
      (extChartAt I p).left_inv hs,
      ← Submission.GeodesicODE.inner_eq_metricCoefficients]
    congr 2
    · exact (modelToTangent_coordinate p (curve s)
        (by simpa [extChartAt_source] using hs) (first s)).symm
    · exact (modelToTangent_coordinate p (curve s)
        (by simpa [extChartAt_source] using hs) (second s)).symm
  have hposition' : DifferentiableAt ℝ position time := by
    simpa [position, p] using hposition
  have hfirst' : DifferentiableAt ℝ firstCoordinate time := by
    simpa [firstCoordinate, p] using hfirst
  have hsecond' : DifferentiableAt ℝ secondCoordinate time := by
    simpa [secondCoordinate, p] using hsecond
  have hpositionTarget : position time ∈ (extChartAt I p).target := by
    simpa only [position, curveCoordinate, p] using mem_extChartAt_target p
  have hmetric : DifferentiableAt ℝ metric (position time) :=
    (((Submission.GeodesicODE.coordMetric_contDiffOn I M p)
      (position time) hpositionTarget).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hpositionTarget)).differentiableAt (by norm_num)
  have hmetricPosition : DifferentiableAt ℝ (fun s => metric (position s)) time := by
    exact (HasFDerivAt.comp_hasDerivAt
      (f := position) (l := metric) time hmetric.hasFDerivAt
        hposition'.hasDerivAt).differentiableAt
  apply hinner.differentiableAt_iff.mpr
  exact (hmetricPosition.clm_apply hfirst').clm_apply hsecond'

noncomputable def IsParallelCoordinateData
    (p : M) (position velocity fieldValue fieldDerivative : E) : Prop :=
  covariantCoordinateDerivative (I := I) (M := M) p position velocity
    fieldValue fieldDerivative = 0

omit [CompleteSpace E] in
theorem isParallelCoordinateData_coordinateChange
    (p q : M) {position : E}
    (hposition : position ∈ Submission.GeodesicODE.coordinateChangeSource I p q)
    (velocity fieldValue fieldDerivative : E)
    (hparallel : IsParallelCoordinateData (I := I) (M := M) p position velocity
      fieldValue fieldDerivative) :
    IsParallelCoordinateData (I := I) (M := M) q
      (Submission.GeodesicODE.coordinateChange I p q position)
      (fderiv ℝ (Submission.GeodesicODE.coordinateChange I p q) position velocity)
      (fderiv ℝ (Submission.GeodesicODE.coordinateChange I p q) position fieldValue)
      (fderiv ℝ (Submission.GeodesicODE.coordinateChange I p q) position fieldDerivative +
        fderiv ℝ (fderiv ℝ (Submission.GeodesicODE.coordinateChange I p q))
          position velocity fieldValue) := by
  unfold IsParallelCoordinateData at hparallel ⊢
  rw [← covariantCoordinateDerivative_coordinateChange
    (I := I) (M := M) p q hposition]
  rw [hparallel, map_zero]

omit [CompleteSpace E] [I.Boundaryless] in
theorem isParallelCoordinateData_add
    (p : M) (position velocity fieldValue₁ fieldDerivative₁ fieldValue₂ fieldDerivative₂ : E)
    (hfirst : IsParallelCoordinateData (I := I) (M := M) p position velocity
      fieldValue₁ fieldDerivative₁)
    (hsecond : IsParallelCoordinateData (I := I) (M := M) p position velocity
      fieldValue₂ fieldDerivative₂) :
    IsParallelCoordinateData (I := I) (M := M) p position velocity
      (fieldValue₁ + fieldValue₂) (fieldDerivative₁ + fieldDerivative₂) := by
  unfold IsParallelCoordinateData at hfirst hsecond ⊢
  rw [covariantCoordinateDerivative_add, hfirst, hsecond, add_zero]

omit [CompleteSpace E] [I.Boundaryless] in
theorem isParallelCoordinateData_smul
    (p : M) (position velocity fieldValue fieldDerivative : E) (scalar : ℝ)
    (hparallel : IsParallelCoordinateData (I := I) (M := M) p position velocity
      fieldValue fieldDerivative) :
    IsParallelCoordinateData (I := I) (M := M) p position velocity
      (scalar • fieldValue) (scalar • fieldDerivative) := by
  unfold IsParallelCoordinateData at hparallel ⊢
  convert covariantCoordinateDerivative_smul (I := I) (M := M) p position velocity
    fieldValue fieldDerivative scalar 0 using 1 <;> simp [hparallel]

omit [CompleteSpace E] in
theorem parallelCoordinateData_metric_derivative_zero
    (p : M) (position : E) (hposition : position ∈ (extChartAt I p).target)
    (velocity first firstDerivative second secondDerivative : E)
    (hfirst : IsParallelCoordinateData (I := I) (M := M) p position velocity
      first firstDerivative)
    (hsecond : IsParallelCoordinateData (I := I) (M := M) p position velocity
      second secondDerivative) :
    fderiv ℝ (Submission.GeodesicODE.coordMetric I M p) position velocity first second +
        Submission.GeodesicODE.coordMetric I M p position firstDerivative second +
        Submission.GeodesicODE.coordMetric I M p position first secondDerivative = 0 := by
  rw [coordMetric_covariantCoordinateDerivative (I := I) (M := M)
    p position hposition]
  rw [hfirst, hsecond]
  simp

noncomputable def parallelCoordinateVectorField
    (p : M) (position velocity : ℝ → E) (state : ℝ × E) : ℝ × E :=
  (1, -Submission.GeodesicODE.christoffel I M p
    (position state.1) (velocity state.1) state.2)

noncomputable def parallelCoordinateCoefficient
    (p : M) (position velocity : ℝ → E) (time : ℝ) : E →L[ℝ] E :=
  (Submission.GeodesicODE.christoffel I M p (position time)) (velocity time)

omit [CompleteSpace E] in
theorem parallelCoordinateCoefficient_contDiffAt
    (p : M) (position velocity : ℝ → E) (time : ℝ)
    (hpositionTarget : position time ∈ (extChartAt I p).target)
    (hposition : ContDiffAt ℝ 1 position time)
    (hvelocity : ContDiffAt ℝ 1 velocity time) :
    ContDiffAt ℝ 1
      (parallelCoordinateCoefficient (I := I) (M := M) p position velocity) time := by
  have hchristoffel : ContDiffAt ℝ 1
      (Submission.GeodesicODE.christoffel I M p) (position time) :=
    ((Submission.GeodesicODE.christoffel_contDiffOn I M p)
      (position time) hpositionTarget).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hpositionTarget)
  exact (hchristoffel.comp time hposition).clm_apply hvelocity

omit [CompleteSpace E] in
theorem parallelCoordinateVectorField_contDiffAt
    (p : M) (position velocity : ℝ → E) (time : ℝ) (fieldValue : E)
    (hpositionTarget : position time ∈ (extChartAt I p).target)
    (hposition : ContDiffAt ℝ 1 position time)
    (hvelocity : ContDiffAt ℝ 1 velocity time) :
    ContDiffAt ℝ 1 (parallelCoordinateVectorField (I := I) (M := M) p position velocity)
      (time, fieldValue) := by
  have hpositionPair : ContDiffAt ℝ 1
      (fun state : ℝ × E => position state.1) (time, fieldValue) :=
    hposition.comp (time, fieldValue) contDiffAt_fst
  have hvelocityPair : ContDiffAt ℝ 1
      (fun state : ℝ × E => velocity state.1) (time, fieldValue) :=
    hvelocity.comp (time, fieldValue) contDiffAt_fst
  have hchristoffel : ContDiffAt ℝ 1
      (Submission.GeodesicODE.christoffel I M p) (position time) :=
    ((Submission.GeodesicODE.christoffel_contDiffOn I M p)
      (position time) hpositionTarget).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hpositionTarget)
  have hcoefficient := (hchristoffel.comp (time, fieldValue) hpositionPair).clm_apply
    hvelocityPair
  have happly := hcoefficient.clm_apply (contDiffAt_snd (n := 1))
  have hone : ContDiffAt ℝ 1 (fun _ : ℝ × E => (1 : ℝ)) (time, fieldValue) :=
    contDiffAt_const
  exact hone.prodMk happly.neg

omit [CompleteSpace E] in
theorem exists_local_parallelCoordinateField
    (p : M) (position velocity : ℝ → E) (time₀ : ℝ) (fieldValue₀ : E)
    (hpositionTarget : position time₀ ∈ (extChartAt I p).target)
    (hposition : ContDiffAt ℝ 1 position time₀)
    (hvelocity : ContDiffAt ℝ 1 velocity time₀) :
    ∃ field : ℝ → E, field time₀ = fieldValue₀ ∧
      ∀ᶠ time in 𝓝 time₀,
        HasDerivAt field
          (-Submission.GeodesicODE.christoffel I M p
            (position time) (velocity time) (field time)) time := by
  let vectorField := parallelCoordinateVectorField (I := I) (M := M) p position velocity
  have hvectorField : ContDiffAt ℝ 1 vectorField (time₀, fieldValue₀) :=
    parallelCoordinateVectorField_contDiffAt (I := I) (M := M)
      p position velocity time₀ fieldValue₀ hpositionTarget hposition hvelocity
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨flow, hflow⟩ := hvectorField.exists_eventually_eq_hasDerivAt 0
  have horbit : ∀ᶠ time in 𝓝 (0 : ℝ),
      flow (time₀, fieldValue₀) 0 = (time₀, fieldValue₀) ∧
        HasDerivAt (flow (time₀, fieldValue₀))
          (vectorField (flow (time₀, fieldValue₀) time)) time :=
    hflow.curry.self_of_nhds
  let orbit := flow (time₀, fieldValue₀)
  have horbitInitial : orbit 0 = (time₀, fieldValue₀) :=
    (horbit.self_of_nhds).1
  have hfirstDerivative : ∀ᶠ time in 𝓝 (0 : ℝ),
      HasDerivAt (fun s => (orbit s).1) 1 time := by
    filter_upwards [horbit] with time htime
    have hcomp := (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt time htime.2
    have h' := hcomp.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
    apply h'.congr_deriv
    rfl
  have hidDerivative : ∀ᶠ time in 𝓝 (0 : ℝ),
      HasDerivAt (fun s : ℝ => time₀ + s) 1 time :=
    Filter.Eventually.of_forall fun time => by simpa using (hasDerivAt_id time).const_add time₀
  have hfirstEq : (fun s => (orbit s).1) =ᶠ[𝓝 0] (fun s : ℝ => time₀ + s) := by
    apply ODE_solution_unique_of_eventually
      (K := 0) (s := fun _ => Set.univ) (v := fun _ _ => (1 : ℝ))
    · exact Filter.Eventually.of_forall fun _ => (LipschitzWith.const 1).lipschitzOnWith
    · filter_upwards [hfirstDerivative] with time htime
      exact ⟨by simpa using htime, Set.mem_univ _⟩
    · filter_upwards [hidDerivative] with time htime
      exact ⟨by simpa using htime, Set.mem_univ _⟩
    · simp only [horbitInitial, add_zero]
  let field : ℝ → E := fun time => (orbit (time - time₀)).2
  refine ⟨field, ?_, ?_⟩
  · simp only [field, sub_self, horbitInitial]
  have hshift : Filter.Tendsto (fun time : ℝ => time - time₀) (𝓝 time₀) (𝓝 0) := by
    have hcontinuous : ContinuousAt (fun time : ℝ => time - time₀) time₀ := by
      fun_prop
    simpa [ContinuousAt] using hcontinuous
  filter_upwards [hshift.eventually horbit, hshift.eventually hfirstEq] with time hODE htimeEq
  have hsecond := (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt
    (time - time₀) hODE.2
  have hsub : HasDerivAt (fun s : ℝ => s - time₀) 1 time :=
    (hasDerivAt_id time).sub_const time₀
  have htranslated := hsecond.scomp time hsub
  change HasDerivAt field
    (-Submission.GeodesicODE.christoffel I M p
      (position time) (velocity time) (field time)) time
  apply htranslated.congr_deriv
  simp only [one_smul]
  change -Submission.GeodesicODE.christoffel I M p
      (position ((orbit (time - time₀)).1))
      (velocity ((orbit (time - time₀)).1)) (orbit (time - time₀)).2 =
    -Submission.GeodesicODE.christoffel I M p
      (position time) (velocity time) (orbit (time - time₀)).2
  rw [htimeEq]
  ring_nf

omit [CompleteSpace E] in
theorem exists_local_parallelFieldAlongInChart
    (p : M) (curve : ℝ → M) (time₀ : ℝ) (fieldValue₀ : TangentSpace I (curve time₀))
    (hcurve : Continuous curve)
    (hcurveP : curve time₀ ∈ (extChartAt I p).source)
    (hposition : ContDiffAt ℝ 2 (curveCoordinate (I := I) p curve) time₀) :
    ∃ field : FieldAlong (I := I) curve,
      field time₀ = fieldValue₀ ∧
        (∀ᶠ time in 𝓝 time₀, DifferentiableAt ℝ
          (fieldAlongCoordinate (I := I) p curve field) time) ∧
        ∀ᶠ time in 𝓝 time₀,
          covariantDerivativeAlongInChart (I := I) (M := M) p curve field time = 0 := by
  let position := curveCoordinate (I := I) p curve
  let velocity := deriv position
  let trivialization := trivializationAt E (TangentSpace I) p
  let initialCoordinate := (trivialization ⟨curve time₀, fieldValue₀⟩).2
  have hpositionTarget : position time₀ ∈ (extChartAt I p).target :=
    (extChartAt I p).map_source hcurveP
  have hpositionOne : ContDiffAt ℝ 1 position time₀ := hposition.of_le (by norm_num)
  have hvelocity : ContDiffAt ℝ 1 velocity time₀ := by
    have hderivative := (hposition.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))
    change ContDiffAt ℝ 1 (fun time => fderiv ℝ position time 1) time₀
    simpa only [position] using hderivative
  obtain ⟨coordinateField, hcoordinateInitial, hcoordinateODE⟩ :=
    exists_local_parallelCoordinateField (I := I) (M := M)
      p position velocity time₀ initialCoordinate hpositionTarget hpositionOne hvelocity
  let field : FieldAlong (I := I) curve := fun time =>
    Submission.GeodesicODE.modelToTangent I p (curve time) (coordinateField time)
  let times := curve ⁻¹' (extChartAt I p).source
  have htimesOpen : IsOpen times := (isOpen_extChartAt_source p).preimage hcurve
  have htime₀ : time₀ ∈ times := hcurveP
  have htimes : times ∈ 𝓝 time₀ := htimesOpen.mem_nhds htime₀
  have hcoordinateOn : ∀ time ∈ times,
      fieldAlongCoordinate (I := I) p curve field time = coordinateField time := by
    intro time htime
    exact coordinate_modelToTangent (I := I) p (curve time)
      (by simpa [times, extChartAt_source] using htime) (coordinateField time)
  have hcoordinateGerm (time : ℝ) (htime : time ∈ times) :
      fieldAlongCoordinate (I := I) p curve field =ᶠ[𝓝 time] coordinateField := by
    filter_upwards [htimesOpen.mem_nhds htime] with s hs
    exact hcoordinateOn s hs
  refine ⟨field, ?_, ?_, ?_⟩
  · change Submission.GeodesicODE.modelToTangent I p (curve time₀)
      (coordinateField time₀) = fieldValue₀
    rw [hcoordinateInitial]
    exact modelToTangent_coordinate p (curve time₀)
      (by simpa [extChartAt_source] using hcurveP) fieldValue₀
  · filter_upwards [hcoordinateODE, htimes] with time hODE htime
    exact (hcoordinateGerm time htime).differentiableAt_iff.mpr hODE.differentiableAt
  filter_upwards [hcoordinateODE, htimes] with time hODE htime
  have hcoordinateGerm := hcoordinateGerm time htime
  have hbase : curve time ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    simpa [times, extChartAt_source] using htime
  unfold covariantDerivativeAlongInChart
  change Submission.GeodesicODE.modelToTangent I p (curve time)
      (covariantCoordinateDerivative (I := I) (M := M) p
        (position time) (velocity time)
        (fieldAlongCoordinate (I := I) p curve field time)
        (deriv (fieldAlongCoordinate (I := I) p curve field) time)) = 0
  rw [hcoordinateGerm.self_of_nhds, hcoordinateGerm.deriv_eq, hODE.deriv]
  unfold covariantCoordinateDerivative
  rw [neg_add_cancel, modelToTangent_zero (I := I) p (curve time) hbase]

omit [CompleteSpace E] in
theorem exists_local_parallelFieldAlong
    (curve : ℝ → M) (time₀ : ℝ) (fieldValue₀ : TangentSpace I (curve time₀))
    (hcurve : Continuous curve)
    (hposition : ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time₀) curve) time₀) :
    ∃ field : FieldAlong (I := I) curve,
      field time₀ = fieldValue₀ ∧
        ∀ᶠ time in 𝓝 time₀,
          CurveDifferentiableAt (I := I) curve time ∧
            FieldAlongDifferentiableAt (I := I) curve field time ∧
              covariantDerivativeAlong (I := I) (M := M) curve field time = 0 := by
  let p := curve time₀
  have hsource : curve time₀ ∈ (extChartAt I p).source := by
    exact mem_extChartAt_source p
  obtain ⟨field, hinitial, hfieldDiff, hparallel⟩ :=
    exists_local_parallelFieldAlongInChart (I := I) (M := M)
      p curve time₀ fieldValue₀ hcurve hsource hposition
  have hsourceNear : ∀ᶠ time in 𝓝 time₀, curve time ∈ (extChartAt I p).source :=
    hcurve.continuousAt ((isOpen_extChartAt_source p).mem_nhds hsource)
  have hpositionNear : ∀ᶠ time in 𝓝 time₀,
      ContDiffAt ℝ 2 (curveCoordinate (I := I) p curve) time :=
    hposition.eventually (by norm_num)
  refine ⟨field, hinitial, ?_⟩
  filter_upwards [hfieldDiff, hparallel, hsourceNear, hpositionNear] with
      time hfield hparallel hsourceP hpositionAt
  have hchart := covariantDerivativeAlongInChart_eq
    (I := I) (M := M) p (curve time) curve field time hcurve hsourceP
      (mem_extChartAt_source (curve time))
      (hpositionAt.differentiableAt (by norm_num)) hfield
  unfold covariantDerivativeAlong
  refine ⟨⟨hcurve.continuousAt, p, hsourceP,
      hpositionAt.differentiableAt (by norm_num)⟩,
    ⟨p, hsourceP, hfield⟩, ?_⟩
  rw [← hchart]
  exact hparallel

omit [CompleteSpace E] in
theorem local_parallelCoordinateField_unique
    (p : M) (position velocity first second : ℝ → E) (time₀ : ℝ)
    (hpositionTarget : position time₀ ∈ (extChartAt I p).target)
    (hposition : ContDiffAt ℝ 1 position time₀)
    (hvelocity : ContDiffAt ℝ 1 velocity time₀)
    (hfirst : ∀ᶠ time in 𝓝 time₀,
      HasDerivAt first
        (-Submission.GeodesicODE.christoffel I M p
          (position time) (velocity time) (first time)) time)
    (hsecond : ∀ᶠ time in 𝓝 time₀,
      HasDerivAt second
        (-Submission.GeodesicODE.christoffel I M p
          (position time) (velocity time) (second time)) time)
    (hinitial : first time₀ = second time₀) :
    first =ᶠ[𝓝 time₀] second := by
  let coefficient := parallelCoordinateCoefficient (I := I) (M := M) p position velocity
  have hcoefficient : ContinuousAt coefficient time₀ :=
    (parallelCoordinateCoefficient_contDiffAt (I := I) (M := M)
      p position velocity time₀ hpositionTarget hposition hvelocity).continuousAt
  have hnear : ∀ᶠ time in 𝓝 time₀,
      coefficient time ∈ Metric.ball (coefficient time₀) 1 :=
    hcoefficient (Metric.ball_mem_nhds _ zero_lt_one)
  let K : ℝ≥0 := ‖coefficient time₀‖₊ + (1 : ℝ≥0)
  have hlipschitz : ∀ᶠ time in 𝓝 time₀,
      LipschitzOnWith K (fun value : E => -(coefficient time value)) Set.univ := by
    filter_upwards [hnear] with time htime
    have hnorm : ‖-coefficient time‖ ≤ (K : ℝ) := by
      rw [norm_neg, show (K : ℝ) = ‖coefficient time₀‖ + 1 by
        simp only [K, NNReal.coe_add, coe_nnnorm, NNReal.coe_one]]
      have hdist : dist (coefficient time) (coefficient time₀) < 1 := htime
      calc
        ‖coefficient time‖ ≤
            ‖coefficient time - coefficient time₀‖ + ‖coefficient time₀‖ := by
          have := norm_add_le (coefficient time - coefficient time₀) (coefficient time₀)
          simpa only [sub_add_cancel] using this
        _ = dist (coefficient time) (coefficient time₀) + ‖coefficient time₀‖ := by
          rw [dist_eq_norm]
        _ ≤ ‖coefficient time₀‖ + 1 := by linarith
    exact (ContinuousLinearMap.lipschitzWith_of_opNorm_le hnorm).lipschitzOnWith
  apply ODE_solution_unique_of_eventually
    (K := K) (s := fun _ => Set.univ)
    (v := fun time value => -(coefficient time value))
  · exact hlipschitz
  · filter_upwards [hfirst] with time htime
    exact ⟨by simpa only [coefficient, parallelCoordinateCoefficient] using htime,
      Set.mem_univ _⟩
  · filter_upwards [hsecond] with time htime
    exact ⟨by simpa only [coefficient, parallelCoordinateCoefficient] using htime,
      Set.mem_univ _⟩
  · exact hinitial

omit [CompleteSpace E] in
theorem local_parallelFieldAlongInChart_unique
    (p : M) (curve : ℝ → M) (first second : FieldAlong (I := I) curve) (time₀ : ℝ)
    (hcurve : Continuous curve)
    (hcurveP : curve time₀ ∈ (extChartAt I p).source)
    (hposition : ContDiffAt ℝ 1 (curveCoordinate (I := I) p curve) time₀)
    (hvelocity : ContDiffAt ℝ 1
      (deriv (curveCoordinate (I := I) p curve)) time₀)
    (hfirst : ∀ᶠ time in 𝓝 time₀,
      HasDerivAt (fieldAlongCoordinate (I := I) p curve first)
        (-Submission.GeodesicODE.christoffel I M p
          (curveCoordinate (I := I) p curve time)
          (deriv (curveCoordinate (I := I) p curve) time)
          (fieldAlongCoordinate (I := I) p curve first time)) time)
    (hsecond : ∀ᶠ time in 𝓝 time₀,
      HasDerivAt (fieldAlongCoordinate (I := I) p curve second)
        (-Submission.GeodesicODE.christoffel I M p
          (curveCoordinate (I := I) p curve time)
          (deriv (curveCoordinate (I := I) p curve) time)
          (fieldAlongCoordinate (I := I) p curve second time)) time)
    (hinitial : first time₀ = second time₀) :
    first =ᶠ[𝓝 time₀] second := by
  let firstCoordinate := fieldAlongCoordinate (I := I) p curve first
  let secondCoordinate := fieldAlongCoordinate (I := I) p curve second
  have hpositionTarget : curveCoordinate (I := I) p curve time₀ ∈
      (extChartAt I p).target := (extChartAt I p).map_source hcurveP
  have hinitialCoordinate : firstCoordinate time₀ = secondCoordinate time₀ := by
    change ((trivializationAt E (TangentSpace I) p) ⟨curve time₀, first time₀⟩).2 =
      ((trivializationAt E (TangentSpace I) p) ⟨curve time₀, second time₀⟩).2
    rw [hinitial]
  have hcoordinateEq := local_parallelCoordinateField_unique
    (I := I) (M := M) p
      (curveCoordinate (I := I) p curve)
      (deriv (curveCoordinate (I := I) p curve))
      firstCoordinate secondCoordinate time₀ hpositionTarget hposition hvelocity
      hfirst hsecond hinitialCoordinate
  have hsourceNear : ∀ᶠ time in 𝓝 time₀, curve time ∈ (extChartAt I p).source :=
    hcurve.continuousAt ((isOpen_extChartAt_source p).mem_nhds hcurveP)
  filter_upwards [hcoordinateEq, hsourceNear] with time hcoordinate hsource
  have hbase : curve time ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    simpa [extChartAt_source] using hsource
  calc
    first time = Submission.GeodesicODE.modelToTangent I p (curve time)
        (firstCoordinate time) :=
      (modelToTangent_coordinate p (curve time) hbase (first time)).symm
    _ = Submission.GeodesicODE.modelToTangent I p (curve time)
        (secondCoordinate time) := by rw [hcoordinate]
    _ = second time := modelToTangent_coordinate p (curve time) hbase (second time)

omit [CompleteSpace E] in
theorem local_parallelFieldAlong_unique
    (p : M) (curve : ℝ → M) (first second : FieldAlong (I := I) curve) (time₀ : ℝ)
    (hcurve : Continuous curve)
    (hsource : curve time₀ ∈ (extChartAt I p).source)
    (hposition : ContDiffAt ℝ 2 (curveCoordinate (I := I) p curve) time₀)
    (hfirst : ∀ᶠ time in 𝓝 time₀,
      CurveDifferentiableAt (I := I) curve time ∧
        FieldAlongDifferentiableAt (I := I) curve first time ∧
          covariantDerivativeAlong (I := I) (M := M) curve first time = 0)
    (hsecond : ∀ᶠ time in 𝓝 time₀,
      CurveDifferentiableAt (I := I) curve time ∧
        FieldAlongDifferentiableAt (I := I) curve second time ∧
          covariantDerivativeAlong (I := I) (M := M) curve second time = 0)
    (hinitial : first time₀ = second time₀) :
    first =ᶠ[𝓝 time₀] second := by
  let position := curveCoordinate (I := I) p curve
  let velocity := deriv position
  let firstCoordinate := fieldAlongCoordinate (I := I) p curve first
  let secondCoordinate := fieldAlongCoordinate (I := I) p curve second
  have hpositionTarget : position time₀ ∈ (extChartAt I p).target :=
    (extChartAt I p).map_source hsource
  have hpositionOne : ContDiffAt ℝ 1 position time₀ := hposition.of_le (by norm_num)
  have hvelocity : ContDiffAt ℝ 1 velocity time₀ := by
    have hderivative := (hposition.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))
    change ContDiffAt ℝ 1 (fun time => fderiv ℝ position time 1) time₀
    simpa only [position] using hderivative
  have hsourceNear : ∀ᶠ time in 𝓝 time₀,
      curve time ∈ (extChartAt I p).source :=
    hcurve.continuousAt ((isOpen_extChartAt_source p).mem_nhds hsource)
  have hpositionNear : ∀ᶠ time in 𝓝 time₀, ContDiffAt ℝ 2 position time :=
    hposition.eventually (by norm_num)
  have hfirstODE : ∀ᶠ time in 𝓝 time₀,
      HasDerivAt firstCoordinate
        (-Submission.GeodesicODE.christoffel I M p
          (position time) (velocity time) (firstCoordinate time)) time := by
    filter_upwards [hfirst, hsourceNear, hpositionNear] with time hparallel hsourceAt hpositionAt
    have hfield : DifferentiableAt ℝ firstCoordinate time :=
      (fieldAlongDifferentiableAt_iff_inChart
        (I := I) p curve first time hcurve hsourceAt hparallel.1).mp hparallel.2.1
    have hcoordinate := fieldAlongCoordinate_covariantDerivativeAlong
      (I := I) (M := M) p curve first time hcurve hsourceAt
        (hpositionAt.differentiableAt (by norm_num)) hfield
    have hzero : fieldAlongCoordinate (I := I) p curve
        (fun s => covariantDerivativeAlong (I := I) (M := M) curve first s) time = 0 := by
      unfold fieldAlongCoordinate
      change ((trivializationAt E (TangentSpace I) p)
        ⟨curve time, covariantDerivativeAlong (I := I) (M := M) curve first time⟩).2 = 0
      rw [hparallel.2.2]
      exact map_zero ((trivializationAt E (TangentSpace I) p).linearEquivAt ℝ
        (curve time) (by simpa [extChartAt_source] using hsourceAt))
    rw [hzero] at hcoordinate
    apply hfield.hasDerivAt.congr_deriv
    unfold covariantCoordinateDerivative at hcoordinate
    change 0 = deriv firstCoordinate time +
      Submission.GeodesicODE.christoffel I M p
        (position time) (velocity time) (firstCoordinate time) at hcoordinate
    change deriv firstCoordinate time =
      -Submission.GeodesicODE.christoffel I M p
        (position time) (velocity time) (firstCoordinate time)
    calc
      deriv firstCoordinate time =
          (deriv firstCoordinate time + Submission.GeodesicODE.christoffel I M p
            (position time) (velocity time) (firstCoordinate time)) -
              Submission.GeodesicODE.christoffel I M p
                (position time) (velocity time) (firstCoordinate time) := by abel
      _ = 0 - Submission.GeodesicODE.christoffel I M p
          (position time) (velocity time) (firstCoordinate time) := by rw [← hcoordinate]
      _ = -Submission.GeodesicODE.christoffel I M p
          (position time) (velocity time) (firstCoordinate time) := by abel
  have hsecondODE : ∀ᶠ time in 𝓝 time₀,
      HasDerivAt secondCoordinate
        (-Submission.GeodesicODE.christoffel I M p
          (position time) (velocity time) (secondCoordinate time)) time := by
    filter_upwards [hsecond, hsourceNear, hpositionNear] with time hparallel hsourceAt hpositionAt
    have hfield : DifferentiableAt ℝ secondCoordinate time :=
      (fieldAlongDifferentiableAt_iff_inChart
        (I := I) p curve second time hcurve hsourceAt hparallel.1).mp hparallel.2.1
    have hcoordinate := fieldAlongCoordinate_covariantDerivativeAlong
      (I := I) (M := M) p curve second time hcurve hsourceAt
        (hpositionAt.differentiableAt (by norm_num)) hfield
    have hzero : fieldAlongCoordinate (I := I) p curve
        (fun s => covariantDerivativeAlong (I := I) (M := M) curve second s) time = 0 := by
      unfold fieldAlongCoordinate
      change ((trivializationAt E (TangentSpace I) p)
        ⟨curve time, covariantDerivativeAlong (I := I) (M := M) curve second time⟩).2 = 0
      rw [hparallel.2.2]
      exact map_zero ((trivializationAt E (TangentSpace I) p).linearEquivAt ℝ
        (curve time) (by simpa [extChartAt_source] using hsourceAt))
    rw [hzero] at hcoordinate
    apply hfield.hasDerivAt.congr_deriv
    unfold covariantCoordinateDerivative at hcoordinate
    change 0 = deriv secondCoordinate time +
      Submission.GeodesicODE.christoffel I M p
        (position time) (velocity time) (secondCoordinate time) at hcoordinate
    change deriv secondCoordinate time =
      -Submission.GeodesicODE.christoffel I M p
        (position time) (velocity time) (secondCoordinate time)
    calc
      deriv secondCoordinate time =
          (deriv secondCoordinate time + Submission.GeodesicODE.christoffel I M p
            (position time) (velocity time) (secondCoordinate time)) -
              Submission.GeodesicODE.christoffel I M p
                (position time) (velocity time) (secondCoordinate time) := by abel
      _ = 0 - Submission.GeodesicODE.christoffel I M p
          (position time) (velocity time) (secondCoordinate time) := by rw [← hcoordinate]
      _ = -Submission.GeodesicODE.christoffel I M p
          (position time) (velocity time) (secondCoordinate time) := by abel
  apply local_parallelFieldAlongInChart_unique
    (I := I) (M := M) p curve first second time₀ hcurve hsource
      hpositionOne hvelocity hfirstODE hsecondODE hinitial

noncomputable def tangentFinBasis (p : M) :
    Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I p) :=
  (Module.finBasis ℝ E).map
    (((trivializationAt E (TangentSpace I) p).linearEquivAt ℝ p
      (mem_baseSet_trivializationAt E (TangentSpace I) p)).symm :
        E ≃ₗ[ℝ] TangentSpace I p)

noncomputable def tangentLinearEquivOfEq {first second : M}
    (h : first = second) :
    TangentSpace I first ≃ₗ[ℝ] TangentSpace I second := by
  subst second
  exact LinearEquiv.refl ℝ _

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless]
  [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem tangentLinearEquivOfEq_inner {first second : M}
    (h : first = second) (firstVector secondVector : TangentSpace I first) :
    inner ℝ (tangentLinearEquivOfEq (I := I) h firstVector)
        (tangentLinearEquivOfEq (I := I) h secondVector) =
      inner ℝ firstVector secondVector := by
  subst second
  rfl

structure LocalParallelFamilyGerm
    (curve : ℝ → M) (time₀ : ℝ) where
  basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ
    (TangentSpace I (curve time₀))
  field : Fin (Module.finrank ℝ E) →
    FieldAlong (I := I) curve
  initial : ∀ index, field index time₀ = basis index
  eventually_parallel : ∀ᶠ time in 𝓝 time₀, ∀ index,
    CurveDifferentiableAt (I := I) curve time ∧
      FieldAlongDifferentiableAt (I := I) curve (field index) time ∧
        covariantDerivativeAlong (I := I) (M := M) curve (field index) time = 0

omit [CompleteSpace E] in
theorem exists_localParallelFamilyGerm
    (curve : ℝ → M) (time₀ : ℝ)
    (hcurve : Continuous curve)
    (hposition : ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time₀) curve) time₀) :
    Nonempty (LocalParallelFamilyGerm (I := I) (M := M) curve time₀) := by
  classical
  let basis := tangentFinBasis (I := I) (curve time₀)
  have hexists (index : Fin (Module.finrank ℝ E)) :
      ∃ field : FieldAlong (I := I) curve,
        field time₀ = basis index ∧
          ∀ᶠ time in 𝓝 time₀,
            CurveDifferentiableAt (I := I) curve time ∧
              FieldAlongDifferentiableAt (I := I) curve field time ∧
                covariantDerivativeAlong (I := I) (M := M) curve field time = 0 :=
    exists_local_parallelFieldAlong
      (I := I) (M := M) curve time₀ (basis index) hcurve hposition
  let field (index : Fin (Module.finrank ℝ E)) :
      FieldAlong (I := I) curve := Classical.choose (hexists index)
  have hinitial : ∀ index, field index time₀ = basis index :=
    fun index => (Classical.choose_spec (hexists index)).1
  have hparallel : ∀ index,
      ∀ᶠ time in 𝓝 time₀,
        CurveDifferentiableAt (I := I) curve time ∧
          FieldAlongDifferentiableAt (I := I) curve (field index) time ∧
            covariantDerivativeAlong (I := I) (M := M) curve (field index) time = 0 :=
    fun index => (Classical.choose_spec (hexists index)).2
  exact ⟨{
    basis := basis
    field := field
    initial := hinitial
    eventually_parallel := Filter.eventually_all.mpr hparallel
  }⟩

structure LocalParallelFrameGerm
    (curve : ℝ → M) (time₀ : ℝ) where
  family : LocalParallelFamilyGerm (I := I) (M := M) curve time₀
  radius : ℝ
  radius_pos : 0 < radius
  parallel_on : ∀ time ∈ Metric.ball time₀ radius, ∀ index,
    CurveDifferentiableAt (I := I) curve time ∧
      FieldAlongDifferentiableAt (I := I) curve (family.field index) time ∧
        covariantDerivativeAlong (I := I) (M := M) curve
          (family.field index) time = 0

omit [CompleteSpace E] in
theorem exists_localParallelFrameGerm
    (curve : ℝ → M) (time₀ : ℝ)
    (hcurve : Continuous curve)
    (hposition : ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time₀) curve) time₀) :
    Nonempty (LocalParallelFrameGerm (I := I) (M := M) curve time₀) := by
  rcases exists_localParallelFamilyGerm
    (I := I) (M := M) curve time₀ hcurve hposition with ⟨family⟩
  obtain ⟨radius, hradius, hball⟩ :=
    Metric.mem_nhds_iff.mp family.eventually_parallel
  exact ⟨{
    family := family
    radius := radius
    radius_pos := hradius
    parallel_on := fun time htime => hball htime
  }⟩

set_option synthInstance.maxHeartbeats 500000 in
omit [CompleteSpace E] in
theorem LocalParallelFrameGerm.inner_eq
    {curve : ℝ → M} {time₀ : ℝ}
    (frame : LocalParallelFrameGerm (I := I) (M := M) curve time₀)
    (hcurve : Continuous curve) {time : ℝ}
    (htime : time ∈ Metric.ball time₀ frame.radius) (first second :
      Fin (Module.finrank ℝ E)) :
    inner ℝ (frame.family.field first time) (frame.family.field second time) =
      inner ℝ (frame.family.field first time₀)
        (frame.family.field second time₀) := by
  let value : ℝ → ℝ := fun s =>
    inner ℝ (frame.family.field first s) (frame.family.field second s)
  have hdifferentiable : DifferentiableOn ℝ value (Metric.ball time₀ frame.radius) := by
    intro s hs
    have hfirstData := frame.parallel_on s hs first
    have hsecondData := frame.parallel_on s hs second
    have hsource : curve s ∈ (extChartAt I (curve s)).source := mem_extChartAt_source (curve s)
    have hposition := (curveDifferentiableAt_iff_inChart
      (I := I) (curve s) curve s hcurve hsource).mp hfirstData.1
    have hfirst := (fieldAlongDifferentiableAt_iff_inChart
      (I := I) (curve s) curve (frame.family.field first) s
        hcurve hsource hfirstData.1).mp hfirstData.2.1
    have hsecond := (fieldAlongDifferentiableAt_iff_inChart
      (I := I) (curve s) curve (frame.family.field second) s
        hcurve hsource hsecondData.1).mp hsecondData.2.1
    exact (fieldAlong_inner_differentiableAt
      (I := I) (M := M) curve (frame.family.field first)
        (frame.family.field second) s hcurve.continuousAt
        hposition hfirst hsecond).differentiableWithinAt
  have hderivative : Set.EqOn (deriv value) 0 (Metric.ball time₀ frame.radius) := by
    intro s hs
    have hfirstData := frame.parallel_on s hs first
    have hsecondData := frame.parallel_on s hs second
    have hsource : curve s ∈ (extChartAt I (curve s)).source := mem_extChartAt_source (curve s)
    have hposition := (curveDifferentiableAt_iff_inChart
      (I := I) (curve s) curve s hcurve hsource).mp hfirstData.1
    have hfirst := (fieldAlongDifferentiableAt_iff_inChart
      (I := I) (curve s) curve (frame.family.field first) s
        hcurve hsource hfirstData.1).mp hfirstData.2.1
    have hsecond := (fieldAlongDifferentiableAt_iff_inChart
      (I := I) (curve s) curve (frame.family.field second) s
        hcurve hsource hsecondData.1).mp hsecondData.2.1
    simpa [value, hfirstData.2.2, hsecondData.2.2] using
      covariantDerivativeAlong_metric
        (I := I) (M := M) curve (frame.family.field first)
          (frame.family.field second) s hcurve.continuousAt hposition hfirst hsecond
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball time₀ frame.radius).isPreconnected hdifferentiable hderivative
      htime (Metric.mem_ball_self frame.radius_pos)

omit [CompleteSpace E] in
theorem LocalParallelFrameGerm.field_linearIndependent
    {curve : ℝ → M} {time₀ : ℝ}
    (frame : LocalParallelFrameGerm (I := I) (M := M) curve time₀)
    (hcurve : Continuous curve) {time : ℝ}
    (htime : time ∈ Metric.ball time₀ frame.radius) :
    LinearIndependent ℝ (fun index => frame.family.field index time) := by
  classical
  rw [← Matrix.det_gram_ne_zero_iff_linearIndependent]
  have hgram : Matrix.gram ℝ (fun index => frame.family.field index time) =
      Matrix.gram ℝ (fun index => frame.family.field index time₀) := by
    ext first second
    exact frame.inner_eq hcurve htime first second
  rw [hgram, Matrix.det_gram_ne_zero_iff_linearIndependent]
  simpa only [frame.family.initial] using frame.family.basis.linearIndependent

noncomputable def LocalParallelFrameGerm.linearMap
    {curve : ℝ → M} {time₀ : ℝ}
    (frame : LocalParallelFrameGerm (I := I) (M := M) curve time₀)
    (time : ℝ) :
    TangentSpace I (curve time₀) →ₗ[ℝ] TangentSpace I (curve time) :=
  frame.family.basis.constr ℝ (fun index => frame.family.field index time)

omit [CompleteSpace E] [I.Boundaryless] in
@[simp] theorem LocalParallelFrameGerm.linearMap_basis
    {curve : ℝ → M} {time₀ : ℝ}
    (frame : LocalParallelFrameGerm (I := I) (M := M) curve time₀)
    (time : ℝ) (index : Fin (Module.finrank ℝ E)) :
    frame.linearMap time (frame.family.basis index) =
      frame.family.field index time := by
  exact frame.family.basis.constr_basis ℝ _ index

omit [CompleteSpace E] in
theorem LocalParallelFrameGerm.linearMap_inner
    {curve : ℝ → M} {time₀ : ℝ}
    (frame : LocalParallelFrameGerm (I := I) (M := M) curve time₀)
    (hcurve : Continuous curve) {time : ℝ}
    (htime : time ∈ Metric.ball time₀ frame.radius)
    (first second : TangentSpace I (curve time₀)) :
    inner ℝ (frame.linearMap time first) (frame.linearMap time second) =
      inner ℝ first second := by
  rw [LocalParallelFrameGerm.linearMap]
  rw [Module.Basis.constr_apply_fintype ℝ frame.family.basis
    (fun index => frame.family.field index time) first]
  rw [Module.Basis.constr_apply_fintype ℝ frame.family.basis
    (fun index => frame.family.field index time) second]
  conv_rhs =>
    rw [← frame.family.basis.sum_equivFun first,
      ← frame.family.basis.sum_equivFun second]
  simp_rw [sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, frame.inner_eq hcurve htime,
    frame.family.initial]

omit [CompleteSpace E] in
theorem LocalParallelFrameGerm.linearMap_injective
    {curve : ℝ → M} {time₀ : ℝ}
    (frame : LocalParallelFrameGerm (I := I) (M := M) curve time₀)
    (hcurve : Continuous curve) {time : ℝ}
    (htime : time ∈ Metric.ball time₀ frame.radius) :
    Function.Injective (frame.linearMap time) := by
  exact frame.family.basis.injective_constr_of_linearIndependent
    (frame.field_linearIndependent hcurve htime)

noncomputable def LocalParallelFrameGerm.linearEquiv
    {curve : ℝ → M} {time₀ : ℝ}
    (frame : LocalParallelFrameGerm (I := I) (M := M) curve time₀)
    (hcurve : Continuous curve) {time : ℝ}
    (htime : time ∈ Metric.ball time₀ frame.radius) :
    TangentSpace I (curve time₀) ≃ₗ[ℝ] TangentSpace I (curve time) :=
  letI : FiniteDimensional ℝ (TangentSpace I (curve time₀)) :=
    frame.family.basis.finiteDimensional_of_finite
  let targetBasis := tangentFinBasis (I := I) (curve time)
  letI : FiniteDimensional ℝ (TangentSpace I (curve time)) :=
    targetBasis.finiteDimensional_of_finite
  LinearEquiv.ofInjectiveOfFinrankEq (frame.linearMap time)
    (frame.linearMap_injective hcurve htime) (by
      rw [Module.finrank_eq_card_basis frame.family.basis,
        Module.finrank_eq_card_basis targetBasis])

noncomputable def LocalParallelFrameGerm.fieldThrough
    {curve : ℝ → M} {time₀ : ℝ}
    (frame : LocalParallelFrameGerm (I := I) (M := M) curve time₀)
    (hcurve : Continuous curve) {source : ℝ}
    (hsource : source ∈ Metric.ball time₀ frame.radius)
    (initial : TangentSpace I (curve source)) : FieldAlong (I := I) curve :=
  fun time => ∑ index,
    frame.family.basis.equivFun
        ((frame.linearEquiv hcurve hsource).symm initial) index •
      frame.family.field index time

omit [CompleteSpace E] in
theorem LocalParallelFrameGerm.fieldThrough_eq_linearMap
    {curve : ℝ → M} {time₀ : ℝ}
    (frame : LocalParallelFrameGerm (I := I) (M := M) curve time₀)
    (hcurve : Continuous curve) {source : ℝ}
    (hsource : source ∈ Metric.ball time₀ frame.radius)
    (initial : TangentSpace I (curve source)) (time : ℝ) :
    frame.fieldThrough hcurve hsource initial time =
      frame.linearMap time ((frame.linearEquiv hcurve hsource).symm initial) := by
  rw [LocalParallelFrameGerm.fieldThrough, LocalParallelFrameGerm.linearMap]
  exact (Module.Basis.constr_apply_fintype ℝ frame.family.basis
    (fun index => frame.family.field index time)
      ((frame.linearEquiv hcurve hsource).symm initial)).symm

omit [CompleteSpace E] in
@[simp] theorem LocalParallelFrameGerm.fieldThrough_source
    {curve : ℝ → M} {time₀ : ℝ}
    (frame : LocalParallelFrameGerm (I := I) (M := M) curve time₀)
    (hcurve : Continuous curve) {source : ℝ}
    (hsource : source ∈ Metric.ball time₀ frame.radius)
    (initial : TangentSpace I (curve source)) :
    frame.fieldThrough hcurve hsource initial source = initial := by
  rw [LocalParallelFrameGerm.fieldThrough_eq_linearMap
    frame hcurve hsource initial source]
  change frame.linearEquiv hcurve hsource
    ((frame.linearEquiv hcurve hsource).symm initial) = initial
  exact (frame.linearEquiv hcurve hsource).apply_symm_apply initial

omit [CompleteSpace E] in
theorem LocalParallelFrameGerm.fieldThrough_parallel
    {curve : ℝ → M} {time₀ : ℝ}
    (frame : LocalParallelFrameGerm (I := I) (M := M) curve time₀)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    {source : ℝ} (hsource : source ∈ Metric.ball time₀ frame.radius)
    (initial : TangentSpace I (curve source)) {time : ℝ}
    (htime : time ∈ Metric.ball time₀ frame.radius) :
    IsParallelAt (I := I) (M := M) curve
      (frame.fieldThrough hcurve hsource initial) time := by
  let baseIndex : Fin (Module.finrank ℝ E) := ⟨0, hfinrank⟩
  have hbase : IsParallelAt (I := I) (M := M) curve
      (frame.family.field baseIndex) time := frame.parallel_on time htime baseIndex
  have hzero : IsParallelAt (I := I) (M := M) curve (fun _ => 0) time := by
    simpa using isParallelAt_const_smul
      (I := I) (M := M) curve (frame.family.field baseIndex) 0 time hcurve hbase
  change IsParallelAt (I := I) (M := M) curve
    (fun s => ∑ index,
      frame.family.basis.equivFun
          ((frame.linearEquiv hcurve hsource).symm initial) index •
        frame.family.field index s) time
  exact isParallelAt_finset_sum
    (I := I) (M := M) curve frame.family.field
      (fun index => frame.family.basis.equivFun
        ((frame.linearEquiv hcurve hsource).symm initial) index)
      Finset.univ time hcurve hzero
        (fun index _ => frame.parallel_on time htime index)

omit [CompleteSpace E] in
@[simp] theorem LocalParallelFrameGerm.linearEquiv_basis
    {curve : ℝ → M} {time₀ : ℝ}
    (frame : LocalParallelFrameGerm (I := I) (M := M) curve time₀)
    (hcurve : Continuous curve) {time : ℝ}
    (htime : time ∈ Metric.ball time₀ frame.radius)
    (index : Fin (Module.finrank ℝ E)) :
    frame.linearEquiv hcurve htime (frame.family.basis index) =
      frame.family.field index time := by
  change frame.linearMap time (frame.family.basis index) = _
  exact frame.linearMap_basis time index

omit [CompleteSpace E] in
theorem LocalParallelFrameGerm.linearEquiv_inner
    {curve : ℝ → M} {time₀ : ℝ}
    (frame : LocalParallelFrameGerm (I := I) (M := M) curve time₀)
    (hcurve : Continuous curve) {time : ℝ}
    (htime : time ∈ Metric.ball time₀ frame.radius)
    (first second : TangentSpace I (curve time₀)) :
    inner ℝ (frame.linearEquiv hcurve htime first)
        (frame.linearEquiv hcurve htime second) = inner ℝ first second := by
  change inner ℝ (frame.linearMap time first) (frame.linearMap time second) = _
  exact frame.linearMap_inner hcurve htime first second

noncomputable def LocalParallelFrameGerm.transport
    {curve : ℝ → M} {time₀ : ℝ}
    (frame : LocalParallelFrameGerm (I := I) (M := M) curve time₀)
    (hcurve : Continuous curve) {source target : ℝ}
    (hsource : source ∈ Metric.ball time₀ frame.radius)
    (htarget : target ∈ Metric.ball time₀ frame.radius) :
    TangentSpace I (curve source) ≃ₗ[ℝ] TangentSpace I (curve target) :=
  (frame.linearEquiv hcurve hsource).symm.trans
    (frame.linearEquiv hcurve htarget)

omit [CompleteSpace E] in
theorem LocalParallelFrameGerm.fieldThrough_target
    {curve : ℝ → M} {time₀ : ℝ}
    (frame : LocalParallelFrameGerm (I := I) (M := M) curve time₀)
    (hcurve : Continuous curve) {source target : ℝ}
    (hsource : source ∈ Metric.ball time₀ frame.radius)
    (htarget : target ∈ Metric.ball time₀ frame.radius)
    (initial : TangentSpace I (curve source)) :
    frame.fieldThrough hcurve hsource initial target =
      frame.transport hcurve hsource htarget initial := by
  rw [LocalParallelFrameGerm.fieldThrough_eq_linearMap
    frame hcurve hsource initial target]
  rw [LocalParallelFrameGerm.transport, LinearEquiv.trans_apply]
  change frame.linearEquiv hcurve htarget
    ((frame.linearEquiv hcurve hsource).symm initial) = _
  rfl

omit [CompleteSpace E] in
@[simp] theorem LocalParallelFrameGerm.transport_field
    {curve : ℝ → M} {time₀ : ℝ}
    (frame : LocalParallelFrameGerm (I := I) (M := M) curve time₀)
    (hcurve : Continuous curve) {source target : ℝ}
    (hsource : source ∈ Metric.ball time₀ frame.radius)
    (htarget : target ∈ Metric.ball time₀ frame.radius)
    (index : Fin (Module.finrank ℝ E)) :
    frame.transport hcurve hsource htarget (frame.family.field index source) =
      frame.family.field index target := by
  rw [LocalParallelFrameGerm.transport, LinearEquiv.trans_apply]
  rw [← frame.linearEquiv_basis hcurve hsource index,
    LinearEquiv.symm_apply_apply, frame.linearEquiv_basis hcurve htarget index]

omit [CompleteSpace E] in
theorem LocalParallelFrameGerm.transport_inner
    {curve : ℝ → M} {time₀ : ℝ}
    (frame : LocalParallelFrameGerm (I := I) (M := M) curve time₀)
    (hcurve : Continuous curve) {source target : ℝ}
    (hsource : source ∈ Metric.ball time₀ frame.radius)
    (htarget : target ∈ Metric.ball time₀ frame.radius)
    (first second : TangentSpace I (curve source)) :
    inner ℝ (frame.transport hcurve hsource htarget first)
        (frame.transport hcurve hsource htarget second) = inner ℝ first second := by
  rw [LocalParallelFrameGerm.transport, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply]
  rw [frame.linearEquiv_inner hcurve htarget]
  symm
  simpa using frame.linearEquiv_inner hcurve hsource
    ((frame.linearEquiv hcurve hsource).symm first)
    ((frame.linearEquiv hcurve hsource).symm second)

omit [CompleteSpace E] in
@[simp] theorem LocalParallelFrameGerm.transport_self
    {curve : ℝ → M} {time₀ : ℝ}
    (frame : LocalParallelFrameGerm (I := I) (M := M) curve time₀)
    (hcurve : Continuous curve) {time : ℝ}
    (htime : time ∈ Metric.ball time₀ frame.radius) :
    frame.transport hcurve htime htime = LinearEquiv.refl ℝ _ := by
  ext value
  simp [LocalParallelFrameGerm.transport]

omit [CompleteSpace E] in
theorem LocalParallelFrameGerm.transport_trans
    {curve : ℝ → M} {time₀ : ℝ}
    (frame : LocalParallelFrameGerm (I := I) (M := M) curve time₀)
    (hcurve : Continuous curve) {first second third : ℝ}
    (hfirst : first ∈ Metric.ball time₀ frame.radius)
    (hsecond : second ∈ Metric.ball time₀ frame.radius)
    (hthird : third ∈ Metric.ball time₀ frame.radius) :
    (frame.transport hcurve hfirst hsecond).trans
        (frame.transport hcurve hsecond hthird) =
      frame.transport hcurve hfirst hthird := by
  ext value
  simp [LocalParallelFrameGerm.transport]

omit [CompleteSpace E] in
theorem LocalParallelFrameGerm.transport_symm
    {curve : ℝ → M} {time₀ : ℝ}
    (frame : LocalParallelFrameGerm (I := I) (M := M) curve time₀)
    (hcurve : Continuous curve) {source target : ℝ}
    (hsource : source ∈ Metric.ball time₀ frame.radius)
    (htarget : target ∈ Metric.ball time₀ frame.radius) :
    (frame.transport hcurve hsource htarget).symm =
      frame.transport hcurve htarget hsource := by
  ext value
  simp [LocalParallelFrameGerm.transport]

omit [CompleteSpace E] in
theorem LocalParallelFrameGerm.transport_norm
    {curve : ℝ → M} {time₀ : ℝ}
    (frame : LocalParallelFrameGerm (I := I) (M := M) curve time₀)
    (hcurve : Continuous curve) {source target : ℝ}
    (hsource : source ∈ Metric.ball time₀ frame.radius)
    (htarget : target ∈ Metric.ball time₀ frame.radius)
    (value : TangentSpace I (curve source)) :
    ‖frame.transport hcurve hsource htarget value‖ = ‖value‖ := by
  have hsq : ‖frame.transport hcurve hsource htarget value‖ ^ 2 = ‖value‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using
      frame.transport_inner hcurve hsource htarget value value
  nlinarith [norm_nonneg (frame.transport hcurve hsource htarget value), norm_nonneg value]

structure CompactParallelFramePartition
    (curve : ℝ → M) (first last : ℝ) where
  point : ℕ → Icc first last
  point_zero : (point 0 : ℝ) = first
  monotone : Monotone point
  stationary : ∃ index, ∀ n ≥ index, (point n : ℝ) = last
  center : ℕ → ℝ
  frame : (n : ℕ) →
    LocalParallelFrameGerm (I := I) (M := M) curve (center n)
  segment_mem : ∀ n (time : Icc first last),
    time ∈ Icc (point n) (point (n + 1)) →
      (time : ℝ) ∈ Metric.ball (center n) (frame n).radius

omit [CompleteSpace E] in
theorem exists_compactParallelFramePartition
    (curve : ℝ → M) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    Nonempty (CompactParallelFramePartition
      (I := I) (M := M) curve first last) := by
  classical
  let frameAt (center : ℝ) :
      LocalParallelFrameGerm (I := I) (M := M) curve center :=
    Classical.choice (exists_localParallelFrameGerm
      (I := I) (M := M) curve center hcurve (hposition center))
  let cover (center : ℝ) : Set (Icc first last) :=
    Subtype.val ⁻¹' Metric.ball center (frameAt center).radius
  have hcoverOpen : ∀ center, IsOpen (cover center) := by
    intro center
    exact Metric.isOpen_ball.preimage continuous_subtype_val
  have hcover : Set.univ ⊆ ⋃ center, cover center := by
    intro time _
    apply Set.mem_iUnion.2
    exact ⟨(time : ℝ), Metric.mem_ball_self (frameAt (time : ℝ)).radius_pos⟩
  obtain ⟨point, hpointZero, hmonotone, hstationary, hsegment⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hfirstLast hcoverOpen hcover
  choose center hcenter using hsegment
  exact ⟨{
    point := point
    point_zero := hpointZero
    monotone := hmonotone
    stationary := by
      obtain ⟨index, hindex⟩ := hstationary
      exact ⟨index, hindex⟩
    center := center
    frame := fun n => frameAt (center n)
    segment_mem := fun n time htime => hcenter n htime
  }⟩

namespace CompactParallelFramePartition

omit [CompleteSpace E] [I.Boundaryless] in
theorem segmentLeftMem
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactParallelFramePartition
      (I := I) (M := M) curve first last) (n : ℕ) :
    ((partition.point n : Icc first last) : ℝ) ∈
      Metric.ball (partition.center n) (partition.frame n).radius := by
  apply partition.segment_mem n (partition.point n)
  exact ⟨le_rfl, partition.monotone (Nat.le_succ n)⟩

omit [CompleteSpace E] [I.Boundaryless] in
theorem segmentRightMem
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactParallelFramePartition
      (I := I) (M := M) curve first last) (n : ℕ) :
    ((partition.point (n + 1) : Icc first last) : ℝ) ∈
      Metric.ball (partition.center n) (partition.frame n).radius := by
  apply partition.segment_mem n (partition.point (n + 1))
  exact ⟨partition.monotone (Nat.le_succ n), le_rfl⟩

noncomputable def stepTransport
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactParallelFramePartition
      (I := I) (M := M) curve first last)
    (hcurve : Continuous curve) (n : ℕ) :
    TangentSpace I (curve (partition.point n : ℝ)) ≃ₗ[ℝ]
      TangentSpace I (curve (partition.point (n + 1) : ℝ)) :=
  (partition.frame n).transport hcurve
    (partition.segmentLeftMem n) (partition.segmentRightMem n)

omit [CompleteSpace E] in
theorem stepTransport_inner
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactParallelFramePartition
      (I := I) (M := M) curve first last)
    (hcurve : Continuous curve) (n : ℕ)
    (firstVector secondVector :
      TangentSpace I (curve (partition.point n : ℝ))) :
    inner ℝ (partition.stepTransport hcurve n firstVector)
        (partition.stepTransport hcurve n secondVector) =
      inner ℝ firstVector secondVector := by
  exact (partition.frame n).transport_inner hcurve
    (partition.segmentLeftMem n) (partition.segmentRightMem n)
      firstVector secondVector

noncomputable def prefixTransport
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactParallelFramePartition
      (I := I) (M := M) curve first last)
    (hcurve : Continuous curve) : (n : ℕ) →
    TangentSpace I (curve (partition.point 0 : ℝ)) ≃ₗ[ℝ]
      TangentSpace I (curve (partition.point n : ℝ))
  | 0 => LinearEquiv.refl ℝ _
  | n + 1 => (partition.prefixTransport hcurve n).trans
      (partition.stepTransport hcurve n)

omit [CompleteSpace E] in
theorem prefixTransport_inner
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactParallelFramePartition
      (I := I) (M := M) curve first last)
    (hcurve : Continuous curve) (n : ℕ)
    (firstVector secondVector :
      TangentSpace I (curve (partition.point 0 : ℝ))) :
    inner ℝ (partition.prefixTransport hcurve n firstVector)
        (partition.prefixTransport hcurve n secondVector) =
      inner ℝ firstVector secondVector := by
  induction n with
  | zero => simp [prefixTransport]
  | succ n inductionHypothesis =>
      rw [prefixTransport, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
        partition.stepTransport_inner hcurve n]
      exact inductionHypothesis

noncomputable def segmentField
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactParallelFramePartition
      (I := I) (M := M) curve first last)
    (hcurve : Continuous curve)
    (initial : TangentSpace I (curve (partition.point 0 : ℝ)))
    (n : ℕ) : FieldAlong (I := I) curve :=
  (partition.frame n).fieldThrough hcurve
    (partition.segmentLeftMem n) (partition.prefixTransport hcurve n initial)

omit [CompleteSpace E] in
@[simp] theorem segmentField_source
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactParallelFramePartition
      (I := I) (M := M) curve first last)
    (hcurve : Continuous curve)
    (initial : TangentSpace I (curve (partition.point 0 : ℝ)))
    (n : ℕ) :
    partition.segmentField hcurve initial n (partition.point n : ℝ) =
      partition.prefixTransport hcurve n initial := by
  exact (partition.frame n).fieldThrough_source hcurve
    (partition.segmentLeftMem n) (partition.prefixTransport hcurve n initial)

omit [CompleteSpace E] in
@[simp] theorem segmentField_target
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactParallelFramePartition
      (I := I) (M := M) curve first last)
    (hcurve : Continuous curve)
    (initial : TangentSpace I (curve (partition.point 0 : ℝ)))
    (n : ℕ) :
    partition.segmentField hcurve initial n (partition.point (n + 1) : ℝ) =
      partition.prefixTransport hcurve (n + 1) initial := by
  rw [segmentField, (partition.frame n).fieldThrough_target hcurve
    (partition.segmentLeftMem n) (partition.segmentRightMem n)]
  rw [prefixTransport, LinearEquiv.trans_apply]
  rfl

omit [CompleteSpace E] in
theorem segmentField_parallel_of_mem_ball
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactParallelFramePartition
      (I := I) (M := M) curve first last)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (initial : TangentSpace I (curve (partition.point 0 : ℝ)))
    (n : ℕ) {time : ℝ}
    (htime : time ∈ Metric.ball
      (partition.center n) (partition.frame n).radius) :
    IsParallelAt (I := I) (M := M) curve
      (partition.segmentField hcurve initial n) time := by
  exact (partition.frame n).fieldThrough_parallel hcurve hfinrank
    (partition.segmentLeftMem n) (partition.prefixTransport hcurve n initial) htime

omit [CompleteSpace E] in
theorem segmentField_parallel
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactParallelFramePartition
      (I := I) (M := M) curve first last)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (initial : TangentSpace I (curve (partition.point 0 : ℝ)))
    (n : ℕ) (time : Icc first last)
    (htime : time ∈ Icc (partition.point n) (partition.point (n + 1))) :
    IsParallelAt (I := I) (M := M) curve
      (partition.segmentField hcurve initial n) (time : ℝ) := by
  exact partition.segmentField_parallel_of_mem_ball hcurve hfinrank initial n
    (partition.segment_mem n time htime)

omit [CompleteSpace E] in
theorem neighboring_segmentField_eventuallyEq
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactParallelFramePartition
      (I := I) (M := M) curve first last)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve (partition.point 0 : ℝ)))
    (n : ℕ) :
    partition.segmentField hcurve initial n =ᶠ[𝓝 (partition.point (n + 1) : ℝ)]
      partition.segmentField hcurve initial (n + 1) := by
  let knot := (partition.point (n + 1) : ℝ)
  have hfirst : ∀ᶠ time in 𝓝 knot,
      IsParallelAt (I := I) (M := M) curve
        (partition.segmentField hcurve initial n) time := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (partition.segmentRightMem n)] with time htime
    exact partition.segmentField_parallel_of_mem_ball
      hcurve hfinrank initial n htime
  have hsecond : ∀ᶠ time in 𝓝 knot,
      IsParallelAt (I := I) (M := M) curve
        (partition.segmentField hcurve initial (n + 1)) time := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (partition.segmentLeftMem (n + 1))] with time htime
    exact partition.segmentField_parallel_of_mem_ball
      hcurve hfinrank initial (n + 1) htime
  apply local_parallelFieldAlong_unique
    (I := I) (M := M) (curve knot) curve
      (partition.segmentField hcurve initial n)
      (partition.segmentField hcurve initial (n + 1)) knot
      hcurve (mem_extChartAt_source (curve knot))
      (hposition knot) hfirst hsecond
  rw [segmentField_target, segmentField_source]

noncomputable def stitchedField
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactParallelFramePartition
      (I := I) (M := M) curve first last)
    (hcurve : Continuous curve)
    (initial : TangentSpace I (curve (partition.point 0 : ℝ))) :
    ℕ → FieldAlong (I := I) curve
  | 0 => partition.segmentField hcurve initial 0
  | n + 1 => fun time =>
      if time ≤ (partition.point (n + 1) : ℝ) then
        partition.stitchedField hcurve initial n time
      else
        partition.segmentField hcurve initial (n + 1) time

omit [CompleteSpace E] in
theorem stitchedField_eventuallyEq_segmentField
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactParallelFramePartition
      (I := I) (M := M) curve first last)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve (partition.point 0 : ℝ)))
    (n : ℕ) :
    partition.stitchedField hcurve initial n =ᶠ[𝓝 (partition.point (n + 1) : ℝ)]
      partition.segmentField hcurve initial n := by
  induction n with
  | zero => exact Filter.Eventually.of_forall (fun _ => rfl)
  | succ n inductionHypothesis =>
      have hseam : partition.stitchedField hcurve initial n =ᶠ[
          𝓝 (partition.point (n + 1) : ℝ)]
          partition.segmentField hcurve initial (n + 1) :=
        inductionHypothesis.trans
          (partition.neighboring_segmentField_eventuallyEq
            hcurve hfinrank hposition initial n)
      by_cases heq : (partition.point (n + 1) : ℝ) =
          (partition.point (n + 2) : ℝ)
      · have hseamRight : partition.stitchedField hcurve initial n =ᶠ[
            𝓝 (partition.point (n + 2) : ℝ)]
            partition.segmentField hcurve initial (n + 1) := by
          rw [← heq]
          exact hseam
        filter_upwards [hseamRight] with time htime
        rw [stitchedField]
        change (if time ≤ (partition.point (n + 1) : ℝ) then
            partition.stitchedField hcurve initial n time
          else partition.segmentField hcurve initial (n + 1) time) =
          partition.segmentField hcurve initial (n + 1) time
        split_ifs
        · exact htime
        · rfl
      · have hle : (partition.point (n + 1) : ℝ) ≤
            (partition.point (n + 2) : ℝ) := by
          exact partition.monotone (Nat.le_succ (n + 1))
        have hlt : (partition.point (n + 1) : ℝ) <
            (partition.point (n + 2) : ℝ) := lt_of_le_of_ne hle heq
        filter_upwards [isOpen_Ioi.mem_nhds hlt] with time htime
        rw [stitchedField]
        change (if time ≤ (partition.point (n + 1) : ℝ) then
            partition.stitchedField hcurve initial n time
          else partition.segmentField hcurve initial (n + 1) time) =
          partition.segmentField hcurve initial (n + 1) time
        rw [if_neg (not_le_of_gt htime)]

omit [CompleteSpace E] in
theorem stitchedField_eventuallyEq_firstSegmentField
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactParallelFramePartition
      (I := I) (M := M) curve first last)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve (partition.point 0 : ℝ)))
    (n : ℕ) :
    partition.stitchedField hcurve initial n =ᶠ[𝓝 (partition.point 0 : ℝ)]
      partition.segmentField hcurve initial 0 := by
  induction n with
  | zero => exact Filter.Eventually.of_forall (fun _ => rfl)
  | succ n inductionHypothesis =>
      let knot := (partition.point (n + 1) : ℝ)
      let oldField := partition.stitchedField hcurve initial n
      let newField := partition.segmentField hcurve initial (n + 1)
      have hle : (partition.point 0 : ℝ) ≤ knot :=
        partition.monotone (Nat.zero_le (n + 1))
      by_cases heq : (partition.point 0 : ℝ) = knot
      · have hseam : oldField =ᶠ[𝓝 knot] newField :=
          (partition.stitchedField_eventuallyEq_segmentField
            hcurve hfinrank hposition initial n).trans
              (partition.neighboring_segmentField_eventuallyEq
                hcurve hfinrank hposition initial n)
        have hseamFirst : oldField =ᶠ[𝓝 (partition.point 0 : ℝ)] newField := by
          rw [heq]
          exact hseam
        have hglueOld : partition.stitchedField hcurve initial (n + 1) =ᶠ[
            𝓝 (partition.point 0 : ℝ)] oldField := by
          filter_upwards [hseamFirst] with time htime
          rw [stitchedField]
          change (if time ≤ knot then oldField time else newField time) = oldField time
          split_ifs
          · rfl
          · exact htime.symm
        exact hglueOld.trans inductionHypothesis
      · have hlt : (partition.point 0 : ℝ) < knot := lt_of_le_of_ne hle heq
        have hglueOld : partition.stitchedField hcurve initial (n + 1) =ᶠ[
            𝓝 (partition.point 0 : ℝ)] oldField := by
          filter_upwards [isOpen_Iio.mem_nhds hlt] with time htime
          rw [stitchedField]
          change (if time ≤ knot then oldField time else newField time) = oldField time
          rw [if_pos htime.le]
        exact hglueOld.trans inductionHypothesis

omit [CompleteSpace E] in
theorem stitchedField_parallel
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactParallelFramePartition
      (I := I) (M := M) curve first last)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve (partition.point 0 : ℝ)))
    (n : ℕ) (time : Icc first last)
    (htime : time ∈ Icc (partition.point 0) (partition.point (n + 1))) :
    IsParallelAt (I := I) (M := M) curve
      (partition.stitchedField hcurve initial n) (time : ℝ) := by
  induction n with
  | zero =>
      exact partition.segmentField_parallel hcurve hfinrank initial 0 time htime
  | succ n inductionHypothesis =>
      let knot := (partition.point (n + 1) : ℝ)
      let oldField := partition.stitchedField hcurve initial n
      let newField := partition.segmentField hcurve initial (n + 1)
      have hseam : oldField =ᶠ[𝓝 knot] newField :=
        (partition.stitchedField_eventuallyEq_segmentField
          hcurve hfinrank hposition initial n).trans
            (partition.neighboring_segmentField_eventuallyEq
              hcurve hfinrank hposition initial n)
      by_cases hleft : (time : ℝ) ≤ knot
      · have hold : IsParallelAt (I := I) (M := M) curve oldField (time : ℝ) := by
          apply inductionHypothesis
          exact ⟨htime.1, hleft⟩
        have hglue : oldField =ᶠ[𝓝 (time : ℝ)]
            partition.stitchedField hcurve initial (n + 1) := by
          by_cases heq : (time : ℝ) = knot
          · have hseamTime : oldField =ᶠ[𝓝 (time : ℝ)] newField := by
              rw [heq]
              exact hseam
            filter_upwards [hseamTime] with current hcurrent
            rw [stitchedField]
            change oldField current =
              if current ≤ knot then oldField current else newField current
            split_ifs
            · rfl
            · exact hcurrent
          · have hlt : (time : ℝ) < knot := lt_of_le_of_ne hleft heq
            filter_upwards [isOpen_Iio.mem_nhds hlt] with current hcurrent
            rw [stitchedField]
            change oldField current =
              if current ≤ knot then oldField current else newField current
            rw [if_pos hcurrent.le]
        exact isParallelAt_congr_of_eventuallyEq
          (I := I) (M := M) curve oldField
            (partition.stitchedField hcurve initial (n + 1)) (time : ℝ)
            hglue hold
      · have hright : knot < (time : ℝ) := lt_of_not_ge hleft
        have hnew : IsParallelAt (I := I) (M := M) curve newField (time : ℝ) := by
          apply partition.segmentField_parallel hcurve hfinrank initial (n + 1) time
          exact ⟨hright.le, htime.2⟩
        have hglue : newField =ᶠ[𝓝 (time : ℝ)]
            partition.stitchedField hcurve initial (n + 1) := by
          filter_upwards [isOpen_Ioi.mem_nhds hright] with current hcurrent
          rw [stitchedField]
          change newField current =
            if current ≤ knot then oldField current else newField current
          rw [if_neg (not_le_of_gt hcurrent)]
        exact isParallelAt_congr_of_eventuallyEq
          (I := I) (M := M) curve newField
            (partition.stitchedField hcurve initial (n + 1)) (time : ℝ)
            hglue hnew

omit [CompleteSpace E] in
@[simp] theorem stitchedField_source
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactParallelFramePartition
      (I := I) (M := M) curve first last)
    (hcurve : Continuous curve)
    (initial : TangentSpace I (curve (partition.point 0 : ℝ)))
    (n : ℕ) :
    partition.stitchedField hcurve initial n (partition.point 0 : ℝ) = initial := by
  induction n with
  | zero => simp [stitchedField, prefixTransport]
  | succ n inductionHypothesis =>
      have hle : (partition.point 0 : ℝ) ≤
          (partition.point (n + 1) : ℝ) :=
        partition.monotone (Nat.zero_le (n + 1))
      rw [stitchedField]
      change (if (partition.point 0 : ℝ) ≤ (partition.point (n + 1) : ℝ) then
          partition.stitchedField hcurve initial n (partition.point 0 : ℝ)
        else partition.segmentField hcurve initial (n + 1) (partition.point 0 : ℝ)) = initial
      rw [if_pos hle, inductionHypothesis]

omit [CompleteSpace E] in
theorem stitchedField_target
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactParallelFramePartition
      (I := I) (M := M) curve first last)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve (partition.point 0 : ℝ)))
    (n : ℕ) :
    partition.stitchedField hcurve initial n (partition.point (n + 1) : ℝ) =
      partition.prefixTransport hcurve (n + 1) initial := by
  rw [(partition.stitchedField_eventuallyEq_segmentField
    hcurve hfinrank hposition initial n).self_of_nhds]
  exact partition.segmentField_target hcurve initial n

omit [CompleteSpace E] in
theorem stitchedField_locallyParallel
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactParallelFramePartition
      (I := I) (M := M) curve first last)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve (partition.point 0 : ℝ)))
    (n : ℕ) (time : Icc first last)
    (htime : time ∈ Icc (partition.point 0) (partition.point (n + 1))) :
    ∀ᶠ nearby in 𝓝 (time : ℝ),
      IsParallelAt (I := I) (M := M) curve
        (partition.stitchedField hcurve initial n) nearby := by
  by_cases hleft : (time : ℝ) = (partition.point 0 : ℝ)
  · have heq := partition.stitchedField_eventuallyEq_firstSegmentField
      hcurve hfinrank hposition initial n
    have heqAt : partition.stitchedField hcurve initial n =ᶠ[𝓝 (time : ℝ)]
        partition.segmentField hcurve initial 0 := by
      rw [hleft]
      exact heq
    have hball : ∀ᶠ nearby in 𝓝 (time : ℝ),
        nearby ∈ Metric.ball (partition.center 0) (partition.frame 0).radius := by
      rw [hleft]
      exact Metric.isOpen_ball.mem_nhds (partition.segmentLeftMem 0)
    filter_upwards [heqAt.eventuallyEq_nhds, hball] with nearby hnearby hnearbyBall
    exact isParallelAt_congr_of_eventuallyEq
      (I := I) (M := M) curve (partition.segmentField hcurve initial 0)
        (partition.stitchedField hcurve initial n) nearby hnearby.symm
        (partition.segmentField_parallel_of_mem_ball
          hcurve hfinrank initial 0 hnearbyBall)
  · by_cases hright : (time : ℝ) = (partition.point (n + 1) : ℝ)
    · have heq := partition.stitchedField_eventuallyEq_segmentField
        hcurve hfinrank hposition initial n
      have heqAt : partition.stitchedField hcurve initial n =ᶠ[𝓝 (time : ℝ)]
          partition.segmentField hcurve initial n := by
        rw [hright]
        exact heq
      have hball : ∀ᶠ nearby in 𝓝 (time : ℝ),
          nearby ∈ Metric.ball (partition.center n) (partition.frame n).radius := by
        rw [hright]
        exact Metric.isOpen_ball.mem_nhds (partition.segmentRightMem n)
      filter_upwards [heqAt.eventuallyEq_nhds, hball] with nearby hnearby hnearbyBall
      exact isParallelAt_congr_of_eventuallyEq
        (I := I) (M := M) curve (partition.segmentField hcurve initial n)
          (partition.stitchedField hcurve initial n) nearby hnearby.symm
          (partition.segmentField_parallel_of_mem_ball
            hcurve hfinrank initial n hnearbyBall)
    · have hinterior : (time : ℝ) ∈ Ioo
          (partition.point 0 : ℝ) (partition.point (n + 1) : ℝ) := by
        exact ⟨lt_of_le_of_ne htime.1 (Ne.symm hleft),
          lt_of_le_of_ne htime.2 hright⟩
      filter_upwards [Ioo_mem_nhds hinterior.1 hinterior.2] with nearby hnearby
      let nearbyInInterval : Icc first last := ⟨nearby,
        le_trans (partition.point 0).property.1 hnearby.1.le,
        le_trans hnearby.2.le (partition.point (n + 1)).property.2⟩
      exact partition.stitchedField_parallel hcurve hfinrank hposition initial n
        nearbyInInterval ⟨hnearby.1.le, hnearby.2.le⟩

end CompactParallelFramePartition

omit [CompleteSpace E] in
theorem exists_locallyParallelFieldAlongOn_Icc
    (curve : ℝ → M) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve first)) :
    ∃ field : FieldAlong (I := I) curve,
      field first = initial ∧
        IsLocallyParallelAlongOn (I := I) (M := M) curve field (Icc first last) := by
  rcases eq_or_lt_of_le hfirstLast with hfirstLastEq | hfirstLastLt
  · subst last
    rcases exists_local_parallelFieldAlong
      (I := I) (M := M) curve first initial hcurve (hposition first) with
      ⟨field, hfieldInitial, hfieldParallel⟩
    refine ⟨field, hfieldInitial, fun time htime => ?_⟩
    have htimeEq : time = first := le_antisymm htime.2 htime.1
    subst time
    exact hfieldParallel
  · rcases exists_compactParallelFramePartition
      (I := I) (M := M) curve hfirstLast hcurve hposition with ⟨partition⟩
    obtain ⟨index, hindex⟩ := partition.stationary
    have hindexPos : 0 < index := by
      by_contra hnot
      have hindexZero : index = 0 := Nat.eq_zero_of_not_pos hnot
      have hpointLast : (partition.point 0 : ℝ) = last := by
        simpa [hindexZero] using hindex index le_rfl
      exact hfirstLastLt.ne (partition.point_zero.symm.trans hpointLast)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hindexPos)
    let initialAtPoint : TangentSpace I (curve (partition.point 0 : ℝ)) :=
      initial
    let field := partition.stitchedField hcurve initialAtPoint n
    refine ⟨field, ?_, fun time htime => ?_⟩
    · have happly : (field (partition.point 0 : ℝ) : E) = field first :=
        congrArg (fun time : ℝ => (field time : E)) partition.point_zero
      have hsourceValue : (field (partition.point 0 : ℝ) : E) =
          (initialAtPoint : E) :=
        partition.stitchedField_source hcurve initialAtPoint n
      have hinitialValue : (initialAtPoint : E) = (initial : E) := rfl
      change (field first : E) = initial
      exact happly.symm.trans (hsourceValue.trans hinitialValue)
    · let timeInInterval : Icc first last := ⟨time, htime⟩
      have hleft : partition.point 0 ≤ timeInInterval := by
        change (partition.point 0 : ℝ) ≤ time
        rw [partition.point_zero]
        exact htime.1
      have hpointLast : (partition.point (n + 1) : ℝ) = last :=
        hindex (n + 1) le_rfl
      have hright : timeInInterval ≤ partition.point (n + 1) := by
        change time ≤ (partition.point (n + 1) : ℝ)
        rw [hpointLast]
        exact htime.2
      exact partition.stitchedField_locallyParallel
        hcurve hfinrank hposition initialAtPoint n timeInInterval ⟨hleft, hright⟩

omit [CompleteSpace E] in
theorem exists_parallelFieldAlongOn_Icc
    (curve : ℝ → M) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve first)) :
    ∃ field : FieldAlong (I := I) curve,
      field first = initial ∧
        ∀ time ∈ Icc first last,
          IsParallelAt (I := I) (M := M) curve field time := by
  rcases exists_locallyParallelFieldAlongOn_Icc
    (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition initial with
    ⟨field, hfieldInitial, hfieldParallel⟩
  exact ⟨field, hfieldInitial, fun time htime =>
    (hfieldParallel time htime).self_of_nhds⟩

omit [CompleteSpace E] in
theorem locallyParallelFieldAlongOn_Icc_unique
    (curve : ℝ → M) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (firstField secondField : FieldAlong (I := I) curve)
    (hfirst : IsLocallyParallelAlongOn
      (I := I) (M := M) curve firstField (Icc first last))
    (hsecond : IsLocallyParallelAlongOn
      (I := I) (M := M) curve secondField (Icc first last))
    (hinitial : firstField first = secondField first) :
    ∀ time ∈ Icc first last, firstField time = secondField time := by
  let equalTimes : Set (Icc first last) :=
    {time | firstField time = secondField time}
  have hopen : IsOpen equalTimes := by
    rw [isOpen_iff_mem_nhds]
    intro time htime
    have heq : firstField =ᶠ[𝓝 (time : ℝ)] secondField :=
      local_parallelFieldAlong_unique
        (I := I) (M := M) (curve time) curve firstField secondField time
          hcurve (mem_extChartAt_source (curve time))
          (hposition time) (hfirst time time.property)
          (hsecond time time.property) htime
    exact heq.comp_tendsto continuous_subtype_val.continuousAt
  have hopenComplement : IsOpen equalTimesᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro time htime
    have hfieldNe : firstField time ≠ secondField time := by
      simpa only [equalTimes, mem_compl_iff, mem_setOf_eq] using htime
    have hfirstAt := (hfirst time time.property).self_of_nhds
    have hsecondAt := (hsecond time time.property).self_of_nhds
    have hfirstCoordinate : DifferentiableAt ℝ
        (fieldAlongCoordinate (I := I) (curve time) curve firstField) time :=
      (fieldAlongDifferentiableAt_iff_inChart
        (I := I) (curve time) curve firstField time hcurve
          (mem_extChartAt_source (curve time)) hfirstAt.1).mp hfirstAt.2.1
    have hsecondCoordinate : DifferentiableAt ℝ
        (fieldAlongCoordinate (I := I) (curve time) curve secondField) time :=
      (fieldAlongDifferentiableAt_iff_inChart
        (I := I) (curve time) curve secondField time hcurve
          (mem_extChartAt_source (curve time)) hsecondAt.1).mp hsecondAt.2.1
    have hcoordinateNe :
        fieldAlongCoordinate (I := I) (curve time) curve firstField time ≠
          fieldAlongCoordinate (I := I) (curve time) curve secondField time := by
      intro hcoordinate
      apply hfieldNe
      have hbase : curve time ∈
          (trivializationAt E (TangentSpace I) (curve time)).baseSet :=
        mem_baseSet_trivializationAt E (TangentSpace I) (curve time)
      calc
        firstField time = Submission.GeodesicODE.modelToTangent I (curve time)
            (curve time)
            (fieldAlongCoordinate (I := I) (curve time) curve firstField time) :=
          (modelToTangent_coordinate
            (I := I) (curve time) (curve time) hbase (firstField time)).symm
        _ = Submission.GeodesicODE.modelToTangent I (curve time)
            (curve time)
            (fieldAlongCoordinate (I := I) (curve time) curve secondField time) := by
          rw [hcoordinate]
        _ = secondField time :=
          modelToTangent_coordinate
            (I := I) (curve time) (curve time) hbase (secondField time)
    have hcoordinateNeNear : ∀ᶠ nearby in 𝓝 (time : ℝ),
        fieldAlongCoordinate (I := I) (curve time) curve firstField nearby ≠
          fieldAlongCoordinate (I := I) (curve time) curve secondField nearby :=
      (hfirstCoordinate.continuousAt.ne_iff_eventually_ne
        hsecondCoordinate.continuousAt).mp hcoordinateNe
    have hfieldNeNear : ∀ᶠ nearby in 𝓝 (time : ℝ),
        firstField nearby ≠ secondField nearby := by
      filter_upwards [hcoordinateNeNear] with nearby hnearby
      intro hfield
      apply hnearby
      unfold fieldAlongCoordinate
      rw [hfield]
    filter_upwards [continuous_subtype_val.continuousAt hfieldNeNear] with nearby hnearby
    exact hnearby
  letI : PreconnectedSpace (Icc first last) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have hequalTimes : equalTimes = Set.univ :=
    IsClopen.eq_univ
      ⟨by simpa using hopenComplement.isClosed_compl, hopen⟩
      ⟨⟨first, le_rfl, hfirstLast⟩, hinitial⟩
  intro time htime
  have hmem : (⟨time, htime⟩ : Icc first last) ∈ equalTimes := by
    rw [hequalTimes]
    exact Set.mem_univ _
  exact hmem

noncomputable def compactParallelField
    (curve : ℝ → M) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve first)) : FieldAlong (I := I) curve :=
  Classical.choose (exists_locallyParallelFieldAlongOn_Icc
    (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition initial)

omit [CompleteSpace E] in
@[simp] theorem compactParallelField_source
    (curve : ℝ → M) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve first)) :
    compactParallelField (I := I) (M := M) curve hfirstLast hcurve hfinrank
      hposition initial first = initial :=
  (Classical.choose_spec (exists_locallyParallelFieldAlongOn_Icc
    (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition initial)).1

omit [CompleteSpace E] in
theorem compactParallelField_locallyParallel
    (curve : ℝ → M) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve first)) :
    IsLocallyParallelAlongOn (I := I) (M := M) curve
      (compactParallelField (I := I) (M := M) curve hfirstLast hcurve hfinrank
        hposition initial) (Icc first last) :=
  (Classical.choose_spec (exists_locallyParallelFieldAlongOn_Icc
    (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition initial)).2

noncomputable def compactParallelTransportLinearMap
    (curve : ℝ → M) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    TangentSpace I (curve first) →ₗ[ℝ] TangentSpace I (curve last) where
  toFun initial := compactParallelField
    (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition initial last
  map_add' firstVector secondVector := by
    let firstField := compactParallelField
      (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition firstVector
    let secondField := compactParallelField
      (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition secondVector
    let sumField : FieldAlong (I := I) curve :=
      fun time => firstField time + secondField time
    have hsumParallel : IsLocallyParallelAlongOn
        (I := I) (M := M) curve sumField (Icc first last) := by
      intro time htime
      filter_upwards
          [compactParallelField_locallyParallel
            (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition
              firstVector time htime,
           compactParallelField_locallyParallel
            (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition
              secondVector time htime] with nearby hfirstNear hsecondNear
      exact isParallelAt_add
        (I := I) (M := M) curve firstField secondField nearby hcurve
          hfirstNear hsecondNear
    have hcanonicalParallel := compactParallelField_locallyParallel
      (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition
        (firstVector + secondVector)
    have hsource : compactParallelField
        (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition
          (firstVector + secondVector) first = sumField first := by
      simp [sumField, firstField, secondField]
    exact locallyParallelFieldAlongOn_Icc_unique
      (I := I) (M := M) curve hfirstLast hcurve hposition
        (compactParallelField
          (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition
            (firstVector + secondVector)) sumField hcanonicalParallel hsumParallel hsource
          last ⟨hfirstLast, le_rfl⟩
  map_smul' scalar initial := by
    let field := compactParallelField
      (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition initial
    let scaledField : FieldAlong (I := I) curve :=
      fun time => scalar • field time
    have hscaledParallel : IsLocallyParallelAlongOn
        (I := I) (M := M) curve scaledField (Icc first last) := by
      intro time htime
      filter_upwards
          [compactParallelField_locallyParallel
            (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition
              initial time htime] with nearby hfieldNear
      exact isParallelAt_const_smul
        (I := I) (M := M) curve field scalar nearby hcurve hfieldNear
    have hcanonicalParallel := compactParallelField_locallyParallel
      (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition
        (scalar • initial)
    have hsource : compactParallelField
        (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition
          (scalar • initial) first = scaledField first := by
      simp [scaledField, field]
    exact locallyParallelFieldAlongOn_Icc_unique
      (I := I) (M := M) curve hfirstLast hcurve hposition
        (compactParallelField
          (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition
            (scalar • initial)) scaledField hcanonicalParallel hscaledParallel hsource
          last ⟨hfirstLast, le_rfl⟩

omit [CompleteSpace E] in
theorem compactParallelTransportLinearMap_apply
    (curve : ℝ → M) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve first)) :
    compactParallelTransportLinearMap
      (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition initial =
        compactParallelField
          (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition initial last :=
  rfl

omit [CompleteSpace E] in
theorem compactParallelField_inner_constant
    (curve : ℝ → M) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (firstVector secondVector : TangentSpace I (curve first))
    (time : ℝ) (htime : time ∈ Icc first last) :
    inner ℝ
        (compactParallelField
          (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition
            firstVector time)
        (compactParallelField
          (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition
            secondVector time) = inner ℝ firstVector secondVector := by
  let firstField := compactParallelField
    (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition firstVector
  let secondField := compactParallelField
    (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition secondVector
  let pairing : ℝ → ℝ := fun current => inner ℝ (firstField current) (secondField current)
  have hparallelFirst := compactParallelField_locallyParallel
    (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition firstVector
  have hparallelSecond := compactParallelField_locallyParallel
    (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition secondVector
  have hpairingDifferentiable (current : ℝ) (hcurrent : current ∈ Icc first last) :
      DifferentiableAt ℝ pairing current := by
    have hfirstAt := (hparallelFirst current hcurrent).self_of_nhds
    have hsecondAt := (hparallelSecond current hcurrent).self_of_nhds
    have hfirstCoordinate := (fieldAlongDifferentiableAt_iff_inChart
      (I := I) (curve current) curve firstField current hcurve
        (mem_extChartAt_source (curve current)) hfirstAt.1).mp hfirstAt.2.1
    have hsecondCoordinate := (fieldAlongDifferentiableAt_iff_inChart
      (I := I) (curve current) curve secondField current hcurve
        (mem_extChartAt_source (curve current)) hsecondAt.1).mp hsecondAt.2.1
    exact fieldAlong_inner_differentiableAt
      (I := I) (M := M) curve firstField secondField current hcurve.continuousAt
        ((hposition current).differentiableAt (by norm_num))
        hfirstCoordinate hsecondCoordinate
  have hpairingContinuous : ContinuousOn pairing (Icc first last) := by
    intro current hcurrent
    exact (hpairingDifferentiable current hcurrent).continuousAt.continuousWithinAt
  have hpairingDerivative : ∀ current ∈ Ico first last,
      HasDerivWithinAt pairing 0 (Ici current) current := by
    intro current hcurrent
    have hcurrentIcc : current ∈ Icc first last := ⟨hcurrent.1, hcurrent.2.le⟩
    have hfirstAt := (hparallelFirst current hcurrentIcc).self_of_nhds
    have hsecondAt := (hparallelSecond current hcurrentIcc).self_of_nhds
    have hfirstCoordinate := (fieldAlongDifferentiableAt_iff_inChart
      (I := I) (curve current) curve firstField current hcurve
        (mem_extChartAt_source (curve current)) hfirstAt.1).mp hfirstAt.2.1
    have hsecondCoordinate := (fieldAlongDifferentiableAt_iff_inChart
      (I := I) (curve current) curve secondField current hcurve
        (mem_extChartAt_source (curve current)) hsecondAt.1).mp hsecondAt.2.1
    have hderivative := covariantDerivativeAlong_metric
      (I := I) (M := M) curve firstField secondField current hcurve.continuousAt
        ((hposition current).differentiableAt (by norm_num))
        hfirstCoordinate hsecondCoordinate
    have hzero : deriv pairing current = 0 := by
      rw [hfirstAt.2.2, hsecondAt.2.2] at hderivative
      simpa only [pairing, inner_zero_left, inner_zero_right, add_zero] using hderivative
    exact ((hpairingDifferentiable current hcurrentIcc).hasDerivAt.congr_deriv hzero).hasDerivWithinAt
  have hconstant := constant_of_has_deriv_right_zero
    hpairingContinuous hpairingDerivative time htime
  simpa only [pairing, firstField, secondField,
    compactParallelField_source] using hconstant

omit [CompleteSpace E] in
theorem compactParallelTransportLinearMap_inner
    (curve : ℝ → M) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (firstVector secondVector : TangentSpace I (curve first)) :
    inner ℝ
        (compactParallelTransportLinearMap
          (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition firstVector)
        (compactParallelTransportLinearMap
          (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition secondVector) =
      inner ℝ firstVector secondVector := by
  exact compactParallelField_inner_constant
    (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition
      firstVector secondVector last ⟨hfirstLast, le_rfl⟩

omit [CompleteSpace E] in
theorem compactParallelTransportLinearMap_injective
    (curve : ℝ → M) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    Function.Injective (compactParallelTransportLinearMap
      (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition) := by
  intro firstVector secondVector heq
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero
    (𝕜 := ℝ) (E := TangentSpace I (curve first))
      (x := firstVector - secondVector)).mp
  rw [← compactParallelTransportLinearMap_inner
    (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition]
  rw [map_sub, heq, sub_self, inner_zero_left]

noncomputable def compactParallelTransport
    (curve : ℝ → M) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    TangentSpace I (curve first) ≃ₗ[ℝ] TangentSpace I (curve last) := by
  let sourceBasis := tangentFinBasis (I := I) (curve first)
  let targetBasis := tangentFinBasis (I := I) (curve last)
  letI : FiniteDimensional ℝ (TangentSpace I (curve first)) :=
    sourceBasis.finiteDimensional_of_finite
  letI : FiniteDimensional ℝ (TangentSpace I (curve last)) :=
    targetBasis.finiteDimensional_of_finite
  exact LinearEquiv.ofInjectiveOfFinrankEq
    (compactParallelTransportLinearMap
      (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition)
    (compactParallelTransportLinearMap_injective
      (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition)
    (by
      rw [Module.finrank_eq_card_basis sourceBasis,
        Module.finrank_eq_card_basis targetBasis])

omit [CompleteSpace E] in
@[simp] theorem compactParallelTransport_apply
    (curve : ℝ → M) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve first)) :
    compactParallelTransport
      (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition initial =
        compactParallelField
          (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition initial last :=
  rfl

omit [CompleteSpace E] in
theorem compactParallelTransport_inner
    (curve : ℝ → M) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (firstVector secondVector : TangentSpace I (curve first)) :
    inner ℝ
        (compactParallelTransport
          (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition firstVector)
        (compactParallelTransport
          (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition secondVector) =
      inner ℝ firstVector secondVector :=
  compactParallelTransportLinearMap_inner
    (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition
      firstVector secondVector

noncomputable def compactParallelTransportIsometry
    (curve : ℝ → M) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    TangentSpace I (curve first) ≃ₗᵢ[ℝ] TangentSpace I (curve last) :=
  (compactParallelTransport
    (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition).isometryOfInner
      (compactParallelTransport_inner
        (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition)

omit [CompleteSpace E] in
@[simp] theorem compactParallelTransport_self
    (curve : ℝ → M) (time : ℝ)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ current, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve current) curve) current) :
    compactParallelTransport
      (I := I) (M := M) curve le_rfl hcurve hfinrank hposition =
        LinearEquiv.refl ℝ (TangentSpace I (curve time)) := by
  ext initial
  exact compactParallelField_source
    (I := I) (M := M) curve le_rfl hcurve hfinrank hposition initial

omit [CompleteSpace E] in
theorem compactParallelTransport_trans
    (curve : ℝ → M) {first middle last : ℝ}
    (hfirstMiddle : first ≤ middle) (hmiddleLast : middle ≤ last)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    (compactParallelTransport
      (I := I) (M := M) curve hfirstMiddle hcurve hfinrank hposition).trans
        (compactParallelTransport
          (I := I) (M := M) curve hmiddleLast hcurve hfinrank hposition) =
      compactParallelTransport
        (I := I) (M := M) curve (hfirstMiddle.trans hmiddleLast)
          hcurve hfinrank hposition := by
  let hfirstLast := hfirstMiddle.trans hmiddleLast
  ext initial
  let longField := compactParallelField
    (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition initial
  let firstField := compactParallelField
    (I := I) (M := M) curve hfirstMiddle hcurve hfinrank hposition initial
  have hlongParallel := compactParallelField_locallyParallel
    (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition initial
  have hfirstParallel := compactParallelField_locallyParallel
    (I := I) (M := M) curve hfirstMiddle hcurve hfinrank hposition initial
  have hlongFirstParallel : IsLocallyParallelAlongOn
      (I := I) (M := M) curve longField (Icc first middle) := by
    intro time htime
    exact hlongParallel time ⟨htime.1, htime.2.trans hmiddleLast⟩
  have hsourceFirst : longField first = firstField first := by
    simp [longField, firstField]
  have heqFirst := locallyParallelFieldAlongOn_Icc_unique
    (I := I) (M := M) curve hfirstMiddle hcurve hposition
      longField firstField hlongFirstParallel hfirstParallel hsourceFirst
  have hmiddle : longField middle =
      compactParallelTransport
        (I := I) (M := M) curve hfirstMiddle hcurve hfinrank hposition initial := by
    exact heqFirst middle ⟨hfirstMiddle, le_rfl⟩
  let secondField := compactParallelField
    (I := I) (M := M) curve hmiddleLast hcurve hfinrank hposition
      (compactParallelTransport
        (I := I) (M := M) curve hfirstMiddle hcurve hfinrank hposition initial)
  have hsecondParallel := compactParallelField_locallyParallel
    (I := I) (M := M) curve hmiddleLast hcurve hfinrank hposition
      (compactParallelTransport
        (I := I) (M := M) curve hfirstMiddle hcurve hfinrank hposition initial)
  have hlongSecondParallel : IsLocallyParallelAlongOn
      (I := I) (M := M) curve longField (Icc middle last) := by
    intro time htime
    exact hlongParallel time ⟨hfirstMiddle.trans htime.1, htime.2⟩
  have hsourceSecond : longField middle = secondField middle := by
    rw [hmiddle]
    exact (compactParallelField_source
      (I := I) (M := M) curve hmiddleLast hcurve hfinrank hposition
        (compactParallelTransport
          (I := I) (M := M) curve hfirstMiddle hcurve hfinrank hposition initial)).symm
  have heqSecond := locallyParallelFieldAlongOn_Icc_unique
    (I := I) (M := M) curve hmiddleLast hcurve hposition
      longField secondField hlongSecondParallel hsecondParallel hsourceSecond
  change secondField last = longField last
  exact (heqSecond last ⟨hmiddleLast, le_rfl⟩).symm

noncomputable def parallelTransport
    (curve : ℝ → M) (first last : ℝ)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    TangentSpace I (curve first) ≃ₗ[ℝ] TangentSpace I (curve last) :=
  if hfirstLast : first ≤ last then
    compactParallelTransport
      (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition
  else
    (compactParallelTransport
      (I := I) (M := M) curve (le_of_not_ge hfirstLast) hcurve hfinrank hposition).symm

omit [CompleteSpace E] in
theorem parallelTransport_of_le
    (curve : ℝ → M) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    parallelTransport
      (I := I) (M := M) curve first last hcurve hfinrank hposition =
        compactParallelTransport
          (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition := by
  simp only [parallelTransport, dif_pos hfirstLast]

omit [CompleteSpace E] in
theorem parallelTransport_of_ge
    (curve : ℝ → M) {first last : ℝ} (hlastFirst : last ≤ first)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    parallelTransport
      (I := I) (M := M) curve first last hcurve hfinrank hposition =
        (compactParallelTransport
          (I := I) (M := M) curve hlastFirst hcurve hfinrank hposition).symm := by
  by_cases hfirstLast : first ≤ last
  · have heq : first = last := le_antisymm hfirstLast hlastFirst
    subst last
    rw [parallelTransport_of_le
      (I := I) (M := M) curve le_rfl hcurve hfinrank hposition]
    rw [compactParallelTransport_self]
    ext initial
    rfl
  · simp only [parallelTransport, dif_neg hfirstLast]

omit [CompleteSpace E] in
@[simp] theorem parallelTransport_self
    (curve : ℝ → M) (time : ℝ)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ current, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve current) curve) current) :
    parallelTransport
      (I := I) (M := M) curve time time hcurve hfinrank hposition =
        LinearEquiv.refl ℝ (TangentSpace I (curve time)) := by
  rw [parallelTransport_of_le
    (I := I) (M := M) curve le_rfl hcurve hfinrank hposition]
  exact compactParallelTransport_self
    (I := I) (M := M) curve time hcurve hfinrank hposition

omit [CompleteSpace E] in
theorem parallelTransport_symm
    (curve : ℝ → M) (first last : ℝ)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    (parallelTransport
      (I := I) (M := M) curve first last hcurve hfinrank hposition).symm =
        parallelTransport
          (I := I) (M := M) curve last first hcurve hfinrank hposition := by
  rcases le_total first last with hfirstLast | hlastFirst
  · by_cases hlastFirst : last ≤ first
    · have heq : first = last := le_antisymm hfirstLast hlastFirst
      subst last
      rw [parallelTransport_self]
      ext initial
      rfl
    · rw [parallelTransport_of_le
        (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition]
      rw [parallelTransport_of_ge
        (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition]
  · by_cases hfirstLast : first ≤ last
    · have heq : first = last := le_antisymm hfirstLast hlastFirst
      subst last
      rw [parallelTransport_self]
      ext initial
      rfl
    · rw [parallelTransport_of_ge
        (I := I) (M := M) curve hlastFirst hcurve hfinrank hposition]
      rw [parallelTransport_of_le
        (I := I) (M := M) curve hlastFirst hcurve hfinrank hposition]
      exact LinearEquiv.symm_symm _

omit [CompleteSpace E] in
theorem parallelTransport_inner
    (curve : ℝ → M) (first last : ℝ)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (firstVector secondVector : TangentSpace I (curve first)) :
    inner ℝ
        (parallelTransport
          (I := I) (M := M) curve first last hcurve hfinrank hposition firstVector)
        (parallelTransport
          (I := I) (M := M) curve first last hcurve hfinrank hposition secondVector) =
      inner ℝ firstVector secondVector := by
  rcases le_total first last with hfirstLast | hlastFirst
  · rw [parallelTransport_of_le
      (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition]
    exact compactParallelTransport_inner
      (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition
        firstVector secondVector
  · rw [parallelTransport_of_ge
      (I := I) (M := M) curve hlastFirst hcurve hfinrank hposition]
    symm
    simpa using compactParallelTransport_inner
      (I := I) (M := M) curve hlastFirst hcurve hfinrank hposition
        ((compactParallelTransport
          (I := I) (M := M) curve hlastFirst hcurve hfinrank hposition).symm firstVector)
        ((compactParallelTransport
          (I := I) (M := M) curve hlastFirst hcurve hfinrank hposition).symm secondVector)

noncomputable def parallelTransportIsometry
    (curve : ℝ → M) (first last : ℝ)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    TangentSpace I (curve first) ≃ₗᵢ[ℝ] TangentSpace I (curve last) :=
  (parallelTransport
    (I := I) (M := M) curve first last hcurve hfinrank hposition).isometryOfInner
      (parallelTransport_inner
        (I := I) (M := M) curve first last hcurve hfinrank hposition)

omit [CompleteSpace E] in
theorem isParallelAt_hasDerivAt_fieldAlongCoordinate
    (p : M) (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ)
    (hcurve : Continuous curve)
    (hsource : curve time ∈ (extChartAt I p).source)
    (hposition : DifferentiableAt ℝ (curveCoordinate (I := I) p curve) time)
    (hparallel : IsParallelAt (I := I) (M := M) curve field time) :
    HasDerivAt (fieldAlongCoordinate (I := I) p curve field)
      (-Submission.GeodesicODE.christoffel I M p
        (curveCoordinate (I := I) p curve time)
        (deriv (curveCoordinate (I := I) p curve) time)
        (fieldAlongCoordinate (I := I) p curve field time)) time := by
  let fieldCoordinate := fieldAlongCoordinate (I := I) p curve field
  have hfield : DifferentiableAt ℝ fieldCoordinate time :=
    (fieldAlongDifferentiableAt_iff_inChart
      (I := I) p curve field time hcurve hsource hparallel.1).mp hparallel.2.1
  have hcoordinate := fieldAlongCoordinate_covariantDerivativeAlong
    (I := I) (M := M) p curve field time hcurve hsource hposition hfield
  have hzero : fieldAlongCoordinate (I := I) p curve
      (fun current => covariantDerivativeAlong
        (I := I) (M := M) curve field current) time = 0 := by
    unfold fieldAlongCoordinate
    change ((trivializationAt E (TangentSpace I) p)
      ⟨curve time, covariantDerivativeAlong (I := I) (M := M) curve field time⟩).2 = 0
    rw [hparallel.2.2]
    exact map_zero ((trivializationAt E (TangentSpace I) p).linearEquivAt ℝ
      (curve time) (by simpa [extChartAt_source] using hsource))
  rw [hzero] at hcoordinate
  apply hfield.hasDerivAt.congr_deriv
  unfold covariantCoordinateDerivative at hcoordinate
  change 0 = deriv fieldCoordinate time +
    Submission.GeodesicODE.christoffel I M p
      (curveCoordinate (I := I) p curve time)
      (deriv (curveCoordinate (I := I) p curve) time)
      (fieldCoordinate time) at hcoordinate
  change deriv fieldCoordinate time =
    -Submission.GeodesicODE.christoffel I M p
      (curveCoordinate (I := I) p curve time)
      (deriv (curveCoordinate (I := I) p curve) time)
      (fieldCoordinate time)
  calc
    deriv fieldCoordinate time =
        (deriv fieldCoordinate time + Submission.GeodesicODE.christoffel I M p
          (curveCoordinate (I := I) p curve time)
          (deriv (curveCoordinate (I := I) p curve) time)
          (fieldCoordinate time)) -
            Submission.GeodesicODE.christoffel I M p
              (curveCoordinate (I := I) p curve time)
              (deriv (curveCoordinate (I := I) p curve) time)
              (fieldCoordinate time) := by abel
    _ = 0 - Submission.GeodesicODE.christoffel I M p
        (curveCoordinate (I := I) p curve time)
        (deriv (curveCoordinate (I := I) p curve) time)
        (fieldCoordinate time) := by rw [← hcoordinate]
    _ = -Submission.GeodesicODE.christoffel I M p
        (curveCoordinate (I := I) p curve time)
        (deriv (curveCoordinate (I := I) p curve) time)
        (fieldCoordinate time) := by abel

omit [CompleteSpace E] in
theorem locallyParallelFieldAlong_coordinate_contDiffAt
    (p : M) (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ)
    (hcurve : Continuous curve)
    (hposition : ContDiffAt ℝ 2 (curveCoordinate (I := I) p curve) time)
    (hsource : curve time ∈ (extChartAt I p).source)
    (hparallel : ∀ᶠ nearby in 𝓝 time,
      IsParallelAt (I := I) (M := M) curve field nearby) :
    ContDiffAt ℝ 1 (fieldAlongCoordinate (I := I) p curve field) time := by
  let position := curveCoordinate (I := I) p curve
  let velocity := deriv position
  let fieldCoordinate := fieldAlongCoordinate (I := I) p curve field
  let rightHandSide : ℝ → E := fun current =>
    -Submission.GeodesicODE.christoffel I M p
      (position current) (velocity current) (fieldCoordinate current)
  let derivative : ℝ → ℝ →L[ℝ] E := fun current =>
    ContinuousLinearMap.toSpanSingleton ℝ (rightHandSide current)
  have hsourceNear : ∀ᶠ current in 𝓝 time,
      curve current ∈ (extChartAt I p).source :=
    hcurve.continuousAt ((isOpen_extChartAt_source p).mem_nhds hsource)
  have hpositionNear : ∀ᶠ current in 𝓝 time,
      ContDiffAt ℝ 2 position current := hposition.eventually (by norm_num)
  let domain : Set ℝ := {current |
    IsParallelAt (I := I) (M := M) curve field current ∧
      curve current ∈ (extChartAt I p).source ∧
        ContDiffAt ℝ 2 position current}
  have hdomain : domain ∈ 𝓝 time := by
    exact hparallel.and (hsourceNear.and hpositionNear)
  apply contDiffAt_one_iff.mpr
  refine ⟨derivative, domain, hdomain, ?_, ?_⟩
  · intro current hcurrent
    have hfieldDifferentiable : DifferentiableAt ℝ fieldCoordinate current :=
      (fieldAlongDifferentiableAt_iff_inChart
        (I := I) p curve field current hcurve hcurrent.2.1 hcurrent.1.1).mp
          hcurrent.1.2.1
    have hpositionTarget : position current ∈ (extChartAt I p).target :=
      (extChartAt I p).map_source hcurrent.2.1
    have hvelocity : ContDiffAt ℝ 1 velocity current := by
      have hderivative :=
        (hcurrent.2.2.fderiv_right (m := 1) (by norm_num)).clm_apply
          (contDiffAt_const (c := (1 : ℝ)))
      change ContDiffAt ℝ 1 (fun nearby => fderiv ℝ position nearby 1) current
      simpa only [position] using hderivative
    have hchristoffel : ContDiffAt ℝ 1
        (Submission.GeodesicODE.christoffel I M p) (position current) :=
      ((Submission.GeodesicODE.christoffel_contDiffOn I M p)
        (position current) hpositionTarget).contDiffAt
          ((isOpen_extChartAt_target p).mem_nhds hpositionTarget)
    have hcoefficient :=
      (hchristoffel.comp current
        (hcurrent.2.2.of_le (by norm_num))).clm_apply hvelocity
    have hrightHandSide : ContinuousAt rightHandSide current := by
      exact (hcoefficient.continuousAt.clm_apply
        hfieldDifferentiable.continuousAt).neg
    exact ((ContinuousLinearMap.toSpanSingletonCLE
      (𝕜 := ℝ) (E := E)).continuousAt.comp
        hrightHandSide).continuousWithinAt
  · intro current hcurrent
    exact (isParallelAt_hasDerivAt_fieldAlongCoordinate
      (I := I) (M := M) p curve field current hcurve hcurrent.2.1
        (hcurrent.2.2.differentiableAt (by norm_num)) hcurrent.1).hasFDerivAt

omit [CompleteSpace E] in
theorem compactParallelField_coordinate_contDiffAt
    (curve : ℝ → M) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve first))
    (time : ℝ) (htime : time ∈ Icc first last) :
    ContDiffAt ℝ 1
      (fieldAlongCoordinate (I := I) (curve time) curve
        (compactParallelField
          (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition initial)) time := by
  exact locallyParallelFieldAlong_coordinate_contDiffAt
    (I := I) (M := M) (curve time) curve
      (compactParallelField
        (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition initial)
      time hcurve (hposition time) (mem_extChartAt_source (curve time))
      (compactParallelField_locallyParallel
        (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition initial
          time htime)

omit [CompleteSpace E] in
theorem parallelTransport_eq_commonLower
    (curve : ℝ → M) {lower first last : ℝ}
    (hlowerFirst : lower ≤ first) (hlowerLast : lower ≤ last)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    parallelTransport
      (I := I) (M := M) curve first last hcurve hfinrank hposition =
        (compactParallelTransport
          (I := I) (M := M) curve hlowerFirst hcurve hfinrank hposition).symm.trans
            (compactParallelTransport
              (I := I) (M := M) curve hlowerLast hcurve hfinrank hposition) := by
  rcases le_total first last with hfirstLast | hlastFirst
  · rw [parallelTransport_of_le
      (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition]
    have hcompose := compactParallelTransport_trans
      (I := I) (M := M) curve hlowerFirst hfirstLast hcurve hfinrank hposition
    ext initial
    change compactParallelTransport
        (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition initial =
      compactParallelTransport
        (I := I) (M := M) curve hlowerLast hcurve hfinrank hposition
          ((compactParallelTransport
            (I := I) (M := M) curve hlowerFirst hcurve hfinrank hposition).symm initial)
    calc
      compactParallelTransport
          (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition initial =
        compactParallelTransport
          (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition
            (compactParallelTransport
              (I := I) (M := M) curve hlowerFirst hcurve hfinrank hposition
                ((compactParallelTransport
                  (I := I) (M := M) curve hlowerFirst hcurve hfinrank hposition).symm
                    initial)) := by rw [LinearEquiv.apply_symm_apply]
      _ = compactParallelTransport
          (I := I) (M := M) curve hlowerLast hcurve hfinrank hposition
            ((compactParallelTransport
              (I := I) (M := M) curve hlowerFirst hcurve hfinrank hposition).symm
                initial) := by
        exact LinearEquiv.congr_fun hcompose
          ((compactParallelTransport
            (I := I) (M := M) curve hlowerFirst hcurve hfinrank hposition).symm
              initial)
  · rw [parallelTransport_of_ge
      (I := I) (M := M) curve hlastFirst hcurve hfinrank hposition]
    have hcompose := compactParallelTransport_trans
      (I := I) (M := M) curve hlowerLast hlastFirst hcurve hfinrank hposition
    ext initial
    apply (compactParallelTransport
      (I := I) (M := M) curve hlastFirst hcurve hfinrank hposition).injective
    rw [LinearEquiv.apply_symm_apply]
    change initial = compactParallelTransport
      (I := I) (M := M) curve hlastFirst hcurve hfinrank hposition
        (compactParallelTransport
          (I := I) (M := M) curve hlowerLast hcurve hfinrank hposition
            ((compactParallelTransport
              (I := I) (M := M) curve hlowerFirst hcurve hfinrank hposition).symm
                initial))
    have happly := LinearEquiv.congr_fun hcompose
      ((compactParallelTransport
        (I := I) (M := M) curve hlowerFirst hcurve hfinrank hposition).symm initial)
    simpa only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using happly.symm

omit [CompleteSpace E] in
theorem parallelTransport_trans
    (curve : ℝ → M) (first middle last : ℝ)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    (parallelTransport
      (I := I) (M := M) curve first middle hcurve hfinrank hposition).trans
        (parallelTransport
          (I := I) (M := M) curve middle last hcurve hfinrank hposition) =
      parallelTransport
        (I := I) (M := M) curve first last hcurve hfinrank hposition := by
  let lower := min first (min middle last)
  have hlowerFirst : lower ≤ first := min_le_left _ _
  have hlowerMiddle : lower ≤ middle :=
    (min_le_right first (min middle last)).trans (min_le_left middle last)
  have hlowerLast : lower ≤ last :=
    (min_le_right first (min middle last)).trans (min_le_right middle last)
  rw [parallelTransport_eq_commonLower
      (I := I) (M := M) curve hlowerFirst hlowerMiddle hcurve hfinrank hposition,
    parallelTransport_eq_commonLower
      (I := I) (M := M) curve hlowerMiddle hlowerLast hcurve hfinrank hposition,
    parallelTransport_eq_commonLower
      (I := I) (M := M) curve hlowerFirst hlowerLast hcurve hfinrank hposition]
  ext initial
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

omit [CompleteSpace E] in
theorem compactParallelField_eq_transport
    (curve : ℝ → M) {first time last : ℝ}
    (hfirstTime : first ≤ time) (htimeLast : time ≤ last)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ current, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve current) curve) current)
    (initial : TangentSpace I (curve first)) :
    compactParallelField
        (I := I) (M := M) curve (hfirstTime.trans htimeLast)
          hcurve hfinrank hposition initial time =
      compactParallelTransport
        (I := I) (M := M) curve hfirstTime hcurve hfinrank hposition initial := by
  let longField := compactParallelField
    (I := I) (M := M) curve (hfirstTime.trans htimeLast)
      hcurve hfinrank hposition initial
  let shortField := compactParallelField
    (I := I) (M := M) curve hfirstTime hcurve hfinrank hposition initial
  have hlongParallel : IsLocallyParallelAlongOn
      (I := I) (M := M) curve longField (Icc first time) := by
    intro current hcurrent
    exact compactParallelField_locallyParallel
      (I := I) (M := M) curve (hfirstTime.trans htimeLast)
        hcurve hfinrank hposition initial current
          ⟨hcurrent.1, hcurrent.2.trans htimeLast⟩
  have hshortParallel := compactParallelField_locallyParallel
    (I := I) (M := M) curve hfirstTime hcurve hfinrank hposition initial
  have hsource : longField first = shortField first := by
    simp [longField, shortField]
  exact locallyParallelFieldAlongOn_Icc_unique
    (I := I) (M := M) curve hfirstTime hcurve hposition
      longField shortField hlongParallel hshortParallel hsource
        time ⟨hfirstTime, le_rfl⟩

noncomputable def parallelTransportField
    (curve : ℝ → M) (source : ℝ)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve source)) : FieldAlong (I := I) curve :=
  fun time => parallelTransport
    (I := I) (M := M) curve source time hcurve hfinrank hposition initial

omit [CompleteSpace E] in
@[simp] theorem parallelTransportField_source
    (curve : ℝ → M) (source : ℝ)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve source)) :
    parallelTransportField
      (I := I) (M := M) curve source hcurve hfinrank hposition initial source = initial := by
  rw [parallelTransportField, parallelTransport_self]
  rfl

omit [CompleteSpace E] in
theorem parallelTransportField_locallyParallel
    (curve : ℝ → M) (source : ℝ)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve source)) (time : ℝ) :
    ∀ᶠ nearby in 𝓝 time,
      IsParallelAt (I := I) (M := M) curve
        (parallelTransportField
          (I := I) (M := M) curve source hcurve hfinrank hposition initial) nearby := by
  let lower := min source time - 1
  let upper := max source time + 1
  have hlowerSource : lower ≤ source := by
    dsimp only [lower]
    linarith [min_le_left source time]
  have hlowerTime : lower < time := by
    dsimp only [lower]
    linarith [min_le_right source time]
  have hsourceUpper : source ≤ upper := by
    dsimp only [upper]
    linarith [le_max_left source time]
  have htimeUpper : time < upper := by
    dsimp only [upper]
    linarith [le_max_right source time]
  let lowerToSource := compactParallelTransport
    (I := I) (M := M) curve hlowerSource hcurve hfinrank hposition
  let seed : TangentSpace I (curve lower) := lowerToSource.symm initial
  let fixedField := compactParallelField
    (I := I) (M := M) curve (hlowerSource.trans hsourceUpper)
      hcurve hfinrank hposition seed
  have hfieldEq : parallelTransportField
      (I := I) (M := M) curve source hcurve hfinrank hposition initial =ᶠ[𝓝 time]
        fixedField := by
    filter_upwards [Ioo_mem_nhds hlowerTime htimeUpper] with nearby hnearby
    have hlowerNearby : lower ≤ nearby := hnearby.1.le
    have hnearbyUpper : nearby ≤ upper := hnearby.2.le
    rw [parallelTransportField,
      parallelTransport_eq_commonLower
        (I := I) (M := M) curve hlowerSource hlowerNearby
          hcurve hfinrank hposition]
    change compactParallelTransport
        (I := I) (M := M) curve hlowerNearby hcurve hfinrank hposition seed =
      fixedField nearby
    exact (compactParallelField_eq_transport
      (I := I) (M := M) curve hlowerNearby hnearbyUpper
        hcurve hfinrank hposition seed).symm
  have hfixedParallel : ∀ᶠ nearby in 𝓝 time,
      IsParallelAt (I := I) (M := M) curve fixedField nearby :=
    compactParallelField_locallyParallel
      (I := I) (M := M) curve (hlowerSource.trans hsourceUpper)
        hcurve hfinrank hposition seed time ⟨hlowerTime.le, htimeUpper.le⟩
  filter_upwards [hfieldEq.eventuallyEq_nhds, hfixedParallel] with nearby heq hparallel
  exact isParallelAt_congr_of_eventuallyEq
    (I := I) (M := M) curve fixedField
      (parallelTransportField
        (I := I) (M := M) curve source hcurve hfinrank hposition initial)
      nearby heq.symm hparallel

omit [CompleteSpace E] in
theorem parallelTransportField_isParallelAlong
    (curve : ℝ → M) (source : ℝ)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve source)) :
    IsParallelAlong (I := I) (M := M) curve
      (parallelTransportField
        (I := I) (M := M) curve source hcurve hfinrank hposition initial) := by
  rw [isParallelAlong_iff]
  intro time
  exact (parallelTransportField_locallyParallel
    (I := I) (M := M) curve source hcurve hfinrank hposition initial time).self_of_nhds

omit [CompleteSpace E] in
theorem parallelTransportField_coordinate_contDiffAt
    (curve : ℝ → M) (source : ℝ)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve source)) (time : ℝ) :
    ContDiffAt ℝ 1
      (fieldAlongCoordinate (I := I) (curve time) curve
        (parallelTransportField
          (I := I) (M := M) curve source hcurve hfinrank hposition initial)) time := by
  exact locallyParallelFieldAlong_coordinate_contDiffAt
    (I := I) (M := M) (curve time) curve
      (parallelTransportField
        (I := I) (M := M) curve source hcurve hfinrank hposition initial)
      time hcurve (hposition time) (mem_extChartAt_source (curve time))
      (parallelTransportField_locallyParallel
        (I := I) (M := M) curve source hcurve hfinrank hposition initial time)

omit [CompleteSpace E] in
theorem parallelTransport_joint_coordinate_contDiffAt
    (curve : ℝ → M) (source : ℝ)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (time : ℝ) (initial : TangentSpace I (curve source)) :
    ContDiffAt ℝ 1
      (fun input : ℝ × TangentSpace I (curve source) =>
        fieldAlongCoordinate (I := I) (curve time) curve
          (parallelTransportField
            (I := I) (M := M) curve source hcurve hfinrank hposition input.2)
          input.1) (time, initial) := by
  let basis := tangentFinBasis (I := I) (curve source)
  letI : FiniteDimensional ℝ (TangentSpace I (curve source)) :=
    basis.finiteDimensional_of_finite
  let coordinateField (index : Fin (Module.finrank ℝ E)) : ℝ → E :=
    fieldAlongCoordinate (I := I) (curve time) curve
      (parallelTransportField
        (I := I) (M := M) curve source hcurve hfinrank hposition (basis index))
  let expansion : ℝ × TangentSpace I (curve source) → E := fun input =>
    ∑ index, basis.equivFun input.2 index • coordinateField index input.1
  have hexpansion : ContDiffAt ℝ 1 expansion (time, initial) := by
    apply ContDiffAt.sum
    intro index _
    let coordinate : TangentSpace I (curve source) →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap (𝕜 := ℝ) (basis.coord index)
    have hcoefficient : ContDiffAt ℝ 1
        (fun input : ℝ × TangentSpace I (curve source) =>
          basis.equivFun input.2 index) (time, initial) := by
      have hcoordinate : ContDiffAt ℝ 1 coordinate initial := coordinate.contDiff.contDiffAt
      have hcomp := hcoordinate.comp (time, initial) (contDiffAt_snd (n := 1))
      apply hcomp.congr_of_eventuallyEq
      exact Filter.Eventually.of_forall fun input => by
        change basis.equivFun input.2 index = coordinate input.2
        rw [show (coordinate : TangentSpace I (curve source) → ℝ) =
            basis.coord index by
          funext value
          change (LinearMap.toContinuousLinearMap (basis.coord index)) value =
            (basis.coord index) value
          exact congrFun (LinearMap.coe_toContinuousLinearMap' (basis.coord index)) value]
        rfl
    have hfield : ContDiffAt ℝ 1
        (fun input : ℝ × TangentSpace I (curve source) =>
          coordinateField index input.1) (time, initial) := by
      have hcoordinateField : ContDiffAt ℝ 1 (coordinateField index) time := by
        simpa only [coordinateField] using
          (parallelTransportField_coordinate_contDiffAt
            (I := I) (M := M) curve source hcurve hfinrank hposition
              (basis index) time)
      apply (hcoordinateField.comp
        (time, initial) (contDiffAt_fst (n := 1))).congr_of_eventuallyEq
      exact Filter.Eventually.of_forall fun _ => rfl
    apply (hcoefficient.smul hfield).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun _ => rfl
  apply hexpansion.congr_of_eventuallyEq
  have hbase : curve time ∈
      (trivializationAt E (TangentSpace I) (curve time)).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) (curve time)
  have hbaseNear : ∀ᶠ current in 𝓝 time,
      curve current ∈ (trivializationAt E (TangentSpace I) (curve time)).baseSet :=
    hcurve.continuousAt
      ((trivializationAt E (TangentSpace I) (curve time)).open_baseSet.mem_nhds hbase)
  have hbasePair : ∀ᶠ input in 𝓝 (time, initial),
      curve input.1 ∈
        (trivializationAt E (TangentSpace I) (curve time)).baseSet :=
    (continuousAt_fst (p := (time, initial))).eventually hbaseNear
  filter_upwards [hbasePair] with input hinput
  change ((trivializationAt E (TangentSpace I) (curve time))
      ⟨curve input.1,
        parallelTransport
          (I := I) (M := M) curve source input.1 hcurve hfinrank hposition input.2⟩).2 =
    ∑ index, basis.equivFun input.2 index •
      ((trivializationAt E (TangentSpace I) (curve time))
        ⟨curve input.1,
          parallelTransport
            (I := I) (M := M) curve source input.1 hcurve hfinrank hposition
              (basis index)⟩).2
  let coordinate := (trivializationAt E (TangentSpace I) (curve time)).linearEquivAt ℝ
    (curve input.1) hinput
  let transport := parallelTransport
    (I := I) (M := M) curve source input.1 hcurve hfinrank hposition
  change coordinate (transport input.2) =
    ∑ index, basis.equivFun input.2 index • coordinate (transport (basis index))
  have htransportExpansion : transport input.2 =
      ∑ index, basis.equivFun input.2 index • transport (basis index) := by
    calc
      transport input.2 = transport
          (∑ index, basis.equivFun input.2 index • basis index) := by
        rw [basis.sum_equivFun]
      _ = _ := by rw [map_sum]; simp_rw [map_smul]
  rw [htransportExpansion, map_sum]
  apply Finset.sum_congr rfl
  intro index _
  rw [map_smul]

omit [CompleteSpace E] in
theorem exists_parallelFieldAlong
    (curve : ℝ → M) (source : ℝ)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve source)) :
    ∃ field : FieldAlong (I := I) curve,
      field source = initial ∧
        IsParallelAlong (I := I) (M := M) curve field :=
  ⟨parallelTransportField
      (I := I) (M := M) curve source hcurve hfinrank hposition initial,
    parallelTransportField_source
      (I := I) (M := M) curve source hcurve hfinrank hposition initial,
    parallelTransportField_isParallelAlong
      (I := I) (M := M) curve source hcurve hfinrank hposition initial⟩

omit [CompleteSpace E] [I.Boundaryless] in
theorem isParallelAlong_isLocallyParallelAlongOn
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) (times : Set ℝ)
    (hfield : IsParallelAlong (I := I) (M := M) curve field) :
    IsLocallyParallelAlongOn (I := I) (M := M) curve field times := by
  intro time _
  exact Filter.Eventually.of_forall fun nearby => hfield nearby (Set.mem_univ nearby)

omit [CompleteSpace E] in
theorem locallyParallelField_endpoint_eq_compactParallelTransport
    (curve : ℝ → M) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (field : FieldAlong (I := I) curve)
    (hfield : IsLocallyParallelAlongOn
      (I := I) (M := M) curve field (Icc first last)) :
    field last = compactParallelTransport
      (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition (field first) := by
  let canonicalField := compactParallelField
    (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition (field first)
  have hcanonicalParallel := compactParallelField_locallyParallel
    (I := I) (M := M) curve hfirstLast hcurve hfinrank hposition (field first)
  have hsource : field first = canonicalField first := by
    simp [canonicalField]
  exact locallyParallelFieldAlongOn_Icc_unique
    (I := I) (M := M) curve hfirstLast hcurve hposition
      field canonicalField hfield hcanonicalParallel hsource
        last ⟨hfirstLast, le_rfl⟩

omit [CompleteSpace E] in
theorem parallelFieldAlong_unique
    (curve : ℝ → M) (source : ℝ)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (firstField secondField : FieldAlong (I := I) curve)
    (hfirst : IsParallelAlong (I := I) (M := M) curve firstField)
    (hsecond : IsParallelAlong (I := I) (M := M) curve secondField)
    (hinitial : firstField source = secondField source) :
    firstField = secondField := by
  funext time
  rcases le_total source time with hsourceTime | htimeSource
  · exact locallyParallelFieldAlongOn_Icc_unique
      (I := I) (M := M) curve hsourceTime hcurve hposition
        firstField secondField
        (isParallelAlong_isLocallyParallelAlongOn
          (I := I) (M := M) curve firstField (Icc source time) hfirst)
        (isParallelAlong_isLocallyParallelAlongOn
          (I := I) (M := M) curve secondField (Icc source time) hsecond)
        hinitial time ⟨hsourceTime, le_rfl⟩
  · let transport := compactParallelTransport
      (I := I) (M := M) curve htimeSource hcurve hfinrank hposition
    apply transport.injective
    rw [← locallyParallelField_endpoint_eq_compactParallelTransport
      (I := I) (M := M) curve htimeSource hcurve hfinrank hposition
        firstField
        (isParallelAlong_isLocallyParallelAlongOn
          (I := I) (M := M) curve firstField (Icc time source) hfirst)]
    rw [← locallyParallelField_endpoint_eq_compactParallelTransport
      (I := I) (M := M) curve htimeSource hcurve hfinrank hposition
        secondField
        (isParallelAlong_isLocallyParallelAlongOn
          (I := I) (M := M) curve secondField (Icc time source) hsecond)]
    exact hinitial

omit [CompleteSpace E] in
theorem exists_compactIntervalLinearIsometry
    (curve : ℝ → M) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    ∃ transport : TangentSpace I (curve first) ≃ₗ[ℝ]
        TangentSpace I (curve last),
      ∀ firstVector secondVector,
        inner ℝ (transport firstVector) (transport secondVector) =
          inner ℝ firstVector secondVector := by
  rcases exists_compactParallelFramePartition
    (I := I) (M := M) curve hfirstLast hcurve hposition with ⟨partition⟩
  obtain ⟨index, hindex⟩ := partition.stationary
  let sourceEq : curve first = curve (partition.point 0 : ℝ) :=
    congrArg curve partition.point_zero.symm
  let targetEq : curve (partition.point index : ℝ) = curve last :=
    congrArg curve (hindex index le_rfl)
  let transport := (tangentLinearEquivOfEq (I := I) sourceEq).trans
    ((partition.prefixTransport hcurve index).trans
      (tangentLinearEquivOfEq (I := I) targetEq))
  refine ⟨transport, fun firstVector secondVector => ?_⟩
  simp only [transport, LinearEquiv.trans_apply]
  rw [tangentLinearEquivOfEq_inner,
    partition.prefixTransport_inner hcurve index,
    tangentLinearEquivOfEq_inner]

omit [CompleteSpace E] in
theorem exists_intervalLinearIsometry
    (curve : ℝ → M) (first last : ℝ)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    ∃ transport : TangentSpace I (curve first) ≃ₗ[ℝ]
        TangentSpace I (curve last),
      ∀ firstVector secondVector,
        inner ℝ (transport firstVector) (transport secondVector) =
          inner ℝ firstVector secondVector := by
  rcases le_total first last with hfirstLast | hlastFirst
  · exact exists_compactIntervalLinearIsometry
      (I := I) (M := M) curve hfirstLast hcurve hposition
  · obtain ⟨transport, htransport⟩ := exists_compactIntervalLinearIsometry
      (I := I) (M := M) curve hlastFirst hcurve hposition
    refine ⟨transport.symm, fun firstVector secondVector => ?_⟩
    symm
    simpa using htransport (transport.symm firstVector) (transport.symm secondVector)

end Submission.SphereTheorem
