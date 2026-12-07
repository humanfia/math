import Submission.SphereTheorem.Curvature

open LeanEval.Geometry.SphereTheorem
open scoped Bundle ContDiff Manifold Topology
open Bundle Set VectorField CovariantDerivative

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

noncomputable abbrev TangentTwoFrame :=
  TotalSpace (E × E) (fun x : M => TangentSpace I x × TangentSpace I x)

noncomputable def orthonormalTwoFrameSet : Set (TangentTwoFrame (I := I) (M := M)) :=
  {frame | inner ℝ frame.2.1 frame.2.1 = 1 ∧
    inner ℝ frame.2.2 frame.2.2 = 1 ∧ inner ℝ frame.2.1 frame.2.2 = 0}

noncomputable abbrev OrthonormalTwoFrame := ↥(orthonormalTwoFrameSet (I := I) (M := M))

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem tangentTwoFrame_first_continuous :
    Continuous (fun frame : TangentTwoFrame (I := I) (M := M) =>
      (⟨frame.1, frame.2.1⟩ : TangentBundle I M)) := by
  exact continuous_fst.comp
    (FiberBundle.Prod.isInducing_diag E (fun x : M => TangentSpace I x)
      E (fun x : M => TangentSpace I x)).continuous

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem tangentTwoFrame_second_continuous :
    Continuous (fun frame : TangentTwoFrame (I := I) (M := M) =>
      (⟨frame.1, frame.2.2⟩ : TangentBundle I M)) := by
  exact continuous_snd.comp
    (FiberBundle.Prod.isInducing_diag E (fun x : M => TangentSpace I x)
      E (fun x : M => TangentSpace I x)).continuous

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] in
theorem orthonormalTwoFrameSet_isClosed :
    IsClosed (orthonormalTwoFrameSet (I := I) (M := M)) := by
  letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    isContinuousRiemannianBundle_of_contMDiff
  have hfirst := tangentTwoFrame_first_continuous (I := I) (M := M)
  have hsecond := tangentTwoFrame_second_continuous (I := I) (M := M)
  have hfirstNorm : Continuous (fun frame : TangentTwoFrame (I := I) (M := M) =>
      inner ℝ frame.2.1 frame.2.1) := hfirst.inner_bundle hfirst
  have hsecondNorm : Continuous (fun frame : TangentTwoFrame (I := I) (M := M) =>
      inner ℝ frame.2.2 frame.2.2) := hsecond.inner_bundle hsecond
  have hcross : Continuous (fun frame : TangentTwoFrame (I := I) (M := M) =>
      inner ℝ frame.2.1 frame.2.2) := hfirst.inner_bundle hsecond
  exact (isClosed_eq hfirstNorm continuous_const).inter
    ((isClosed_eq hsecondNorm continuous_const).inter
      (isClosed_eq hcross continuous_const))

omit [CompleteSpace E] [I.Boundaryless] in
theorem tangentTwoFrame_bounded_isCompact [T2Space M] [CompactSpace M] :
    IsCompact {frame : TangentTwoFrame (I := I) (M := M) |
      ‖frame.2.1‖ ≤ 1 ∧ ‖frame.2.2‖ ≤ 1} := by
  let diagonal : TangentTwoFrame (I := I) (M := M) →
      TangentBundle I M × TangentBundle I M := fun frame =>
    (⟨frame.1, frame.2.1⟩, ⟨frame.1, frame.2.2⟩)
  let compactProduct := boundedSpeedStates (I := I) (M := M) 1 ×ˢ
    boundedSpeedStates (I := I) (M := M) 1
  have hcompact : IsCompact compactProduct :=
    (boundedSpeedStates_isCompact (I := I) (M := M) 1).prod
      (boundedSpeedStates_isCompact (I := I) (M := M) 1)
  have hinducing : Topology.IsInducing diagonal :=
    FiberBundle.Prod.isInducing_diag E (fun x : M => TangentSpace I x)
      E (fun x : M => TangentSpace I x)
  have hrange : Set.range diagonal =
      {states : TangentBundle I M × TangentBundle I M | states.1.1 = states.2.1} := by
    ext states
    constructor
    · rintro ⟨frame, rfl⟩
      rfl
    · rcases states with ⟨⟨x, u⟩, ⟨y, v⟩⟩
      simp only [Set.mem_setOf_eq]
      intro hxy
      subst y
      exact ⟨⟨x, (u, v)⟩, rfl⟩
  have hrangeClosed : IsClosed (Set.range diagonal) := by
    rw [hrange]
    exact isClosed_eq
      ((FiberBundle.continuous_proj E (fun x : M => TangentSpace I x)).comp continuous_fst)
      ((FiberBundle.continuous_proj E (fun x : M => TangentSpace I x)).comp continuous_snd)
  have hpreimage : IsCompact (diagonal ⁻¹' compactProduct) :=
    hinducing.isCompact_preimage hrangeClosed hcompact
  convert hpreimage using 1
  ext frame
  rfl

omit [CompleteSpace E] [I.Boundaryless] in
theorem orthonormalTwoFrameSet_isCompact [T2Space M] [CompactSpace M] :
    IsCompact (orthonormalTwoFrameSet (I := I) (M := M)) := by
  apply (tangentTwoFrame_bounded_isCompact (I := I) (M := M)).of_isClosed_subset
    (orthonormalTwoFrameSet_isClosed (I := I) (M := M))
  intro frame hframe
  rcases hframe with ⟨hfirst, hsecond, _⟩
  constructor
  · rw [norm_eq_sqrt_real_inner, hfirst, Real.sqrt_one]
  · rw [norm_eq_sqrt_real_inner, hsecond, Real.sqrt_one]

omit [CompleteSpace E] [IsManifold I ∞ M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem orthonormalTwoFrame_nonempty [Nonempty M]
    (hdim : 2 ≤ Module.finrank ℝ E) :
    Nonempty (OrthonormalTwoFrame (I := I) (M := M)) := by
  let x : M := Classical.choice inferInstance
  letI : FiniteDimensional ℝ (TangentSpace I x) := by
    change FiniteDimensional ℝ E
    infer_instance
  let basis := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hdimTangent : 2 ≤ Module.finrank ℝ (TangentSpace I x) := by
    change 2 ≤ Module.finrank ℝ E
    exact hdim
  let firstIndex : Fin (Module.finrank ℝ (TangentSpace I x)) :=
    ⟨0, lt_of_lt_of_le (by norm_num) hdimTangent⟩
  let secondIndex : Fin (Module.finrank ℝ (TangentSpace I x)) :=
    ⟨1, hdimTangent⟩
  refine ⟨⟨⟨x, (basis firstIndex, basis secondIndex)⟩, ?_⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [basis.inner_eq_ite]
    simp
  · rw [basis.inner_eq_ite]
    simp
  · rw [basis.inner_eq_ite]
    simp [firstIndex, secondIndex]

noncomputable def sectionalCurvature
    [T2Space M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (frame : OrthonormalTwoFrame (I := I) (M := M)) : ℝ :=
  inner ℝ
    (curvatureAt (I := I) cov htor frame.1.1 frame.1.2.1 frame.1.2.2 frame.1.2.2)
    frame.1.2.1

omit [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem sectionalCurvature_quarterPinched
    [T2Space M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hpinch : QuarterPinched cov)
    (frame : OrthonormalTwoFrame (I := I) (M := M)) :
    1 < sectionalCurvature (I := I) cov htor frame ∧
      sectionalCurvature (I := I) cov htor frame ≤ 4 := by
  let x := frame.1.1
  let u := frame.1.2.1
  let v := frame.1.2.2
  let U := smoothVectorFieldExtension (I := I) x u
  let V := smoothVectorFieldExtension (I := I) x v
  have hU := smoothVectorFieldExtension_contMDiff (I := I) x u
  have hV := smoothVectorFieldExtension_contMDiff (I := I) x v
  have hbound := hpinch U V hU hV x
    (by simpa only [U, smoothVectorFieldExtension_apply] using frame.2.1)
    (by simpa only [V, smoothVectorFieldExtension_apply] using frame.2.2.1)
    (by simpa only [U, V, smoothVectorFieldExtension_apply] using frame.2.2.2)
  simpa only [sectionalCurvature, curvatureAt_apply, curvatureAtValue,
    smoothVectorFieldExtension_apply, x, u, v, U, V]
    using hbound

noncomputable def curvatureComponent
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    (x : M) (i j k l : Fin (Module.finrank ℝ E)) (y : M) : ℝ :=
  let hx := mem_baseSet_trivializationAt E (TangentSpace I) x
  let basis := Module.finBasis ℝ E
  inner ℝ
    (coordinateCurvatureField (I := I) cov x (basis i) (basis j) (basis k) y)
    (smoothChartCoordinateField (I := I) x x hx (basis l) y)

omit [I.Boundaryless] in
theorem curvatureComponent_continuous
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (x : M) (i j k l : Fin (Module.finrank ℝ E)) :
    Continuous (curvatureComponent (I := I) cov x i j k l) := by
  letI : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    isContinuousRiemannianBundle_of_contMDiff
  let hx := mem_baseSet_trivializationAt E (TangentSpace I) x
  let basis := Module.finBasis ℝ E
  have hcurvature := coordinateCurvatureField_contMDiff (I := I) cov x
    (basis i) (basis j) (basis k)
  have hfourth := smoothChartCoordinateField_contMDiff (I := I) x x hx (basis l)
  exact hcurvature.continuous.inner_bundle hfourth.continuous

noncomputable def tangentTwoFrameFirstCoordinate
    (x : M) (frame : TangentTwoFrame (I := I) (M := M)) : E :=
  ((trivializationAt E (TangentSpace I) x) ⟨frame.1, frame.2.1⟩).2

noncomputable def tangentTwoFrameSecondCoordinate
    (x : M) (frame : TangentTwoFrame (I := I) (M := M)) : E :=
  ((trivializationAt E (TangentSpace I) x) ⟨frame.1, frame.2.2⟩).2

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem tangentTwoFrameFirstCoordinate_continuousAt
    (frame : TangentTwoFrame (I := I) (M := M)) :
    ContinuousAt (tangentTwoFrameFirstCoordinate (I := I) (M := M) frame.1) frame := by
  let first : TangentTwoFrame (I := I) (M := M) → TangentBundle I M :=
    fun state => ⟨state.1, state.2.1⟩
  have hfirst : ContinuousAt first frame :=
    (tangentTwoFrame_first_continuous (I := I) (M := M)).continuousAt
  exact (FiberBundle.continuousAt_totalSpace E first).mp hfirst |>.2

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem tangentTwoFrameSecondCoordinate_continuousAt
    (frame : TangentTwoFrame (I := I) (M := M)) :
    ContinuousAt (tangentTwoFrameSecondCoordinate (I := I) (M := M) frame.1) frame := by
  let second : TangentTwoFrame (I := I) (M := M) → TangentBundle I M :=
    fun state => ⟨state.1, state.2.2⟩
  have hsecond : ContinuousAt second frame :=
    (tangentTwoFrame_second_continuous (I := I) (M := M)).continuousAt
  exact (FiberBundle.continuousAt_totalSpace E second).mp hsecond |>.2

noncomputable def sectionalCurvatureModel
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    (x : M) (frame : TangentTwoFrame (I := I) (M := M)) : ℝ :=
  let basis := Module.finBasis ℝ E
  let first := tangentTwoFrameFirstCoordinate (I := I) (M := M) x frame
  let second := tangentTwoFrameSecondCoordinate (I := I) (M := M) x frame
  ∑ k, ∑ j, ∑ l, ∑ i,
    basis.coord i first * basis.coord j second * basis.coord k second *
      basis.coord l first * curvatureComponent (I := I) cov x i j k l frame.1

omit [I.Boundaryless] in
theorem sectionalCurvatureModel_continuousAt
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (frame : TangentTwoFrame (I := I) (M := M)) :
    ContinuousAt (sectionalCurvatureModel (I := I) cov frame.1) frame := by
  let basis := Module.finBasis ℝ E
  have hfirst := tangentTwoFrameFirstCoordinate_continuousAt (I := I) (M := M) frame
  have hsecond := tangentTwoFrameSecondCoordinate_continuousAt (I := I) (M := M) frame
  have hfirstCoord (i : Fin (Module.finrank ℝ E)) :
      ContinuousAt (fun state => basis.coord i
        (tangentTwoFrameFirstCoordinate (I := I) (M := M) frame.1 state)) frame :=
    by simpa only [Function.comp_def] using
      (basis.coord i).continuous_of_finiteDimensional.continuousAt.comp hfirst
  have hsecondCoord (i : Fin (Module.finrank ℝ E)) :
      ContinuousAt (fun state => basis.coord i
        (tangentTwoFrameSecondCoordinate (I := I) (M := M) frame.1 state)) frame :=
    by simpa only [Function.comp_def] using
      (basis.coord i).continuous_of_finiteDimensional.continuousAt.comp hsecond
  have hbase : Continuous
      (fun state : TangentTwoFrame (I := I) (M := M) => state.1) :=
    FiberBundle.continuous_proj (E × E)
      (fun x : M => TangentSpace I x × TangentSpace I x)
  have hcomponent (i j k l : Fin (Module.finrank ℝ E)) :
      ContinuousAt (fun state : TangentTwoFrame (I := I) (M := M) =>
        curvatureComponent (I := I) cov frame.1 i j k l state.1) frame :=
    by simpa only [Function.comp_def] using
      (curvatureComponent_continuous (I := I) cov frame.1 i j k l).continuousAt.comp
        hbase.continuousAt
  unfold sectionalCurvatureModel
  dsimp only
  apply tendsto_finsetSum Finset.univ
  intro k _
  apply tendsto_finsetSum Finset.univ
  intro j _
  apply tendsto_finsetSum Finset.univ
  intro l _
  apply tendsto_finsetSum Finset.univ
  intro i _
  exact ((((hfirstCoord i).mul (hsecondCoord j)).mul (hsecondCoord k)).mul
    (hfirstCoord l)).mul (hcomponent i j k l)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem curvatureQuartic_sum
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} [Fintype ι]
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V)
    (vectors : ι → V) (first second : ι → ℝ) :
    inner ℝ
        (R (∑ i, first i • vectors i) (∑ j, second j • vectors j)
          (∑ k, second k • vectors k))
        (∑ l, first l • vectors l) =
      ∑ k, ∑ j, ∑ l, ∑ i,
        first i * second j * second k * first l *
          inner ℝ (R (vectors i) (vectors j) (vectors k)) (vectors l) := by
  rw [map_sum]
  simp only [map_smul, sum_inner, real_inner_smul_left]
  simp_rw [map_sum]
  simp only [map_smul]
  simp_rw [LinearMap.sum_apply, LinearMap.smul_apply]
  simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  simp_rw [LinearMap.sum_apply, LinearMap.smul_apply]
  simp_rw [sum_inner, real_inner_smul_left]
  simp_rw [Finset.mul_sum]
  congr 1
  funext k
  congr 1
  funext j
  congr 1
  funext l
  congr 1
  funext i
  ring

omit [CompleteSpace E] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem coordinate_basis_sum_eq
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (x y : M) (hy : y ∈ (trivializationAt E (TangentSpace I) x).baseSet)
    (vector : TangentSpace I y)
    (hfields : ∀ i : Fin (Module.finrank ℝ E),
      smoothChartCoordinateField (I := I) x x
          (mem_baseSet_trivializationAt E (TangentSpace I) x) (Module.finBasis ℝ E i) y =
        Submission.GeodesicODE.modelToTangent I x y (Module.finBasis ℝ E i)) :
    ∑ i : Fin (Module.finrank ℝ E),
        (Module.finBasis ℝ E).coord i
          (((trivializationAt E (TangentSpace I) x) ⟨y, vector⟩).2) •
          smoothChartCoordinateField (I := I) x x
            (mem_baseSet_trivializationAt E (TangentSpace I) x)
            (Module.finBasis ℝ E i) y = vector := by
  let basis := Module.finBasis ℝ E
  let coordinate := ((trivializationAt E (TangentSpace I) x) ⟨y, vector⟩).2
  calc
    ∑ i, basis.coord i coordinate •
        smoothChartCoordinateField (I := I) x x
          (mem_baseSet_trivializationAt E (TangentSpace I) x) (basis i) y =
      ∑ i, basis.coord i coordinate •
        Submission.GeodesicODE.modelToTangent I x y (basis i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hfields i]
    _ = Submission.GeodesicODE.modelToTangent I x y
        (∑ i, basis.coord i coordinate • basis i) := by
          unfold Submission.GeodesicODE.modelToTangent
          change (∑ i, basis.coord i coordinate •
              (trivializationAt E (TangentSpace I) x).symm y (basis i)) =
            (trivializationAt E (TangentSpace I) x).symm y
              (∑ i, basis.coord i coordinate • basis i)
          calc
            _ = ∑ i, basis.coord i coordinate •
                (trivializationAt E (TangentSpace I) x).symmL ℝ y (basis i) := by
                  apply Finset.sum_congr rfl
                  intro i _
                  rw [(trivializationAt E (TangentSpace I) x).symmL_apply hy]
            _ = (trivializationAt E (TangentSpace I) x).symmL ℝ y
                (∑ i, basis.coord i coordinate • basis i) := by
                  rw [map_sum]
                  simp only [map_smul]
            _ = _ := by
              rw [(trivializationAt E (TangentSpace I) x).symmL_apply hy]
    _ = Submission.GeodesicODE.modelToTangent I x y coordinate := by
          simp_rw [basis.coord_apply]
          rw [basis.sum_repr]
    _ = vector := modelToTangent_coordinate x y hy vector

omit [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem sectionalCurvatureModel_eq
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (x : M) (frame : TangentTwoFrame (I := I) (M := M))
    (hbase : frame.1 ∈ (trivializationAt E (TangentSpace I) x).baseSet)
    (hfields : ∀ i : Fin (Module.finrank ℝ E),
      smoothChartCoordinateField (I := I) x x
          (mem_baseSet_trivializationAt E (TangentSpace I) x) (Module.finBasis ℝ E i)
          frame.1 =
        Submission.GeodesicODE.modelToTangent I x frame.1 (Module.finBasis ℝ E i)) :
    sectionalCurvatureModel (I := I) cov x frame =
      inner ℝ
        (curvatureAt (I := I) cov htor frame.1 frame.2.1 frame.2.2 frame.2.2)
        frame.2.1 := by
  let basis := Module.finBasis ℝ E
  let hx := mem_baseSet_trivializationAt E (TangentSpace I) x
  let field (i : Fin (Module.finrank ℝ E)) :=
    smoothChartCoordinateField (I := I) x x hx (basis i)
  let first := tangentTwoFrameFirstCoordinate (I := I) (M := M) x frame
  let second := tangentTwoFrameSecondCoordinate (I := I) (M := M) x frame
  have hfield (i : Fin (Module.finrank ℝ E)) : CMDiff ∞ (T% (field i)) :=
    smoothChartCoordinateField_contMDiff (I := I) x x hx (basis i)
  have hfirst : ∑ i, basis.coord i first • field i frame.1 = frame.2.1 := by
    exact coordinate_basis_sum_eq (I := I) x frame.1 hbase frame.2.1 hfields
  have hsecond : ∑ i, basis.coord i second • field i frame.1 = frame.2.2 := by
    exact coordinate_basis_sum_eq (I := I) x frame.1 hbase frame.2.2 hfields
  have hcomponent (i j k l : Fin (Module.finrank ℝ E)) :
      curvatureComponent (I := I) cov x i j k l frame.1 =
        inner ℝ
          (curvatureAt (I := I) cov htor frame.1
            (field i frame.1) (field j frame.1) (field k frame.1))
          (field l frame.1) := by
    unfold curvatureComponent coordinateCurvatureField
    dsimp only [basis, hx, field]
    rw [curv_eq_curvatureAt (I := I) cov htor
      (hfield i) (hfield j) (hfield k) frame.1]
  unfold sectionalCurvatureModel
  dsimp only [basis, first, second]
  simp_rw [hcomponent]
  rw [← curvatureQuartic_sum (curvatureAt (I := I) cov htor frame.1)
    (fun i => field i frame.1)
    (fun i => basis.coord i first) (fun i => basis.coord i second)]
  rw [hfirst, hsecond]

omit [I.Boundaryless] in
theorem sectionalCurvature_continuous
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) :
    Continuous (sectionalCurvature (I := I) cov htor) := by
  rw [continuous_iff_continuousAt]
  intro frame
  let x := frame.1.1
  have hmodelAmbient := sectionalCurvatureModel_continuousAt
    (I := I) cov frame.1
  have hmodel : ContinuousAt
      (fun other : OrthonormalTwoFrame (I := I) (M := M) =>
        sectionalCurvatureModel (I := I) cov x other.1) frame := by
    exact hmodelAmbient.comp continuous_subtype_val.continuousAt
  have hbase : ContinuousAt
      (fun other : OrthonormalTwoFrame (I := I) (M := M) => other.1.1) frame := by
    exact (FiberBundle.continuous_proj (E × E)
      (fun y : M => TangentSpace I y × TangentSpace I y)).continuousAt.comp
        continuous_subtype_val.continuousAt
  have hbaseSet : ∀ᶠ other in 𝓝 frame,
      other.1.1 ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    hbase.eventually ((trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I) x))
  have hcoordinateFields : ∀ᶠ y in 𝓝 x,
      ∀ i : Fin (Module.finrank ℝ E),
        smoothChartCoordinateField (I := I) x x
            (mem_baseSet_trivializationAt E (TangentSpace I) x) (Module.finBasis ℝ E i) y =
          Submission.GeodesicODE.modelToTangent I x y (Module.finBasis ℝ E i) := by
    have hall : ∀ᶠ y in 𝓝 x,
        ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
          smoothChartCoordinateField (I := I) x x
              (mem_baseSet_trivializationAt E (TangentSpace I) x)
              (Module.finBasis ℝ E i) y =
            Submission.GeodesicODE.modelToTangent I x y (Module.finBasis ℝ E i) :=
      (Filter.eventually_all_finset Finset.univ).2 (fun i _ =>
        smoothChartCoordinateField_eventuallyEq (I := I) x x
          (mem_baseSet_trivializationAt E (TangentSpace I) x) (Module.finBasis ℝ E i))
    simpa only [Finset.mem_univ, forall_const] using hall
  have hfields : ∀ᶠ other in 𝓝 frame,
      ∀ i : Fin (Module.finrank ℝ E),
        smoothChartCoordinateField (I := I) x x
            (mem_baseSet_trivializationAt E (TangentSpace I) x) (Module.finBasis ℝ E i)
            other.1.1 =
          Submission.GeodesicODE.modelToTangent I x other.1.1
            (Module.finBasis ℝ E i) :=
    hbase.eventually hcoordinateFields
  apply hmodel.congr
  filter_upwards [hbaseSet, hfields] with other hotherBase hotherFields
  exact sectionalCurvatureModel_eq (I := I) cov htor x other.1
    hotherBase hotherFields

omit [I.Boundaryless] in
theorem exists_sectionalCurvature_minimum
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M] [CompactSpace M] [Nonempty M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) :
    ∃ frame : OrthonormalTwoFrame (I := I) (M := M),
      ∀ other, sectionalCurvature (I := I) cov htor frame ≤
        sectionalCurvature (I := I) cov htor other := by
  letI : CompactSpace (OrthonormalTwoFrame (I := I) (M := M)) :=
    isCompact_iff_compactSpace.mp
      (orthonormalTwoFrameSet_isCompact (I := I) (M := M))
  letI : Nonempty (OrthonormalTwoFrame (I := I) (M := M)) :=
    orthonormalTwoFrame_nonempty (I := I) (M := M) hdim
  obtain ⟨frame, _, hframe⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty : (Set.univ : Set (OrthonormalTwoFrame (I := I) (M := M))).Nonempty)
    (sectionalCurvature_continuous (I := I) cov htor).continuousOn
  exact ⟨frame, fun other => hframe (Set.mem_univ other)⟩

noncomputable def minimumCurvatureFrame
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M] [CompactSpace M] [Nonempty M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) : OrthonormalTwoFrame (I := I) (M := M) :=
  Classical.choose (exists_sectionalCurvature_minimum (I := I) hdim cov htor)

noncomputable def pinchingConstant
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M] [CompactSpace M] [Nonempty M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) : ℝ :=
  sectionalCurvature (I := I) cov htor (minimumCurvatureFrame (I := I) hdim cov htor)

omit [I.Boundaryless] in
theorem pinchingConstant_spec
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M] [CompactSpace M] [Nonempty M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) :
    pinchingConstant (I := I) hdim cov htor =
        sectionalCurvature (I := I) cov htor
          (minimumCurvatureFrame (I := I) hdim cov htor) ∧
      ∀ frame, pinchingConstant (I := I) hdim cov htor ≤
        sectionalCurvature (I := I) cov htor frame := by
  refine ⟨rfl, ?_⟩
  exact Classical.choose_spec
    (exists_sectionalCurvature_minimum (I := I) hdim cov htor)

omit [I.Boundaryless] in
theorem one_lt_pinchingConstant
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M] [CompactSpace M] [Nonempty M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hpinch : QuarterPinched cov) :
    1 < pinchingConstant (I := I) hdim cov htor := by
  exact (sectionalCurvature_quarterPinched (I := I) cov htor hpinch
    (minimumCurvatureFrame (I := I) hdim cov htor)).1

omit [I.Boundaryless] in
theorem pinchingConstant_le_sectionalCurvature
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M] [CompactSpace M] [Nonempty M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (frame : OrthonormalTwoFrame (I := I) (M := M)) :
    pinchingConstant (I := I) hdim cov htor ≤
      sectionalCurvature (I := I) cov htor frame :=
  (pinchingConstant_spec (I := I) hdim cov htor).2 frame

omit [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem sectionalCurvature_le_four
    [T2Space M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hpinch : QuarterPinched cov)
    (frame : OrthonormalTwoFrame (I := I) (M := M)) :
    sectionalCurvature (I := I) cov htor frame ≤ 4 :=
  (sectionalCurvature_quarterPinched (I := I) cov htor hpinch frame).2

end Submission.SphereTheorem
