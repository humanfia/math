import Submission.KlainInvariantPolynomialDescent

open LeanEval.ConvexGeometry
open MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace

namespace Submission

noncomputable section

theorem radialCone_orthogonalSphereAction_preimage {ambient : ℕ}
    (rotation : OrthogonalGroup ambient) (set : Set (UnitSphere ambient)) :
    Set.Ioo (0 : ℝ) 1 •
        ((↑) '' (orthogonalSphereAction rotation ⁻¹' set)) =
      (orthogonalAction rotation) ⁻¹'
        (Set.Ioo (0 : ℝ) 1 • ((↑) '' set)) := by
  ext point
  constructor
  · rintro ⟨scalar, hscalar, vector, ⟨direction, hdirection, rfl⟩, rfl⟩
    change orthogonalAction rotation (scalar • direction.1) ∈
      Set.Ioo (0 : ℝ) 1 • ((↑) '' set)
    rw [map_smul]
    exact Set.mem_image2_of_mem hscalar
      ⟨orthogonalSphereAction rotation direction, hdirection, rfl⟩
  · intro hpoint
    change orthogonalAction rotation point ∈
      Set.Ioo (0 : ℝ) 1 • ((↑) '' set) at hpoint
    rcases hpoint with
      ⟨scalar, hscalar, vector, ⟨direction, hdirection, rfl⟩, heq⟩
    refine ⟨scalar, hscalar,
      (orthogonalSphereAction rotation⁻¹ direction : E ambient), ?_, ?_⟩
    · refine ⟨orthogonalSphereAction rotation⁻¹ direction, ?_, rfl⟩
      change orthogonalSphereAction rotation
          (orthogonalSphereAction rotation⁻¹ direction) ∈ set
      simpa [← orthogonalSphereAction_mul] using hdirection
    · apply (orthogonalAction rotation).injective
      calc
        orthogonalAction rotation
            (scalar • (orthogonalSphereAction rotation⁻¹ direction : E ambient)) =
            scalar • (orthogonalSphereAction rotation
              (orthogonalSphereAction rotation⁻¹ direction) : E ambient) := by
              rw [map_smul]
              rfl
        _ = scalar • direction.1 := by
          rw [← orthogonalSphereAction_mul]
          simp
        _ = orthogonalAction rotation point := heq

noncomputable def orthogonalSphereHomeomorph {ambient : ℕ}
    (rotation : OrthogonalGroup ambient) :
    UnitSphere ambient ≃ₜ UnitSphere ambient where
  toFun := orthogonalSphereAction rotation
  invFun := orthogonalSphereAction rotation⁻¹
  left_inv direction := by
    rw [← orthogonalSphereAction_mul]
    simp
  right_inv direction := by
    rw [← orthogonalSphereAction_mul]
    simp
  continuous_toFun := continuous_orthogonalSphereAction rotation
  continuous_invFun := continuous_orthogonalSphereAction rotation⁻¹

theorem sphereSurfaceMeasure_orthogonalSphereAction_preimage {ambient : ℕ}
    (rotation : OrthogonalGroup ambient) {set : Set (UnitSphere ambient)}
    (hset : MeasurableSet set) :
    sphereSurfaceMeasure ambient (orthogonalSphereAction rotation ⁻¹' set) =
      sphereSurfaceMeasure ambient set := by
  unfold sphereSurfaceMeasure
  rw [(volume : Measure (E ambient)).toSphere_apply'
      (hset.preimage (continuous_orthogonalSphereAction rotation).measurable),
    (volume : Measure (E ambient)).toSphere_apply' hset,
    radialCone_orthogonalSphereAction_preimage]
  congr 1
  exact (LinearIsometryEquiv.measurePreserving
    (orthogonalAction rotation)).measure_preimage_emb
      (orthogonalAction rotation).toHomeomorph.measurableEmbedding _

theorem sphereSurfaceMeasure_orthogonalSphereAction_measurePreserving
    {ambient : ℕ} (rotation : OrthogonalGroup ambient) :
    MeasurePreserving (orthogonalSphereAction rotation)
      (sphereSurfaceMeasure ambient) (sphereSurfaceMeasure ambient) := by
  refine ⟨(continuous_orthogonalSphereAction rotation).measurable, ?_⟩
  apply Measure.ext
  intro set hset
  rw [Measure.map_apply
    (continuous_orthogonalSphereAction rotation).measurable hset]
  exact sphereSurfaceMeasure_orthogonalSphereAction_preimage rotation hset

theorem integral_sphereSurfaceMeasure_comp_orthogonalSphereAction_eq
    {ambient : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (function : UnitSphere ambient → F) (rotation : OrthogonalGroup ambient) :
    (∫ direction, function (orthogonalSphereAction rotation direction)
        ∂sphereSurfaceMeasure ambient) =
      ∫ direction, function direction ∂sphereSurfaceMeasure ambient := by
  exact (sphereSurfaceMeasure_orthogonalSphereAction_measurePreserving rotation).integral_comp
    (orthogonalSphereHomeomorph rotation).measurableEmbedding function

theorem integral_sphereSurfaceMeasure_eq_comp_orthogonalSphereAction
    {ambient : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (function : UnitSphere ambient → F) (rotation : OrthogonalGroup ambient) :
    (∫ direction, function direction ∂sphereSurfaceMeasure ambient) =
      ∫ direction, function (orthogonalSphereAction rotation direction)
        ∂sphereSurfaceMeasure ambient :=
  (integral_sphereSurfaceMeasure_comp_orthogonalSphereAction_eq
    function rotation).symm

theorem sphereCosineKernel_integrable {ambient : ℕ}
    (density : C(UnitSphere ambient, ℝ)) (direction : UnitSphere ambient) :
    Integrable (fun integrationDirection : UnitSphere ambient =>
      |inner ℝ direction.1 integrationDirection.1| * density integrationDirection)
      (sphereSurfaceMeasure ambient) := by
  letI : IsFiniteMeasure (sphereSurfaceMeasure ambient) := by
    unfold sphereSurfaceMeasure
    infer_instance
  have hcontinuous : Continuous
      (fun integrationDirection : UnitSphere ambient =>
        |inner ℝ direction.1 integrationDirection.1| *
          density integrationDirection) := by
    fun_prop
  exact integrableOn_univ.mp
    (hcontinuous.continuousOn.integrableOn_compact
      (μ := sphereSurfaceMeasure ambient) isCompact_univ)

theorem continuous_sphereCosineIntegral {ambient : ℕ}
    (density : C(UnitSphere ambient, ℝ)) :
    Continuous (fun direction : UnitSphere ambient =>
      ∫ integrationDirection : UnitSphere ambient,
        |inner ℝ direction.1 integrationDirection.1| *
          density integrationDirection ∂sphereSurfaceMeasure ambient) := by
  letI : IsFiniteMeasure (sphereSurfaceMeasure ambient) := by
    unfold sphereSurfaceMeasure
    infer_instance
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support
    (μ := sphereSurfaceMeasure ambient) isCompact_univ
  · apply Continuous.continuousOn
    exact (((continuous_subtype_val.comp continuous_fst).inner
      (continuous_subtype_val.comp continuous_snd)).abs).mul
      (density.continuous.comp continuous_snd)
  · intro direction integrationDirection _ hintegrationDirection
    simp at hintegrationDirection

noncomputable def sphereCosineOperatorLinearMap (ambient : ℕ) :
    C(UnitSphere ambient, ℝ) →ₗ[ℝ] C(UnitSphere ambient, ℝ) where
  toFun density :=
    ⟨fun direction =>
      ∫ integrationDirection : UnitSphere ambient,
        |inner ℝ direction.1 integrationDirection.1| *
          density integrationDirection ∂sphereSurfaceMeasure ambient,
      continuous_sphereCosineIntegral density⟩
  map_add' first second := by
    ext direction
    simp only [ContinuousMap.add_apply, mul_add]
    exact integral_add
      (sphereCosineKernel_integrable first direction)
      (sphereCosineKernel_integrable second direction)
  map_smul' scalar density := by
    ext direction
    change (∫ integrationDirection : UnitSphere ambient,
        |inner ℝ direction.1 integrationDirection.1| *
          (scalar * density integrationDirection)
          ∂sphereSurfaceMeasure ambient) =
      scalar * ∫ integrationDirection : UnitSphere ambient,
        |inner ℝ direction.1 integrationDirection.1| *
          density integrationDirection ∂sphereSurfaceMeasure ambient
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      integral_const_mul scalar
        (fun integrationDirection : UnitSphere ambient =>
          |inner ℝ direction.1 integrationDirection.1| *
            density integrationDirection)

@[simp] theorem sphereCosineOperatorLinearMap_apply {ambient : ℕ}
    (density : C(UnitSphere ambient, ℝ)) (direction : UnitSphere ambient) :
    sphereCosineOperatorLinearMap ambient density direction =
      ∫ integrationDirection : UnitSphere ambient,
        |inner ℝ direction.1 integrationDirection.1| *
          density integrationDirection ∂sphereSurfaceMeasure ambient :=
  rfl

theorem sphereCosineOperatorLinearMap_norm_le (ambient : ℕ)
    (density : C(UnitSphere ambient, ℝ)) :
    ‖sphereCosineOperatorLinearMap ambient density‖ ≤
      (sphereSurfaceMeasure ambient).real Set.univ * ‖density‖ := by
  letI : IsFiniteMeasure (sphereSurfaceMeasure ambient) := by
    unfold sphereSurfaceMeasure
    infer_instance
  apply (ContinuousMap.norm_le
    (f := sphereCosineOperatorLinearMap ambient density)
    (mul_nonneg measureReal_nonneg (norm_nonneg density))).mpr
  intro direction
  refine (norm_integral_le_of_norm_le_const
    (μ := sphereSurfaceMeasure ambient) (C := ‖density‖) ?_).trans_eq ?_
  · filter_upwards with integrationDirection
    rw [Real.norm_eq_abs, abs_mul, abs_abs]
    have hinner :
        |inner ℝ direction.1 integrationDirection.1| ≤ 1 := by
      simpa [mem_sphere_zero_iff_norm.mp direction.2,
        mem_sphere_zero_iff_norm.mp integrationDirection.2] using
        abs_real_inner_le_norm direction.1 integrationDirection.1
    exact (mul_le_mul hinner (density.norm_coe_le_norm integrationDirection)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [mul_comm]

noncomputable def sphereCosineOperator (ambient : ℕ) :
    C(UnitSphere ambient, ℝ) →L[ℝ] C(UnitSphere ambient, ℝ) :=
  (sphereCosineOperatorLinearMap ambient).mkContinuous
    ((sphereSurfaceMeasure ambient).real Set.univ)
    (sphereCosineOperatorLinearMap_norm_le ambient)

@[simp] theorem sphereCosineOperator_apply {ambient : ℕ}
    (density : C(UnitSphere ambient, ℝ)) (direction : UnitSphere ambient) :
    sphereCosineOperator ambient density direction =
      ∫ integrationDirection : UnitSphere ambient,
        |inner ℝ direction.1 integrationDirection.1| *
          density integrationDirection ∂sphereSurfaceMeasure ambient :=
  by
    change sphereCosineOperatorLinearMap ambient density direction = _
    rfl

theorem sphereCosineOperator_eq_sphereCosineTransform {ambient : ℕ}
    (density : C(UnitSphere ambient, ℝ)) (direction : UnitSphere ambient) :
    sphereCosineOperator ambient density direction =
      sphereCosineTransform density
        ((InnerProductSpace.toDual ℝ (E ambient)) direction.1) :=
  by
    rw [sphereCosineOperator_apply]
    rfl

theorem sphereCosineOperator_mem_even {ambient : ℕ}
    (density : C(UnitSphere ambient, ℝ)) :
    sphereCosineOperator ambient density ∈ evenSphereFunctionSpace ambient := by
  intro direction
  simp only [sphereCosineOperator_apply, unitSphereNeg_coe,
    inner_neg_left, abs_neg]

@[simp] theorem orthogonalAction_symm {ambient : ℕ}
    (rotation : OrthogonalGroup ambient) :
    (orthogonalAction rotation).symm = orthogonalAction rotation⁻¹ := by
  simpa using orthogonalAction_inv_symm (rotation := rotation⁻¹)

@[simp] theorem orthogonalGroup_inv_entry {ambient : ℕ}
    (rotation : OrthogonalGroup ambient) (row column : Fin ambient) :
    (rotation⁻¹).1 row column = rotation.1 column row := by
  rfl

@[simp] theorem orthogonalSphereAction_inv_pole_eq_dualSphereOrbit
    (n : ℕ) (rotation : OrthogonalGroup (n + 1)) :
    orthogonalSphereAction rotation⁻¹ (unitSpherePole n) =
      dualSphereOrbit n rotation := by
  apply Subtype.ext
  change orthogonalAction rotation⁻¹ (unitSpherePole n).1 =
    (orthogonalAction rotation).symm (unitSpherePole n).1
  rw [orthogonalAction_symm]

noncomputable def inverseOrthogonalCoordinatePolynomial {ambient : ℕ}
    (direction : UnitSphere ambient) (coordinate : Fin ambient) :
    MvPolynomial (OrthogonalCoordinateIndex ambient) ℝ :=
  ∑ source : Fin ambient,
    MvPolynomial.C (direction.1 source) *
      MvPolynomial.X (source, coordinate)

theorem inverseOrthogonalCoordinatePolynomial_totalDegree_le {ambient : ℕ}
    (direction : UnitSphere ambient) (coordinate : Fin ambient) :
    (inverseOrthogonalCoordinatePolynomial direction coordinate).totalDegree ≤ 1 := by
  unfold inverseOrthogonalCoordinatePolynomial
  apply MvPolynomial.totalDegree_finsetSum_le
  intro source _
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

@[simp] theorem eval_inverseOrthogonalCoordinatePolynomial {ambient : ℕ}
    (direction : UnitSphere ambient) (coordinate : Fin ambient)
    (rotation : OrthogonalGroup ambient) :
    MvPolynomial.eval
        (fun entry : OrthogonalCoordinateIndex ambient =>
          rotation.1 entry.1 entry.2)
        (inverseOrthogonalCoordinatePolynomial direction coordinate) =
      (orthogonalAction rotation⁻¹ direction.1 : E ambient) coordinate := by
  rw [inverseOrthogonalCoordinatePolynomial, map_sum]
  simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [orthogonalAction_apply]
  change (∑ source, direction.1 source * rotation.1 source coordinate) =
    (Matrix.toEuclideanLin (rotation⁻¹).1 direction.1).ofLp coordinate
  rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
  apply Finset.sum_congr rfl
  intro source _
  change direction.1 source * rotation.1 source coordinate =
    (rotation⁻¹).1 coordinate source * direction.1 source
  rw [orthogonalGroup_inv_entry, mul_comm]

noncomputable def inverseOrthogonalSpherePolynomial {ambient : ℕ}
    (direction : UnitSphere ambient) (polynomial : MvPolynomial (Fin ambient) ℝ) :
    MvPolynomial (OrthogonalCoordinateIndex ambient) ℝ :=
  MvPolynomial.bind₁ (inverseOrthogonalCoordinatePolynomial direction) polynomial

theorem inverseOrthogonalSpherePolynomial_mem_restrictTotalDegree
    {ambient degree : ℕ} (direction : UnitSphere ambient)
    {polynomial : MvPolynomial (Fin ambient) ℝ}
    (hpolynomial : polynomial ∈
      MvPolynomial.restrictTotalDegree (Fin ambient) ℝ degree) :
    inverseOrthogonalSpherePolynomial direction polynomial ∈
      MvPolynomial.restrictTotalDegree
        (OrthogonalCoordinateIndex ambient) ℝ degree := by
  rw [MvPolynomial.mem_restrictTotalDegree]
  exact (MvPolynomial.totalDegree_bind₁_le
    (inverseOrthogonalCoordinatePolynomial direction)
    (inverseOrthogonalCoordinatePolynomial_totalDegree_le direction)
    polynomial).trans
      ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp hpolynomial)

@[simp] theorem eval_inverseOrthogonalSpherePolynomial {ambient : ℕ}
    (direction : UnitSphere ambient) (polynomial : MvPolynomial (Fin ambient) ℝ)
    (rotation : OrthogonalGroup ambient) :
    MvPolynomial.eval
        (fun entry : OrthogonalCoordinateIndex ambient =>
          rotation.1 entry.1 entry.2)
        (inverseOrthogonalSpherePolynomial direction polynomial) =
      MvPolynomial.eval (orthogonalAction rotation⁻¹ direction.1) polynomial := by
  unfold inverseOrthogonalSpherePolynomial
  change MvPolynomial.aeval
      (fun entry : OrthogonalCoordinateIndex ambient =>
        rotation.1 entry.1 entry.2)
      (MvPolynomial.bind₁
        (inverseOrthogonalCoordinatePolynomial direction) polynomial) =
    MvPolynomial.aeval (orthogonalAction rotation⁻¹ direction.1).ofLp polynomial
  rw [MvPolynomial.aeval_bind₁]
  apply congrArg (fun hom : MvPolynomial (Fin ambient) ℝ →ₐ[ℝ] ℝ => hom polynomial)
  apply MvPolynomial.algHom_ext
  intro coordinate
  simp [eval_inverseOrthogonalCoordinatePolynomial]

theorem continuous_coeff_inverseOrthogonalCoordinatePolynomial {ambient : ℕ}
    (coordinate : Fin ambient)
    (exponent : OrthogonalCoordinateIndex ambient →₀ ℕ) :
    Continuous (fun direction : UnitSphere ambient =>
      (inverseOrthogonalCoordinatePolynomial direction coordinate).coeff exponent) := by
  unfold inverseOrthogonalCoordinatePolynomial
  simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_mul,
    MvPolynomial.coeff_C, MvPolynomial.coeff_X]
  apply continuous_finsetSum
  intro source _
  apply continuous_finsetSum
  intro pair _
  have hcoordinate : Continuous (fun direction : UnitSphere ambient =>
      direction.1 source) := by
    fun_prop
  split_ifs <;> first | exact hcoordinate.mul continuous_const | exact continuous_const

theorem continuous_coeff_inverseOrthogonalSpherePolynomial {ambient : ℕ}
    (polynomial : MvPolynomial (Fin ambient) ℝ) :
    ∀ exponent : OrthogonalCoordinateIndex ambient →₀ ℕ,
      Continuous (fun direction : UnitSphere ambient =>
        (inverseOrthogonalSpherePolynomial direction polynomial).coeff exponent) := by
  induction polynomial using MvPolynomial.induction_on with
  | C scalar =>
      intro exponent
      simp [inverseOrthogonalSpherePolynomial]
      fun_prop
  | add first second hfirst hsecond =>
      intro exponent
      simp only [inverseOrthogonalSpherePolynomial, map_add,
        MvPolynomial.coeff_add]
      exact (hfirst exponent).add (hsecond exponent)
  | mul_X polynomial coordinate hpolynomial =>
      intro exponent
      simp only [inverseOrthogonalSpherePolynomial, map_mul,
        MvPolynomial.bind₁_X_right, MvPolynomial.coeff_mul]
      apply continuous_finsetSum
      intro pair _
      exact (hpolynomial pair.1).mul
        (continuous_coeff_inverseOrthogonalCoordinatePolynomial coordinate pair.2)

noncomputable def integratedSphereCosineOrbitPolynomial
    (n degree : ℕ) (polynomial : MvPolynomial (Fin (n + 1)) ℝ) :
    MvPolynomial (OrthogonalCoordinateIndex (n + 1)) ℝ :=
  ∑ exponent : OrthogonalBoundedExponent (n + 1) degree,
    MvPolynomial.monomial exponent.toFinsupp
      (∫ direction : UnitSphere (n + 1),
        |inner ℝ (unitSpherePole n).1 direction.1| *
          (inverseOrthogonalSpherePolynomial direction polynomial).coeff
            exponent.toFinsupp
        ∂sphereSurfaceMeasure (n + 1))

theorem integratedSphereCosineOrbitPolynomial_mem_restrictTotalDegree
    (n degree : ℕ) (polynomial : MvPolynomial (Fin (n + 1)) ℝ) :
    integratedSphereCosineOrbitPolynomial n degree polynomial ∈
      MvPolynomial.restrictTotalDegree
        (OrthogonalCoordinateIndex (n + 1)) ℝ degree := by
  apply Submodule.sum_mem
  intro exponent _
  rw [MvPolynomial.mem_restrictTotalDegree]
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by
    change exponent.toFinsupp.sum (fun _ power => power) ≤ degree
    rw [OrthogonalBoundedExponent.toFinsupp_sum]
    exact exponent.2)

theorem eval_integratedSphereCosineOrbitPolynomial
    (n degree : ℕ) (polynomial : MvPolynomial (Fin (n + 1)) ℝ)
    (hdegree : polynomial ∈
      MvPolynomial.restrictTotalDegree (Fin (n + 1)) ℝ degree)
    (rotation : OrthogonalGroup (n + 1)) :
    MvPolynomial.eval
        (fun entry : OrthogonalCoordinateIndex (n + 1) =>
          rotation.1 entry.1 entry.2)
        (integratedSphereCosineOrbitPolynomial n degree polynomial) =
      ∫ direction : UnitSphere (n + 1),
        |inner ℝ (unitSpherePole n).1 direction.1| *
          MvPolynomial.eval (orthogonalAction rotation⁻¹ direction.1) polynomial
        ∂sphereSurfaceMeasure (n + 1) := by
  letI : IsFiniteMeasure (sphereSurfaceMeasure (n + 1)) := by
    unfold sphereSurfaceMeasure
    infer_instance
  rw [integratedSphereCosineOrbitPolynomial, map_sum]
  simp_rw [MvPolynomial.eval_monomial]
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum Finset.univ]
  · apply integral_congr_ae
    filter_upwards with direction
    have hsubstitutionDegree :=
      inverseOrthogonalSpherePolynomial_mem_restrictTotalDegree direction hdegree
    have hreconstruct := congrArg
      (MvPolynomial.eval
        (fun entry : OrthogonalCoordinateIndex (n + 1) =>
          rotation.1 entry.1 entry.2))
      (sum_bounded_monomial_coeff_eq
        (inverseOrthogonalSpherePolynomial direction polynomial)
        hsubstitutionDegree)
    simp only [map_sum, MvPolynomial.eval_monomial] at hreconstruct
    calc
      ∑ exponent : OrthogonalBoundedExponent (n + 1) degree,
          (|inner ℝ (unitSpherePole n).1 direction.1| *
              (inverseOrthogonalSpherePolynomial direction polynomial).coeff
                exponent.toFinsupp) *
            exponent.toFinsupp.prod (fun entry power =>
              rotation.1 entry.1 entry.2 ^ power) =
        |inner ℝ (unitSpherePole n).1 direction.1| *
          (∑ exponent : OrthogonalBoundedExponent (n + 1) degree,
            (inverseOrthogonalSpherePolynomial direction polynomial).coeff
                exponent.toFinsupp *
              exponent.toFinsupp.prod (fun entry power =>
                rotation.1 entry.1 entry.2 ^ power)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro exponent _
          ring
      _ = |inner ℝ (unitSpherePole n).1 direction.1| *
          MvPolynomial.eval
            (fun entry : OrthogonalCoordinateIndex (n + 1) =>
              rotation.1 entry.1 entry.2)
            (inverseOrthogonalSpherePolynomial direction polynomial) := by
        rw [hreconstruct]
      _ = |inner ℝ (unitSpherePole n).1 direction.1| *
          MvPolynomial.eval (orthogonalAction rotation⁻¹ direction.1) polynomial := by
        rw [eval_inverseOrthogonalSpherePolynomial]
  · intro exponent _
    apply integrableOn_univ.mp
    exact (((continuous_const.inner continuous_subtype_val).abs.mul
      (continuous_coeff_inverseOrthogonalSpherePolynomial polynomial
        exponent.toFinsupp)).mul continuous_const).continuousOn.integrableOn_compact
        (μ := sphereSurfaceMeasure (n + 1)) isCompact_univ

theorem sphereCosineOperator_orthogonalEquivariant {ambient : ℕ}
    (rotation : OrthogonalGroup ambient)
    (density : C(UnitSphere ambient, ℝ)) :
    sphereCosineOperator ambient (sphereOrthogonalPullback rotation density) =
      sphereOrthogonalPullback rotation (sphereCosineOperator ambient density) := by
  ext direction
  let transported : UnitSphere ambient → ℝ := fun integrationDirection =>
    |inner ℝ direction.1
      (orthogonalSphereAction rotation⁻¹ integrationDirection).1| *
        density integrationDirection
  calc
    sphereCosineOperator ambient
        (sphereOrthogonalPullback rotation density) direction =
        ∫ integrationDirection : UnitSphere ambient,
          transported (orthogonalSphereAction rotation integrationDirection)
            ∂sphereSurfaceMeasure ambient := by
      rw [sphereCosineOperator_apply]
      apply integral_congr_ae
      filter_upwards with integrationDirection
      change |inner ℝ direction.1 integrationDirection.1| *
          density (orthogonalSphereAction rotation integrationDirection) =
        transported (orthogonalSphereAction rotation integrationDirection)
      dsimp only [transported]
      rw [show orthogonalSphereAction rotation⁻¹
          (orthogonalSphereAction rotation integrationDirection) =
          integrationDirection by
        rw [← orthogonalSphereAction_mul]
        simp]
    _ = ∫ integrationDirection : UnitSphere ambient,
        transported integrationDirection ∂sphereSurfaceMeasure ambient :=
      integral_sphereSurfaceMeasure_comp_orthogonalSphereAction_eq
        transported rotation
    _ = sphereOrthogonalPullback rotation
        (sphereCosineOperator ambient density) direction := by
      rw [sphereOrthogonalPullback_apply, sphereCosineOperator_apply]
      apply integral_congr_ae
      filter_upwards with integrationDirection
      change |inner ℝ direction.1
          (orthogonalSphereAction rotation⁻¹ integrationDirection).1| *
          density integrationDirection =
        |inner ℝ (orthogonalSphereAction rotation direction).1
          integrationDirection.1| * density integrationDirection
      rw [orthogonalSphereAction_coe, orthogonalSphereAction_coe]
      exact congrArg (fun value : ℝ => |value| * density integrationDirection)
        (by
          simpa only [orthogonalAction_symm] using
            ((orthogonalAction rotation).inner_map_eq_flip
              direction.1 integrationDirection.1).symm)

theorem sphereCosineOperator_mem_finiteDegreeSphereOrbitPolynomialSpace
    (n degree : ℕ) {function : C(UnitSphere (n + 1), ℝ)}
    (hfunction : function ∈
      finiteDegreeEvenSphereCoordinatePolynomialSpace (n + 1) degree) :
    sphereCosineOperator (n + 1) function ∈
      finiteDegreeSphereOrbitPolynomialSpace n degree := by
  rcases hfunction.1 with ⟨polynomial, rfl⟩
  change sphereOrbitPullback n
      (sphereCosineOperator (n + 1)
        (sphereCoordinatePolynomialRestriction (n + 1) degree polynomial)) ∈
    finiteDegreeOrthogonalPolynomialRange (n + 1) degree
  refine ⟨⟨integratedSphereCosineOrbitPolynomial n degree polynomial.1,
    integratedSphereCosineOrbitPolynomial_mem_restrictTotalDegree
      n degree polynomial.1⟩, ?_⟩
  funext rotation
  rw [orthogonalPolynomialRestriction, LinearMap.coe_mk, AddHom.coe_mk,
    sphereOrbitPullback_apply,
    eval_integratedSphereCosineOrbitPolynomial n degree polynomial.1 polynomial.2]
  have hequivariant := congrArg
    (fun transformed : C(UnitSphere (n + 1), ℝ) =>
      transformed (unitSpherePole n))
    (sphereCosineOperator_orthogonalEquivariant rotation⁻¹
      (sphereCoordinatePolynomialRestriction (n + 1) degree polynomial))
  change (∫ direction : UnitSphere (n + 1),
      |inner ℝ (unitSpherePole n).1 direction.1| *
        MvPolynomial.eval (orthogonalAction rotation⁻¹ direction.1) polynomial.1
      ∂sphereSurfaceMeasure (n + 1)) =
    sphereCosineOperator (n + 1)
      (sphereCoordinatePolynomialRestriction (n + 1) degree polynomial)
      (dualSphereOrbit n rotation)
  simpa only [sphereCosineOperator_apply, sphereOrthogonalPullback_apply,
    orthogonalSphereAction_inv_pole_eq_dualSphereOrbit,
    orthogonalSphereAction_coe,
    sphereCoordinatePolynomialRestriction, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousMap.coe_mk] using hequivariant

theorem sphereCosineOperator_mem_finiteDegreeEvenCoordinatePolynomialSpace
    (n degree : ℕ) {function : C(UnitSphere (n + 1), ℝ)}
    (hfunction : function ∈
      finiteDegreeEvenSphereCoordinatePolynomialSpace (n + 1) degree) :
    sphereCosineOperator (n + 1) function ∈
      finiteDegreeEvenSphereCoordinatePolynomialSpace (n + 1)
        (sphereOrbitDescentCutoff n degree) := by
  constructor
  · exact finiteDegreeSphereOrbitPolynomialSpace_le_coordinatePolynomialSpace
      n degree
      (sphereCosineOperator_mem_finiteDegreeSphereOrbitPolynomialSpace
        n degree hfunction)
  · exact sphereCosineOperator_mem_even function

noncomputable def finiteDegreeEvenSphereCosineMap (n degree : ℕ) :
    finiteDegreeEvenSphereCoordinatePolynomialSpace (n + 1) degree →ₗ[ℝ]
      finiteDegreeEvenSphereCoordinatePolynomialSpace (n + 1)
        (sphereOrbitDescentCutoff n degree) where
  toFun function :=
    ⟨sphereCosineOperator (n + 1) function.1,
      sphereCosineOperator_mem_finiteDegreeEvenCoordinatePolynomialSpace
        n degree function.2⟩
  map_add' _ _ := by
    apply Subtype.ext
    exact map_add (sphereCosineOperator (n + 1)) _ _
  map_smul' _ _ := by
    apply Subtype.ext
    exact map_smul (sphereCosineOperator (n + 1)) _ _

noncomputable def finiteDegreeEvenSphereCosineContinuousMap (n degree : ℕ) :
    finiteDegreeEvenSphereCoordinatePolynomialSpace (n + 1) degree →L[ℝ]
      finiteDegreeEvenSphereCoordinatePolynomialSpace (n + 1)
        (sphereOrbitDescentCutoff n degree) :=
  LinearMap.toContinuousLinearMap (finiteDegreeEvenSphereCosineMap n degree)

@[simp] theorem finiteDegreeEvenSphereCosineMap_apply
    (n degree : ℕ)
    (function : finiteDegreeEvenSphereCoordinatePolynomialSpace (n + 1) degree) :
    (finiteDegreeEvenSphereCosineMap n degree function :
      C(UnitSphere (n + 1), ℝ)) =
      sphereCosineOperator (n + 1) function.1 :=
  rfl

@[simp] theorem finiteDegreeEvenSphereCosineContinuousMap_apply
    (n degree : ℕ)
    (function : finiteDegreeEvenSphereCoordinatePolynomialSpace (n + 1) degree) :
    (finiteDegreeEvenSphereCosineContinuousMap n degree function :
      C(UnitSphere (n + 1), ℝ)) =
      sphereCosineOperator (n + 1) function.1 := by
  rfl

theorem finiteDegreeEvenSphereCosineMap_orthogonalEquivariant
    (n degree : ℕ) (rotation : OrthogonalGroup (n + 1))
    (function : finiteDegreeEvenSphereCoordinatePolynomialSpace (n + 1) degree) :
    finiteDegreeEvenSphereCosineMap n degree
        (finiteDegreeEvenSphereOrthogonalPullback
          (n + 1) degree rotation function) =
      finiteDegreeEvenSphereOrthogonalPullback
        (n + 1) (sphereOrbitDescentCutoff n degree) rotation
          (finiteDegreeEvenSphereCosineMap n degree function) := by
  apply Subtype.ext
  change sphereCosineOperator (n + 1)
      (sphereOrthogonalPullback rotation function.1) =
    sphereOrthogonalPullback rotation
      (sphereCosineOperator (n + 1) function.1)
  exact sphereCosineOperator_orthogonalEquivariant rotation function.1

end

end Submission
