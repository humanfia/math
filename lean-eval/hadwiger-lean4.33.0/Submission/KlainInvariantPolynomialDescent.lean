import Submission.KlainFiniteDegreeSmoothing
import Mathlib.MeasureTheory.Integral.PeakFunction

open LeanEval.ConvexGeometry
open Filter MeasureTheory Set
open scoped Classical ENNReal RealInnerProductSpace Topology

namespace Submission

noncomputable section

theorem continuous_dualSphereOrbit (n : ℕ) :
    Continuous (dualSphereOrbit n) := by
  let riesz := InnerProductSpace.toDual ℝ (E (n + 1))
  have hcontinuous : Continuous (fun rotation : OrthogonalGroup (n + 1) =>
      riesz.symm (rotateFunctional rotation (riesz (unitSpherePole n).1))) :=
    riesz.symm.continuous.comp
      (continuous_rotateFunctional (riesz (unitSpherePole n).1))
  have heq : (fun rotation : OrthogonalGroup (n + 1) =>
      riesz.symm (rotateFunctional rotation (riesz (unitSpherePole n).1))) =
      fun rotation => (dualSphereOrbit n rotation).1 := by
    funext rotation
    apply riesz.injective
    rw [riesz.apply_symm_apply]
    exact (toDual_dualSphereOrbit n rotation).symm
  rw [heq] at hcontinuous
  exact hcontinuous.subtype_mk _

theorem dualSphereOrbit_surjective (n : ℕ) :
    Function.Surjective (dualSphereOrbit n) := by
  intro direction
  exact ⟨sphereOrthogonalSection direction, dualSphereOrbit_section direction⟩

noncomputable def sphereOrbitMeasure (n : ℕ) :
    Measure (UnitSphere (n + 1)) :=
  Measure.map (dualSphereOrbit n) (orthogonalProbabilityMeasure (n + 1))

instance sphereOrbitMeasure_isProbability (n : ℕ) :
    IsProbabilityMeasure (sphereOrbitMeasure n) := by
  unfold sphereOrbitMeasure
  exact Measure.isProbabilityMeasure_map
    (continuous_dualSphereOrbit n).aemeasurable

instance sphereOrbitMeasure_isOpenPos (n : ℕ) :
    (sphereOrbitMeasure n).IsOpenPosMeasure := by
  unfold sphereOrbitMeasure
  exact (continuous_dualSphereOrbit n).isOpenPosMeasure_map
    (dualSphereOrbit_surjective n)

noncomputable def sphereZonalBase {ambient : ℕ}
    (center direction : UnitSphere ambient) : ℝ :=
  2 + inner ℝ center.1 direction.1

theorem continuous_sphereZonalBase {ambient : ℕ}
    (center : UnitSphere ambient) :
    Continuous (sphereZonalBase center) := by
  unfold sphereZonalBase
  exact continuous_const.add
    (continuous_const.inner continuous_subtype_val)

theorem sphereZonalBase_nonnegative {ambient : ℕ}
    (center direction : UnitSphere ambient) :
    0 ≤ sphereZonalBase center direction := by
  have hinner : -1 ≤ inner ℝ center.1 direction.1 := by
    calc
      -1 = -(‖center.1‖ * ‖direction.1‖) := by
        rw [mem_sphere_zero_iff_norm.mp center.2,
          mem_sphere_zero_iff_norm.mp direction.2]
        norm_num
      _ ≤ inner ℝ center.1 direction.1 := neg_le_of_abs_le (abs_real_inner_le_norm _ _)
  unfold sphereZonalBase
  linarith

theorem one_le_sphereZonalBase {ambient : ℕ}
    (center direction : UnitSphere ambient) :
    1 ≤ sphereZonalBase center direction := by
  have hinner : -1 ≤ inner ℝ center.1 direction.1 := by
    calc
      -1 = -(‖center.1‖ * ‖direction.1‖) := by
        rw [mem_sphere_zero_iff_norm.mp center.2,
          mem_sphere_zero_iff_norm.mp direction.2]
        norm_num
      _ ≤ inner ℝ center.1 direction.1 := neg_le_of_abs_le (abs_real_inner_le_norm _ _)
  unfold sphereZonalBase
  linarith

@[simp] theorem sphereZonalBase_self {ambient : ℕ}
    (center : UnitSphere ambient) :
    sphereZonalBase center center = 3 := by
  rw [sphereZonalBase, real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.mp center.2]
  norm_num

theorem sphereZonalBase_dualSphereOrbit (n : ℕ)
    (first second : OrthogonalGroup (n + 1)) :
    sphereZonalBase (dualSphereOrbit n first) (dualSphereOrbit n second) =
      sphereZonalBase (unitSpherePole n)
        (dualSphereOrbit n (second * first⁻¹)) := by
  unfold sphereZonalBase
  congr 1
  calc
    inner ℝ (dualSphereOrbit n first).1 (dualSphereOrbit n second).1 =
        inner ℝ (orthogonalAction first (dualSphereOrbit n first).1)
          (orthogonalAction first (dualSphereOrbit n second).1) :=
      ((orthogonalAction first).inner_map_map _ _).symm
    _ = inner ℝ (unitSpherePole n).1
        (dualSphereOrbit n (second * first⁻¹)).1 := by
      simp [dualSphereOrbit, orthogonalAction_mul]

theorem sphereZonalBase_lt_self {ambient : ℕ}
    {center direction : UnitSphere ambient} (hne : direction ≠ center) :
    sphereZonalBase center direction < sphereZonalBase center center := by
  rw [sphereZonalBase_self, sphereZonalBase]
  have hinner : inner ℝ center.1 direction.1 < 1 :=
    (inner_lt_one_iff_real_of_norm_eq_one
      (mem_sphere_zero_iff_norm.mp center.2)
      (mem_sphere_zero_iff_norm.mp direction.2)).2 (by
        intro heq
        apply hne
        exact Subtype.ext heq.symm)
  linarith

noncomputable def sphereZonalMass (n index : ℕ) : ℝ :=
  ∫ direction : UnitSphere (n + 1),
    sphereZonalBase (unitSpherePole n) direction ^ index
      ∂sphereOrbitMeasure n

theorem integral_sphereOrbitMeasure (n : ℕ)
    (function : UnitSphere (n + 1) → ℝ)
    (hfunction : AEStronglyMeasurable function (sphereOrbitMeasure n)) :
    (∫ direction, function direction ∂sphereOrbitMeasure n) =
      ∫ rotation, function (dualSphereOrbit n rotation)
        ∂orthogonalProbabilityMeasure (n + 1) := by
  exact integral_map (continuous_dualSphereOrbit n).aemeasurable hfunction

theorem integral_sphereZonalBase_pow_eq_mass (n index : ℕ)
    (center : UnitSphere (n + 1)) :
    (∫ direction : UnitSphere (n + 1),
      sphereZonalBase center direction ^ index ∂sphereOrbitMeasure n) =
        sphereZonalMass n index := by
  obtain ⟨rotation, rfl⟩ := dualSphereOrbit_surjective n center
  rw [integral_sphereOrbitMeasure]
  · unfold sphereZonalMass
    rw [integral_sphereOrbitMeasure]
    · simp_rw [sphereZonalBase_dualSphereOrbit]
      exact integral_orthogonalProbability_mul_right_eq
        (fun other : OrthogonalGroup (n + 1) =>
          sphereZonalBase (unitSpherePole n) (dualSphereOrbit n other) ^ index)
        rotation⁻¹
    · exact (continuous_sphereZonalBase (unitSpherePole n)).pow index
        |>.aestronglyMeasurable
  · exact (continuous_sphereZonalBase (dualSphereOrbit n rotation)).pow index
      |>.aestronglyMeasurable

theorem sphereZonalMass_pos (n index : ℕ) :
    0 < sphereZonalMass n index := by
  unfold sphereZonalMass
  have hintegrable : Integrable (fun direction : UnitSphere (n + 1) =>
      sphereZonalBase (unitSpherePole n) direction ^ index)
      (sphereOrbitMeasure n) := by
    apply integrableOn_univ.mp
    exact ((continuous_sphereZonalBase (unitSpherePole n)).pow index).continuousOn
      |>.integrableOn_compact (μ := sphereOrbitMeasure n) isCompact_univ
  calc
    0 < (1 : ℝ) := zero_lt_one
    _ = ∫ _direction : UnitSphere (n + 1), (1 : ℝ)
        ∂sphereOrbitMeasure n := by simp
    _ ≤ ∫ direction : UnitSphere (n + 1),
        sphereZonalBase (unitSpherePole n) direction ^ index
          ∂sphereOrbitMeasure n := by
      apply integral_mono (integrable_const 1) hintegrable
      intro direction
      exact one_le_pow₀ (one_le_sphereZonalBase (unitSpherePole n) direction)

noncomputable def zonalSphereSmoothing (n index : ℕ)
    (function : C(UnitSphere (n + 1), ℝ)) :
    C(UnitSphere (n + 1), ℝ) where
  toFun center :=
    (sphereZonalMass n index)⁻¹ *
      ∫ direction : UnitSphere (n + 1),
        sphereZonalBase center direction ^ index * function direction
          ∂sphereOrbitMeasure n
  continuous_toFun := by
    apply continuous_const.mul
    apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support (k := Set.univ) isCompact_univ
    · apply Continuous.continuousOn
      apply Continuous.mul
      · apply Continuous.pow
        unfold sphereZonalBase
        exact continuous_const.add
          (continuous_subtype_val.comp continuous_fst |>.inner
            (continuous_subtype_val.comp continuous_snd))
      · exact function.continuous.comp continuous_snd
    · intro center direction _ hdirection
      exact (hdirection trivial).elim

@[simp] theorem zonalSphereSmoothing_apply (n index : ℕ)
    (function : C(UnitSphere (n + 1), ℝ))
    (center : UnitSphere (n + 1)) :
    zonalSphereSmoothing n index function center =
      (sphereZonalMass n index)⁻¹ *
        ∫ direction : UnitSphere (n + 1),
          sphereZonalBase center direction ^ index * function direction
            ∂sphereOrbitMeasure n := rfl

theorem tendsto_zonalSphereSmoothing_apply (n : ℕ)
    (function : C(UnitSphere (n + 1), ℝ))
    (center : UnitSphere (n + 1)) :
    Tendsto (fun index => zonalSphereSmoothing n index function center)
      atTop (𝓝 (function center)) := by
  have hpeak :=
    tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn
      (μ := sphereOrbitMeasure n) (x₀ := center) (s := Set.univ)
      isCompact_univ
      (c := sphereZonalBase center)
      (continuous_sphereZonalBase center).continuousOn
      (fun direction _ hne => sphereZonalBase_lt_self hne)
      (fun direction _ => sphereZonalBase_nonnegative center direction)
      (by simp)
      (by simp)
      function.continuous.continuousOn
  simpa only [zonalSphereSmoothing_apply, integral_sphereZonalBase_pow_eq_mass,
    setIntegral_univ, smul_eq_mul] using hpeak

abbrev SphereBoundedExponent (ambient degree : ℕ) :=
  { exponent : Fin ambient → Fin (degree + 1) //
    ∑ coordinate, (exponent coordinate : ℕ) ≤ degree }

noncomputable def SphereBoundedExponent.toFinsupp {ambient degree : ℕ}
    (exponent : SphereBoundedExponent ambient degree) :
    Fin ambient →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun coordinate =>
    (exponent.1 coordinate : ℕ))

@[simp] theorem SphereBoundedExponent.toFinsupp_apply {ambient degree : ℕ}
    (exponent : SphereBoundedExponent ambient degree)
    (coordinate : Fin ambient) :
    exponent.toFinsupp coordinate = exponent.1 coordinate := by
  change Finsupp.equivFunOnFinite.symm
    (fun coordinate => (exponent.1 coordinate : ℕ)) coordinate = _
  exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply
    (fun coordinate => (exponent.1 coordinate : ℕ))) coordinate

theorem SphereBoundedExponent.toFinsupp_sum {ambient degree : ℕ}
    (exponent : SphereBoundedExponent ambient degree) :
    exponent.toFinsupp.sum (fun _ power => power) =
      ∑ coordinate, (exponent.1 coordinate : ℕ) := by
  rw [Finsupp.sum_fintype exponent.toFinsupp (fun _ power => power)
    (fun _ => rfl)]
  simp

noncomputable def SphereBoundedExponent.ofFinsupp {ambient degree : ℕ}
    (exponent : Fin ambient →₀ ℕ)
    (hdegree : exponent.sum (fun _ power => power) ≤ degree) :
    SphereBoundedExponent ambient degree := by
  let bounded : Fin ambient → Fin (degree + 1) :=
    fun coordinate => ⟨exponent coordinate, Nat.lt_succ_of_le <|
      (Finsupp.single_eval_le_sum exponent rfl
        (fun power => Nat.zero_le power) coordinate).trans hdegree⟩
  exact ⟨bounded, by
    change ∑ coordinate, exponent coordinate ≤ degree
    rw [Finsupp.sum_fintype exponent (fun _ power => power)
      (fun _ => rfl)] at hdegree
    exact hdegree⟩

@[simp] theorem SphereBoundedExponent.toFinsupp_ofFinsupp
    {ambient degree : ℕ} (exponent : Fin ambient →₀ ℕ)
    (hdegree : exponent.sum (fun _ power => power) ≤ degree) :
    (SphereBoundedExponent.ofFinsupp exponent hdegree).toFinsupp = exponent := by
  ext coordinate
  simp [SphereBoundedExponent.ofFinsupp]

theorem SphereBoundedExponent.toFinsupp_injective {ambient degree : ℕ} :
    Function.Injective
      (@SphereBoundedExponent.toFinsupp ambient degree) := by
  intro first second heq
  apply Subtype.ext
  funext coordinate
  apply Fin.ext
  simpa using DFunLike.congr_fun heq coordinate

theorem sum_sphereBounded_monomial_coeff_eq {ambient degree : ℕ}
    (polynomial : MvPolynomial (Fin ambient) ℝ)
    (hdegree : polynomial ∈ MvPolynomial.restrictTotalDegree
      (Fin ambient) ℝ degree) :
    (∑ exponent : SphereBoundedExponent ambient degree,
      MvPolynomial.monomial exponent.toFinsupp
        (polynomial.coeff exponent.toFinsupp)) = polynomial := by
  apply MvPolynomial.ext
  intro exponent
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hsupport : exponent ∈ polynomial.support
  · have hexponentDegree :
        exponent.sum (fun _ power => power) ≤ degree :=
      (MvPolynomial.le_totalDegree hsupport).trans
        ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp hdegree)
    let bounded := SphereBoundedExponent.ofFinsupp exponent hexponentDegree
    rw [Finset.sum_eq_single bounded]
    · rw [SphereBoundedExponent.toFinsupp_ofFinsupp]
      simp
    · intro other _ hne
      have hconverted : other.toFinsupp ≠ exponent := by
        intro heq
        apply hne
        apply SphereBoundedExponent.toFinsupp_injective
        rw [heq]
        exact (SphereBoundedExponent.toFinsupp_ofFinsupp
          exponent hexponentDegree).symm
      simp [hconverted]
    · simp
  · have hcoeff : polynomial.coeff exponent = 0 :=
      MvPolynomial.notMem_support_iff.mp hsupport
    rw [hcoeff]
    apply Finset.sum_eq_zero
    intro other _
    split_ifs with heq
    · rw [heq, hcoeff]
    · rfl

noncomputable def sphereInnerLinearPolynomial {ambient : ℕ}
    (direction : UnitSphere ambient) : MvPolynomial (Fin ambient) ℝ :=
  ∑ coordinate : Fin ambient,
    MvPolynomial.C (direction.1 coordinate) * MvPolynomial.X coordinate

noncomputable def sphereZonalKernelPolynomial {ambient : ℕ}
    (index : ℕ) (direction : UnitSphere ambient) :
    MvPolynomial (Fin ambient) ℝ :=
  (MvPolynomial.C 2 + sphereInnerLinearPolynomial direction) ^ index

theorem sphereZonalKernelPolynomial_mem_restrictTotalDegree {ambient : ℕ}
    (index : ℕ) (direction : UnitSphere ambient) :
    sphereZonalKernelPolynomial index direction ∈
      MvPolynomial.restrictTotalDegree (Fin ambient) ℝ index := by
  rw [MvPolynomial.mem_restrictTotalDegree]
  unfold sphereZonalKernelPolynomial sphereInnerLinearPolynomial
  have hbase :
      (MvPolynomial.C 2 +
        ∑ coordinate : Fin ambient,
          MvPolynomial.C (direction.1 coordinate) *
            MvPolynomial.X coordinate).totalDegree ≤ 1 := by
    apply (MvPolynomial.totalDegree_add _ _).trans
    simp only [MvPolynomial.totalDegree_C]
    apply max_le
    · simp
    · apply MvPolynomial.totalDegree_finsetSum_le
      intro coordinate _
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  calc
    ((MvPolynomial.C 2 +
        ∑ coordinate : Fin ambient,
          MvPolynomial.C (direction.1 coordinate) *
            MvPolynomial.X coordinate) ^ index).totalDegree ≤
        index * (MvPolynomial.C 2 +
          ∑ coordinate : Fin ambient,
            MvPolynomial.C (direction.1 coordinate) *
              MvPolynomial.X coordinate).totalDegree :=
      MvPolynomial.totalDegree_pow _ _
    _ ≤ index * 1 := Nat.mul_le_mul_left index hbase
    _ = index := Nat.mul_one index

@[simp] theorem eval_sphereZonalKernelPolynomial {ambient : ℕ}
    (index : ℕ) (center direction : UnitSphere ambient) :
    MvPolynomial.eval center.1
      (sphereZonalKernelPolynomial index direction) =
        sphereZonalBase center direction ^ index := by
  unfold sphereZonalKernelPolynomial sphereInnerLinearPolynomial sphereZonalBase
  simp only [map_pow, map_add, MvPolynomial.eval_C, map_sum, map_mul,
    MvPolynomial.eval_X]
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]

theorem continuous_coeff_sphereZonalKernelPolynomial {ambient : ℕ}
    (index : ℕ) (exponent : Fin ambient →₀ ℕ) :
    Continuous (fun direction : UnitSphere ambient =>
      (sphereZonalKernelPolynomial index direction).coeff exponent) := by
  let basePolynomial : UnitSphere ambient → MvPolynomial (Fin ambient) ℝ :=
    fun direction => MvPolynomial.C 2 + sphereInnerLinearPolynomial direction
  have hlinear : ∀ exponent,
      Continuous (fun direction : UnitSphere ambient =>
        (sphereInnerLinearPolynomial direction).coeff exponent) := by
    intro power
    unfold sphereInnerLinearPolynomial
    simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_mul,
      MvPolynomial.coeff_C, MvPolynomial.coeff_X]
    apply continuous_finsetSum
    intro coordinate _
    apply continuous_finsetSum
    intro pair _
    have hcoordinate : Continuous (fun direction : UnitSphere ambient =>
        direction.1 coordinate) :=
      (continuous_apply coordinate).comp
        ((PiLp.continuous_ofLp 2 (fun _ : Fin ambient => ℝ)).comp
          continuous_subtype_val)
    split_ifs <;> first | exact hcoordinate.mul continuous_const | exact continuous_const
  have hbase : ∀ exponent,
      Continuous (fun direction => (basePolynomial direction).coeff exponent) := by
    intro power
    simp only [basePolynomial, MvPolynomial.coeff_add]
    exact continuous_const.add (hlinear power)
  exact continuous_coeff_pow_of_continuous_coeff basePolynomial hbase index exponent

noncomputable def integratedZonalSpherePolynomial (n index : ℕ)
    (function : C(UnitSphere (n + 1), ℝ)) :
    MvPolynomial (Fin (n + 1)) ℝ :=
  ∑ exponent : SphereBoundedExponent (n + 1) index,
    MvPolynomial.monomial exponent.toFinsupp
      ((sphereZonalMass n index)⁻¹ *
        ∫ direction : UnitSphere (n + 1),
          (sphereZonalKernelPolynomial index direction).coeff exponent.toFinsupp *
            function direction ∂sphereOrbitMeasure n)

theorem integratedZonalSpherePolynomial_mem_restrictTotalDegree
    (n index : ℕ) (function : C(UnitSphere (n + 1), ℝ)) :
    integratedZonalSpherePolynomial n index function ∈
      MvPolynomial.restrictTotalDegree (Fin (n + 1)) ℝ index := by
  apply Submodule.sum_mem
  intro exponent _
  rw [MvPolynomial.mem_restrictTotalDegree]
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by
    change exponent.toFinsupp.sum (fun _ power => power) ≤ index
    rw [SphereBoundedExponent.toFinsupp_sum]
    exact exponent.2)

theorem eval_integratedZonalSpherePolynomial (n index : ℕ)
    (function : C(UnitSphere (n + 1), ℝ))
    (center : UnitSphere (n + 1)) :
    MvPolynomial.eval center.1
      (integratedZonalSpherePolynomial n index function) =
        zonalSphereSmoothing n index function center := by
  rw [integratedZonalSpherePolynomial, map_sum]
  simp_rw [MvPolynomial.eval_monomial]
  simp_rw [mul_assoc, ← integral_mul_const]
  rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ]
  · rw [zonalSphereSmoothing_apply]
    congr 1
    apply integral_congr_ae
    filter_upwards with direction
    have hreconstruct := congrArg
      (MvPolynomial.eval center.1)
      (sum_sphereBounded_monomial_coeff_eq
        (sphereZonalKernelPolynomial index direction)
        (sphereZonalKernelPolynomial_mem_restrictTotalDegree index direction))
    simp only [map_sum, MvPolynomial.eval_monomial] at hreconstruct
    calc
      ∑ exponent : SphereBoundedExponent (n + 1) index,
          (sphereZonalKernelPolynomial index direction).coeff exponent.toFinsupp *
            function direction *
              exponent.toFinsupp.prod (fun coordinate power =>
                center.1 coordinate ^ power) =
          (∑ exponent : SphereBoundedExponent (n + 1) index,
            (sphereZonalKernelPolynomial index direction).coeff exponent.toFinsupp *
              exponent.toFinsupp.prod (fun coordinate power =>
                center.1 coordinate ^ power)) * function direction := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro exponent _
        ring
      _ = MvPolynomial.eval center.1
          (sphereZonalKernelPolynomial index direction) * function direction := by
        rw [hreconstruct]
      _ = sphereZonalBase center direction ^ index * function direction := by
        rw [eval_sphereZonalKernelPolynomial]
  · intro exponent _
    apply integrableOn_univ.mp
    exact (((continuous_coeff_sphereZonalKernelPolynomial index exponent.toFinsupp).mul
      function.continuous).mul continuous_const).continuousOn.integrableOn_compact
        (μ := sphereOrbitMeasure n) isCompact_univ

theorem zonalSphereSmoothing_mem_coordinatePolynomialSpace
    (n index : ℕ) (function : C(UnitSphere (n + 1), ℝ)) :
    zonalSphereSmoothing n index function ∈
      finiteDegreeSphereCoordinatePolynomialSpace (n + 1) index := by
  refine ⟨⟨integratedZonalSpherePolynomial n index function,
    integratedZonalSpherePolynomial_mem_restrictTotalDegree n index function⟩, ?_⟩
  apply ContinuousMap.ext
  intro center
  exact eval_integratedZonalSpherePolynomial n index function center

noncomputable def orthogonalRightProductCoordinatePolynomial {ambient : ℕ}
    (left : OrthogonalGroup ambient)
    (coordinate : OrthogonalCoordinateIndex ambient) :
    MvPolynomial (OrthogonalCoordinateIndex ambient) ℝ :=
  ∑ source : Fin ambient,
    MvPolynomial.C (left.1 coordinate.1 source) *
      MvPolynomial.X (source, coordinate.2)

theorem orthogonalRightProductCoordinatePolynomial_totalDegree_le {ambient : ℕ}
    (left : OrthogonalGroup ambient)
    (coordinate : OrthogonalCoordinateIndex ambient) :
    (orthogonalRightProductCoordinatePolynomial left coordinate).totalDegree ≤ 1 := by
  unfold orthogonalRightProductCoordinatePolynomial
  apply MvPolynomial.totalDegree_finsetSum_le
  intro source _
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

@[simp] theorem eval_orthogonalRightProductCoordinatePolynomial {ambient : ℕ}
    (left rotation : OrthogonalGroup ambient)
    (coordinate : OrthogonalCoordinateIndex ambient) :
    MvPolynomial.eval (fun entry : OrthogonalCoordinateIndex ambient =>
      rotation.1 entry.1 entry.2)
      (orthogonalRightProductCoordinatePolynomial left coordinate) =
        (left * rotation).1 coordinate.1 coordinate.2 := by
  unfold orthogonalRightProductCoordinatePolynomial
  rw [map_sum]
  simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  change (∑ source, left.1 coordinate.1 source *
    rotation.1 source coordinate.2) =
      (left.1 * rotation.1) coordinate.1 coordinate.2
  rw [Matrix.mul_apply]

noncomputable def orthogonalRightTranslatePolynomial {ambient : ℕ}
    (left : OrthogonalGroup ambient)
    (polynomial : MvPolynomial (OrthogonalCoordinateIndex ambient) ℝ) :
    MvPolynomial (OrthogonalCoordinateIndex ambient) ℝ :=
  MvPolynomial.bind₁ (orthogonalRightProductCoordinatePolynomial left) polynomial

@[simp] theorem eval_orthogonalRightTranslatePolynomial {ambient : ℕ}
    (left rotation : OrthogonalGroup ambient)
    (polynomial : MvPolynomial (OrthogonalCoordinateIndex ambient) ℝ) :
    MvPolynomial.eval (fun entry : OrthogonalCoordinateIndex ambient =>
      rotation.1 entry.1 entry.2)
      (orthogonalRightTranslatePolynomial left polynomial) =
        MvPolynomial.eval (fun entry : OrthogonalCoordinateIndex ambient =>
          (left * rotation).1 entry.1 entry.2) polynomial := by
  unfold orthogonalRightTranslatePolynomial
  change MvPolynomial.aeval (fun entry : OrthogonalCoordinateIndex ambient =>
      rotation.1 entry.1 entry.2)
      (MvPolynomial.bind₁ (orthogonalRightProductCoordinatePolynomial left) polynomial) =
    MvPolynomial.aeval (fun entry : OrthogonalCoordinateIndex ambient =>
      (left * rotation).1 entry.1 entry.2) polynomial
  rw [MvPolynomial.aeval_bind₁]
  have hhom :
      (MvPolynomial.aeval (R := ℝ) fun coordinate =>
        MvPolynomial.aeval (fun entry : OrthogonalCoordinateIndex ambient =>
          rotation.1 entry.1 entry.2)
          (orthogonalRightProductCoordinatePolynomial left coordinate)) =
      MvPolynomial.aeval (R := ℝ)
        (fun entry : OrthogonalCoordinateIndex ambient =>
          (left * rotation).1 entry.1 entry.2) := by
    apply MvPolynomial.algHom_ext
    intro coordinate
    simp [eval_orthogonalRightProductCoordinatePolynomial]
  rw [hhom]

theorem orthogonalRightTranslatePolynomial_mem_restrictTotalDegree
    {ambient degree : ℕ} (left : OrthogonalGroup ambient)
    {polynomial : MvPolynomial (OrthogonalCoordinateIndex ambient) ℝ}
    (hpolynomial : polynomial ∈ MvPolynomial.restrictTotalDegree
      (OrthogonalCoordinateIndex ambient) ℝ degree) :
    orthogonalRightTranslatePolynomial left polynomial ∈
      MvPolynomial.restrictTotalDegree
        (OrthogonalCoordinateIndex ambient) ℝ degree := by
  rw [MvPolynomial.mem_restrictTotalDegree]
  exact (MvPolynomial.totalDegree_bind₁_le
    (orthogonalRightProductCoordinatePolynomial left)
    (orthogonalRightProductCoordinatePolynomial_totalDegree_le left)
    polynomial).trans
      ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp hpolynomial)

theorem continuous_coeff_orthogonalRightProductCoordinatePolynomial
    {ambient : ℕ} (coordinate : OrthogonalCoordinateIndex ambient)
    (exponent : OrthogonalCoordinateIndex ambient →₀ ℕ) :
    Continuous (fun left : OrthogonalGroup ambient =>
      (orthogonalRightProductCoordinatePolynomial left coordinate).coeff exponent) := by
  unfold orthogonalRightProductCoordinatePolynomial
  simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_mul,
    MvPolynomial.coeff_C, MvPolynomial.coeff_X]
  apply continuous_finsetSum
  intro source _
  apply continuous_finsetSum
  intro pair _
  have hentry : Continuous (fun left : OrthogonalGroup ambient =>
      left.1 coordinate.1 source) :=
    (continuous_apply source).comp
      ((continuous_apply coordinate.1).comp continuous_subtype_val)
  split_ifs <;> first | exact hentry.mul continuous_const | exact continuous_const

theorem continuous_coeff_orthogonalRightTranslatePolynomial {ambient : ℕ}
    (polynomial : MvPolynomial (OrthogonalCoordinateIndex ambient) ℝ) :
    ∀ exponent : OrthogonalCoordinateIndex ambient →₀ ℕ,
      Continuous (fun left : OrthogonalGroup ambient =>
        (orthogonalRightTranslatePolynomial left polynomial).coeff exponent) := by
  induction polynomial using MvPolynomial.induction_on with
  | C scalar =>
      intro exponent
      simp [orthogonalRightTranslatePolynomial]
      fun_prop
  | add first second hfirst hsecond =>
      intro exponent
      simp only [orthogonalRightTranslatePolynomial, map_add,
        MvPolynomial.coeff_add]
      exact (hfirst exponent).add (hsecond exponent)
  | mul_X polynomial coordinate hpolynomial =>
      intro exponent
      simp only [orthogonalRightTranslatePolynomial, map_mul,
        MvPolynomial.bind₁_X_right]
      simp only [MvPolynomial.coeff_mul]
      apply continuous_finsetSum
      intro pair _
      exact (hpolynomial pair.1).mul
        (continuous_coeff_orthogonalRightProductCoordinatePolynomial
          coordinate pair.2)

noncomputable def integratedZonalOrbitPolynomial (n index degree : ℕ)
    (polynomial : MvPolynomial (OrthogonalCoordinateIndex (n + 1)) ℝ) :
    MvPolynomial (OrthogonalCoordinateIndex (n + 1)) ℝ :=
  ∑ exponent : OrthogonalBoundedExponent (n + 1) degree,
    MvPolynomial.monomial exponent.toFinsupp
      ((sphereZonalMass n index)⁻¹ *
        ∫ left : OrthogonalGroup (n + 1),
          sphereZonalBase (unitSpherePole n) (dualSphereOrbit n left) ^ index *
            (orthogonalRightTranslatePolynomial left polynomial).coeff
              exponent.toFinsupp
            ∂orthogonalProbabilityMeasure (n + 1))

theorem integratedZonalOrbitPolynomial_mem_restrictTotalDegree
    (n index degree : ℕ)
    (polynomial : MvPolynomial (OrthogonalCoordinateIndex (n + 1)) ℝ) :
    integratedZonalOrbitPolynomial n index degree polynomial ∈
      MvPolynomial.restrictTotalDegree
        (OrthogonalCoordinateIndex (n + 1)) ℝ degree := by
  apply Submodule.sum_mem
  intro exponent _
  rw [MvPolynomial.mem_restrictTotalDegree]
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by
    change exponent.toFinsupp.sum (fun _ power => power) ≤ degree
    rw [OrthogonalBoundedExponent.toFinsupp_sum]
    exact exponent.2)

theorem eval_integratedZonalOrbitPolynomial
    (n index degree : ℕ)
    (polynomial : MvPolynomial (OrthogonalCoordinateIndex (n + 1)) ℝ)
    (hdegree : polynomial ∈ MvPolynomial.restrictTotalDegree
      (OrthogonalCoordinateIndex (n + 1)) ℝ degree)
    (rotation : OrthogonalGroup (n + 1)) :
    MvPolynomial.eval (fun entry : OrthogonalCoordinateIndex (n + 1) =>
      rotation.1 entry.1 entry.2)
      (integratedZonalOrbitPolynomial n index degree polynomial) =
        (sphereZonalMass n index)⁻¹ *
          ∫ left : OrthogonalGroup (n + 1),
            sphereZonalBase (unitSpherePole n) (dualSphereOrbit n left) ^ index *
              MvPolynomial.eval
                (fun entry : OrthogonalCoordinateIndex (n + 1) =>
                  (left * rotation).1 entry.1 entry.2) polynomial
              ∂orthogonalProbabilityMeasure (n + 1) := by
  rw [integratedZonalOrbitPolynomial, map_sum]
  simp_rw [MvPolynomial.eval_monomial]
  simp_rw [mul_assoc, ← integral_mul_const]
  rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ]
  congr 1
  apply integral_congr_ae
  filter_upwards with left
  have htranslated : orthogonalRightTranslatePolynomial left polynomial ∈
      MvPolynomial.restrictTotalDegree
        (OrthogonalCoordinateIndex (n + 1)) ℝ degree :=
    orthogonalRightTranslatePolynomial_mem_restrictTotalDegree left hdegree
  have hreconstruct := congrArg
    (MvPolynomial.eval (fun entry : OrthogonalCoordinateIndex (n + 1) =>
      rotation.1 entry.1 entry.2))
    (sum_bounded_monomial_coeff_eq
      (orthogonalRightTranslatePolynomial left polynomial) htranslated)
  simp only [map_sum, MvPolynomial.eval_monomial] at hreconstruct
  calc
    ∑ exponent : OrthogonalBoundedExponent (n + 1) degree,
        (sphereZonalBase (unitSpherePole n) (dualSphereOrbit n left) ^ index *
          (orthogonalRightTranslatePolynomial left polynomial).coeff
            exponent.toFinsupp) *
          exponent.toFinsupp.prod (fun entry power =>
            rotation.1 entry.1 entry.2 ^ power) =
      sphereZonalBase (unitSpherePole n) (dualSphereOrbit n left) ^ index *
        (∑ exponent : OrthogonalBoundedExponent (n + 1) degree,
          (orthogonalRightTranslatePolynomial left polynomial).coeff
            exponent.toFinsupp *
          exponent.toFinsupp.prod (fun entry power =>
            rotation.1 entry.1 entry.2 ^ power)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro exponent _
      ring
    _ = sphereZonalBase (unitSpherePole n) (dualSphereOrbit n left) ^ index *
        MvPolynomial.eval (fun entry : OrthogonalCoordinateIndex (n + 1) =>
          rotation.1 entry.1 entry.2)
          (orthogonalRightTranslatePolynomial left polynomial) := by
      rw [hreconstruct]
    _ = sphereZonalBase (unitSpherePole n) (dualSphereOrbit n left) ^ index *
        MvPolynomial.eval (fun entry : OrthogonalCoordinateIndex (n + 1) =>
          (left * rotation).1 entry.1 entry.2) polynomial := by
      rw [eval_orthogonalRightTranslatePolynomial]
  · intro exponent _
    apply integrableOn_univ.mp
    exact ((((continuous_sphereZonalBase (unitSpherePole n)).comp
      (continuous_dualSphereOrbit n)).pow index).mul
        (continuous_coeff_orthogonalRightTranslatePolynomial polynomial
          exponent.toFinsupp)).mul continuous_const
      |>.continuousOn.integrableOn_compact
        (μ := orthogonalProbabilityMeasure (n + 1)) isCompact_univ

theorem zonalSphereSmoothing_mem_orbitPolynomialSpace
    (n index degree : ℕ)
    {function : C(UnitSphere (n + 1), ℝ)}
    (hfunction : function ∈ finiteDegreeSphereOrbitPolynomialSpace n degree) :
    zonalSphereSmoothing n index function ∈
      finiteDegreeSphereOrbitPolynomialSpace n degree := by
  rcases hfunction with ⟨polynomial, hpolynomial⟩
  change sphereOrbitPullback n (zonalSphereSmoothing n index function) ∈
    finiteDegreeOrthogonalPolynomialRange (n + 1) degree
  refine ⟨⟨integratedZonalOrbitPolynomial n index degree polynomial.1,
    integratedZonalOrbitPolynomial_mem_restrictTotalDegree
      n index degree polynomial.1⟩, ?_⟩
  funext rotation
  rw [orthogonalPolynomialRestriction, LinearMap.coe_mk, AddHom.coe_mk,
    sphereOrbitPullback_apply,
    eval_integratedZonalOrbitPolynomial n index degree polynomial.1 polynomial.2,
    zonalSphereSmoothing_apply]
  rw [integral_sphereOrbitMeasure]
  · congr 1
    rw [← integral_orthogonalProbability_mul_right_eq
      (fun other : OrthogonalGroup (n + 1) =>
        sphereZonalBase (dualSphereOrbit n rotation) (dualSphereOrbit n other) ^ index *
          function (dualSphereOrbit n other)) rotation]
    apply integral_congr_ae
    filter_upwards with left
    rw [sphereZonalBase_dualSphereOrbit]
    simp only [mul_inv_cancel_right]
    have hpullback := congrFun hpolynomial (left * rotation)
    have heval : MvPolynomial.eval
        (fun entry : OrthogonalCoordinateIndex (n + 1) =>
          (left * rotation).1 entry.1 entry.2) polynomial.1 =
        function (dualSphereOrbit n (left * rotation)) := by
      simpa [orthogonalPolynomialRestriction, sphereOrbitPullback_apply] using hpullback
    exact congrArg (fun value : ℝ =>
      sphereZonalBase (unitSpherePole n) (dualSphereOrbit n left) ^ index * value) heval
  · exact (((continuous_sphereZonalBase (dualSphereOrbit n rotation)).pow index).mul
      function.continuous).aestronglyMeasurable

noncomputable def sphereCoordinatePolynomialRestrictionUnbounded (ambient : ℕ) :
    MvPolynomial (Fin ambient) ℝ →ₗ[ℝ] C(UnitSphere ambient, ℝ) where
  toFun polynomial :=
    ⟨fun direction => MvPolynomial.eval direction.1 polynomial,
      (MvPolynomial.continuous_eval polynomial).comp
        ((PiLp.continuous_ofLp 2 (fun _ : Fin ambient => ℝ)).comp
          continuous_subtype_val)⟩
  map_add' first second := by
    apply ContinuousMap.ext
    intro direction
    simp
  map_smul' scalar polynomial := by
    apply ContinuousMap.ext
    intro direction
    simp [Algebra.smul_def]

noncomputable def sphereCoordinatePolynomialSpace (ambient : ℕ) :
    Submodule ℝ C(UnitSphere ambient, ℝ) :=
  (sphereCoordinatePolynomialRestrictionUnbounded ambient).range

theorem finiteDegreeSphereCoordinatePolynomialSpace_le_unbounded
    (ambient degree : ℕ) :
    finiteDegreeSphereCoordinatePolynomialSpace ambient degree ≤
      sphereCoordinatePolynomialSpace ambient := by
  rintro function ⟨polynomial, rfl⟩
  exact ⟨polynomial.1, rfl⟩

noncomputable def orbitCoordinatePolynomialSubspace (n degree : ℕ) :
    Submodule ℝ (finiteDegreeSphereOrbitPolynomialSpace n degree) :=
  (sphereCoordinatePolynomialSpace (n + 1)).comap
    ({
      toFun function := function.1
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
    } : finiteDegreeSphereOrbitPolynomialSpace n degree →ₗ[ℝ]
      C(UnitSphere (n + 1), ℝ))

noncomputable def orbitCoordinatePolynomialSubspaceToFunction
    (n degree : ℕ) :
    orbitCoordinatePolynomialSubspace n degree →ₗ[ℝ]
      (UnitSphere (n + 1) → ℝ) where
  toFun function := function.1.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def zonalOrbitCoordinateApproximant
    (n degree index : ℕ) (function : C(UnitSphere (n + 1), ℝ))
    (hfunction : function ∈ finiteDegreeSphereOrbitPolynomialSpace n degree) :
    orbitCoordinatePolynomialSubspace n degree :=
  ⟨⟨zonalSphereSmoothing n index function,
      zonalSphereSmoothing_mem_orbitPolynomialSpace n index degree hfunction⟩,
    finiteDegreeSphereCoordinatePolynomialSpace_le_unbounded (n + 1) index
      (zonalSphereSmoothing_mem_coordinatePolynomialSpace n index function)⟩

theorem tendsto_zonalOrbitCoordinateApproximant
    (n degree : ℕ) (function : C(UnitSphere (n + 1), ℝ))
    (hfunction : function ∈ finiteDegreeSphereOrbitPolynomialSpace n degree) :
    Tendsto
      (fun index => orbitCoordinatePolynomialSubspaceToFunction n degree
        (zonalOrbitCoordinateApproximant n degree index function hfunction))
      atTop (𝓝 (fun direction => function direction)) := by
  rw [tendsto_pi_nhds]
  intro direction
  exact tendsto_zonalSphereSmoothing_apply n function direction

theorem isClosed_range_orbitCoordinatePolynomialSubspaceToFunction
    (n degree : ℕ) :
    IsClosed (Set.range
      (orbitCoordinatePolynomialSubspaceToFunction n degree)) := by
  have hinjective : Function.Injective
      (orbitCoordinatePolynomialSubspaceToFunction n degree) := by
    intro first second heq
    apply Subtype.ext
    apply Subtype.ext
    apply ContinuousMap.ext
    intro direction
    exact congrFun heq direction
  have hker : (orbitCoordinatePolynomialSubspaceToFunction n degree).ker = ⊥ := by
    apply le_antisymm
    · intro element helement
      change element = 0
      apply hinjective
      exact LinearMap.mem_ker.mp helement
    · exact bot_le
  exact (LinearMap.isClosedEmbedding_of_injective
    (𝕜 := ℝ)
    (E := orbitCoordinatePolynomialSubspace n degree)
    (F := UnitSphere (n + 1) → ℝ)
    (f := orbitCoordinatePolynomialSubspaceToFunction n degree)
    hker).isClosed_range

theorem finiteDegreeSphereOrbitPolynomialSpace_le_coordinatePolynomialSpaceUnbounded
    (n degree : ℕ) :
    finiteDegreeSphereOrbitPolynomialSpace n degree ≤
      sphereCoordinatePolynomialSpace (n + 1) := by
  intro function hfunction
  have hrange : (fun direction => function direction) ∈ Set.range
      (orbitCoordinatePolynomialSubspaceToFunction n degree) :=
    (isClosed_range_orbitCoordinatePolynomialSubspaceToFunction n degree).mem_of_tendsto
      (tendsto_zonalOrbitCoordinateApproximant n degree function hfunction)
      (Eventually.of_forall fun index =>
        ⟨zonalOrbitCoordinateApproximant n degree index function hfunction, rfl⟩)
  rcases hrange with ⟨coordinateFunction, hcoordinateFunction⟩
  have heq : coordinateFunction.1.1 = function := by
    apply ContinuousMap.ext
    intro direction
    exact congrFun hcoordinateFunction direction
  rw [← heq]
  exact coordinateFunction.2

noncomputable def sphereOrbitBasisCoordinatePolynomial (n degree : ℕ)
    (index : Fin (Module.finrank ℝ
      (finiteDegreeSphereOrbitPolynomialSpace n degree))) :
    MvPolynomial (Fin (n + 1)) ℝ :=
  ((finiteDegreeSphereOrbitPolynomialSpace_le_coordinatePolynomialSpaceUnbounded
    n degree)
      (Module.finBasis ℝ
        (finiteDegreeSphereOrbitPolynomialSpace n degree) index).2).choose

theorem sphereOrbitBasisCoordinatePolynomial_spec (n degree : ℕ)
    (index : Fin (Module.finrank ℝ
      (finiteDegreeSphereOrbitPolynomialSpace n degree))) :
    sphereCoordinatePolynomialRestrictionUnbounded (n + 1)
        (sphereOrbitBasisCoordinatePolynomial n degree index) =
      (Module.finBasis ℝ
        (finiteDegreeSphereOrbitPolynomialSpace n degree) index).1 :=
  ((finiteDegreeSphereOrbitPolynomialSpace_le_coordinatePolynomialSpaceUnbounded
    n degree)
      (Module.finBasis ℝ
        (finiteDegreeSphereOrbitPolynomialSpace n degree) index).2).choose_spec

noncomputable def sphereOrbitDescentCutoff (n degree : ℕ) : ℕ :=
  Finset.univ.sup fun index : Fin (Module.finrank ℝ
    (finiteDegreeSphereOrbitPolynomialSpace n degree)) =>
      (sphereOrbitBasisCoordinatePolynomial n degree index).totalDegree

theorem sphereOrbitBasisCoordinatePolynomial_totalDegree_le_cutoff
    (n degree : ℕ)
    (index : Fin (Module.finrank ℝ
      (finiteDegreeSphereOrbitPolynomialSpace n degree))) :
    (sphereOrbitBasisCoordinatePolynomial n degree index).totalDegree ≤
      sphereOrbitDescentCutoff n degree := by
  unfold sphereOrbitDescentCutoff
  exact Finset.le_sup (f := fun basisIndex : Fin (Module.finrank ℝ
    (finiteDegreeSphereOrbitPolynomialSpace n degree)) =>
      (sphereOrbitBasisCoordinatePolynomial n degree basisIndex).totalDegree)
    (Finset.mem_univ index)

theorem sphereOrbitBasis_mem_finiteDegreeCoordinatePolynomialSpace
    (n degree : ℕ)
    (index : Fin (Module.finrank ℝ
      (finiteDegreeSphereOrbitPolynomialSpace n degree))) :
    (Module.finBasis ℝ
      (finiteDegreeSphereOrbitPolynomialSpace n degree) index).1 ∈
        finiteDegreeSphereCoordinatePolynomialSpace (n + 1)
          (sphereOrbitDescentCutoff n degree) := by
  let polynomial := sphereOrbitBasisCoordinatePolynomial n degree index
  have hdegree : polynomial ∈ MvPolynomial.restrictTotalDegree
      (Fin (n + 1)) ℝ (sphereOrbitDescentCutoff n degree) := by
    rw [MvPolynomial.mem_restrictTotalDegree]
    exact sphereOrbitBasisCoordinatePolynomial_totalDegree_le_cutoff n degree index
  refine ⟨⟨polynomial, hdegree⟩, ?_⟩
  exact sphereOrbitBasisCoordinatePolynomial_spec n degree index

theorem finiteDegreeSphereOrbitPolynomialSpace_le_coordinatePolynomialSpace
    (n degree : ℕ) :
    finiteDegreeSphereOrbitPolynomialSpace n degree ≤
      finiteDegreeSphereCoordinatePolynomialSpace (n + 1)
        (sphereOrbitDescentCutoff n degree) := by
  intro function hfunction
  let boundedFunction : finiteDegreeSphereOrbitPolynomialSpace n degree :=
    ⟨function, hfunction⟩
  have hsum := (Module.finBasis ℝ
    (finiteDegreeSphereOrbitPolynomialSpace n degree)).sum_repr boundedFunction
  have hsumValues := congrArg
    (finiteDegreeSphereOrbitPolynomialSpace n degree).subtype hsum
  have hsumMem :
      (∑ index,
        ((Module.finBasis ℝ
          (finiteDegreeSphereOrbitPolynomialSpace n degree)).repr boundedFunction) index •
          (Module.finBasis ℝ
            (finiteDegreeSphereOrbitPolynomialSpace n degree) index).1) ∈
        finiteDegreeSphereCoordinatePolynomialSpace (n + 1)
          (sphereOrbitDescentCutoff n degree) := by
    apply Submodule.sum_mem
    intro index _
    exact Submodule.smul_mem _ _
      (sphereOrbitBasis_mem_finiteDegreeCoordinatePolynomialSpace n degree index)
  have hvalueEq :
      (∑ index,
        ((Module.finBasis ℝ
          (finiteDegreeSphereOrbitPolynomialSpace n degree)).repr boundedFunction) index •
          (Module.finBasis ℝ
            (finiteDegreeSphereOrbitPolynomialSpace n degree) index).1) = function := by
    simpa only [map_sum, map_smul, boundedFunction,
      Submodule.coe_subtype] using hsumValues
  rw [← hvalueEq]
  exact hsumMem

theorem evenOrthogonalPowerSmoothedUnitSupport_mem_finiteDegreeEven
    (n index : ℕ) (support : CenteredSublinearSupport (n + 1)) :
    evenOrthogonalPowerSmoothedUnitSupport n index support ∈
      finiteDegreeEvenSphereCoordinatePolynomialSpace (n + 1)
        (sphereOrbitDescentCutoff n index) := by
  constructor
  · exact finiteDegreeSphereOrbitPolynomialSpace_le_coordinatePolynomialSpace
      n index
      (evenOrthogonalPowerSmoothedUnitSupport_mem_orbitPolynomialSpace
        n index support)
  · exact evenOrthogonalPowerSmoothedUnitSupport_even n index support

end

end Submission
