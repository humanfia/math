import Submission.KlainFiniteLpRegularization
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.Topology.Algebra.MvPolynomial

open LeanEval.ConvexGeometry
open Filter MeasureTheory
open scoped Classical ENNReal Matrix.Norms.Elementwise NNReal RealInnerProductSpace Topology

namespace Submission

noncomputable section

abbrev OrthogonalGroup (n : ℕ) := Matrix.orthogonalGroup (Fin n) ℝ

attribute [local instance] starRingOfComm

theorem orthogonalGroup_isClosed (n : ℕ) :
    IsClosed (OrthogonalGroup n : Set (Matrix (Fin n) (Fin n) ℝ)) :=
  isClosed_unitary

theorem orthogonalGroup_isBounded (n : ℕ) :
    Bornology.IsBounded
      (OrthogonalGroup n : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  apply Metric.isBounded_iff.mpr
  refine ⟨2, ?_⟩
  intro first hfirst second hsecond
  rw [dist_eq_norm]
  calc
    ‖first - second‖ ≤ ‖first‖ + ‖second‖ := norm_sub_le first second
    _ ≤ 1 + 1 := add_le_add
      (entrywise_sup_norm_bound_of_unitary hfirst)
      (entrywise_sup_norm_bound_of_unitary hsecond)
    _ = 2 := by norm_num

theorem orthogonalGroup_isCompact (n : ℕ) :
    IsCompact (OrthogonalGroup n : Set (Matrix (Fin n) (Fin n) ℝ)) :=
  Metric.isCompact_of_isClosed_isBounded
    (orthogonalGroup_isClosed n) (orthogonalGroup_isBounded n)

noncomputable instance orthogonalGroupCompactSpace (n : ℕ) :
    CompactSpace (OrthogonalGroup n) :=
  isCompact_iff_compactSpace.mp (orthogonalGroup_isCompact n)

noncomputable instance orthogonalGroupMeasurableSpace (n : ℕ) :
    MeasurableSpace (OrthogonalGroup n) :=
  borel _

noncomputable instance orthogonalGroupBorelSpace (n : ℕ) :
    BorelSpace (OrthogonalGroup n) :=
  ⟨rfl⟩

theorem continuous_orthogonalGroup_neg (n : ℕ) :
    Continuous (fun rotation : OrthogonalGroup n => -rotation) := by
  exact (continuous_neg.comp continuous_subtype_val).subtype_mk _

noncomputable def orthogonalHaarMass (n : ℕ) : ℝ≥0∞ :=
  (Measure.haar : Measure (OrthogonalGroup n)) Set.univ

theorem orthogonalHaarMass_pos (n : ℕ) :
    0 < orthogonalHaarMass n := by
  exact Measure.measure_univ_pos.mpr
    (NeZero.ne (Measure.haar : Measure (OrthogonalGroup n)))

theorem orthogonalHaarMass_ne_top (n : ℕ) :
    orthogonalHaarMass n ≠ ∞ :=
  measure_ne_top (Measure.haar : Measure (OrthogonalGroup n)) Set.univ

noncomputable def orthogonalProbabilityMeasure (n : ℕ) :
    Measure (OrthogonalGroup n) :=
  (orthogonalHaarMass n)⁻¹ •
    (Measure.haar : Measure (OrthogonalGroup n))

instance orthogonalProbabilityMeasure_isProbability (n : ℕ) :
    IsProbabilityMeasure (orthogonalProbabilityMeasure n) := by
  constructor
  rw [orthogonalProbabilityMeasure, Measure.smul_apply]
  change (orthogonalHaarMass n)⁻¹ * orthogonalHaarMass n = 1
  exact ENNReal.inv_mul_cancel (orthogonalHaarMass_pos n).ne'
    (orthogonalHaarMass_ne_top n)

instance orthogonalProbabilityMeasure_isMulLeftInvariant (n : ℕ) :
    (orthogonalProbabilityMeasure n).IsMulLeftInvariant := by
  unfold orthogonalProbabilityMeasure
  infer_instance

instance orthogonalProbabilityMeasure_isHaarMeasure (n : ℕ) :
    (orthogonalProbabilityMeasure n).IsHaarMeasure := by
  unfold orthogonalProbabilityMeasure
  apply Measure.IsHaarMeasure.smul
    (Measure.haar : Measure (OrthogonalGroup n))
  · exact ENNReal.inv_ne_zero.mpr (orthogonalHaarMass_ne_top n)
  · exact ENNReal.inv_ne_top.mpr (orthogonalHaarMass_pos n).ne'

theorem measurePreserving_orthogonalConjugation (n : ℕ)
    (rotation : OrthogonalGroup n) :
    MeasurePreserving (MulAut.conj rotation)
      (orthogonalProbabilityMeasure n) (orthogonalProbabilityMeasure n) := by
  apply (MulAut.conj rotation).toMonoidHom.measurePreserving
  · exact IsTopologicalGroup.continuous_conj rotation
  · exact (MulAut.conj rotation).surjective
  · rfl

instance orthogonalProbabilityMeasure_isMulRightInvariant (n : ℕ) :
    (orthogonalProbabilityMeasure n).IsMulRightInvariant := by
  constructor
  intro rotation
  have hconjugation :=
    (measurePreserving_orthogonalConjugation n rotation⁻¹).map_eq
  calc
    Measure.map (fun other => other * rotation)
        (orthogonalProbabilityMeasure n) =
        Measure.map (fun other => rotation * other)
          (Measure.map (MulAut.conj rotation⁻¹)
            (orthogonalProbabilityMeasure n)) := by
      rw [Measure.map_map]
      · congr 1
        funext other
        simp only [Function.comp_apply, MulAut.conj_apply]
        group
      · exact measurable_const_mul rotation
      · exact (IsTopologicalGroup.continuous_conj rotation⁻¹).measurable
    _ = Measure.map (fun other => rotation * other)
        (orthogonalProbabilityMeasure n) := by
      rw [hconjugation]
    _ = orthogonalProbabilityMeasure n :=
      map_mul_left_eq_self _ _

instance orthogonalProbabilityMeasure_isInvInvariant (n : ℕ) :
    (orthogonalProbabilityMeasure n).IsInvInvariant := by
  letI : (orthogonalProbabilityMeasure n).inv.IsHaarMeasure := {
    toIsFiniteMeasureOnCompacts := by infer_instance
    toIsMulLeftInvariant := by infer_instance
    toIsOpenPosMeasure := by
      constructor
      intro set hopen hnonempty
      rw [Measure.inv_apply]
      exact hopen.inv.measure_ne_zero (orthogonalProbabilityMeasure n)
        hnonempty.inv }
  constructor
  have hpreserving : MeasurePreserving (MonoidHom.id (OrthogonalGroup n))
      (orthogonalProbabilityMeasure n).inv
      (orthogonalProbabilityMeasure n) := by
    apply (MonoidHom.id (OrthogonalGroup n)).measurePreserving
    · exact continuous_id
    · exact Function.surjective_id
    · simp
  have hmap := hpreserving.map_eq
  change Measure.map id (orthogonalProbabilityMeasure n).inv =
    orthogonalProbabilityMeasure n at hmap
  simpa only [Measure.map_id] using hmap

theorem integral_orthogonalProbability_mul_left_eq {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (function : OrthogonalGroup n → F) (rotation : OrthogonalGroup n) :
    (∫ other, function (rotation * other) ∂orthogonalProbabilityMeasure n) =
      ∫ other, function other ∂orthogonalProbabilityMeasure n :=
  integral_mul_left_eq_self function rotation

theorem integral_orthogonalProbability_mul_right_eq {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (function : OrthogonalGroup n → F) (rotation : OrthogonalGroup n) :
    (∫ other, function (other * rotation) ∂orthogonalProbabilityMeasure n) =
      ∫ other, function other ∂orthogonalProbabilityMeasure n :=
  integral_mul_right_eq_self function rotation

theorem integral_orthogonalProbability_inv_eq {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (function : OrthogonalGroup n → F) :
    (∫ rotation, function rotation⁻¹ ∂orthogonalProbabilityMeasure n) =
      ∫ rotation, function rotation ∂orthogonalProbabilityMeasure n :=
  integral_inv_eq_self function (orthogonalProbabilityMeasure n)

theorem integral_orthogonalProbability_neg_eq {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (function : OrthogonalGroup n → F) :
    (∫ rotation, function (-rotation) ∂orthogonalProbabilityMeasure n) =
      ∫ rotation, function rotation ∂orthogonalProbabilityMeasure n := by
  simpa only [neg_one_mul] using
    integral_orthogonalProbability_mul_left_eq function
      (-1 : OrthogonalGroup n)

noncomputable def orthogonalAction {n : ℕ} (rotation : OrthogonalGroup n) :
    E n ≃ₗᵢ[ℝ] E n :=
  Unitary.linearIsometryEquiv
    ⟨(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) rotation.1, by
      constructor
      · rw [← map_star, ← map_mul]
        have h := congrArg
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
          rotation.property.1
        rw [map_one] at h
        exact h
      · rw [← map_star, ← map_mul]
        have h := congrArg
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
          rotation.property.2
        rw [map_one] at h
        exact h⟩

@[simp] theorem orthogonalAction_apply {n : ℕ}
    (rotation : OrthogonalGroup n) (point : E n) :
    orthogonalAction rotation point =
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) rotation.1 point :=
  rfl

@[simp] theorem orthogonalAction_one {n : ℕ} :
    orthogonalAction (1 : OrthogonalGroup n) =
      LinearIsometryEquiv.refl ℝ (E n) := by
  apply LinearIsometryEquiv.ext
  intro point
  rw [orthogonalAction_apply]
  change ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) 1) point = point
  simp

@[simp] theorem orthogonalAction_mul {n : ℕ}
    (first second : OrthogonalGroup n) :
    orthogonalAction (first * second) =
      (orthogonalAction second).trans (orthogonalAction first) := by
  apply LinearIsometryEquiv.ext
  intro point
  rw [orthogonalAction_apply]
  change ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
      (first.1 * second.1)) point =
    orthogonalAction first (orthogonalAction second point)
  rw [orthogonalAction_apply, orthogonalAction_apply, map_mul]
  rfl

@[simp] theorem orthogonalAction_inv_symm {n : ℕ}
    (rotation : OrthogonalGroup n) :
    (orthogonalAction rotation⁻¹).symm = orthogonalAction rotation := by
  apply LinearIsometryEquiv.ext
  intro point
  apply (orthogonalAction rotation⁻¹).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  symm
  calc
    orthogonalAction rotation⁻¹ (orthogonalAction rotation point) =
        orthogonalAction (rotation⁻¹ * rotation) point := by
      rw [orthogonalAction_mul]
      rfl
    _ = point := by simp

@[simp] theorem orthogonalAction_neg {n : ℕ}
    (rotation : OrthogonalGroup n) :
    (orthogonalAction (-rotation) : E n →L[ℝ] E n) =
      -(orthogonalAction rotation : E n →L[ℝ] E n) := by
  apply ContinuousLinearMap.ext
  intro point
  change ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (-rotation.1)) point = _
  rw [map_neg]
  rfl

noncomputable def rotateFunctional {n : ℕ} (rotation : OrthogonalGroup n)
    (functional : StrongDual ℝ (E n)) : StrongDual ℝ (E n) :=
  functional.comp (orthogonalAction rotation : E n →L[ℝ] E n)

@[simp] theorem rotateFunctional_one {n : ℕ}
    (functional : StrongDual ℝ (E n)) :
    rotateFunctional (1 : OrthogonalGroup n) functional = functional := by
  ext point
  simp [rotateFunctional]

@[simp] theorem rotateFunctional_neg {n : ℕ}
    (rotation : OrthogonalGroup n) (functional : StrongDual ℝ (E n)) :
    rotateFunctional rotation (-functional) =
      -rotateFunctional rotation functional := by
  rfl

@[simp] theorem rotateFunctional_add {n : ℕ}
    (rotation : OrthogonalGroup n)
    (first second : StrongDual ℝ (E n)) :
    rotateFunctional rotation (first + second) =
      rotateFunctional rotation first + rotateFunctional rotation second := by
  rfl

@[simp] theorem rotateFunctional_smul {n : ℕ}
    (rotation : OrthogonalGroup n) (scalar : ℝ)
    (functional : StrongDual ℝ (E n)) :
    rotateFunctional rotation (scalar • functional) =
      scalar • rotateFunctional rotation functional := by
  rfl

@[simp] theorem rotateFunctional_neg_rotation {n : ℕ}
    (rotation : OrthogonalGroup n)
    (functional : StrongDual ℝ (E n)) :
    rotateFunctional (-rotation) functional =
      -rotateFunctional rotation functional := by
  ext point
  simp [rotateFunctional]

@[simp] theorem norm_rotateFunctional {n : ℕ}
    (rotation : OrthogonalGroup n) (functional : StrongDual ℝ (E n)) :
    ‖rotateFunctional rotation functional‖ = ‖functional‖ := by
  exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv functional
    (orthogonalAction rotation)

theorem CenteredSublinearSupport.abs_sub_le {n : ℕ}
    (support : CenteredSublinearSupport n)
    (first second : StrongDual ℝ (E n)) :
    |support first - support second| ≤ support.bound * ‖first - second‖ := by
  rw [abs_le]
  constructor
  · have hadd := support.add_le' first (second - first)
    have hbound := support.le_bound_mul_norm (second - first)
    rw [add_sub_cancel] at hadd
    rw [norm_sub_rev] at hbound
    linarith
  · have hadd := support.add_le' second (first - second)
    have hbound := support.le_bound_mul_norm (first - second)
    rw [add_sub_cancel] at hadd
    linarith

theorem CenteredSublinearSupport.lipschitzWith {n : ℕ}
    (support : CenteredSublinearSupport n) :
    LipschitzWith ⟨support.bound, support.bound_nonnegative⟩ support := by
  apply LipschitzWith.of_dist_le_mul
  intro first second
  rw [Real.dist_eq, dist_eq_norm]
  exact support.abs_sub_le first second

theorem CenteredSublinearSupport.continuous {n : ℕ}
    (support : CenteredSublinearSupport n) : Continuous support :=
  support.lipschitzWith.continuous

theorem continuous_orthogonalAction_clm (n : ℕ) :
    Continuous (fun rotation : OrthogonalGroup n =>
      (orthogonalAction rotation : E n →L[ℝ] E n)) := by
  let linear : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E n →L[ℝ] E n :=
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv
      |>.toLinearEquiv.toLinearMap
  have hlinear : Continuous linear := linear.continuous_of_finiteDimensional
  have heq : (fun rotation : OrthogonalGroup n =>
      (orthogonalAction rotation : E n →L[ℝ] E n)) =
      fun rotation => linear rotation.1 := by
    funext rotation
    apply ContinuousLinearMap.ext
    intro point
    exact orthogonalAction_apply rotation point
  rw [heq]
  exact hlinear.comp continuous_subtype_val

theorem continuous_rotateFunctional {n : ℕ}
    (functional : StrongDual ℝ (E n)) :
    Continuous (fun rotation : OrthogonalGroup n =>
      rotateFunctional rotation functional) := by
  have hcomp : Continuous
      (fun operator : E n →L[ℝ] E n => functional.comp operator) :=
    (ContinuousLinearMap.compL ℝ (E n) (E n) ℝ functional).continuous
  exact hcomp.comp (continuous_orthogonalAction_clm n)

structure OrthogonalAveragingKernel (n : ℕ) where
  weight : OrthogonalGroup n → ℝ
  continuous_weight : Continuous weight
  weight_nonnegative : ∀ rotation, 0 ≤ weight rotation
  integral_weight :
    ∫ rotation, weight rotation ∂orthogonalProbabilityMeasure n = 1

structure EvenOrthogonalAveragingKernel (n : ℕ)
    extends OrthogonalAveragingKernel n where
  weight_neg : ∀ rotation, weight (-rotation) = weight rotation

namespace OrthogonalAveragingKernel

theorem integrable_weight {n : ℕ} (kernel : OrthogonalAveragingKernel n) :
    Integrable kernel.weight (orthogonalProbabilityMeasure n) := by
  apply integrableOn_univ.mp
  exact kernel.continuous_weight.continuousOn.integrableOn_compact
    (μ := orthogonalProbabilityMeasure n) isCompact_univ

noncomputable def evenize {n : ℕ} (kernel : OrthogonalAveragingKernel n) :
    EvenOrthogonalAveragingKernel n where
  weight rotation := (kernel.weight rotation + kernel.weight (-rotation)) / 2
  continuous_weight := by
    exact (kernel.continuous_weight.add
      (kernel.continuous_weight.comp
        (continuous_orthogonalGroup_neg n))).div_const 2
  weight_nonnegative rotation := by
    exact div_nonneg
      (add_nonneg (kernel.weight_nonnegative rotation)
        (kernel.weight_nonnegative (-rotation))) (by norm_num)
  integral_weight := by
    have hintegrableNeg : Integrable (fun rotation => kernel.weight (-rotation))
        (orthogonalProbabilityMeasure n) := by
      apply integrableOn_univ.mp
      exact (kernel.continuous_weight.comp
        (continuous_orthogonalGroup_neg n)).continuousOn
          |>.integrableOn_compact
            (μ := orthogonalProbabilityMeasure n) isCompact_univ
    have hneg : (∫ rotation, kernel.weight (-rotation)
        ∂orthogonalProbabilityMeasure n) = 1 := by
      rw [integral_orthogonalProbability_neg_eq, kernel.integral_weight]
    calc
      (∫ rotation, (kernel.weight rotation + kernel.weight (-rotation)) / 2
          ∂orthogonalProbabilityMeasure n) =
          ((∫ rotation, kernel.weight rotation
              ∂orthogonalProbabilityMeasure n) +
            ∫ rotation, kernel.weight (-rotation)
              ∂orthogonalProbabilityMeasure n) / 2 := by
        rw [integral_div, integral_add kernel.integrable_weight hintegrableNeg]
      _ = 1 := by rw [kernel.integral_weight, hneg]; norm_num
  weight_neg rotation := by
    rw [neg_neg, add_comm]

@[simp] theorem evenize_weight {n : ℕ}
    (kernel : OrthogonalAveragingKernel n) (rotation : OrthogonalGroup n) :
    (kernel.evenize).weight rotation =
      (kernel.weight rotation + kernel.weight (-rotation)) / 2 :=
  rfl

theorem continuous_integrand {n : ℕ} (kernel : OrthogonalAveragingKernel n)
    (support : CenteredSublinearSupport n)
    (functional : StrongDual ℝ (E n)) :
    Continuous (fun rotation : OrthogonalGroup n =>
      kernel.weight rotation *
        support (rotateFunctional rotation functional)) := by
  exact kernel.continuous_weight.mul
    (support.continuous.comp (continuous_rotateFunctional functional))

theorem integrable_integrand {n : ℕ} (kernel : OrthogonalAveragingKernel n)
    (support : CenteredSublinearSupport n)
    (functional : StrongDual ℝ (E n)) :
    Integrable (fun rotation : OrthogonalGroup n =>
      kernel.weight rotation *
        support (rotateFunctional rotation functional))
      (orthogonalProbabilityMeasure n) := by
  apply integrableOn_univ.mp
  exact (kernel.continuous_integrand support functional).continuousOn
    |>.integrableOn_compact
      (μ := orthogonalProbabilityMeasure n) isCompact_univ

noncomputable def averageSupport {n : ℕ}
    (kernel : OrthogonalAveragingKernel n)
    (support : CenteredSublinearSupport n) : CenteredSublinearSupport n where
  toFun functional :=
    ∫ rotation, kernel.weight rotation *
      support (rotateFunctional rotation functional)
      ∂orthogonalProbabilityMeasure n
  neg' functional := by
    apply integral_congr_ae
    filter_upwards with rotation
    rw [rotateFunctional_neg, support.neg']
  add_le' first second := by
    rw [← integral_add
      (kernel.integrable_integrand support first)
      (kernel.integrable_integrand support second)]
    apply integral_mono_ae
    · exact kernel.integrable_integrand support (first + second)
    · exact (kernel.integrable_integrand support first).add
        (kernel.integrable_integrand support second)
    filter_upwards with rotation
    rw [rotateFunctional_add]
    calc
      kernel.weight rotation *
          support (rotateFunctional rotation first +
            rotateFunctional rotation second) ≤
          kernel.weight rotation *
            (support (rotateFunctional rotation first) +
              support (rotateFunctional rotation second)) :=
        mul_le_mul_of_nonneg_left (support.add_le' _ _)
          (kernel.weight_nonnegative rotation)
      _ = kernel.weight rotation * support (rotateFunctional rotation first) +
          kernel.weight rotation * support (rotateFunctional rotation second) := by
        ring
  smul_nonnegative' scalar hscalar functional := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with rotation
    rw [rotateFunctional_smul, support.smul_nonnegative' scalar hscalar]
    ring
  bound := support.bound
  bound_nonnegative := support.bound_nonnegative
  le_bound_mul_norm functional := by
    calc
      (∫ rotation, kernel.weight rotation *
          support (rotateFunctional rotation functional)
          ∂orthogonalProbabilityMeasure n) ≤
          ∫ rotation, kernel.weight rotation *
            (support.bound * ‖functional‖)
            ∂orthogonalProbabilityMeasure n := by
        apply integral_mono_ae
        · exact kernel.integrable_integrand support functional
        · simpa only [mul_comm] using kernel.integrable_weight.const_mul
            (support.bound * ‖functional‖)
        filter_upwards with rotation
        apply mul_le_mul_of_nonneg_left _
          (kernel.weight_nonnegative rotation)
        rw [← norm_rotateFunctional rotation functional]
        exact support.le_bound_mul_norm _
      _ = support.bound * ‖functional‖ := by
        calc
          (∫ rotation, kernel.weight rotation *
              (support.bound * ‖functional‖)
              ∂orthogonalProbabilityMeasure n) =
              (support.bound * ‖functional‖) *
                ∫ rotation, kernel.weight rotation
                  ∂orthogonalProbabilityMeasure n := by
            rw [← integral_const_mul]
            apply integral_congr_ae
            filter_upwards with rotation
            ring
          _ = support.bound * ‖functional‖ := by
            rw [kernel.integral_weight, mul_one]

@[simp] theorem averageSupport_apply {n : ℕ}
    (kernel : OrthogonalAveragingKernel n)
    (support : CenteredSublinearSupport n)
    (functional : StrongDual ℝ (E n)) :
    kernel.averageSupport support functional =
      ∫ rotation, kernel.weight rotation *
        support (rotateFunctional rotation functional)
        ∂orthogonalProbabilityMeasure n :=
  rfl

theorem evenize_averageSupport_apply {n : ℕ}
    (kernel : OrthogonalAveragingKernel n)
    (support : CenteredSublinearSupport n)
    (functional : StrongDual ℝ (E n)) :
    kernel.evenize.toOrthogonalAveragingKernel.averageSupport support functional =
      kernel.averageSupport support functional := by
  have hintegrableNeg : Integrable (fun rotation : OrthogonalGroup n =>
      kernel.weight (-rotation) *
        support (rotateFunctional rotation functional))
      (orthogonalProbabilityMeasure n) := by
    apply integrableOn_univ.mp
    exact ((kernel.continuous_weight.comp (continuous_orthogonalGroup_neg n)).mul
      (support.continuous.comp
        (continuous_rotateFunctional functional))).continuousOn
          |>.integrableOn_compact
            (μ := orthogonalProbabilityMeasure n) isCompact_univ
  have hrawEqNeg :
      (∫ rotation, kernel.weight rotation *
          support (rotateFunctional rotation functional)
          ∂orthogonalProbabilityMeasure n) =
        ∫ rotation, kernel.weight (-rotation) *
          support (rotateFunctional rotation functional)
          ∂orthogonalProbabilityMeasure n := by
    simpa only [neg_neg, rotateFunctional_neg_rotation, support.neg'] using
      integral_orthogonalProbability_neg_eq
        (fun rotation => kernel.weight (-rotation) *
          support (rotateFunctional rotation functional))
  rw [averageSupport_apply, averageSupport_apply]
  change (∫ rotation,
      ((kernel.weight rotation + kernel.weight (-rotation)) / 2) *
        support (rotateFunctional rotation functional)
      ∂orthogonalProbabilityMeasure n) = _
  rw [show (fun rotation : OrthogonalGroup n =>
      ((kernel.weight rotation + kernel.weight (-rotation)) / 2) *
        support (rotateFunctional rotation functional)) =
      fun rotation =>
        (kernel.weight rotation *
          support (rotateFunctional rotation functional) +
        kernel.weight (-rotation) *
          support (rotateFunctional rotation functional)) / 2 by
    funext rotation
    ring]
  rw [integral_div, integral_add
    (kernel.integrable_integrand support functional) hintegrableNeg, ← hrawEqNeg]
  ring

theorem evenize_averageSupport_body {n : ℕ}
    (kernel : OrthogonalAveragingKernel n)
    (support : CenteredSublinearSupport n) :
    (kernel.evenize.toOrthogonalAveragingKernel.averageSupport support).body =
      (kernel.averageSupport support).body := by
  apply convexBody_eq_of_dualSupport_eq
  intro functional
  rw [CenteredSublinearSupport.dualSupport_body,
    CenteredSublinearSupport.dualSupport_body,
    kernel.evenize_averageSupport_apply]

noncomputable def rotationDisplacement {n : ℕ}
    (rotation : OrthogonalGroup n) : ℝ :=
  ‖(orthogonalAction rotation : E n →L[ℝ] E n) - 1‖

theorem rotationDisplacement_nonnegative {n : ℕ}
    (rotation : OrthogonalGroup n) :
    0 ≤ rotationDisplacement rotation :=
  norm_nonneg _

@[simp] theorem rotationDisplacement_one {n : ℕ} :
    rotationDisplacement (1 : OrthogonalGroup n) = 0 := by
  rw [rotationDisplacement, orthogonalAction_one]
  change ‖(1 : E n →L[ℝ] E n) - 1‖ = 0
  simp

theorem continuous_rotationDisplacement (n : ℕ) :
    Continuous (@rotationDisplacement n) := by
  exact ((continuous_orthogonalAction_clm n).sub continuous_const).norm

theorem norm_rotateFunctional_sub_le {n : ℕ}
    (rotation : OrthogonalGroup n)
    (functional : StrongDual ℝ (E n)) :
    ‖rotateFunctional rotation functional - functional‖ ≤
      ‖functional‖ * rotationDisplacement rotation := by
  calc
    ‖rotateFunctional rotation functional - functional‖ =
        ‖functional.comp
          ((orthogonalAction rotation : E n →L[ℝ] E n) - 1)‖ := by
      congr 1
      apply ContinuousLinearMap.ext
      intro point
      simp [rotateFunctional]
    _ ≤ ‖functional‖ *
        ‖(orthogonalAction rotation : E n →L[ℝ] E n) - 1‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖functional‖ * rotationDisplacement rotation := rfl

noncomputable def radius {n : ℕ} (kernel : OrthogonalAveragingKernel n) : ℝ :=
  ∫ rotation, kernel.weight rotation * rotationDisplacement rotation
    ∂orthogonalProbabilityMeasure n

theorem integrable_weight_mul_rotationDisplacement {n : ℕ}
    (kernel : OrthogonalAveragingKernel n) :
    Integrable (fun rotation =>
      kernel.weight rotation * rotationDisplacement rotation)
      (orthogonalProbabilityMeasure n) := by
  apply integrableOn_univ.mp
  exact (kernel.continuous_weight.mul (continuous_rotationDisplacement n)).continuousOn
    |>.integrableOn_compact
      (μ := orthogonalProbabilityMeasure n) isCompact_univ

theorem radius_nonnegative {n : ℕ} (kernel : OrthogonalAveragingKernel n) :
    0 ≤ kernel.radius := by
  apply integral_nonneg
  intro rotation
  exact mul_nonneg (kernel.weight_nonnegative rotation)
    (rotationDisplacement_nonnegative rotation)

theorem integral_weight_mul_const {n : ℕ}
    (kernel : OrthogonalAveragingKernel n) (constant : ℝ) :
    (∫ rotation, kernel.weight rotation * constant
        ∂orthogonalProbabilityMeasure n) = constant := by
  calc
    (∫ rotation, kernel.weight rotation * constant
        ∂orthogonalProbabilityMeasure n) =
        constant * ∫ rotation, kernel.weight rotation
          ∂orthogonalProbabilityMeasure n := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with rotation
      ring
    _ = constant := by rw [kernel.integral_weight, mul_one]

theorem abs_averageSupport_sub_le {n : ℕ}
    (kernel : OrthogonalAveragingKernel n)
    (support : CenteredSublinearSupport n)
    (functional : StrongDual ℝ (E n)) :
    |kernel.averageSupport support functional - support functional| ≤
      support.bound * ‖functional‖ * kernel.radius := by
  have hconstant :
      (∫ rotation, kernel.weight rotation * support functional
          ∂orthogonalProbabilityMeasure n) = support functional :=
    kernel.integral_weight_mul_const (support functional)
  rw [averageSupport_apply, ← hconstant, ← integral_sub
    (kernel.integrable_integrand support functional)
    (by
      simpa only [mul_comm] using kernel.integrable_weight.const_mul
        (support functional))]
  calc
    |∫ rotation,
        (kernel.weight rotation *
            support (rotateFunctional rotation functional) -
          kernel.weight rotation * support functional)
          ∂orthogonalProbabilityMeasure n| ≤
        ∫ rotation,
          |kernel.weight rotation *
              support (rotateFunctional rotation functional) -
            kernel.weight rotation * support functional|
          ∂orthogonalProbabilityMeasure n :=
      abs_integral_le_integral_abs
    _ ≤ ∫ rotation,
          kernel.weight rotation *
            (support.bound * ‖functional‖ * rotationDisplacement rotation)
          ∂orthogonalProbabilityMeasure n := by
      apply integral_mono_ae
      · exact (kernel.integrable_integrand support functional).sub
          (by
            simpa only [mul_comm] using kernel.integrable_weight.const_mul
              (support functional)) |>.abs
      · have hintegrable := kernel.integrable_weight_mul_rotationDisplacement
        exact hintegrable.const_mul (support.bound * ‖functional‖) |>.congr
          (Filter.Eventually.of_forall fun rotation => by ring)
      filter_upwards with rotation
      rw [← mul_sub, abs_mul,
        abs_of_nonneg (kernel.weight_nonnegative rotation)]
      calc
        kernel.weight rotation *
            |support (rotateFunctional rotation functional) -
              support functional| ≤
            kernel.weight rotation *
              (support.bound *
                ‖rotateFunctional rotation functional - functional‖) :=
          mul_le_mul_of_nonneg_left
            (support.abs_sub_le _ _) (kernel.weight_nonnegative rotation)
        _ ≤ kernel.weight rotation *
            (support.bound * ‖functional‖ * rotationDisplacement rotation) := by
          apply mul_le_mul_of_nonneg_left _ (kernel.weight_nonnegative rotation)
          calc
            support.bound *
                ‖rotateFunctional rotation functional - functional‖ ≤
                support.bound *
                  (‖functional‖ * rotationDisplacement rotation) :=
              mul_le_mul_of_nonneg_left
                (norm_rotateFunctional_sub_le rotation functional)
                support.bound_nonnegative
            _ = support.bound * ‖functional‖ *
                rotationDisplacement rotation := by ring
    _ = support.bound * ‖functional‖ * kernel.radius := by
      calc
        (∫ rotation,
            kernel.weight rotation *
              (support.bound * ‖functional‖ * rotationDisplacement rotation)
            ∂orthogonalProbabilityMeasure n) =
            (support.bound * ‖functional‖) *
              ∫ rotation,
                kernel.weight rotation * rotationDisplacement rotation
                ∂orthogonalProbabilityMeasure n := by
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards with rotation
          ring
        _ = support.bound * ‖functional‖ * kernel.radius := rfl

theorem dist_averageSupport_body_le {n : ℕ}
    (kernel : OrthogonalAveragingKernel n)
    (support : CenteredSublinearSupport n) :
    dist (kernel.averageSupport support).body support.body ≤
      support.bound * kernel.radius := by
  apply dist_convexBody_le_of_dualSupport_le _ _
    (support.bound * kernel.radius)
    (mul_nonneg support.bound_nonnegative kernel.radius_nonnegative)
  · intro functional
    rw [(kernel.averageSupport support).dualSupport_body,
      support.dualSupport_body]
    have herror := kernel.abs_averageSupport_sub_le support functional
    rw [abs_le] at herror
    nlinarith [norm_nonneg functional]
  · intro functional
    rw [(kernel.averageSupport support).dualSupport_body,
      support.dualSupport_body]
    have herror := kernel.abs_averageSupport_sub_le support functional
    rw [abs_le] at herror
    nlinarith [norm_nonneg functional]

end OrthogonalAveragingKernel

noncomputable def orthogonalDeviation {n : ℕ}
    (rotation : OrthogonalGroup n) : ℝ :=
  ∑ row : Fin n, ∑ column : Fin n,
    (rotation.1 row column -
      (1 : Matrix (Fin n) (Fin n) ℝ) row column) ^ 2

theorem orthogonalDeviation_eq_trace {n : ℕ}
    (rotation : OrthogonalGroup n) :
    orthogonalDeviation rotation =
      2 * n - 2 * Matrix.trace rotation.1 := by
  have horthogonal :
      rotation.1 * Matrix.transpose rotation.1 = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp rotation.property
  have hrow (row : Fin n) :
      ∑ column : Fin n, rotation.1 row column ^ 2 = 1 := by
    have hentry := congr_fun (congr_fun horthogonal row) row
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      if_pos, pow_two] using hentry
  rw [orthogonalDeviation, Matrix.trace]
  simp_rw [sub_sq]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp [hrow, Matrix.one_apply, Matrix.diag]
  rw [← Finset.mul_sum]
  ring

theorem orthogonalDeviation_conj {n : ℕ}
    (conjugator rotation : OrthogonalGroup n) :
    orthogonalDeviation (conjugator * rotation * conjugator⁻¹) =
      orthogonalDeviation rotation := by
  rw [orthogonalDeviation_eq_trace, orthogonalDeviation_eq_trace]
  congr 2
  change Matrix.trace
      (conjugator.1 * rotation.1 * (conjugator⁻¹).1) =
    Matrix.trace rotation.1
  rw [Matrix.trace_mul_cycle]
  change Matrix.trace ((conjugator⁻¹ * conjugator * rotation).1) = _
  rw [inv_mul_cancel, one_mul]

theorem orthogonalDeviation_nonnegative {n : ℕ}
    (rotation : OrthogonalGroup n) :
    0 ≤ orthogonalDeviation rotation := by
  apply Finset.sum_nonneg
  intro row _
  exact Finset.sum_nonneg fun column _ => sq_nonneg _

@[simp] theorem orthogonalDeviation_one {n : ℕ} :
    orthogonalDeviation (1 : OrthogonalGroup n) = 0 := by
  simp [orthogonalDeviation]

theorem orthogonalDeviation_le {n : ℕ}
    (rotation : OrthogonalGroup n) :
    orthogonalDeviation rotation ≤ 4 * (n : ℝ) ^ 2 := by
  have hterm (row column : Fin n) :
      (rotation.1 row column -
        (1 : Matrix (Fin n) (Fin n) ℝ) row column) ^ 2 ≤ 4 := by
    have hrotation : |rotation.1 row column| ≤ 1 := by
      simpa only [Real.norm_eq_abs] using
        entry_norm_bound_of_unitary rotation.property row column
    have hone :
        |(1 : Matrix (Fin n) (Fin n) ℝ) row column| ≤ 1 := by
      simp only [Matrix.one_apply]
      split_ifs <;> norm_num
    have habs :
        |rotation.1 row column -
          (1 : Matrix (Fin n) (Fin n) ℝ) row column| ≤ 2 := by
      calc
        |rotation.1 row column -
            (1 : Matrix (Fin n) (Fin n) ℝ) row column| ≤
            |rotation.1 row column| +
              |(1 : Matrix (Fin n) (Fin n) ℝ) row column| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hrotation hone
        _ = 2 := by norm_num
    calc
      (rotation.1 row column -
          (1 : Matrix (Fin n) (Fin n) ℝ) row column) ^ 2 ≤
          (2 : ℝ) ^ 2 := sq_le_sq.mpr (by simpa using habs)
      _ = 4 := by norm_num
  calc
    orthogonalDeviation rotation ≤
        ∑ _row : Fin n, ∑ _column : Fin n, (4 : ℝ) := by
      apply Finset.sum_le_sum
      intro row _
      exact Finset.sum_le_sum fun column _ => hterm row column
    _ = 4 * (n : ℝ) ^ 2 := by simp; ring

theorem orthogonalDeviation_eq_zero_iff {n : ℕ}
    (rotation : OrthogonalGroup n) :
    orthogonalDeviation rotation = 0 ↔ rotation = 1 := by
  constructor
  · intro hzero
    apply Subtype.ext
    ext row column
    have houter := (Finset.sum_eq_zero_iff_of_nonneg
      (fun row _ => Finset.sum_nonneg fun column _ => sq_nonneg
        (rotation.1 row column -
          (1 : Matrix (Fin n) (Fin n) ℝ) row column))).mp hzero row
      (Finset.mem_univ row)
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg
      (fun column _ => sq_nonneg
        (rotation.1 row column -
          (1 : Matrix (Fin n) (Fin n) ℝ) row column))).mp houter column
      (Finset.mem_univ column)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hinner)
  · rintro rfl
    exact orthogonalDeviation_one

theorem continuous_orthogonalDeviation (n : ℕ) :
    Continuous (@orthogonalDeviation n) := by
  unfold orthogonalDeviation
  apply continuous_finsetSum
  intro row _
  apply continuous_finsetSum
  intro column _
  have hrow : Continuous
      (fun rotation : OrthogonalGroup n => rotation.1 row) :=
    (continuous_apply row).comp continuous_subtype_val
  have hentry : Continuous
      (fun rotation : OrthogonalGroup n => rotation.1 row column) :=
    (continuous_apply column).comp hrow
  exact (hentry.sub continuous_const).pow 2

noncomputable def orthogonalPowerCeiling (n : ℕ) : ℝ :=
  4 * (n : ℝ) ^ 2 + 1

noncomputable def orthogonalPowerBase {n : ℕ}
    (rotation : OrthogonalGroup n) : ℝ :=
  orthogonalPowerCeiling n - orthogonalDeviation rotation

theorem orthogonalPowerBase_conj {n : ℕ}
    (conjugator rotation : OrthogonalGroup n) :
    orthogonalPowerBase (conjugator * rotation * conjugator⁻¹) =
      orthogonalPowerBase rotation := by
  unfold orthogonalPowerBase
  rw [orthogonalDeviation_conj]

theorem orthogonalPowerCeiling_pos (n : ℕ) :
    0 < orthogonalPowerCeiling n := by
  unfold orthogonalPowerCeiling
  positivity

theorem orthogonalPowerBase_le_ceiling {n : ℕ}
    (rotation : OrthogonalGroup n) :
    orthogonalPowerBase rotation ≤ orthogonalPowerCeiling n := by
  unfold orthogonalPowerBase
  linarith [orthogonalDeviation_nonnegative rotation]

theorem one_le_orthogonalPowerBase {n : ℕ}
    (rotation : OrthogonalGroup n) :
    1 ≤ orthogonalPowerBase rotation := by
  unfold orthogonalPowerBase orthogonalPowerCeiling
  linarith [orthogonalDeviation_le rotation]

@[simp] theorem orthogonalPowerBase_one {n : ℕ} :
    orthogonalPowerBase (1 : OrthogonalGroup n) =
      orthogonalPowerCeiling n := by
  simp [orthogonalPowerBase]

theorem orthogonalPowerBase_eq_ceiling_iff {n : ℕ}
    (rotation : OrthogonalGroup n) :
    orthogonalPowerBase rotation = orthogonalPowerCeiling n ↔ rotation = 1 := by
  rw [orthogonalPowerBase]
  constructor
  · intro heq
    apply (orthogonalDeviation_eq_zero_iff rotation).mp
    linarith
  · rintro rfl
    simp

theorem continuous_orthogonalPowerBase (n : ℕ) :
    Continuous (@orthogonalPowerBase n) :=
  continuous_const.sub (continuous_orthogonalDeviation n)

noncomputable def orthogonalPowerMass (n index : ℕ) : ℝ :=
  ∫ rotation : OrthogonalGroup n, orthogonalPowerBase rotation ^ index
    ∂orthogonalProbabilityMeasure n

abbrev OrthogonalCoordinateIndex (n : ℕ) := Fin n × Fin n

noncomputable def orthogonalTranslatedTracePolynomial {n : ℕ}
    (left : OrthogonalGroup n) :
    MvPolynomial (OrthogonalCoordinateIndex n) ℝ :=
  ∑ row : Fin n, ∑ column : Fin n,
    MvPolynomial.C (left.1 row column) *
      MvPolynomial.X (row, column)

@[simp] theorem eval_orthogonalTranslatedTracePolynomial {n : ℕ}
    (left rotation : OrthogonalGroup n) :
    MvPolynomial.eval (fun coordinate : OrthogonalCoordinateIndex n =>
      rotation.1 coordinate.1 coordinate.2)
      (orthogonalTranslatedTracePolynomial left) =
      Matrix.trace (left.1 * (rotation⁻¹).1) := by
  rw [orthogonalTranslatedTracePolynomial, map_sum, Matrix.trace]
  apply Finset.sum_congr rfl
  intro row _
  rw [map_sum, Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro column _
  simp

noncomputable def translatedEvenPowerPolynomial {n : ℕ}
    (index : ℕ) (left : OrthogonalGroup n) :
    MvPolynomial (OrthogonalCoordinateIndex n) ℝ :=
  let constant := orthogonalPowerCeiling n - 2 * n
  let tracePolynomial := orthogonalTranslatedTracePolynomial left
  MvPolynomial.C ((2 * orthogonalPowerMass n index)⁻¹) *
    ((MvPolynomial.C constant +
        MvPolynomial.C 2 * tracePolynomial) ^ index +
      (MvPolynomial.C constant +
        MvPolynomial.C (-2) * tracePolynomial) ^ index)

theorem translatedEvenPowerPolynomial_mem_restrictTotalDegree {n : ℕ}
    (index : ℕ) (left : OrthogonalGroup n) :
    translatedEvenPowerPolynomial index left ∈
      MvPolynomial.restrictTotalDegree
        (OrthogonalCoordinateIndex n) ℝ index := by
  rw [MvPolynomial.mem_restrictTotalDegree]
  unfold translatedEvenPowerPolynomial
  have htrace :
      (orthogonalTranslatedTracePolynomial left).totalDegree ≤ 1 := by
    unfold orthogonalTranslatedTracePolynomial
    apply MvPolynomial.totalDegree_finsetSum_le
    intro row _
    apply MvPolynomial.totalDegree_finsetSum_le
    intro column _
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have haffinePlus :
      (MvPolynomial.C (orthogonalPowerCeiling n - 2 * (n : ℝ)) +
        MvPolynomial.C 2 *
          orthogonalTranslatedTracePolynomial left).totalDegree ≤ 1 := by
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le
      (by rw [MvPolynomial.totalDegree_C]; exact zero_le)
      ((MvPolynomial.totalDegree_mul _ _).trans (by simpa using htrace)))
  have haffineMinus :
      (MvPolynomial.C (orthogonalPowerCeiling n - 2 * (n : ℝ)) +
        MvPolynomial.C (-2) *
          orthogonalTranslatedTracePolynomial left).totalDegree ≤ 1 := by
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le
      (by rw [MvPolynomial.totalDegree_C]; exact zero_le)
      ((MvPolynomial.totalDegree_mul _ _).trans (by simpa using htrace)))
  have hplusPower :
      ((MvPolynomial.C (orthogonalPowerCeiling n - 2 * (n : ℝ)) +
        MvPolynomial.C 2 * orthogonalTranslatedTracePolynomial left) ^ index
          |>.totalDegree) ≤ index := by
    exact (MvPolynomial.totalDegree_pow _ _).trans
      ((Nat.mul_le_mul_left index haffinePlus).trans (by simp))
  have hminusPower :
      ((MvPolynomial.C (orthogonalPowerCeiling n - 2 * (n : ℝ)) +
        MvPolynomial.C (-2) * orthogonalTranslatedTracePolynomial left) ^ index
          |>.totalDegree) ≤ index := by
    exact (MvPolynomial.totalDegree_pow _ _).trans
      ((Nat.mul_le_mul_left index haffineMinus).trans (by simp))
  have hsum :
      (((MvPolynomial.C (orthogonalPowerCeiling n - 2 * (n : ℝ)) +
          MvPolynomial.C 2 * orthogonalTranslatedTracePolynomial left) ^ index +
        (MvPolynomial.C (orthogonalPowerCeiling n - 2 * (n : ℝ)) +
          MvPolynomial.C (-2) * orthogonalTranslatedTracePolynomial left) ^ index
            |>.totalDegree)) ≤ index :=
    (MvPolynomial.totalDegree_add _ _).trans
      (max_le hplusPower hminusPower)
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact hsum)

theorem integrable_orthogonalPower {n index : ℕ} :
    Integrable (fun rotation : OrthogonalGroup n =>
      orthogonalPowerBase rotation ^ index)
      (orthogonalProbabilityMeasure n) := by
  apply integrableOn_univ.mp
  exact ((continuous_orthogonalPowerBase n).pow index).continuousOn
    |>.integrableOn_compact
      (μ := orthogonalProbabilityMeasure n) isCompact_univ

theorem one_le_orthogonalPowerMass (n index : ℕ) :
    1 ≤ orthogonalPowerMass n index := by
  rw [show (1 : ℝ) = ∫ _rotation : OrthogonalGroup n, (1 : ℝ)
      ∂orthogonalProbabilityMeasure n by simp]
  apply integral_mono_ae
  · exact integrable_const 1
  · exact integrable_orthogonalPower
  filter_upwards with rotation
  exact one_le_pow₀ (one_le_orthogonalPowerBase rotation)

theorem orthogonalPowerMass_pos (n index : ℕ) :
    0 < orthogonalPowerMass n index :=
  zero_lt_one.trans_le (one_le_orthogonalPowerMass n index)

noncomputable def orthogonalPowerWeight (n index : ℕ)
    (rotation : OrthogonalGroup n) : ℝ :=
  orthogonalPowerBase rotation ^ index / orthogonalPowerMass n index

theorem continuous_orthogonalPowerWeight (n index : ℕ) :
    Continuous (orthogonalPowerWeight n index) := by
  exact ((continuous_orthogonalPowerBase n).pow index).div_const _

theorem orthogonalPowerWeight_nonnegative (n index : ℕ)
    (rotation : OrthogonalGroup n) :
    0 ≤ orthogonalPowerWeight n index rotation := by
  exact div_nonneg
    (pow_nonneg (zero_le_one.trans (one_le_orthogonalPowerBase rotation)) _)
    (orthogonalPowerMass_pos n index).le

theorem integral_orthogonalPowerWeight (n index : ℕ) :
    (∫ rotation, orthogonalPowerWeight n index rotation
      ∂orthogonalProbabilityMeasure n) = 1 := by
  rw [show (fun rotation => orthogonalPowerWeight n index rotation) =
      fun rotation : OrthogonalGroup n =>
        orthogonalPowerBase rotation ^ index /
          orthogonalPowerMass n index by rfl,
    integral_div]
  change orthogonalPowerMass n index / orthogonalPowerMass n index = 1
  exact div_self (orthogonalPowerMass_pos n index).ne'

noncomputable def orthogonalPowerKernel (n index : ℕ) :
    OrthogonalAveragingKernel n where
  weight := orthogonalPowerWeight n index
  continuous_weight := continuous_orthogonalPowerWeight n index
  weight_nonnegative := orthogonalPowerWeight_nonnegative n index
  integral_weight := integral_orthogonalPowerWeight n index

noncomputable def evenOrthogonalPowerKernel (n index : ℕ) :
    EvenOrthogonalAveragingKernel n :=
  (orthogonalPowerKernel n index).evenize

@[simp] theorem evenOrthogonalPowerKernel_weight (n index : ℕ)
    (rotation : OrthogonalGroup n) :
    (evenOrthogonalPowerKernel n index).weight rotation =
      ((orthogonalPowerBase rotation ^ index /
          orthogonalPowerMass n index) +
        (orthogonalPowerBase (-rotation) ^ index /
          orthogonalPowerMass n index)) / 2 :=
  rfl

@[simp] theorem eval_translatedEvenPowerPolynomial {n : ℕ}
    (index : ℕ) (left rotation : OrthogonalGroup n) :
    MvPolynomial.eval (fun coordinate : OrthogonalCoordinateIndex n =>
      rotation.1 coordinate.1 coordinate.2)
      (translatedEvenPowerPolynomial index left) =
      (evenOrthogonalPowerKernel n index).weight (left * rotation⁻¹) := by
  rw [translatedEvenPowerPolynomial]
  simp only [map_mul, MvPolynomial.eval_C, map_add, map_pow,
    eval_orthogonalTranslatedTracePolynomial,
    evenOrthogonalPowerKernel_weight]
  rw [orthogonalPowerBase, orthogonalDeviation_eq_trace]
  rw [orthogonalPowerBase, orthogonalDeviation_eq_trace]
  rw [show (left * rotation⁻¹).1 = left.1 * (rotation⁻¹).1 by rfl]
  rw [show (-(left * rotation⁻¹)).1 =
    -(left.1 * (rotation⁻¹).1) by rfl]
  rw [Matrix.trace_neg]
  have hmass : orthogonalPowerMass n index ≠ 0 :=
    (orthogonalPowerMass_pos n index).ne'
  field_simp
  ring

theorem evenOrthogonalPowerKernel_weight_conj {n index : ℕ}
    (conjugator rotation : OrthogonalGroup n) :
    (evenOrthogonalPowerKernel n index).weight
      (conjugator * rotation * conjugator⁻¹) =
    (evenOrthogonalPowerKernel n index).weight rotation := by
  rw [evenOrthogonalPowerKernel_weight, evenOrthogonalPowerKernel_weight,
    orthogonalPowerBase_conj]
  have hneg :
      -(conjugator * rotation * conjugator⁻¹) =
        conjugator * (-rotation) * conjugator⁻¹ := by
    simp [mul_assoc]
  rw [hneg, orthogonalPowerBase_conj]

theorem evenOrthogonalPowerKernel_averageSupport_body {n : ℕ}
    (index : ℕ) (support : CenteredSublinearSupport n) :
    ((evenOrthogonalPowerKernel n index).toOrthogonalAveragingKernel
      |>.averageSupport support).body =
      ((orthogonalPowerKernel n index).averageSupport support).body :=
  (orthogonalPowerKernel n index).evenize_averageSupport_body support

@[simp] theorem orthogonalPowerKernel_weight (n index : ℕ)
    (rotation : OrthogonalGroup n) :
    (orthogonalPowerKernel n index).weight rotation =
      orthogonalPowerBase rotation ^ index /
      orthogonalPowerMass n index :=
  rfl

theorem rotationDisplacement_le_two {n : ℕ}
    (rotation : OrthogonalGroup n) :
    OrthogonalAveragingKernel.rotationDisplacement rotation ≤ 2 := by
  unfold OrthogonalAveragingKernel.rotationDisplacement
  calc
    ‖(orthogonalAction rotation : E n →L[ℝ] E n) - 1‖ ≤
        ‖(orthogonalAction rotation : E n →L[ℝ] E n)‖ +
          ‖(1 : E n →L[ℝ] E n)‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add
      (orthogonalAction rotation).toLinearIsometry.norm_toContinuousLinearMap_le
      (LinearIsometryEquiv.refl ℝ (E n)).toLinearIsometry.norm_toContinuousLinearMap_le
    _ = 2 := by norm_num

noncomputable def orthogonalPowerNumerator (n index : ℕ) : ℝ :=
  ∫ rotation : OrthogonalGroup n,
    orthogonalPowerBase rotation ^ index *
      OrthogonalAveragingKernel.rotationDisplacement rotation
    ∂orthogonalProbabilityMeasure n

theorem integrable_orthogonalPowerNumerator {n index : ℕ} :
    Integrable (fun rotation : OrthogonalGroup n =>
      orthogonalPowerBase rotation ^ index *
        OrthogonalAveragingKernel.rotationDisplacement rotation)
      (orthogonalProbabilityMeasure n) := by
  apply integrableOn_univ.mp
  exact (((continuous_orthogonalPowerBase n).pow index).mul
    (OrthogonalAveragingKernel.continuous_rotationDisplacement n)).continuousOn
      |>.integrableOn_compact
        (μ := orthogonalProbabilityMeasure n) isCompact_univ

theorem orthogonalPowerNumerator_nonnegative (n index : ℕ) :
    0 ≤ orthogonalPowerNumerator n index := by
  apply integral_nonneg
  intro rotation
  exact mul_nonneg
    (pow_nonneg (zero_le_one.trans (one_le_orthogonalPowerBase rotation)) _)
    (OrthogonalAveragingKernel.rotationDisplacement_nonnegative rotation)

theorem orthogonalPowerKernel_radius_eq (n index : ℕ) :
    (orthogonalPowerKernel n index).radius =
      orthogonalPowerNumerator n index / orthogonalPowerMass n index := by
  rw [OrthogonalAveragingKernel.radius]
  change (∫ rotation : OrthogonalGroup n,
      (orthogonalPowerBase rotation ^ index /
          orthogonalPowerMass n index) *
        OrthogonalAveragingKernel.rotationDisplacement rotation
      ∂orthogonalProbabilityMeasure n) = _
  rw [show (fun rotation : OrthogonalGroup n =>
      (orthogonalPowerBase rotation ^ index /
          orthogonalPowerMass n index) *
        OrthogonalAveragingKernel.rotationDisplacement rotation) =
      fun rotation =>
        (orthogonalPowerBase rotation ^ index *
          OrthogonalAveragingKernel.rotationDisplacement rotation) /
            orthogonalPowerMass n index by
    funext rotation
    ring]
  rw [integral_div]
  rfl

theorem orthogonalProbabilityMeasure_pos_of_isOpen {n : ℕ}
    {set : Set (OrthogonalGroup n)} (hopen : IsOpen set)
    (hnonempty : set.Nonempty) :
    0 < (orthogonalProbabilityMeasure n).real set := by
  have hprobability : 0 < orthogonalProbabilityMeasure n set :=
    hopen.measure_pos (orthogonalProbabilityMeasure n) hnonempty
  exact ENNReal.toReal_pos hprobability.ne'
    (measure_ne_top (orthogonalProbabilityMeasure n) set)

theorem tendsto_orthogonalPowerKernel_radius (n : ℕ) :
    Tendsto (fun index => (orthogonalPowerKernel n index).radius)
      atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro lower hlower
    filter_upwards with index
    exact hlower.trans_le (orthogonalPowerKernel n index).radius_nonnegative
  · intro epsilon hepsilon
    let localRadius : ℝ := min (epsilon / 2) 1
    have hlocalRadiusPos : 0 < localRadius := by
      dsimp only [localRadius]
      exact lt_min (half_pos hepsilon) zero_lt_one
    have hlocalRadiusLe : localRadius ≤ epsilon / 2 :=
      min_le_left _ _
    have hlocalRadiusLt : localRadius < epsilon :=
      hlocalRadiusLe.trans_lt (half_lt_self hepsilon)
    let far : Set (OrthogonalGroup n) :=
      {rotation | localRadius ≤
        OrthogonalAveragingKernel.rotationDisplacement rotation}
    have hfarClosed : IsClosed far := by
      exact isClosed_le continuous_const
        (OrthogonalAveragingKernel.continuous_rotationDisplacement n)
    by_cases hfarNonempty : far.Nonempty
    · obtain ⟨maximizer, hmaximizerFar, hmaximizer⟩ :=
        hfarClosed.isCompact.exists_isMaxOn hfarNonempty
          (continuous_orthogonalPowerBase n).continuousOn
      let maximum := orthogonalPowerBase maximizer
      have hmaximumLe : maximum ≤ orthogonalPowerCeiling n :=
        orthogonalPowerBase_le_ceiling maximizer
      have hmaximizerNe : maximizer ≠ 1 := by
        intro heq
        subst maximizer
        change localRadius ≤
          OrthogonalAveragingKernel.rotationDisplacement
            (1 : OrthogonalGroup n) at hmaximizerFar
        rw [OrthogonalAveragingKernel.rotationDisplacement_one] at hmaximizerFar
        linarith
      have hmaximumLt : maximum < orthogonalPowerCeiling n :=
        lt_of_le_of_ne hmaximumLe fun heq =>
          hmaximizerNe
            ((orthogonalPowerBase_eq_ceiling_iff maximizer).mp heq)
      have hmaximumNonnegative : 0 ≤ maximum :=
        zero_le_one.trans (one_le_orthogonalPowerBase maximizer)
      let midpoint := (maximum + orthogonalPowerCeiling n) / 2
      have hmaximumMidpoint : maximum < midpoint := by
        dsimp only [midpoint]
        linarith
      have hmidpointCeiling : midpoint < orthogonalPowerCeiling n := by
        dsimp only [midpoint]
        linarith
      have hmidpointPos : 0 < midpoint :=
        hmaximumNonnegative.trans_lt hmaximumMidpoint
      let near : Set (OrthogonalGroup n) :=
        {rotation | midpoint < orthogonalPowerBase rotation}
      have hnearOpen : IsOpen near :=
        isOpen_lt continuous_const (continuous_orthogonalPowerBase n)
      have hnearNonempty : near.Nonempty := by
        refine ⟨1, ?_⟩
        change midpoint < orthogonalPowerBase (1 : OrthogonalGroup n)
        rw [orthogonalPowerBase_one]
        exact hmidpointCeiling
      let nearMass := (orthogonalProbabilityMeasure n).real near
      have hnearMassPos : 0 < nearMass :=
        orthogonalProbabilityMeasure_pos_of_isOpen hnearOpen hnearNonempty
      have hmassLower (index : ℕ) :
          nearMass * midpoint ^ index ≤ orthogonalPowerMass n index := by
        rw [orthogonalPowerMass]
        calc
          nearMass * midpoint ^ index =
              ∫ rotation : OrthogonalGroup n,
                near.indicator (fun _ => midpoint ^ index) rotation
                ∂orthogonalProbabilityMeasure n := by
            rw [integral_indicator_const _ hnearOpen.measurableSet]
            rfl
          _ ≤ ∫ rotation : OrthogonalGroup n,
              orthogonalPowerBase rotation ^ index
              ∂orthogonalProbabilityMeasure n := by
            apply integral_mono_ae
            · exact (integrable_const (midpoint ^ index)).indicator
                hnearOpen.measurableSet
            · exact integrable_orthogonalPower
            filter_upwards with rotation
            by_cases hrotation : rotation ∈ near
            · rw [Set.indicator_of_mem hrotation]
              exact pow_le_pow_left₀ hmidpointPos.le hrotation.le index
            · rw [Set.indicator_of_notMem hrotation]
              exact pow_nonneg
                (zero_le_one.trans (one_le_orthogonalPowerBase rotation)) _
      have hnumeratorUpper (index : ℕ) :
          orthogonalPowerNumerator n index ≤
            localRadius * orthogonalPowerMass n index +
              2 * maximum ^ index := by
        rw [orthogonalPowerNumerator, orthogonalPowerMass]
        calc
          (∫ rotation : OrthogonalGroup n,
              orthogonalPowerBase rotation ^ index *
                OrthogonalAveragingKernel.rotationDisplacement rotation
              ∂orthogonalProbabilityMeasure n) ≤
              ∫ rotation : OrthogonalGroup n,
                (localRadius * orthogonalPowerBase rotation ^ index +
                  2 * maximum ^ index)
                ∂orthogonalProbabilityMeasure n := by
            apply integral_mono_ae
            · exact integrable_orthogonalPowerNumerator
            · exact integrable_orthogonalPower.const_mul localRadius |>.add
                (integrable_const (2 * maximum ^ index))
            filter_upwards with rotation
            by_cases hrotation :
                OrthogonalAveragingKernel.rotationDisplacement rotation <
                  localRadius
            · calc
                orthogonalPowerBase rotation ^ index *
                    OrthogonalAveragingKernel.rotationDisplacement rotation ≤
                    orthogonalPowerBase rotation ^ index * localRadius :=
                  mul_le_mul_of_nonneg_left hrotation.le
                    (pow_nonneg
                      (zero_le_one.trans
                        (one_le_orthogonalPowerBase rotation)) _)
                _ ≤ localRadius * orthogonalPowerBase rotation ^ index +
                    2 * maximum ^ index := by
                  rw [mul_comm]
                  exact le_add_of_nonneg_right
                    (mul_nonneg (by norm_num) (pow_nonneg hmaximumNonnegative _))
            · have hrotationFar : rotation ∈ far := by
                exact le_of_not_gt hrotation
              have hbaseLe : orthogonalPowerBase rotation ≤ maximum :=
                hmaximizer hrotationFar
              have hpowerLe : orthogonalPowerBase rotation ^ index ≤
                  maximum ^ index :=
                pow_le_pow_left₀
                  (zero_le_one.trans (one_le_orthogonalPowerBase rotation))
                  hbaseLe index
              calc
                orthogonalPowerBase rotation ^ index *
                    OrthogonalAveragingKernel.rotationDisplacement rotation ≤
                    orthogonalPowerBase rotation ^ index * 2 :=
                  mul_le_mul_of_nonneg_left (rotationDisplacement_le_two rotation)
                    (pow_nonneg
                      (zero_le_one.trans
                        (one_le_orthogonalPowerBase rotation)) _)
                _ ≤ 2 * maximum ^ index := by
                  nlinarith
                _ ≤ localRadius * orthogonalPowerBase rotation ^ index +
                    2 * maximum ^ index :=
                  le_add_of_nonneg_left
                    (mul_nonneg hlocalRadiusPos.le
                      (pow_nonneg
                        (zero_le_one.trans
                          (one_le_orthogonalPowerBase rotation)) _))
          _ = localRadius *
                (∫ rotation : OrthogonalGroup n,
                  orthogonalPowerBase rotation ^ index
                  ∂orthogonalProbabilityMeasure n) +
              2 * maximum ^ index := by
            rw [integral_add, integral_const_mul, integral_const]
            · simp
            · exact integrable_orthogonalPower.const_mul localRadius
            · exact integrable_const (2 * maximum ^ index)
      let ratio := maximum / midpoint
      have hratioNonnegative : 0 ≤ ratio :=
        div_nonneg hmaximumNonnegative hmidpointPos.le
      have hratioLtOne : ratio < 1 :=
        (div_lt_one hmidpointPos).mpr hmaximumMidpoint
      have hradiusBound (index : ℕ) :
          (orthogonalPowerKernel n index).radius ≤
            localRadius + (2 / nearMass) * ratio ^ index := by
        rw [orthogonalPowerKernel_radius_eq]
        apply (div_le_iff₀ (orthogonalPowerMass_pos n index)).mpr
        calc
          orthogonalPowerNumerator n index ≤
              localRadius * orthogonalPowerMass n index +
                2 * maximum ^ index := hnumeratorUpper index
          _ ≤ localRadius * orthogonalPowerMass n index +
              ((2 / nearMass) * ratio ^ index) *
                orthogonalPowerMass n index := by
            apply add_le_add le_rfl
            calc
                2 * maximum ^ index =
                    ((2 / nearMass) * ratio ^ index) *
                      (nearMass * midpoint ^ index) := by
                  dsimp only [ratio]
                  rw [div_pow]
                  field_simp [hnearMassPos.ne', hmidpointPos.ne']
                _ ≤ ((2 / nearMass) * ratio ^ index) *
                    orthogonalPowerMass n index :=
                  mul_le_mul_of_nonneg_left (hmassLower index)
                    (mul_nonneg (div_nonneg (by norm_num) hnearMassPos.le)
                      (pow_nonneg hratioNonnegative _))
          _ = (localRadius + (2 / nearMass) * ratio ^ index) *
              orthogonalPowerMass n index := by ring
      have herror : Tendsto
          (fun index : ℕ => (2 / nearMass) * ratio ^ index)
          atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hratioNonnegative hratioLtOne).const_mul
            (2 / nearMass)
      have heventuallyError : ∀ᶠ index : ℕ in atTop,
          (2 / nearMass) * ratio ^ index < epsilon / 2 :=
        herror.eventually (Iio_mem_nhds (half_pos hepsilon))
      filter_upwards [heventuallyError] with index hindex
      exact (hradiusBound index).trans_lt (by linarith)
    · have hall (rotation : OrthogonalGroup n) :
          OrthogonalAveragingKernel.rotationDisplacement rotation <
            localRadius := by
        by_contra hnot
        apply hfarNonempty
        exact ⟨rotation, le_of_not_gt hnot⟩
      have hradiusLe (index : ℕ) :
          (orthogonalPowerKernel n index).radius ≤ localRadius := by
        rw [OrthogonalAveragingKernel.radius]
        calc
          (∫ rotation,
              (orthogonalPowerKernel n index).weight rotation *
                OrthogonalAveragingKernel.rotationDisplacement rotation
              ∂orthogonalProbabilityMeasure n) ≤
              ∫ rotation,
                (orthogonalPowerKernel n index).weight rotation * localRadius
                ∂orthogonalProbabilityMeasure n := by
            apply integral_mono_ae
            · exact (orthogonalPowerKernel n index).integrable_weight_mul_rotationDisplacement
            · simpa only [mul_comm] using
                (orthogonalPowerKernel n index).integrable_weight.const_mul localRadius
            filter_upwards with rotation
            exact mul_le_mul_of_nonneg_left (hall rotation).le
              ((orthogonalPowerKernel n index).weight_nonnegative rotation)
          _ = localRadius :=
            (orthogonalPowerKernel n index).integral_weight_mul_const localRadius
      filter_upwards with index
      exact (hradiusLe index).trans_lt hlocalRadiusLt

noncomputable def finiteLpCenteredSupport {n : ℕ}
    (vertices : Finset (E n)) (exponentIndex : ℕ) :
    CenteredSublinearSupport n :=
  CenteredSublinearSupport.normPullback
    (finiteLpEvaluation vertices exponentIndex)

@[simp] theorem finiteLpCenteredSupport_apply {n : ℕ}
    (vertices : Finset (E n)) (exponentIndex : ℕ)
    (functional : StrongDual ℝ (E n)) :
    finiteLpCenteredSupport vertices exponentIndex functional =
      ‖finiteLpEvaluation vertices exponentIndex functional‖ :=
  rfl

theorem finiteLpCenteredSupport_body {n : ℕ}
    (vertices : Finset (E n)) (exponentIndex : ℕ) :
    (finiteLpCenteredSupport vertices exponentIndex).body =
      finiteLpBody vertices exponentIndex :=
  rfl

noncomputable def orthogonalPowerSmoothedFiniteLpBody {n : ℕ}
    (vertices : Finset (E n)) (exponentIndex smoothingIndex : ℕ) :
    ConvexBody (E n) :=
  ((orthogonalPowerKernel n smoothingIndex).averageSupport
    (finiteLpCenteredSupport vertices exponentIndex)).body

theorem convexBodyDualSupport_orthogonalPowerSmoothedFiniteLpBody {n : ℕ}
    (vertices : Finset (E n)) (exponentIndex smoothingIndex : ℕ)
    (functional : StrongDual ℝ (E n)) :
    convexBodyDualSupport
        (orthogonalPowerSmoothedFiniteLpBody vertices exponentIndex smoothingIndex)
        functional =
      ∫ rotation : OrthogonalGroup n,
        (orthogonalPowerBase rotation ^ smoothingIndex /
            orthogonalPowerMass n smoothingIndex) *
          ‖finiteLpEvaluation vertices exponentIndex
            (rotateFunctional rotation functional)‖
        ∂orthogonalProbabilityMeasure n := by
  rw [orthogonalPowerSmoothedFiniteLpBody,
    CenteredSublinearSupport.dualSupport_body,
    OrthogonalAveragingKernel.averageSupport_apply]
  rfl

theorem negBody_orthogonalPowerSmoothedFiniteLpBody {n : ℕ}
    (vertices : Finset (E n)) (exponentIndex smoothingIndex : ℕ) :
    negBody (orthogonalPowerSmoothedFiniteLpBody
      vertices exponentIndex smoothingIndex) =
      orthogonalPowerSmoothedFiniteLpBody
        vertices exponentIndex smoothingIndex :=
  ((orthogonalPowerKernel n smoothingIndex).averageSupport
    (finiteLpCenteredSupport vertices exponentIndex)).negBody_body

theorem dist_orthogonalPowerSmoothedFiniteLpBody_le {n : ℕ}
    (vertices : Finset (E n)) (exponentIndex smoothingIndex : ℕ) :
    dist (orthogonalPowerSmoothedFiniteLpBody
        vertices exponentIndex smoothingIndex)
      (finiteLpBody vertices exponentIndex) ≤
        ‖finiteLpEvaluation vertices exponentIndex‖ *
          (orthogonalPowerKernel n smoothingIndex).radius := by
  rw [← finiteLpCenteredSupport_body]
  exact (orthogonalPowerKernel n smoothingIndex).dist_averageSupport_body_le
    (finiteLpCenteredSupport vertices exponentIndex)

theorem tendsto_orthogonalPowerSmoothedFiniteLpBody {n : ℕ}
    (vertices : Finset (E n)) (exponentIndex : ℕ) :
    Tendsto
      (fun smoothingIndex =>
        orthogonalPowerSmoothedFiniteLpBody
          vertices exponentIndex smoothingIndex)
      atTop (𝓝 (finiteLpBody vertices exponentIndex)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg)
    (dist_orthogonalPowerSmoothedFiniteLpBody_le vertices exponentIndex)
  simpa only [mul_zero] using
    (tendsto_orthogonalPowerKernel_radius n).const_mul
      ‖finiteLpEvaluation vertices exponentIndex‖

theorem tendsto_orthogonalPowerSmoothedRegularizedFiniteLpBody {n : ℕ}
    (vertices : Finset (E n)) (scale : ℝ≥0) (exponentIndex : ℕ) :
    Tendsto
      (fun smoothingIndex =>
        orthogonalPowerSmoothedFiniteLpBody
          (regularizedVertices vertices scale) exponentIndex smoothingIndex)
      atTop
      (𝓝 (finiteLpBody
        (regularizedVertices vertices scale) exponentIndex)) :=
  tendsto_orthogonalPowerSmoothedFiniteLpBody
    (regularizedVertices vertices scale) exponentIndex

theorem continuous_coeff_pow_of_continuous_coeff
    {X σ : Type*} [TopologicalSpace X]
    (polynomial : X → MvPolynomial σ ℝ)
    (hcontinuous : ∀ exponent, Continuous (fun point =>
      (polynomial point).coeff exponent)) :
    ∀ (power : ℕ) (exponent : σ →₀ ℕ),
      Continuous (fun point => (polynomial point ^ power).coeff exponent) := by
  intro power
  induction power with
  | zero =>
      intro exponent
      simp only [pow_zero, MvPolynomial.coeff_one]
      fun_prop
  | succ power induction =>
      intro exponent
      simp_rw [pow_succ, MvPolynomial.coeff_mul]
      apply continuous_finsetSum
      intro pair _
      exact (induction pair.1).mul (hcontinuous pair.2)

theorem continuous_coeff_translatedEvenPowerPolynomial {n : ℕ} (index : ℕ)
    (exponent : OrthogonalCoordinateIndex n →₀ ℕ) :
    Continuous (fun left : OrthogonalGroup n =>
      (translatedEvenPowerPolynomial index left).coeff exponent) := by
  let plusPolynomial : OrthogonalGroup n →
      MvPolynomial (OrthogonalCoordinateIndex n) ℝ := fun left =>
    MvPolynomial.C (orthogonalPowerCeiling n - 2 * (n : ℝ)) +
      MvPolynomial.C 2 * orthogonalTranslatedTracePolynomial left
  let minusPolynomial : OrthogonalGroup n →
      MvPolynomial (OrthogonalCoordinateIndex n) ℝ := fun left =>
    MvPolynomial.C (orthogonalPowerCeiling n - 2 * (n : ℝ)) +
      MvPolynomial.C (-2) * orthogonalTranslatedTracePolynomial left
  have htrace : ∀ exponent,
      Continuous (fun left : OrthogonalGroup n =>
        (orthogonalTranslatedTracePolynomial left).coeff exponent) := by
    intro exponent
    unfold orthogonalTranslatedTracePolynomial
    simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_mul,
      MvPolynomial.coeff_C, MvPolynomial.coeff_X]
    apply continuous_finsetSum
    intro row _
    apply continuous_finsetSum
    intro column _
    apply continuous_finsetSum
    intro pair _
    have hentry : Continuous (fun left : OrthogonalGroup n =>
        left.1 row column) :=
      (continuous_apply column).comp
        ((continuous_apply row).comp continuous_subtype_val)
    split_ifs <;> first | exact hentry.mul continuous_const | exact continuous_const
  have hplus : ∀ exponent,
      Continuous (fun left => (plusPolynomial left).coeff exponent) := by
    intro exponent
    simp only [plusPolynomial, MvPolynomial.coeff_add,
      MvPolynomial.coeff_mul]
    apply Continuous.add continuous_const
    apply continuous_finsetSum
    intro pair _
    exact continuous_const.mul (htrace pair.2)
  have hminus : ∀ exponent,
      Continuous (fun left => (minusPolynomial left).coeff exponent) := by
    intro exponent
    simp only [minusPolynomial, MvPolynomial.coeff_add,
      MvPolynomial.coeff_mul]
    apply Continuous.add continuous_const
    apply continuous_finsetSum
    intro pair _
    exact continuous_const.mul (htrace pair.2)
  have hplusPow := continuous_coeff_pow_of_continuous_coeff
    plusPolynomial hplus index
  have hminusPow := continuous_coeff_pow_of_continuous_coeff
    minusPolynomial hminus index
  rw [show (fun left : OrthogonalGroup n =>
      (translatedEvenPowerPolynomial index left).coeff exponent) =
      fun left => (MvPolynomial.C ((2 * orthogonalPowerMass n index)⁻¹) *
        (plusPolynomial left ^ index + minusPolynomial left ^ index)).coeff
          exponent by
    funext left
    rfl]
  simp only [MvPolynomial.coeff_mul, MvPolynomial.coeff_add]
  apply continuous_finsetSum
  intro pair _
  exact continuous_const.mul ((hplusPow pair.2).add (hminusPow pair.2))
abbrev OrthogonalBoundedExponent (n index : ℕ) :=
  { exponent : OrthogonalCoordinateIndex n → Fin (index + 1) //
    ∑ coordinate, (exponent coordinate : ℕ) ≤ index }

noncomputable def OrthogonalBoundedExponent.toFinsupp {n index : ℕ}
    (exponent : OrthogonalBoundedExponent n index) :
    OrthogonalCoordinateIndex n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun coordinate =>
    (exponent.1 coordinate : ℕ))

@[simp] theorem OrthogonalBoundedExponent.toFinsupp_apply {n index : ℕ}
    (exponent : OrthogonalBoundedExponent n index)
    (coordinate : OrthogonalCoordinateIndex n) :
    exponent.toFinsupp coordinate = exponent.1 coordinate := by
  change Finsupp.equivFunOnFinite.symm
    (fun coordinate => (exponent.1 coordinate : ℕ)) coordinate = _
  exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply
    (fun coordinate => (exponent.1 coordinate : ℕ))) coordinate

theorem OrthogonalBoundedExponent.toFinsupp_sum {n index : ℕ}
    (exponent : OrthogonalBoundedExponent n index) :
    exponent.toFinsupp.sum (fun _ degree => degree) =
      ∑ coordinate, (exponent.1 coordinate : ℕ) := by
  rw [Finsupp.sum_fintype exponent.toFinsupp (fun _ degree => degree)
    (fun _ => rfl)]
  simp

noncomputable def OrthogonalBoundedExponent.ofFinsupp {n index : ℕ}
    (exponent : OrthogonalCoordinateIndex n →₀ ℕ)
    (hdegree : exponent.sum (fun _ degree => degree) ≤ index) :
    OrthogonalBoundedExponent n index := by
  let bounded : OrthogonalCoordinateIndex n → Fin (index + 1) :=
    fun coordinate => ⟨exponent coordinate, Nat.lt_succ_of_le <|
      (Finsupp.single_eval_le_sum exponent rfl
        (fun degree => Nat.zero_le degree) coordinate).trans hdegree⟩
  exact ⟨bounded, by
    change ∑ coordinate, exponent coordinate ≤ index
    rw [Finsupp.sum_fintype exponent (fun _ degree => degree)
      (fun _ => rfl)] at hdegree
    exact hdegree⟩

@[simp] theorem OrthogonalBoundedExponent.toFinsupp_ofFinsupp {n index : ℕ}
    (exponent : OrthogonalCoordinateIndex n →₀ ℕ)
    (hdegree : exponent.sum (fun _ degree => degree) ≤ index) :
    (OrthogonalBoundedExponent.ofFinsupp exponent hdegree).toFinsupp = exponent := by
  ext coordinate
  simp [OrthogonalBoundedExponent.ofFinsupp]


theorem OrthogonalBoundedExponent.toFinsupp_injective {n index : ℕ} :
    Function.Injective
      (@OrthogonalBoundedExponent.toFinsupp n index) := by
  intro first second heq
  apply Subtype.ext
  funext coordinate
  apply Fin.ext
  simpa using DFunLike.congr_fun heq coordinate

theorem sum_bounded_monomial_coeff_eq {n index : ℕ}
    (polynomial : MvPolynomial (OrthogonalCoordinateIndex n) ℝ)
    (hdegree : polynomial ∈ MvPolynomial.restrictTotalDegree
      (OrthogonalCoordinateIndex n) ℝ index) :
    (∑ exponent : OrthogonalBoundedExponent n index,
      MvPolynomial.monomial exponent.toFinsupp
        (polynomial.coeff exponent.toFinsupp)) = polynomial := by
  apply MvPolynomial.ext
  intro exponent
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hsupport : exponent ∈ polynomial.support
  · have hexponentDegree :
        exponent.sum (fun _ degree => degree) ≤ index :=
      (MvPolynomial.le_totalDegree hsupport).trans
        ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp hdegree)
    let bounded := OrthogonalBoundedExponent.ofFinsupp exponent hexponentDegree
    rw [Finset.sum_eq_single bounded]
    · rw [OrthogonalBoundedExponent.toFinsupp_ofFinsupp]
      simp
    · intro other _ hne
      have hconverted : other.toFinsupp ≠ exponent := by
        intro heq
        apply hne
        apply OrthogonalBoundedExponent.toFinsupp_injective
        rw [heq]
        exact (OrthogonalBoundedExponent.toFinsupp_ofFinsupp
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

noncomputable def integratedTranslatedEvenPowerPolynomial {n : ℕ}
    (index : ℕ) (support : CenteredSublinearSupport n)
    (functional : StrongDual ℝ (E n)) :
    MvPolynomial (OrthogonalCoordinateIndex n) ℝ :=
  ∑ exponent : OrthogonalBoundedExponent n index,
    MvPolynomial.monomial exponent.toFinsupp
      (∫ left : OrthogonalGroup n,
        (translatedEvenPowerPolynomial index left).coeff exponent.toFinsupp *
          support (rotateFunctional left functional)
        ∂orthogonalProbabilityMeasure n)

theorem integratedTranslatedEvenPowerPolynomial_mem_restrictTotalDegree
    {n : ℕ} (index : ℕ) (support : CenteredSublinearSupport n)
    (functional : StrongDual ℝ (E n)) :
    integratedTranslatedEvenPowerPolynomial index support functional ∈
      MvPolynomial.restrictTotalDegree
        (OrthogonalCoordinateIndex n) ℝ index := by
  apply Submodule.sum_mem
  intro exponent _
  rw [MvPolynomial.mem_restrictTotalDegree]
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by
    change exponent.toFinsupp.sum (fun _ degree => degree) ≤ index
    rw [OrthogonalBoundedExponent.toFinsupp_sum]
    exact exponent.2)

theorem eval_integratedTranslatedEvenPowerPolynomial {n : ℕ}
    (index : ℕ) (support : CenteredSublinearSupport n)
    (functional : StrongDual ℝ (E n)) (rotation : OrthogonalGroup n) :
    MvPolynomial.eval (fun coordinate : OrthogonalCoordinateIndex n =>
      rotation.1 coordinate.1 coordinate.2)
      (integratedTranslatedEvenPowerPolynomial index support functional) =
      ∫ left : OrthogonalGroup n,
        (evenOrthogonalPowerKernel n index).weight (left * rotation⁻¹) *
          support (rotateFunctional left functional)
        ∂orthogonalProbabilityMeasure n := by
  rw [integratedTranslatedEvenPowerPolynomial, map_sum]
  simp_rw [MvPolynomial.eval_monomial]
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum Finset.univ]
  · apply integral_congr_ae
    filter_upwards with left
    have hreconstruct := congrArg
      (MvPolynomial.eval (fun coordinate : OrthogonalCoordinateIndex n =>
        rotation.1 coordinate.1 coordinate.2))
      (sum_bounded_monomial_coeff_eq
        (translatedEvenPowerPolynomial index left)
        (translatedEvenPowerPolynomial_mem_restrictTotalDegree index left))
    simp only [map_sum, MvPolynomial.eval_monomial] at hreconstruct
    calc
      ∑ exponent : OrthogonalBoundedExponent n index,
          ((translatedEvenPowerPolynomial index left).coeff exponent.toFinsupp *
            support (rotateFunctional left functional)) *
              exponent.toFinsupp.prod (fun coordinate degree =>
                rotation.1 coordinate.1 coordinate.2 ^ degree) =
          (∑ exponent : OrthogonalBoundedExponent n index,
            (translatedEvenPowerPolynomial index left).coeff exponent.toFinsupp *
              exponent.toFinsupp.prod (fun coordinate degree =>
                rotation.1 coordinate.1 coordinate.2 ^ degree)) *
            support (rotateFunctional left functional) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro exponent _
        ring
      _ = MvPolynomial.eval (fun coordinate : OrthogonalCoordinateIndex n =>
            rotation.1 coordinate.1 coordinate.2)
            (translatedEvenPowerPolynomial index left) *
          support (rotateFunctional left functional) := by rw [hreconstruct]
      _ = (evenOrthogonalPowerKernel n index).weight (left * rotation⁻¹) *
          support (rotateFunctional left functional) := by
        rw [eval_translatedEvenPowerPolynomial]
  · intro exponent _
    apply integrableOn_univ.mp
    exact (((continuous_coeff_translatedEvenPowerPolynomial index
      exponent.toFinsupp).mul
        (support.continuous.comp (continuous_rotateFunctional functional))).mul
          continuous_const).continuousOn.integrableOn_compact
            (μ := orthogonalProbabilityMeasure n) isCompact_univ

@[simp] theorem rotateFunctional_rotateFunctional {n : ℕ}
    (first second : OrthogonalGroup n)
    (functional : StrongDual ℝ (E n)) :
    rotateFunctional first (rotateFunctional second functional) =
      rotateFunctional (second * first) functional := by
  ext point
  simp [rotateFunctional, orthogonalAction_mul]

theorem evenOrthogonalPowerKernel_averageSupport_rotateFunctional_eq_polynomial {n : ℕ} (index : ℕ) (support : CenteredSublinearSupport n)
    (functional : StrongDual ℝ (E n)) (rotation : OrthogonalGroup n) :
    ((evenOrthogonalPowerKernel n index).toOrthogonalAveragingKernel
      |>.averageSupport support) (rotateFunctional rotation functional) =
      MvPolynomial.eval (fun coordinate : OrthogonalCoordinateIndex n =>
        rotation.1 coordinate.1 coordinate.2)
        (integratedTranslatedEvenPowerPolynomial index support functional) := by
  rw [eval_integratedTranslatedEvenPowerPolynomial,
    OrthogonalAveragingKernel.averageSupport_apply]
  rw [← integral_orthogonalProbability_mul_left_eq
    (fun other : OrthogonalGroup n =>
      (evenOrthogonalPowerKernel n index).weight other *
        support (rotateFunctional other (rotateFunctional rotation functional)))
    rotation⁻¹]
  apply integral_congr_ae
  filter_upwards with other
  rw [rotateFunctional_rotateFunctional]
  rw [show rotation * (rotation⁻¹ * other) = other by
    rw [← mul_assoc, mul_inv_cancel, one_mul]]
  rw [show (evenOrthogonalPowerKernel n index).weight (rotation⁻¹ * other) =
      (evenOrthogonalPowerKernel n index).weight (other * rotation⁻¹) by
    have hcentral := evenOrthogonalPowerKernel_weight_conj (index := index)
      rotation⁻¹ (other * rotation⁻¹)
    simpa [mul_assoc] using hcentral]

noncomputable def unitSpherePole (n : ℕ) : UnitSphere (n + 1) :=
  ⟨EuclideanSpace.single 0 1, by
    apply mem_sphere_zero_iff_norm.mpr
    simp⟩

@[simp] theorem unitSpherePole_coe (n : ℕ) :
    (unitSpherePole n : E (n + 1)) = EuclideanSpace.single 0 1 := rfl

theorem exists_linearIsometryEquiv_apply_eq_of_unit
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (firstVector secondVector : V)
    (hfirst : ‖firstVector‖ = 1) (hsecond : ‖secondVector‖ = 1) :
    ∃ isometry : V ≃ₗᵢ[ℝ] V, isometry firstVector = secondVector := by
  let first := LinearIsometry.toSpanSingleton ℝ V hfirst
  let second := LinearIsometry.toSpanSingleton ℝ V hsecond
  let firstRange : Submodule ℝ V := LinearMap.range first.toLinearMap
  let partialIsometry : firstRange →ₗᵢ[ℝ] V :=
    second.comp first.equivRange.symm.toLinearIsometry
  let extended : V →ₗᵢ[ℝ] V := partialIsometry.extend
  let isometry : V ≃ₗᵢ[ℝ] V := extended.toLinearIsometryEquiv rfl
  refine ⟨isometry, ?_⟩
  have hmem : firstVector ∈ firstRange := by
    refine ⟨1, ?_⟩
    simp [first]
  change extended firstVector = secondVector
  rw [← show ((⟨firstVector, hmem⟩ : firstRange) : V) = firstVector by rfl,
    LinearIsometry.extend_apply]
  change second (first.equivRange.symm ⟨firstVector, hmem⟩) = secondVector
  have hscalar : first.equivRange.symm ⟨firstVector, hmem⟩ = 1 := by
    apply first.injective
    calc
      first (first.equivRange.symm ⟨firstVector, hmem⟩) = firstVector := by
        exact congrArg Subtype.val
          (first.equivRange.apply_symm_apply ⟨firstVector, hmem⟩)
      _ = first 1 := by simp [first]
  rw [hscalar]
  simp [second]

noncomputable def orthogonalMatrixOfLinearIsometry {n : ℕ}
    (isometry : E n ≃ₗᵢ[ℝ] E n) : OrthogonalGroup n :=
  ⟨LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      isometry.toLinearEquiv.toLinearMap,
    isometry.toMatrix_mem_unitaryGroup
      (EuclideanSpace.basisFun (Fin n) ℝ)
      (EuclideanSpace.basisFun (Fin n) ℝ)⟩

@[simp] theorem orthogonalAction_orthogonalMatrixOfLinearIsometry {n : ℕ}
    (isometry : E n ≃ₗᵢ[ℝ] E n) (point : E n) :
    orthogonalAction (orthogonalMatrixOfLinearIsometry isometry) point =
      isometry point := by
  rw [orthogonalAction_apply]
  change Matrix.toEuclideanLin
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        isometry.toLinearEquiv.toLinearMap) point = isometry point
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_toMatrix]
  rfl

theorem rotateFunctional_toDual {n : ℕ}
    (rotation : OrthogonalGroup n) (vector : E n) :
    rotateFunctional rotation (InnerProductSpace.toDual ℝ (E n) vector) =
      InnerProductSpace.toDual ℝ (E n)
        ((orthogonalAction rotation).symm vector) := by
  ext point
  simp only [rotateFunctional, ContinuousLinearMap.comp_apply]
  change inner ℝ vector ((orthogonalAction rotation) point) =
    inner ℝ ((orthogonalAction rotation).symm vector) point
  simpa using (orthogonalAction rotation).inner_map_map
    ((orthogonalAction rotation).symm vector) point

theorem exists_rotateFunctional_unitSpherePole_eq {n : ℕ}
    (direction : UnitSphere (n + 1)) :
    ∃ rotation : OrthogonalGroup (n + 1),
      rotateFunctional rotation
        (InnerProductSpace.toDual ℝ (E (n + 1)) (unitSpherePole n).1) =
      InnerProductSpace.toDual ℝ (E (n + 1)) direction.1 := by
  obtain ⟨isometry, hisometry⟩ :=
    exists_linearIsometryEquiv_apply_eq_of_unit direction.1
      (unitSpherePole n : E (n + 1))
      (mem_sphere_zero_iff_norm.mp direction.2)
      (mem_sphere_zero_iff_norm.mp (unitSpherePole n).2)
  let rotation := orthogonalMatrixOfLinearIsometry isometry
  refine ⟨rotation, ?_⟩
  rw [rotateFunctional_toDual]
  congr 1
  apply (orthogonalAction rotation).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  symm
  rw [show rotation = orthogonalMatrixOfLinearIsometry isometry by rfl,
    orthogonalAction_orthogonalMatrixOfLinearIsometry]
  exact hisometry

noncomputable def sphereOrthogonalSection {n : ℕ}
    (direction : UnitSphere (n + 1)) : OrthogonalGroup (n + 1) :=
  (exists_rotateFunctional_unitSpherePole_eq direction).choose

@[simp] theorem rotateFunctional_sphereOrthogonalSection_pole {n : ℕ}
    (direction : UnitSphere (n + 1)) :
    rotateFunctional (sphereOrthogonalSection direction)
      (InnerProductSpace.toDual ℝ (E (n + 1)) (unitSpherePole n).1) =
    InnerProductSpace.toDual ℝ (E (n + 1)) direction.1 :=
  (exists_rotateFunctional_unitSpherePole_eq direction).choose_spec

abbrev FiniteDegreeOrthogonalPolynomial (n index : ℕ) :=
  MvPolynomial.restrictTotalDegree (OrthogonalCoordinateIndex n) ℝ index

noncomputable def spherePolynomialRestriction (n index : ℕ) :
    FiniteDegreeOrthogonalPolynomial (n + 1) index →ₗ[ℝ]
      (UnitSphere (n + 1) → ℝ) where
  toFun polynomial direction :=
    MvPolynomial.eval
      (fun coordinate : OrthogonalCoordinateIndex (n + 1) =>
        (sphereOrthogonalSection direction).1 coordinate.1 coordinate.2)
      polynomial.1
  map_add' first second := by
    funext direction
    exact map_add _ _ _
  map_smul' scalar polynomial := by
    funext direction
    simp [Algebra.smul_def]

noncomputable def finiteDegreeSpherePolynomialRange (n index : ℕ) :
    Submodule ℝ (UnitSphere (n + 1) → ℝ) :=
  (spherePolynomialRestriction n index).range

noncomputable instance finiteDegreeSpherePolynomialRange_finiteDimensional
    (n index : ℕ) :
    FiniteDimensional ℝ (finiteDegreeSpherePolynomialRange n index) :=
  LinearMap.finiteDimensional_range (spherePolynomialRestriction n index)

noncomputable def continuousMapToFunction (X : Type*) [TopologicalSpace X] :
    C(X, ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun function := function
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def dualSphereOrbit (n : ℕ)
    (rotation : OrthogonalGroup (n + 1)) : UnitSphere (n + 1) :=
  ⟨(orthogonalAction rotation).symm (unitSpherePole n).1, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp (unitSpherePole n).2⟩

@[simp] theorem dualSphereOrbit_coe (n : ℕ)
    (rotation : OrthogonalGroup (n + 1)) :
    (dualSphereOrbit n rotation : E (n + 1)) =
      (orthogonalAction rotation).symm (unitSpherePole n).1 := rfl

@[simp] theorem toDual_dualSphereOrbit (n : ℕ)
    (rotation : OrthogonalGroup (n + 1)) :
    InnerProductSpace.toDual ℝ (E (n + 1)) (dualSphereOrbit n rotation).1 =
      rotateFunctional rotation
        (InnerProductSpace.toDual ℝ (E (n + 1)) (unitSpherePole n).1) := by
  rw [dualSphereOrbit_coe, rotateFunctional_toDual]

@[simp] theorem dualSphereOrbit_section {n : ℕ}
    (direction : UnitSphere (n + 1)) :
    dualSphereOrbit n (sphereOrthogonalSection direction) = direction := by
  apply Subtype.ext
  apply (InnerProductSpace.toDual ℝ (E (n + 1))).injective
  rw [toDual_dualSphereOrbit,
    rotateFunctional_sphereOrthogonalSection_pole]

noncomputable def sphereOrbitPullback (n : ℕ) :
    C(UnitSphere (n + 1), ℝ) →ₗ[ℝ]
      (OrthogonalGroup (n + 1) → ℝ) where
  toFun function rotation := function (dualSphereOrbit n rotation)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem sphereOrbitPullback_apply (n : ℕ)
    (function : C(UnitSphere (n + 1), ℝ))
    (rotation : OrthogonalGroup (n + 1)) :
    sphereOrbitPullback n function rotation =
      function (dualSphereOrbit n rotation) := rfl

theorem sphereOrbitPullback_injective (n : ℕ) :
    Function.Injective (sphereOrbitPullback n) := by
  intro first second heq
  apply ContinuousMap.ext
  intro direction
  have hpoint := congrFun heq (sphereOrthogonalSection direction)
  simpa using hpoint

noncomputable def orthogonalPolynomialRestriction (n degree : ℕ) :
    FiniteDegreeOrthogonalPolynomial n degree →ₗ[ℝ]
      (OrthogonalGroup n → ℝ) where
  toFun polynomial rotation :=
    MvPolynomial.eval
      (fun coordinate : OrthogonalCoordinateIndex n =>
        rotation.1 coordinate.1 coordinate.2) polynomial.1
  map_add' _ _ := by
    funext rotation
    simp
  map_smul' _ _ := by
    funext rotation
    simp [Algebra.smul_def]

noncomputable def finiteDegreeOrthogonalPolynomialRange (n degree : ℕ) :
    Submodule ℝ (OrthogonalGroup n → ℝ) :=
  (orthogonalPolynomialRestriction n degree).range

noncomputable instance finiteDegreeOrthogonalPolynomialRange_finiteDimensional
    (n degree : ℕ) :
    FiniteDimensional ℝ (finiteDegreeOrthogonalPolynomialRange n degree) :=
  LinearMap.finiteDimensional_range (orthogonalPolynomialRestriction n degree)

noncomputable def finiteDegreeSphereOrbitPolynomialSpace (n degree : ℕ) :
    Submodule ℝ C(UnitSphere (n + 1), ℝ) :=
  (finiteDegreeOrthogonalPolynomialRange (n + 1) degree).comap
    (sphereOrbitPullback n)

noncomputable instance finiteDegreeSphereOrbitPolynomialSpace_finiteDimensional
    (n degree : ℕ) :
    FiniteDimensional ℝ (finiteDegreeSphereOrbitPolynomialSpace n degree) := by
  let inclusion : finiteDegreeSphereOrbitPolynomialSpace n degree →ₗ[ℝ]
      finiteDegreeOrthogonalPolynomialRange (n + 1) degree := {
    toFun function := ⟨sphereOrbitPullback n function.1, function.2⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  exact FiniteDimensional.of_injective inclusion (by
    intro first second heq
    apply Subtype.ext
    apply sphereOrbitPullback_injective n
    exact congrArg (fun function :
      finiteDegreeOrthogonalPolynomialRange (n + 1) degree => function.1) heq)

noncomputable def finiteDegreeContinuousSpherePolynomialSpace (n index : ℕ) :
    Submodule ℝ C(UnitSphere (n + 1), ℝ) :=
  (finiteDegreeSpherePolynomialRange n index).comap
    (continuousMapToFunction (UnitSphere (n + 1)))

noncomputable instance finiteDegreeContinuousSpherePolynomialSpace_finiteDimensional
    (n index : ℕ) :
    FiniteDimensional ℝ
      (finiteDegreeContinuousSpherePolynomialSpace n index) := by
  let inclusion : finiteDegreeContinuousSpherePolynomialSpace n index →ₗ[ℝ]
      finiteDegreeSpherePolynomialRange n index := {
    toFun function :=
      ⟨continuousMapToFunction (UnitSphere (n + 1)) function.1, function.2⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  exact FiniteDimensional.of_injective inclusion (by
    intro first second heq
    apply Subtype.ext
    apply ContinuousMap.ext
    intro direction
    exact congrFun (congrArg Subtype.val heq) direction)

noncomputable def evenOrthogonalPowerSmoothedUnitSupport (n index : ℕ)
    (support : CenteredSublinearSupport (n + 1)) :
    C(UnitSphere (n + 1), ℝ) where
  toFun direction :=
    ((evenOrthogonalPowerKernel (n + 1) index).toOrthogonalAveragingKernel
      |>.averageSupport support)
      ((InnerProductSpace.toDual ℝ (E (n + 1))) direction.1)
  continuous_toFun :=
    (((evenOrthogonalPowerKernel (n + 1) index).toOrthogonalAveragingKernel
      |>.averageSupport support).continuous).comp
      ((InnerProductSpace.toDual ℝ (E (n + 1))).continuous.comp
        continuous_subtype_val)

@[simp] theorem evenOrthogonalPowerSmoothedUnitSupport_apply
    (n index : ℕ) (support : CenteredSublinearSupport (n + 1))
    (direction : UnitSphere (n + 1)) :
    evenOrthogonalPowerSmoothedUnitSupport n index support direction =
      ((evenOrthogonalPowerKernel (n + 1) index).toOrthogonalAveragingKernel
        |>.averageSupport support)
        ((InnerProductSpace.toDual ℝ (E (n + 1))) direction.1) := rfl

theorem evenOrthogonalPowerSmoothedUnitSupport_mem_finiteDegree
    (n index : ℕ) (support : CenteredSublinearSupport (n + 1)) :
    evenOrthogonalPowerSmoothedUnitSupport n index support ∈
      finiteDegreeContinuousSpherePolynomialSpace n index := by
  let poleFunctional :=
    InnerProductSpace.toDual ℝ (E (n + 1)) (unitSpherePole n).1
  let polynomial :=
    integratedTranslatedEvenPowerPolynomial index support poleFunctional
  have hdegree : polynomial ∈
      MvPolynomial.restrictTotalDegree
        (OrthogonalCoordinateIndex (n + 1)) ℝ index :=
    integratedTranslatedEvenPowerPolynomial_mem_restrictTotalDegree
      index support poleFunctional
  change (evenOrthogonalPowerSmoothedUnitSupport n index support :
    UnitSphere (n + 1) → ℝ) ∈ finiteDegreeSpherePolynomialRange n index
  refine ⟨⟨polynomial, hdegree⟩, ?_⟩
  funext direction
  symm
  change ((evenOrthogonalPowerKernel (n + 1) index).toOrthogonalAveragingKernel
      |>.averageSupport support)
      ((InnerProductSpace.toDual ℝ (E (n + 1))) direction.1) = _
  rw [← rotateFunctional_sphereOrthogonalSection_pole direction]
  exact evenOrthogonalPowerKernel_averageSupport_rotateFunctional_eq_polynomial
    index support poleFunctional (sphereOrthogonalSection direction)

theorem evenOrthogonalPowerSmoothedUnitSupport_even
    (n index : ℕ) (support : CenteredSublinearSupport (n + 1))
    (direction : UnitSphere (n + 1)) :
    evenOrthogonalPowerSmoothedUnitSupport n index support
        (unitSphereNeg direction) =
      evenOrthogonalPowerSmoothedUnitSupport n index support direction := by
  rw [evenOrthogonalPowerSmoothedUnitSupport_apply,
    evenOrthogonalPowerSmoothedUnitSupport_apply]
  change ((evenOrthogonalPowerKernel (n + 1) index).toOrthogonalAveragingKernel
      |>.averageSupport support)
      ((InnerProductSpace.toDual ℝ (E (n + 1))) (-direction.1)) = _
  rw [map_neg]
  exact ((evenOrthogonalPowerKernel (n + 1) index).toOrthogonalAveragingKernel
    |>.averageSupport support).neg' _

theorem evenOrthogonalPowerSmoothedUnitSupport_mem_orbitPolynomialSpace
    (n index : ℕ) (support : CenteredSublinearSupport (n + 1)) :
    evenOrthogonalPowerSmoothedUnitSupport n index support ∈
      finiteDegreeSphereOrbitPolynomialSpace n index := by
  let poleFunctional :=
    InnerProductSpace.toDual ℝ (E (n + 1)) (unitSpherePole n).1
  let polynomial :=
    integratedTranslatedEvenPowerPolynomial index support poleFunctional
  have hdegree : polynomial ∈
      MvPolynomial.restrictTotalDegree
        (OrthogonalCoordinateIndex (n + 1)) ℝ index :=
    integratedTranslatedEvenPowerPolynomial_mem_restrictTotalDegree
      index support poleFunctional
  change sphereOrbitPullback n
      (evenOrthogonalPowerSmoothedUnitSupport n index support) ∈
    finiteDegreeOrthogonalPolynomialRange (n + 1) index
  refine ⟨⟨polynomial, hdegree⟩, ?_⟩
  funext rotation
  change MvPolynomial.eval
      (fun coordinate : OrthogonalCoordinateIndex (n + 1) =>
        rotation.1 coordinate.1 coordinate.2) polynomial =
    ((evenOrthogonalPowerKernel (n + 1) index).toOrthogonalAveragingKernel
      |>.averageSupport support)
      ((InnerProductSpace.toDual ℝ (E (n + 1))) (dualSphereOrbit n rotation).1)
  rw [toDual_dualSphereOrbit]
  exact (evenOrthogonalPowerKernel_averageSupport_rotateFunctional_eq_polynomial
    index support poleFunctional rotation).symm

theorem MvPolynomial.totalDegree_bind₁_le
    {σ τ : Type*} (linear : σ → MvPolynomial τ ℝ)
    (hlinear : ∀ coordinate, (linear coordinate).totalDegree ≤ 1)
    (polynomial : MvPolynomial σ ℝ) :
    (MvPolynomial.bind₁ linear polynomial).totalDegree ≤
      polynomial.totalDegree := by
  conv_lhs => rw [MvPolynomial.as_sum polynomial, map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro exponent hexponent
  rw [MvPolynomial.bind₁_monomial]
  calc
    (MvPolynomial.C (polynomial.coeff exponent) *
        ∏ coordinate ∈ exponent.support,
          linear coordinate ^ exponent coordinate).totalDegree ≤
      (MvPolynomial.C (polynomial.coeff exponent) :
        MvPolynomial τ ℝ).totalDegree +
        (∏ coordinate ∈ exponent.support,
          linear coordinate ^ exponent coordinate).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + ∑ coordinate ∈ exponent.support,
        (linear coordinate ^ exponent coordinate).totalDegree := by
      gcongr
      · simp
      · exact MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ coordinate ∈ exponent.support, exponent coordinate := by
      simp only [zero_add]
      apply Finset.sum_le_sum
      intro coordinate _
      exact (MvPolynomial.totalDegree_pow _ _).trans
        ((Nat.mul_le_mul_left _ (hlinear coordinate)).trans (by simp))
    _ = exponent.sum (fun _ degree => degree) := rfl
    _ ≤ polynomial.totalDegree := MvPolynomial.le_totalDegree hexponent
abbrev SphereCoordinatePolynomial (ambient degree : ℕ) :=
  MvPolynomial.restrictTotalDegree (Fin ambient) ℝ degree

noncomputable def sphereCoordinatePolynomialRestriction (ambient degree : ℕ) :
    SphereCoordinatePolynomial ambient degree →ₗ[ℝ]
      C(UnitSphere ambient, ℝ) where
  toFun polynomial :=
    ⟨fun direction => MvPolynomial.eval direction.1 polynomial.1,
      (MvPolynomial.continuous_eval polynomial.1).comp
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

noncomputable def finiteDegreeSphereCoordinatePolynomialSpace
    (ambient degree : ℕ) : Submodule ℝ C(UnitSphere ambient, ℝ) :=
  (sphereCoordinatePolynomialRestriction ambient degree).range

noncomputable instance finiteDegreeSphereCoordinatePolynomialSpace_finiteDimensional
    (ambient degree : ℕ) :
    FiniteDimensional ℝ
      (finiteDegreeSphereCoordinatePolynomialSpace ambient degree) :=
  LinearMap.finiteDimensional_range
    (sphereCoordinatePolynomialRestriction ambient degree)

noncomputable def evenSphereFunctionSpace (ambient : ℕ) :
    Submodule ℝ C(UnitSphere ambient, ℝ) where
  carrier := {function | ∀ direction,
    function (unitSphereNeg direction) = function direction}
  zero_mem' direction := rfl
  add_mem' {first second} hfirst hsecond direction := by
    rw [ContinuousMap.add_apply, ContinuousMap.add_apply,
      hfirst direction, hsecond direction]
  smul_mem' scalar function hfunction direction := by
    rw [ContinuousMap.smul_apply, ContinuousMap.smul_apply,
      hfunction direction]

noncomputable def finiteDegreeEvenSphereCoordinatePolynomialSpace
    (ambient degree : ℕ) : Submodule ℝ C(UnitSphere ambient, ℝ) :=
  finiteDegreeSphereCoordinatePolynomialSpace ambient degree ⊓
    evenSphereFunctionSpace ambient

noncomputable instance
    finiteDegreeEvenSphereCoordinatePolynomialSpace_finiteDimensional
    (ambient degree : ℕ) :
    FiniteDimensional ℝ
      (finiteDegreeEvenSphereCoordinatePolynomialSpace ambient degree) := by
  let inclusion :
      finiteDegreeEvenSphereCoordinatePolynomialSpace ambient degree →ₗ[ℝ]
        finiteDegreeSphereCoordinatePolynomialSpace ambient degree := {
    toFun function := ⟨function.1, function.2.1⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  exact FiniteDimensional.of_injective inclusion (by
    intro first second heq
    apply Subtype.ext
    exact congrArg (fun function :
      finiteDegreeSphereCoordinatePolynomialSpace ambient degree => function.1) heq)

noncomputable def orthogonalCoordinateLinearPolynomial {ambient : ℕ}
    (rotation : OrthogonalGroup ambient) (coordinate : Fin ambient) :
    MvPolynomial (Fin ambient) ℝ :=
  ∑ source : Fin ambient,
    MvPolynomial.C (rotation.1 coordinate source) * MvPolynomial.X source

theorem orthogonalCoordinateLinearPolynomial_totalDegree_le {ambient : ℕ}
    (rotation : OrthogonalGroup ambient) (coordinate : Fin ambient) :
    (orthogonalCoordinateLinearPolynomial rotation coordinate).totalDegree ≤ 1 := by
  unfold orthogonalCoordinateLinearPolynomial
  apply MvPolynomial.totalDegree_finsetSum_le
  intro source _
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

@[simp] theorem eval_orthogonalCoordinateLinearPolynomial {ambient : ℕ}
    (rotation : OrthogonalGroup ambient) (coordinate : Fin ambient)
    (vector : E ambient) :
    MvPolynomial.eval vector
      (orthogonalCoordinateLinearPolynomial rotation coordinate) =
      (orthogonalAction rotation vector : E ambient) coordinate := by
  rw [orthogonalCoordinateLinearPolynomial, map_sum]
  simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [orthogonalAction_apply]
  change (∑ source, rotation.1 coordinate source * vector source) = _
  change (∑ source, rotation.1 coordinate source * vector source) =
    (Matrix.toEuclideanLin rotation.1 vector).ofLp coordinate
  rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
  rfl

noncomputable def orthogonalPolynomialSubstitution {ambient : ℕ}
    (rotation : OrthogonalGroup ambient)
    (polynomial : MvPolynomial (Fin ambient) ℝ) :
    MvPolynomial (Fin ambient) ℝ :=
  MvPolynomial.bind₁ (orthogonalCoordinateLinearPolynomial rotation) polynomial

@[simp] theorem eval_orthogonalPolynomialSubstitution {ambient : ℕ}
    (rotation : OrthogonalGroup ambient)
    (polynomial : MvPolynomial (Fin ambient) ℝ) (vector : E ambient) :
    MvPolynomial.eval vector
      (orthogonalPolynomialSubstitution rotation polynomial) =
      MvPolynomial.eval (orthogonalAction rotation vector) polynomial := by
  unfold orthogonalPolynomialSubstitution
  change MvPolynomial.aeval vector.ofLp
      (MvPolynomial.bind₁ (orthogonalCoordinateLinearPolynomial rotation) polynomial) =
    MvPolynomial.aeval (orthogonalAction rotation vector).ofLp polynomial
  rw [MvPolynomial.aeval_bind₁]
  have hhom :
      (MvPolynomial.aeval (R := ℝ) fun coordinate =>
        MvPolynomial.aeval vector.ofLp
          (orthogonalCoordinateLinearPolynomial rotation coordinate)) =
      MvPolynomial.aeval (R := ℝ)
        (orthogonalAction rotation vector).ofLp := by
    apply MvPolynomial.algHom_ext
    intro coordinate
    simp [eval_orthogonalCoordinateLinearPolynomial]
  rw [hhom]

example {ambient degree : ℕ} (rotation : OrthogonalGroup ambient)
    (polynomial : SphereCoordinatePolynomial ambient degree) :
    orthogonalPolynomialSubstitution rotation polynomial.1 ∈
      MvPolynomial.restrictTotalDegree (Fin ambient) ℝ degree := by
  rw [MvPolynomial.mem_restrictTotalDegree]
  exact (MvPolynomial.totalDegree_bind₁_le
    (orthogonalCoordinateLinearPolynomial rotation)
    (orthogonalCoordinateLinearPolynomial_totalDegree_le rotation)
    polynomial.1).trans
      ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp polynomial.2)
noncomputable def orthogonalSphereAction {ambient : ℕ}
    (rotation : OrthogonalGroup ambient) (direction : UnitSphere ambient) :
    UnitSphere ambient :=
  ⟨orthogonalAction rotation direction.1, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp direction.2⟩

@[simp] theorem orthogonalSphereAction_coe {ambient : ℕ}
    (rotation : OrthogonalGroup ambient) (direction : UnitSphere ambient) :
    (orthogonalSphereAction rotation direction : E ambient) =
      orthogonalAction rotation direction.1 := rfl

theorem continuous_orthogonalSphereAction {ambient : ℕ}
    (rotation : OrthogonalGroup ambient) :
    Continuous (orthogonalSphereAction rotation) := by
  exact ((orthogonalAction rotation).continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem orthogonalSphereAction_neg {ambient : ℕ}
    (rotation : OrthogonalGroup ambient) (direction : UnitSphere ambient) :
    orthogonalSphereAction rotation (unitSphereNeg direction) =
      unitSphereNeg (orthogonalSphereAction rotation direction) := by
  apply Subtype.ext
  simp [orthogonalSphereAction]

@[simp] theorem orthogonalSphereAction_one {ambient : ℕ}
    (direction : UnitSphere ambient) :
    orthogonalSphereAction (1 : OrthogonalGroup ambient) direction = direction := by
  apply Subtype.ext
  simp [orthogonalSphereAction]

@[simp] theorem orthogonalSphereAction_mul {ambient : ℕ}
    (first second : OrthogonalGroup ambient)
    (direction : UnitSphere ambient) :
    orthogonalSphereAction (first * second) direction =
      orthogonalSphereAction first (orthogonalSphereAction second direction) := by
  apply Subtype.ext
  simp [orthogonalSphereAction, orthogonalAction_mul]

noncomputable def sphereOrthogonalPullback {ambient : ℕ}
    (rotation : OrthogonalGroup ambient) :
    C(UnitSphere ambient, ℝ) →ₗ[ℝ] C(UnitSphere ambient, ℝ) where
  toFun function := function.comp
    ⟨orthogonalSphereAction rotation,
      continuous_orthogonalSphereAction rotation⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem sphereOrthogonalPullback_apply {ambient : ℕ}
    (rotation : OrthogonalGroup ambient)
    (function : C(UnitSphere ambient, ℝ))
    (direction : UnitSphere ambient) :
    sphereOrthogonalPullback rotation function direction =
      function (orthogonalSphereAction rotation direction) := rfl

@[simp] theorem sphereOrthogonalPullback_one {ambient : ℕ} :
    sphereOrthogonalPullback (1 : OrthogonalGroup ambient) =
      LinearMap.id := by
  ext function direction
  simp

theorem sphereOrthogonalPullback_mul {ambient : ℕ}
    (first second : OrthogonalGroup ambient) :
    sphereOrthogonalPullback (first * second) =
      (sphereOrthogonalPullback second).comp
        (sphereOrthogonalPullback first) := by
  ext function direction
  simp

theorem sphereOrthogonalPullback_mem_finiteDegree {ambient degree : ℕ}
    (rotation : OrthogonalGroup ambient)
    {function : C(UnitSphere ambient, ℝ)}
    (hfunction : function ∈
      finiteDegreeSphereCoordinatePolynomialSpace ambient degree) :
    sphereOrthogonalPullback rotation function ∈
      finiteDegreeSphereCoordinatePolynomialSpace ambient degree := by
  rcases hfunction with ⟨polynomial, rfl⟩
  let substituted := orthogonalPolynomialSubstitution rotation polynomial.1
  have hdegree : substituted ∈
      MvPolynomial.restrictTotalDegree (Fin ambient) ℝ degree := by
    rw [MvPolynomial.mem_restrictTotalDegree]
    exact (MvPolynomial.totalDegree_bind₁_le
      (orthogonalCoordinateLinearPolynomial rotation)
      (orthogonalCoordinateLinearPolynomial_totalDegree_le rotation)
      polynomial.1).trans
        ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp polynomial.2)
  refine ⟨⟨substituted, hdegree⟩, ?_⟩
  apply ContinuousMap.ext
  intro direction
  change MvPolynomial.eval direction.1 substituted =
    MvPolynomial.eval (orthogonalAction rotation direction.1) polynomial.1
  exact eval_orthogonalPolynomialSubstitution
    rotation polynomial.1 direction.1

theorem sphereOrthogonalPullback_mem_even {ambient : ℕ}
    (rotation : OrthogonalGroup ambient)
    {function : C(UnitSphere ambient, ℝ)}
    (hfunction : function ∈ evenSphereFunctionSpace ambient) :
    sphereOrthogonalPullback rotation function ∈
      evenSphereFunctionSpace ambient := by
  intro direction
  change function (orthogonalSphereAction rotation (unitSphereNeg direction)) =
    function (orthogonalSphereAction rotation direction)
  rw [orthogonalSphereAction_neg, hfunction]

theorem sphereOrthogonalPullback_mem_finiteDegreeEven {ambient degree : ℕ}
    (rotation : OrthogonalGroup ambient)
    {function : C(UnitSphere ambient, ℝ)}
    (hfunction : function ∈
      finiteDegreeEvenSphereCoordinatePolynomialSpace ambient degree) :
    sphereOrthogonalPullback rotation function ∈
      finiteDegreeEvenSphereCoordinatePolynomialSpace ambient degree :=
  ⟨sphereOrthogonalPullback_mem_finiteDegree rotation hfunction.1,
    sphereOrthogonalPullback_mem_even rotation hfunction.2⟩

noncomputable def finiteDegreeEvenSphereOrthogonalPullback
    (ambient degree : ℕ) (rotation : OrthogonalGroup ambient) :
    finiteDegreeEvenSphereCoordinatePolynomialSpace ambient degree →ₗ[ℝ]
      finiteDegreeEvenSphereCoordinatePolynomialSpace ambient degree where
  toFun function :=
    ⟨sphereOrthogonalPullback rotation function.1,
      sphereOrthogonalPullback_mem_finiteDegreeEven rotation function.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def finiteDegreeEvenSphereOrthogonalRepresentation
    (ambient degree : ℕ) :
    Representation ℝ (OrthogonalGroup ambient)
      (finiteDegreeEvenSphereCoordinatePolynomialSpace ambient degree) where
  toFun rotation :=
    finiteDegreeEvenSphereOrthogonalPullback ambient degree rotation⁻¹
  map_one' := by
    ext function direction
    simp [finiteDegreeEvenSphereOrthogonalPullback]
  map_mul' first second := by
    ext function direction
    simp [finiteDegreeEvenSphereOrthogonalPullback]
    rfl

end

end Submission
