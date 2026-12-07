import Submission.JordanHomeomorph
import Submission.CaratheodoryLengthArea

namespace Submission

open Set Metric MeasureTheory
open scoped ENNReal

noncomputable section

abbrev planeComplexLinearIsometry : Plane ≃ₗᵢ[ℝ] ℂ :=
  JordanCurveExt.Transport.planeEquiv

abbrev planeComplexHomeomorph : Plane ≃ₜ ℂ :=
  planeComplexLinearIsometry.toHomeomorph

noncomputable def planeUnitBallComplexHomeomorph :
    Metric.ball (0 : Plane) 1 ≃ₜ Metric.ball (0 : ℂ) 1 :=
  planeComplexHomeomorph.sets (by
    change Metric.ball (0 : Plane) 1 =
      planeComplexLinearIsometry ⁻¹' Metric.ball (0 : ℂ) 1
    rw [planeComplexLinearIsometry.preimage_ball]
    simp)

structure JordanInsideRiemannData {r : UnitSphere → Plane}
    (domains : JordanDomainData r) where
  basePoint : domains.inside
  homeomorph : domains.inside ≃ₜ Metric.ball (0 : Plane) 1
  basePoint_image : (homeomorph basePoint : Plane) = 0
  complexMap : ℂ → ℂ
  complexMap_differentiable : DifferentiableOn ℂ complexMap
    (planeComplexHomeomorph '' domains.inside)
  complexMap_agrees (point : domains.inside) :
    planeComplexHomeomorph (homeomorph point : Plane) =
      complexMap (planeComplexHomeomorph point)
  complexInverseMap : ℂ → ℂ
  complexInverseMap_differentiable :
    DifferentiableOn ℂ complexInverseMap (Metric.ball (0 : ℂ) 1)
  complexMap_inverse (point : ℂ) (point_mem : point ∈ Metric.ball (0 : ℂ) 1) :
    complexMap (complexInverseMap point) = point
  complexInverseMap_map (point : planeComplexHomeomorph '' domains.inside) :
    complexInverseMap (complexMap point) = point
  complexInverseMap_deriv_energy :
    (∫⁻ z in Metric.ball (0 : ℂ) 1,
      ENNReal.ofReal (‖deriv complexInverseMap z‖ ^ 2) ∂volume) =
        volume (planeComplexHomeomorph '' domains.inside)

theorem exists_jordanInsideRiemannData {r : UnitSphere → Plane}
    (domains : JordanDomainData r) :
    Nonempty (JordanInsideRiemannData domains) := by
  let complexInside : Set ℂ := planeComplexHomeomorph '' domains.inside
  have complexInside_isOpen : IsOpen complexInside :=
    planeComplexHomeomorph.isOpen_image.mpr domains.inside_isOpen
  have complexInside_isSimplyConnected : IsSimplyConnected complexInside := by
    change IsSimplyConnected (planeComplexHomeomorph '' domains.inside)
    exact planeComplexHomeomorph.isSimplyConnected_image.mpr
      domains.inside_isSimplyConnected
  have complexInside_ne_univ : complexInside ≠ Set.univ := by
    intro complexInside_eq
    apply domains.inside_ne_univ
    ext point
    constructor
    · exact fun _ ↦ Set.mem_univ point
    · intro _
      have image_mem : planeComplexHomeomorph point ∈ complexInside :=
        complexInside_eq.symm ▸ Set.mem_univ _
      obtain ⟨source, source_mem, source_image⟩ := image_mem
      exact planeComplexHomeomorph.injective source_image ▸ source_mem
  obtain ⟨basePoint, basePoint_mem⟩ := domains.inside_nonempty
  have complexBasePoint_mem : planeComplexHomeomorph basePoint ∈ complexInside :=
    ⟨basePoint, basePoint_mem, rfl⟩
  obtain ⟨complexData, complexBasePoint_image⟩ :=
    Complex.exists_riemannHomeomorphData_map_eq_zero complexInside_isOpen
      complexInside_isSimplyConnected complexInside_ne_univ complexBasePoint_mem
  let homeomorph : domains.inside ≃ₜ Metric.ball (0 : Plane) 1 :=
    (planeComplexHomeomorph.image domains.inside).trans
      (complexData.homeomorph.trans planeUnitBallComplexHomeomorph.symm)
  refine ⟨{
    basePoint := ⟨basePoint, basePoint_mem⟩
    homeomorph := homeomorph
    basePoint_image := ?_
    complexMap := complexData.map
    complexMap_differentiable := complexData.map_differentiable
    complexMap_agrees := ?_
    complexInverseMap := complexData.inverseMap
    complexInverseMap_differentiable := complexData.inverseMap_differentiable
    complexMap_inverse := ?_
    complexInverseMap_map := ?_
    complexInverseMap_deriv_energy := complexData.inverseMap_deriv_energy }⟩
  change planeComplexLinearIsometry.symm
    (complexData.homeomorph ⟨planeComplexHomeomorph basePoint, complexBasePoint_mem⟩) = 0
  rw [complexData.homeomorph_apply, complexBasePoint_image]
  exact map_zero planeComplexLinearIsometry.symm
  intro point
  change planeComplexLinearIsometry
      (planeComplexLinearIsometry.symm
        (complexData.homeomorph
          ⟨planeComplexHomeomorph point, ⟨point, point.property, rfl⟩⟩)) =
    complexData.map (planeComplexHomeomorph point)
  rw [planeComplexLinearIsometry.apply_symm_apply, complexData.homeomorph_apply]
  · intro point point_mem
    rw [complexData.inverseMap_of_mem point_mem, ← complexData.homeomorph_apply]
    exact congrArg Subtype.val
      (complexData.homeomorph.apply_symm_apply ⟨point, point_mem⟩)
  · intro point
    have map_mem : complexData.map point ∈ Metric.ball (0 : ℂ) 1 := by
      rw [← complexData.homeomorph_apply]
      exact (complexData.homeomorph point).property
    rw [complexData.inverseMap_of_mem map_mem]
    have target_eq :
        (⟨complexData.map point, map_mem⟩ : Metric.ball (0 : ℂ) 1) =
          complexData.homeomorph point := by
      apply Subtype.ext
      exact (complexData.homeomorph_apply point).symm
    rw [target_eq, complexData.homeomorph.symm_apply_apply]

namespace JordanInsideRiemannData

theorem complexInside_isBounded {r : UnitSphere → Plane}
    {domains : JordanDomainData r} (_data : JordanInsideRiemannData domains) :
    Bornology.IsBounded (planeComplexHomeomorph '' domains.inside) :=
  planeComplexLinearIsometry.isometry.lipschitz.isBounded_image domains.inside_isBounded

theorem complexInverseMap_deriv_energy_lt_top {r : UnitSphere → Plane}
    {domains : JordanDomainData r} (data : JordanInsideRiemannData domains) :
    (∫⁻ z in Metric.ball (0 : ℂ) 1,
      ENNReal.ofReal (‖deriv data.complexInverseMap z‖ ^ 2) ∂volume) < ∞ := by
  rw [data.complexInverseMap_deriv_energy]
  exact data.complexInside_isBounded.measure_lt_top

end JordanInsideRiemannData

noncomputable def jordanInsideRiemannData {r : UnitSphere → Plane}
    (domains : JordanDomainData r) : JordanInsideRiemannData domains :=
  Classical.choice (exists_jordanInsideRiemannData domains)

def closureInclusion {X : Type*} [TopologicalSpace X] (set : Set X) :
    set → closure set :=
  Set.inclusion subset_closure

theorem closureInclusion_continuous {X : Type*} [TopologicalSpace X] (set : Set X) :
    Continuous (closureInclusion set) :=
  continuous_inclusion subset_closure

theorem closureInclusion_denseRange {X : Type*} [TopologicalSpace X] (set : Set X) :
    DenseRange (closureInclusion set) := by
  exact (denseRange_inclusion_iff subset_closure).mpr Set.Subset.rfl

theorem closureInclusion_isUniformEmbedding {X : Type*} [UniformSpace X]
    (set : Set X) : IsUniformEmbedding (closureInclusion set) :=
  isUniformEmbedding_set_inclusion subset_closure

noncomputable def uniformClosureExtension
    {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {source : Set X} {target : Set Y} (map : source → target) :
    closure source → closure target :=
  (closureInclusion_isUniformEmbedding source).isUniformInducing.isDenseInducing
      (closureInclusion_denseRange source) |>.extend
    (closureInclusion target ∘ map)

theorem uniformClosureExtension_uniformContinuous
    {X Y : Type*} [UniformSpace X] [UniformSpace Y] [CompleteSpace Y]
    {source : Set X} {target : Set Y} (map : source → target)
    (map_uniformContinuous : UniformContinuous map) :
    UniformContinuous (uniformClosureExtension map) := by
  letI : CompleteSpace (closure target : Set Y) :=
    isClosed_closure.isComplete.completeSpace_coe
  apply uniformContinuous_uniformly_extend
    (closureInclusion_isUniformEmbedding source).isUniformInducing
    (closureInclusion_denseRange source)
  exact (closureInclusion_isUniformEmbedding target).uniformContinuous.comp
    map_uniformContinuous

theorem uniformClosureExtension_inclusion
    {X Y : Type*} [UniformSpace X] [UniformSpace Y] [CompleteSpace Y] [T0Space Y]
    {source : Set X} {target : Set Y} (map : source → target)
    (map_uniformContinuous : UniformContinuous map) (point : source) :
    uniformClosureExtension map (closureInclusion source point) =
      closureInclusion target (map point) := by
  letI : CompleteSpace (closure target : Set Y) :=
    isClosed_closure.isComplete.completeSpace_coe
  exact uniformly_extend_of_ind
    (closureInclusion_isUniformEmbedding source).isUniformInducing
    (closureInclusion_denseRange source)
    ((closureInclusion_isUniformEmbedding target).uniformContinuous.comp
      map_uniformContinuous) point

structure MutualContinuousExtensionData
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {source : Set X} {target : Set Y} (homeomorph : source ≃ₜ target) where
  forward : closure source → closure target
  inverse : closure target → closure source
  forward_continuous : Continuous forward
  inverse_continuous : Continuous inverse
  forward_inclusion :
    forward ∘ closureInclusion source = closureInclusion target ∘ homeomorph
  inverse_inclusion :
    inverse ∘ closureInclusion target = closureInclusion source ∘ homeomorph.symm

noncomputable def mutualContinuousExtensionsOfUniformContinuous
    {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    [CompleteSpace X] [CompleteSpace Y] [T0Space X] [T0Space Y]
    {source : Set X} {target : Set Y} (homeomorph : source ≃ₜ target)
    (forward_uniformContinuous : UniformContinuous homeomorph)
    (inverse_uniformContinuous : UniformContinuous homeomorph.symm) :
    MutualContinuousExtensionData homeomorph where
  forward := uniformClosureExtension homeomorph
  inverse := uniformClosureExtension homeomorph.symm
  forward_continuous :=
    (uniformClosureExtension_uniformContinuous homeomorph
      forward_uniformContinuous).continuous
  inverse_continuous :=
    (uniformClosureExtension_uniformContinuous homeomorph.symm
      inverse_uniformContinuous).continuous
  forward_inclusion := by
    funext point
    exact uniformClosureExtension_inclusion homeomorph
      forward_uniformContinuous point
  inverse_inclusion := by
    funext point
    exact uniformClosureExtension_inclusion homeomorph.symm
      inverse_uniformContinuous point

namespace MutualContinuousExtensionData

theorem inverse_forward
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] {source : Set X} {target : Set Y}
    {homeomorph : source ≃ₜ target}
    (extensions : MutualContinuousExtensionData homeomorph) :
    extensions.inverse ∘ extensions.forward = id := by
  apply (closureInclusion_denseRange source).equalizer
    (extensions.inverse_continuous.comp extensions.forward_continuous) continuous_id
  funext point
  change extensions.inverse (extensions.forward (closureInclusion source point)) =
    closureInclusion source point
  rw [show extensions.forward (closureInclusion source point) =
      closureInclusion target (homeomorph point) by
    exact congrFun extensions.forward_inclusion point]
  rw [show extensions.inverse (closureInclusion target (homeomorph point)) =
      closureInclusion source (homeomorph.symm (homeomorph point)) by
    exact congrFun extensions.inverse_inclusion (homeomorph point)]
  rw [homeomorph.symm_apply_apply]

theorem forward_inverse
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] {source : Set X} {target : Set Y}
    {homeomorph : source ≃ₜ target}
    (extensions : MutualContinuousExtensionData homeomorph) :
    extensions.forward ∘ extensions.inverse = id := by
  apply (closureInclusion_denseRange target).equalizer
    (extensions.forward_continuous.comp extensions.inverse_continuous) continuous_id
  funext point
  change extensions.forward (extensions.inverse (closureInclusion target point)) =
    closureInclusion target point
  rw [show extensions.inverse (closureInclusion target point) =
      closureInclusion source (homeomorph.symm point) by
    exact congrFun extensions.inverse_inclusion point]
  rw [show extensions.forward (closureInclusion source (homeomorph.symm point)) =
      closureInclusion target (homeomorph (homeomorph.symm point)) by
    exact congrFun extensions.forward_inclusion (homeomorph.symm point)]
  rw [homeomorph.apply_symm_apply]

noncomputable def toHomeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] {source : Set X} {target : Set Y}
    {homeomorph : source ≃ₜ target}
    (extensions : MutualContinuousExtensionData homeomorph) :
    closure source ≃ₜ closure target where
  toFun := extensions.forward
  invFun := extensions.inverse
  left_inv := fun point ↦ congrFun extensions.inverse_forward point
  right_inv := fun point ↦ congrFun extensions.forward_inverse point
  continuous_toFun := extensions.forward_continuous
  continuous_invFun := extensions.inverse_continuous

end MutualContinuousExtensionData

end

end Submission
