import Submission.JordanDomain

noncomputable section

namespace Submission

def unitSphereToClosedUnitDisk (point : UnitSphere) : ClosedUnitDisk :=
  ⟨point, Metric.sphere_subset_closedBall point.property⟩

def unitSphereToClosedUnitExterior (point : UnitSphere) : ClosedUnitExterior :=
  ⟨point, fun point_mem_ball ↦
    Set.disjoint_left.mp Metric.sphere_disjoint_ball point.property point_mem_ball⟩

@[simp]
theorem coe_unitSphereToClosedUnitDisk (point : UnitSphere) :
    (unitSphereToClosedUnitDisk point : Plane) = point :=
  rfl

@[simp]
theorem coe_unitSphereToClosedUnitExterior (point : UnitSphere) :
    (unitSphereToClosedUnitExterior point : Plane) = point :=
  rfl

theorem continuous_unitSphereToClosedUnitDisk : Continuous unitSphereToClosedUnitDisk :=
  continuous_subtype_val.subtype_mk fun point ↦ Metric.sphere_subset_closedBall point.property

theorem continuous_unitSphereToClosedUnitExterior :
    Continuous unitSphereToClosedUnitExterior :=
  continuous_subtype_val.subtype_mk fun point point_mem_ball ↦
    Set.disjoint_left.mp Metric.sphere_disjoint_ball point.property point_mem_ball

theorem unitSphereToClosedUnitDisk_injective :
    Function.Injective unitSphereToClosedUnitDisk := fun _ _ point_eq ↦
  Subtype.ext (congrArg (fun point : ClosedUnitDisk ↦ (point : Plane)) point_eq)

theorem unitSphereToClosedUnitExterior_injective :
    Function.Injective unitSphereToClosedUnitExterior := fun _ _ point_eq ↦
  Subtype.ext (congrArg (fun point : ClosedUnitExterior ↦ (point : Plane)) point_eq)

theorem closedUnitDisk_union_closedUnitExterior :
    (ClosedUnitDisk : Set Plane) ∪ ClosedUnitExterior = Set.univ := by
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro point _
  by_cases point_mem_ball : point ∈ Metric.ball (0 : Plane) 1
  · exact Or.inl (Metric.ball_subset_closedBall point_mem_ball)
  · exact Or.inr point_mem_ball

theorem closedUnitDisk_inter_closedUnitExterior :
    (ClosedUnitDisk : Set Plane) ∩ ClosedUnitExterior = UnitSphere := by
  simpa [ClosedUnitDisk, ClosedUnitExterior, UnitSphere, Set.sdiff_eq] using
    (Metric.closedBall_sdiff_ball :
      Metric.closedBall (0 : Plane) 1 \ Metric.ball (0 : Plane) 1 =
        Metric.sphere (0 : Plane) 1)

def insideBoundaryMap {r : UnitSphere → Plane} (domains : JordanDomainData r)
    (homeomorph : ClosedUnitDisk ≃ₜ InsideClosure domains) (point : UnitSphere) : Plane :=
  homeomorph (unitSphereToClosedUnitDisk point)

def outsideBoundaryMap {r : UnitSphere → Plane} (domains : JordanDomainData r)
    (homeomorph : ClosedUnitExterior ≃ₜ OutsideClosure domains) (point : UnitSphere) : Plane :=
  homeomorph (unitSphereToClosedUnitExterior point)

structure JordanInsideHomeomorphData {r : UnitSphere → Plane}
    (domains : JordanDomainData r) where
  homeomorph : ClosedUnitDisk ≃ₜ InsideClosure domains
  boundary_range : Set.range (insideBoundaryMap domains homeomorph) = Set.range r

structure JordanOutsideHomeomorphData {r : UnitSphere → Plane}
    (domains : JordanDomainData r) where
  homeomorph : ClosedUnitExterior ≃ₜ OutsideClosure domains
  boundary_range : Set.range (outsideBoundaryMap domains homeomorph) = Set.range r

structure JordanRegionalHomeomorphData {r : UnitSphere → Plane}
    (domains : JordanDomainData r) where
  inside : JordanInsideHomeomorphData domains
  outside : JordanOutsideHomeomorphData domains

namespace JordanInsideHomeomorphData

theorem boundaryMap_continuous {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideHomeomorphData domains) :
    Continuous (insideBoundaryMap domains data.homeomorph) :=
  continuous_subtype_val.comp
    (data.homeomorph.continuous.comp continuous_unitSphereToClosedUnitDisk)

theorem boundaryMap_injective {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideHomeomorphData domains) :
    Function.Injective (insideBoundaryMap domains data.homeomorph) := by
  intro left right point_eq
  apply unitSphereToClosedUnitDisk_injective
  apply data.homeomorph.injective
  exact Subtype.ext point_eq

theorem boundaryMap_isClosedEmbedding {r : UnitSphere → Plane}
    {domains : JordanDomainData r} (data : JordanInsideHomeomorphData domains) :
    Topology.IsClosedEmbedding (insideBoundaryMap domains data.homeomorph) :=
  data.boundaryMap_continuous.isClosedEmbedding data.boundaryMap_injective

noncomputable def boundaryRangeHomeomorph {r : UnitSphere → Plane}
    {domains : JordanDomainData r} (data : JordanInsideHomeomorphData domains) :
    UnitSphere ≃ₜ Set.range r :=
  data.boundaryMap_isClosedEmbedding.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr data.boundary_range)

noncomputable def boundaryParameterization {r : UnitSphere → Plane}
    {domains : JordanDomainData r} (data : JordanInsideHomeomorphData domains) :
    UnitSphere ≃ₜ UnitSphere :=
  data.boundaryRangeHomeomorph.trans domains.curveHomeomorph.symm

theorem boundaryParameterization_apply {r : UnitSphere → Plane}
    {domains : JordanDomainData r} (data : JordanInsideHomeomorphData domains)
    (point : UnitSphere) :
    r (data.boundaryParameterization point) = insideBoundaryMap domains data.homeomorph point := by
  rw [← domains.coe_curveHomeomorph_apply (data.boundaryParameterization point)]
  simp only [boundaryParameterization, Homeomorph.trans_apply]
  rw [domains.curveHomeomorph.apply_symm_apply]
  rfl

end JordanInsideHomeomorphData

namespace JordanOutsideHomeomorphData

theorem boundaryMap_continuous {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanOutsideHomeomorphData domains) :
    Continuous (outsideBoundaryMap domains data.homeomorph) :=
  continuous_subtype_val.comp
    (data.homeomorph.continuous.comp continuous_unitSphereToClosedUnitExterior)

theorem boundaryMap_injective {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanOutsideHomeomorphData domains) :
    Function.Injective (outsideBoundaryMap domains data.homeomorph) := by
  intro left right point_eq
  apply unitSphereToClosedUnitExterior_injective
  apply data.homeomorph.injective
  exact Subtype.ext point_eq

theorem boundaryMap_isClosedEmbedding {r : UnitSphere → Plane}
    {domains : JordanDomainData r} (data : JordanOutsideHomeomorphData domains) :
    Topology.IsClosedEmbedding (outsideBoundaryMap domains data.homeomorph) :=
  data.boundaryMap_continuous.isClosedEmbedding data.boundaryMap_injective

noncomputable def boundaryRangeHomeomorph {r : UnitSphere → Plane}
    {domains : JordanDomainData r} (data : JordanOutsideHomeomorphData domains) :
    UnitSphere ≃ₜ Set.range r :=
  data.boundaryMap_isClosedEmbedding.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr data.boundary_range)

noncomputable def boundaryParameterization {r : UnitSphere → Plane}
    {domains : JordanDomainData r} (data : JordanOutsideHomeomorphData domains) :
    UnitSphere ≃ₜ UnitSphere :=
  data.boundaryRangeHomeomorph.trans domains.curveHomeomorph.symm

theorem boundaryParameterization_apply {r : UnitSphere → Plane}
    {domains : JordanDomainData r} (data : JordanOutsideHomeomorphData domains)
    (point : UnitSphere) :
    r (data.boundaryParameterization point) =
      outsideBoundaryMap domains data.homeomorph point := by
  rw [← domains.coe_curveHomeomorph_apply (data.boundaryParameterization point)]
  simp only [boundaryParameterization, Homeomorph.trans_apply]
  rw [domains.curveHomeomorph.apply_symm_apply]
  rfl

end JordanOutsideHomeomorphData

namespace JordanRegionalHomeomorphData

noncomputable def boundaryDiscrepancy {r : UnitSphere → Plane}
    {domains : JordanDomainData r} (data : JordanRegionalHomeomorphData domains) :
    UnitSphere ≃ₜ UnitSphere :=
  data.inside.boundaryParameterization.trans
    data.outside.boundaryParameterization.symm

theorem outsideBoundaryMap_boundaryDiscrepancy {r : UnitSphere → Plane}
    {domains : JordanDomainData r} (data : JordanRegionalHomeomorphData domains)
    (point : UnitSphere) :
    outsideBoundaryMap domains data.outside.homeomorph (data.boundaryDiscrepancy point) =
      insideBoundaryMap domains data.inside.homeomorph point := by
  rw [← data.outside.boundaryParameterization_apply,
    boundaryDiscrepancy, Homeomorph.trans_apply,
    data.outside.boundaryParameterization.apply_symm_apply,
    data.inside.boundaryParameterization_apply]

end JordanRegionalHomeomorphData

end Submission
