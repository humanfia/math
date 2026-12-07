import Submission.BoundaryCorrection

open Set Metric Function

namespace Submission

noncomputable section

noncomputable def subtypeExtension {set : Set Plane} (map : set → Plane) : Plane → Plane :=
  Function.extend Subtype.val map fun _ ↦ 0

@[simp]
theorem subtypeExtension_apply_of_mem {set : Set Plane} (map : set → Plane)
    {point : Plane} (point_mem : point ∈ set) :
    subtypeExtension map point = map ⟨point, point_mem⟩ :=
  Function.extend_val_apply point_mem

theorem continuousOn_subtypeExtension {set : Set Plane} {map : set → Plane}
    (map_continuous : Continuous map) : ContinuousOn (subtypeExtension map) set := by
  rw [continuousOn_iff_continuous_domRestrict]
  have restrict_eq : set.domRestrict (subtypeExtension map) = map := by
    funext point
    exact subtypeExtension_apply_of_mem map point.property
  rw [restrict_eq]
  exact map_continuous

namespace JordanAgreeingHomeomorphData

noncomputable def insideForwardExtension
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanAgreeingHomeomorphData domains) : Plane → Plane :=
  subtypeExtension fun point : ClosedUnitDisk ↦ (data.inside.homeomorph point : Plane)

noncomputable def outsideForwardExtension
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanAgreeingHomeomorphData domains) : Plane → Plane :=
  subtypeExtension fun point : ClosedUnitExterior ↦ (data.outside.homeomorph point : Plane)

noncomputable def insideInverseExtension
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanAgreeingHomeomorphData domains) : Plane → Plane :=
  subtypeExtension fun point : InsideClosure domains ↦
    (data.inside.homeomorph.symm point : Plane)

noncomputable def outsideInverseExtension
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanAgreeingHomeomorphData domains) : Plane → Plane :=
  subtypeExtension fun point : OutsideClosure domains ↦
    (data.outside.homeomorph.symm point : Plane)

theorem continuousOn_insideForwardExtension
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanAgreeingHomeomorphData domains) :
    ContinuousOn data.insideForwardExtension ClosedUnitDisk :=
  continuousOn_subtypeExtension
    (continuous_subtype_val.comp data.inside.homeomorph.continuous)

theorem continuousOn_outsideForwardExtension
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanAgreeingHomeomorphData domains) :
    ContinuousOn data.outsideForwardExtension ClosedUnitExterior :=
  continuousOn_subtypeExtension
    (continuous_subtype_val.comp data.outside.homeomorph.continuous)

theorem continuousOn_insideInverseExtension
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanAgreeingHomeomorphData domains) :
    ContinuousOn data.insideInverseExtension (InsideClosure domains) :=
  continuousOn_subtypeExtension
    (continuous_subtype_val.comp data.inside.homeomorph.symm.continuous)

theorem continuousOn_outsideInverseExtension
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanAgreeingHomeomorphData domains) :
    ContinuousOn data.outsideInverseExtension (OutsideClosure domains) :=
  continuousOn_subtypeExtension
    (continuous_subtype_val.comp data.outside.homeomorph.symm.continuous)

theorem forwardExtensions_eq_of_mem_inter
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanAgreeingHomeomorphData domains) {point : Plane}
    (point_mem : point ∈ (ClosedUnitDisk : Set Plane) ∩ ClosedUnitExterior) :
    data.insideForwardExtension point = data.outsideForwardExtension point := by
  have point_sphere : point ∈ UnitSphere := by
    rw [← closedUnitDisk_inter_closedUnitExterior]
    exact point_mem
  let spherePoint : UnitSphere := ⟨point, point_sphere⟩
  simpa only [insideForwardExtension, outsideForwardExtension,
    subtypeExtension_apply_of_mem
      (fun point : ClosedUnitDisk ↦ (data.inside.homeomorph point : Plane)) point_mem.1,
    subtypeExtension_apply_of_mem
      (fun point : ClosedUnitExterior ↦ (data.outside.homeomorph point : Plane)) point_mem.2,
    insideBoundaryMap, outsideBoundaryMap,
    unitSphereToClosedUnitDisk, unitSphereToClosedUnitExterior] using
      (data.boundary_eq spherePoint).symm

theorem inverseExtensions_eq_of_mem_inter
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanAgreeingHomeomorphData domains) {point : Plane}
    (point_mem : point ∈ InsideClosure domains ∩ OutsideClosure domains) :
    data.insideInverseExtension point = data.outsideInverseExtension point := by
  have point_curve : point ∈ Set.range r := by
    rw [← domains.closure_inter]
    exact point_mem
  have point_mem_inside_boundary : point ∈
      Set.range (insideBoundaryMap domains data.inside.homeomorph) := by
    rw [data.inside.boundary_range]
    exact point_curve
  obtain ⟨spherePoint, spherePoint_eq⟩ := point_mem_inside_boundary
  have inside_subtype_eq :
      data.inside.homeomorph (unitSphereToClosedUnitDisk spherePoint) =
        ⟨point, point_mem.1⟩ := by
    apply Subtype.ext
    exact spherePoint_eq
  have outside_subtype_eq :
      data.outside.homeomorph (unitSphereToClosedUnitExterior spherePoint) =
        ⟨point, point_mem.2⟩ := by
    apply Subtype.ext
    exact (data.boundary_eq spherePoint).trans spherePoint_eq
  rw [insideInverseExtension, outsideInverseExtension,
    subtypeExtension_apply_of_mem
      (fun point : InsideClosure domains ↦
        (data.inside.homeomorph.symm point : Plane)) point_mem.1,
    subtypeExtension_apply_of_mem
      (fun point : OutsideClosure domains ↦
        (data.outside.homeomorph.symm point : Plane)) point_mem.2,
    ← inside_subtype_eq, data.inside.homeomorph.symm_apply_apply,
    ← outside_subtype_eq, data.outside.homeomorph.symm_apply_apply]
  rfl

noncomputable def pastedForward
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanAgreeingHomeomorphData domains) : Plane → Plane := by
  classical
  exact (ClosedUnitDisk : Set Plane).piecewise
    data.insideForwardExtension data.outsideForwardExtension

noncomputable def pastedInverse
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanAgreeingHomeomorphData domains) : Plane → Plane := by
  classical
  exact (InsideClosure domains : Set Plane).piecewise
    data.insideInverseExtension data.outsideInverseExtension

theorem pastedForward_eq_inside_of_mem
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanAgreeingHomeomorphData domains) {point : Plane}
    (point_mem : point ∈ ClosedUnitDisk) :
    data.pastedForward point = data.inside.homeomorph ⟨point, point_mem⟩ := by
  classical
  rw [pastedForward, Set.piecewise, if_pos point_mem,
    insideForwardExtension,
    subtypeExtension_apply_of_mem
      (fun point : ClosedUnitDisk ↦ (data.inside.homeomorph point : Plane)) point_mem]

theorem pastedForward_eq_outside_of_mem
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanAgreeingHomeomorphData domains) {point : Plane}
    (point_mem : point ∈ ClosedUnitExterior) :
    data.pastedForward point = data.outside.homeomorph ⟨point, point_mem⟩ := by
  by_cases point_mem_disk : point ∈ ClosedUnitDisk
  · rw [data.pastedForward_eq_inside_of_mem point_mem_disk]
    have extension_eq := data.forwardExtensions_eq_of_mem_inter
      ⟨point_mem_disk, point_mem⟩
    rw [insideForwardExtension, outsideForwardExtension,
      subtypeExtension_apply_of_mem
        (fun point : ClosedUnitDisk ↦ (data.inside.homeomorph point : Plane)) point_mem_disk,
      subtypeExtension_apply_of_mem
        (fun point : ClosedUnitExterior ↦ (data.outside.homeomorph point : Plane)) point_mem]
      at extension_eq
    exact extension_eq
  · classical
    rw [pastedForward, Set.piecewise, if_neg point_mem_disk,
      outsideForwardExtension,
      subtypeExtension_apply_of_mem
        (fun point : ClosedUnitExterior ↦ (data.outside.homeomorph point : Plane)) point_mem]

theorem pastedInverse_eq_inside_of_mem
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanAgreeingHomeomorphData domains) {point : Plane}
    (point_mem : point ∈ InsideClosure domains) :
    data.pastedInverse point = data.inside.homeomorph.symm ⟨point, point_mem⟩ := by
  classical
  rw [pastedInverse, Set.piecewise, if_pos point_mem,
    insideInverseExtension,
    subtypeExtension_apply_of_mem
      (fun point : InsideClosure domains ↦
        (data.inside.homeomorph.symm point : Plane)) point_mem]

theorem pastedInverse_eq_outside_of_mem
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanAgreeingHomeomorphData domains) {point : Plane}
    (point_mem : point ∈ OutsideClosure domains) :
    data.pastedInverse point = data.outside.homeomorph.symm ⟨point, point_mem⟩ := by
  by_cases point_mem_inside : point ∈ InsideClosure domains
  · rw [data.pastedInverse_eq_inside_of_mem point_mem_inside]
    have extension_eq := data.inverseExtensions_eq_of_mem_inter
      ⟨point_mem_inside, point_mem⟩
    rw [insideInverseExtension, outsideInverseExtension,
      subtypeExtension_apply_of_mem
        (fun point : InsideClosure domains ↦
          (data.inside.homeomorph.symm point : Plane)) point_mem_inside,
      subtypeExtension_apply_of_mem
        (fun point : OutsideClosure domains ↦
          (data.outside.homeomorph.symm point : Plane)) point_mem]
      at extension_eq
    exact extension_eq
  · classical
    rw [pastedInverse, Set.piecewise, if_neg point_mem_inside,
      outsideInverseExtension,
      subtypeExtension_apply_of_mem
        (fun point : OutsideClosure domains ↦
          (data.outside.homeomorph.symm point : Plane)) point_mem]

theorem continuous_pastedForward
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanAgreeingHomeomorphData domains) :
    Continuous data.pastedForward := by
  have inside_continuous : ContinuousOn data.pastedForward ClosedUnitDisk :=
    data.continuousOn_insideForwardExtension.congr fun point point_mem ↦ by
      rw [data.pastedForward_eq_inside_of_mem point_mem,
        insideForwardExtension,
        subtypeExtension_apply_of_mem
          (fun point : ClosedUnitDisk ↦ (data.inside.homeomorph point : Plane)) point_mem]
  have outside_continuous : ContinuousOn data.pastedForward ClosedUnitExterior :=
    data.continuousOn_outsideForwardExtension.congr fun point point_mem ↦ by
      rw [data.pastedForward_eq_outside_of_mem point_mem,
        outsideForwardExtension,
        subtypeExtension_apply_of_mem
          (fun point : ClosedUnitExterior ↦
            (data.outside.homeomorph point : Plane)) point_mem]
  rw [← continuousOn_univ, ← closedUnitDisk_union_closedUnitExterior]
  exact inside_continuous.union_of_isClosed outside_continuous
    Metric.isClosed_closedBall Metric.isOpen_ball.isClosed_compl

theorem continuous_pastedInverse
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanAgreeingHomeomorphData domains) :
    Continuous data.pastedInverse := by
  have inside_continuous :
      ContinuousOn data.pastedInverse (InsideClosure domains) :=
    data.continuousOn_insideInverseExtension.congr fun point point_mem ↦ by
      rw [data.pastedInverse_eq_inside_of_mem point_mem,
        insideInverseExtension,
        subtypeExtension_apply_of_mem
          (fun point : InsideClosure domains ↦
            (data.inside.homeomorph.symm point : Plane)) point_mem]
  have outside_continuous :
      ContinuousOn data.pastedInverse (OutsideClosure domains) :=
    data.continuousOn_outsideInverseExtension.congr fun point point_mem ↦ by
      rw [data.pastedInverse_eq_outside_of_mem point_mem,
        outsideInverseExtension,
        subtypeExtension_apply_of_mem
          (fun point : OutsideClosure domains ↦
            (data.outside.homeomorph.symm point : Plane)) point_mem]
  rw [← continuousOn_univ, ← domains.closure_union]
  exact inside_continuous.union_of_isClosed outside_continuous
    isClosed_closure isClosed_closure

theorem pastedInverse_pastedForward
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanAgreeingHomeomorphData domains) (point : Plane) :
    data.pastedInverse (data.pastedForward point) = point := by
  by_cases point_mem_disk : point ∈ ClosedUnitDisk
  · rw [data.pastedForward_eq_inside_of_mem point_mem_disk]
    rw [data.pastedInverse_eq_inside_of_mem
      (data.inside.homeomorph ⟨point, point_mem_disk⟩).property]
    exact congrArg Subtype.val
      (data.inside.homeomorph.symm_apply_apply ⟨point, point_mem_disk⟩)
  · have point_mem_exterior : point ∈ ClosedUnitExterior := fun point_mem_ball ↦
      point_mem_disk (Metric.ball_subset_closedBall point_mem_ball)
    rw [data.pastedForward_eq_outside_of_mem point_mem_exterior]
    rw [data.pastedInverse_eq_outside_of_mem
      (data.outside.homeomorph ⟨point, point_mem_exterior⟩).property]
    exact congrArg Subtype.val
      (data.outside.homeomorph.symm_apply_apply ⟨point, point_mem_exterior⟩)

theorem pastedForward_pastedInverse
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanAgreeingHomeomorphData domains) (point : Plane) :
    data.pastedForward (data.pastedInverse point) = point := by
  by_cases point_mem_inside : point ∈ InsideClosure domains
  · rw [data.pastedInverse_eq_inside_of_mem point_mem_inside]
    rw [data.pastedForward_eq_inside_of_mem
      (data.inside.homeomorph.symm ⟨point, point_mem_inside⟩).property]
    exact congrArg Subtype.val
      (data.inside.homeomorph.apply_symm_apply ⟨point, point_mem_inside⟩)
  · have point_mem_outside : point ∈ OutsideClosure domains := by
      have point_mem_union : point ∈
          closure domains.inside ∪ closure domains.outside := by
        rw [domains.closure_union]
        exact Set.mem_univ point
      exact point_mem_union.resolve_left point_mem_inside
    rw [data.pastedInverse_eq_outside_of_mem point_mem_outside]
    rw [data.pastedForward_eq_outside_of_mem
      (data.outside.homeomorph.symm ⟨point, point_mem_outside⟩).property]
    exact congrArg Subtype.val
      (data.outside.homeomorph.apply_symm_apply ⟨point, point_mem_outside⟩)

end JordanAgreeingHomeomorphData

structure JordanPastedHomeomorphData {r : UnitSphere → Plane}
    (domains : JordanDomainData r) where
  regional : JordanAgreeingHomeomorphData domains
  forward_continuous : Continuous regional.pastedForward
  inverse_continuous : Continuous regional.pastedInverse
  inverse_forward (point : Plane) :
    regional.pastedInverse (regional.pastedForward point) = point
  forward_inverse (point : Plane) :
    regional.pastedForward (regional.pastedInverse point) = point

namespace JordanAgreeingHomeomorphData

noncomputable def jordanPastedHomeomorphData
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanAgreeingHomeomorphData domains) :
    JordanPastedHomeomorphData domains where
  regional := data
  forward_continuous := data.continuous_pastedForward
  inverse_continuous := data.continuous_pastedInverse
  inverse_forward := data.pastedInverse_pastedForward
  forward_inverse := data.pastedForward_pastedInverse

end JordanAgreeingHomeomorphData

noncomputable def jordanPastedHomeomorphData
    {r : UnitSphere → Plane} (domains : JordanDomainData r) :
    JordanPastedHomeomorphData domains :=
  (jordanAgreeingHomeomorphData domains).jordanPastedHomeomorphData

end

end Submission
