import Submission.BoundaryComponentCircle
import Submission.BoundaryTransverseField

open LeanEval.Geometry
open scoped Manifold ContDiff Topology

namespace Submission

open Set
open ComplexCoordinateDisk

noncomputable section

namespace AmbientC1CompactSurface

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [SecondCountableTopology X] [ChartedSpace ℂ X] [IsManifold mℂ 1 X]

set_option backward.isDefEq.respectTransparency false in
omit [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]
    [IsManifold mℂ 1 X] in
theorem mem_boundaryRealC1Chart_source_iff (K : AmbientC1CompactSurface X)
    (p q : frontier K.carrier) :
    q ∈ (K.boundaryRealC1Chart p).source ↔
      q.1 ∈ (K.boundaryC1Chart p).toOpenPartialHomeomorph.source := by
  simp [boundaryRealC1Chart, subtypeLocalChartOfIsImage,
    sourceOpenInSubtype]

set_option backward.isDefEq.respectTransparency false in
omit [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]
    [IsManifold mℂ 1 X] in
theorem mem_boundaryRealC1Chart_target_iff (K : AmbientC1CompactSurface X)
    (p : frontier K.carrier) (t : ℝ) :
    t ∈ (K.boundaryRealC1Chart p).target ↔
      (0, t) ∈ (K.boundaryC1Chart p).toOpenPartialHomeomorph.target := by
  simp [boundaryRealC1Chart, subtypeLocalChartOfIsImage,
    targetOpenInSubtype, coordinateBoundaryLineHomeomorphReal]

set_option backward.isDefEq.respectTransparency false in
omit [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]
    [IsManifold mℂ 1 X] in
theorem boundaryRealC1Chart_apply (K : AmbientC1CompactSurface X)
    (p q : frontier K.carrier)
    (hq : q ∈ (K.boundaryRealC1Chart p).source) :
    K.boundaryRealC1Chart p q =
      ((K.boundaryC1Chart p).toOpenPartialHomeomorph q.1).2 := by
  let e := (K.boundaryC1Chart p).toOpenPartialHomeomorph
  let U := sourceOpenInSubtype e (frontier K.carrier)
  have hU : Nonempty U :=
    ⟨⟨p, K.mem_boundaryC1Chart_source p⟩⟩
  let u := U.openPartialHomeomorphSubtypeCoe hU
  have hqu : q ∈ u.target := by
    change q ∈ (U.openPartialHomeomorphSubtypeCoe hU).target
    rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    exact (K.mem_boundaryRealC1Chart_source_iff p q).mp hq
  have hu : (u.symm q).1 = q := by
    simpa only [u, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_coe,
      id_eq] using u.right_inv hqu
  simp [boundaryRealC1Chart, subtypeLocalChartOfIsImage,
    homeomorphSubtypeOpenOfIsImage, coordinateBoundaryLineHomeomorphReal]
  rw [hu]

set_option backward.isDefEq.respectTransparency false in
omit [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]
    [IsManifold mℂ 1 X] in
theorem boundaryRealC1Chart_symm_apply (K : AmbientC1CompactSurface X)
    (p : frontier K.carrier) (t : ℝ)
    (ht : t ∈ (K.boundaryRealC1Chart p).target) :
    ((K.boundaryRealC1Chart p).symm t).1 =
      (K.boundaryC1Chart p).toOpenPartialHomeomorph.symm (0, t) := by
  let e := (K.boundaryC1Chart p).toOpenPartialHomeomorph
  let V := targetOpenInSubtype e coordinateBoundaryLine
  have hpE := K.mem_boundaryC1Chart_source p
  have hepTarget : e p.1 ∈ e.target := e.map_source hpE
  have hepLine : e p.1 ∈ coordinateBoundaryLine := by
    rw [← frontier_coordinateHalfPlane]
    exact ((K.boundaryC1Chart_isImage p).frontier.apply_mem_iff hpE).mpr p.2
  have hV : Nonempty V := ⟨⟨⟨e p.1, hepLine⟩, hepTarget⟩⟩
  let v := V.openPartialHomeomorphSubtypeCoe hV
  let qt : coordinateBoundaryLine := ⟨(0, t), by
    change (0 : ℝ) = 0
    rfl⟩
  have hqv : qt ∈ v.target := by
    change qt ∈ (V.openPartialHomeomorphSubtypeCoe hV).target
    rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    exact (K.mem_boundaryRealC1Chart_target_iff p t).mp ht
  have hv : (v.symm qt).1 = qt := by
    simpa only [v, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_coe,
      id_eq] using v.right_inv hqv
  simp [boundaryRealC1Chart, subtypeLocalChartOfIsImage,
    homeomorphSubtypeOpenOfIsImage, coordinateBoundaryLineHomeomorphReal]
  rw [hv]

omit [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]
    [IsManifold mℂ 1 X] in
theorem boundaryRealC1Transition_mapsTo_ambient
    (K : AmbientC1CompactSurface X) (p q : frontier K.carrier) :
    MapsTo (fun t : ℝ => (0, t))
      ((K.boundaryRealC1Chart p).symm.trans (K.boundaryRealC1Chart q)).source
      ((K.boundaryC1Chart p).toOpenPartialHomeomorph.symm.trans
        (K.boundaryC1Chart q).toOpenPartialHomeomorph).source := by
  intro t ht
  rw [OpenPartialHomeomorph.trans_source] at ht ⊢
  have htAmbient := (K.mem_boundaryRealC1Chart_target_iff p t).mp ht.1
  have hsymm := K.boundaryRealC1Chart_symm_apply p t ht.1
  have hqAmbient := (K.mem_boundaryRealC1Chart_source_iff q
    ((K.boundaryRealC1Chart p).symm t)).mp ht.2
  rw [hsymm] at hqAmbient
  exact ⟨htAmbient, hqAmbient⟩

omit [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]
    [IsManifold mℂ 1 X] in
theorem boundaryRealC1Transition_apply
    (K : AmbientC1CompactSurface X) (p q : frontier K.carrier)
    {t : ℝ}
    (ht : t ∈ ((K.boundaryRealC1Chart p).symm.trans
      (K.boundaryRealC1Chart q)).source) :
    ((K.boundaryRealC1Chart p).symm.trans
      (K.boundaryRealC1Chart q)) t =
      (((K.boundaryC1Chart p).toOpenPartialHomeomorph.symm.trans
        (K.boundaryC1Chart q).toOpenPartialHomeomorph) (0, t)).2 := by
  have ht' := ht
  rw [OpenPartialHomeomorph.trans_source] at ht'
  have hsymm := K.boundaryRealC1Chart_symm_apply p t ht'.1
  change K.boundaryRealC1Chart q ((K.boundaryRealC1Chart p).symm t) =
    ((K.boundaryC1Chart q).toOpenPartialHomeomorph
      ((K.boundaryC1Chart p).toOpenPartialHomeomorph.symm (0, t))).2
  rw [K.boundaryRealC1Chart_apply q _ ht'.2, hsymm]

omit [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]
    [IsManifold mℂ 1 X] in
/-- Every transition of the explicit boundary atlas is genuinely C¹. -/
theorem boundaryRealC1Transition_contDiffOn
    (K : AmbientC1CompactSurface X) (p q : frontier K.carrier) :
    ContDiffOn ℝ 1
      ((K.boundaryRealC1Chart p).symm.trans (K.boundaryRealC1Chart q))
      ((K.boundaryRealC1Chart p).symm.trans
        (K.boundaryRealC1Chart q)).source := by
  let T := (K.boundaryC1Chart p).toOpenPartialHomeomorph.symm.trans
    (K.boundaryC1Chart q).toOpenPartialHomeomorph
  have hlift : ContDiff ℝ 1 (fun t : ℝ => ((0 : ℝ), t)) := by fun_prop
  have hT : ContDiffOn ℝ 1 (fun t : ℝ => T (0, t))
      ((K.boundaryRealC1Chart p).symm.trans
        (K.boundaryRealC1Chart q)).source := by
    exact (boundaryChartTransition_contDiffOn
      (K.boundaryC1Chart p) (K.boundaryC1Chart q)).comp
        hlift.contDiffOn (K.boundaryRealC1Transition_mapsTo_ambient p q)
  exact hT.snd.congr fun t ht => K.boundaryRealC1Transition_apply p q ht

/-- The order-one boundary atlas is the same explicit atlas used by the topological boundary
interface.  Keeping a single charted space makes all downstream regularity statements refer to
the selected ambient C¹ half-plane charts rather than to a merely compatible witness atlas. -/
noncomputable abbrev chartedSpaceBoundaryC1 (K : AmbientC1CompactSurface X) :
    ChartedSpace ℝ (frontier K.carrier) := K.chartedSpaceBoundaryReal

omit [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]
    [IsManifold mℂ 1 X] in
/-- The frontier atlas induced by ambient C¹ half-plane charts is an order-one manifold atlas. -/
theorem isManifold_one_boundaryC1 (K : AmbientC1CompactSurface X) :
    letI := K.chartedSpaceBoundaryC1
    IsManifold (modelWithCornersSelf ℝ ℝ) 1 (frontier K.carrier) := by
  let _ := K.chartedSpaceBoundaryC1
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change e ∈ range K.boundaryRealC1Chart at he
  change e' ∈ range K.boundaryRealC1Chart at he'
  obtain ⟨p, rfl⟩ := he
  obtain ⟨q, rfl⟩ := he'
  simpa only [mfld_simps] using K.boundaryRealC1Transition_contDiffOn p q

/-- The induced order-one charted space on a connected frontier component. -/
@[instance_reducible]
noncomputable def chartedSpaceBoundaryComponentC1
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    ChartedSpace ℝ (K.BoundaryComponentType c) := by
  let _ := K.chartedSpaceBoundaryC1
  exact TopologicalSpace.Opens.instChartedSpace (K.boundaryComponentOpens c)

omit [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]
    [IsManifold mℂ 1 X] in
/-- Each compact frontier component is a genuine order-one real one-manifold. -/
theorem isManifold_one_boundaryComponentC1
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    letI := K.chartedSpaceBoundaryComponentC1 c
    IsManifold (modelWithCornersSelf ℝ ℝ) 1 (K.BoundaryComponentType c) := by
  let _ := K.chartedSpaceBoundaryC1
  let _ : IsManifold (modelWithCornersSelf ℝ ℝ) 1 (frontier K.carrier) :=
    K.isManifold_one_boundaryC1
  let _ := K.chartedSpaceBoundaryComponentC1 c
  infer_instance

end AmbientC1CompactSurface

end

end Submission
