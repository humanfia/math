-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/ProjectedMarking.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/ProjectedMarking.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiskDescent/ProjectedMarking.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.ProjectedTube
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.CoreArcs

/-! A marked tube retains its original two transverse coordinates under a
change of linear coordinates on the physical three-space. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Function Geometry LeanEval.KnotTheory Topology
open SpatialPrism

noncomputable section
variable {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Y] {q : Y → E} {K P : Set Y} {ε : ℝ}

def ProjectedTube.changePhysical (T : ProjectedTube q K P ε) (e : E ≃ₗ[ℝ] F) (r : Y → F)
    (coord : ∀ y, r y = e (q y)) : ProjectedTube r K P ε := by
  classical
  let forward := e.toAffineEquiv.toAffineMap
  let back := e.symm.toAffineEquiv.toAffineMap
  let markF : E × (ℝ × ℝ) →ᵃ[ℝ] F × (ℝ × ℝ) := (forward.comp AffineMap.fst).prod AffineMap.snd
  let markB : F × (ℝ × ℝ) →ᵃ[ℝ] E × (ℝ × ℝ) := (back.comp AffineMap.fst).prod AffineMap.snd
  have mf (y : Y × (ℝ × ℝ)) : markF (projectMark q y) = projectMark r y := Prod.ext (coord y.1).symm rfl
  have mb (y : Y × (ℝ × ℝ)) : markB (projectMark r y) = projectMark q y :=
    Prod.ext ((congrArg e.symm (coord y.1)).trans (e.symm_apply_apply _)) rfl
  refine ⟨T.chart,?_,?_⟩
  · obtain ⟨G,covers⟩ := T.forward
    refine ⟨G.image (fun L => forward.comp (L.comp markB)),?_⟩
    intro x
    obtain ⟨L,mem,atx⟩ := covers x
    exact ⟨_,Finset.mem_image_of_mem _ mem,(coord _).trans ((congrArg e atx).trans (congrArg (fun z => e (L z)) (mb x.val).symm))⟩
  · obtain ⟨G,covers⟩ := T.backward
    refine ⟨G.image (fun L => markF.comp (L.comp back)),?_⟩
    intro y
    obtain ⟨L,mem,aty⟩ := covers y
    have b : back (r y.val) = q y.val := (congrArg e.symm (coord y.val)).trans (e.symm_apply_apply _)
    exact ⟨_,Finset.mem_image_of_mem _ mem,(mf _).symm.trans ((congrArg markF aty).trans (congrArg (fun z => markF (L z)) b.symm))⟩

variable {I : Type*} {C : I → SpatialPrism E} {L : (i : I) → LiftedArc q (C i)}
    {A : (i : I) → ArcChart (L i)}

theorem marked_tube_center {T : ProjectedTube q (liftedCore L) (liftedTube A ε) ε} (nonneg : 0 ≤ ε)
    (value : ∀ i (x : brick ε), (T.chart (liftedMark L i x)).val = (A i).liftCell ε x.val) :
    ∀ y : liftedCore L, (T.chart ⟨(y.val,0),y.property,
      ⟨⟨neg_nonpos.mpr nonneg,nonneg⟩,neg_nonpos.mpr nonneg,nonneg⟩⟩).val = y.val := by
  rintro ⟨y,hy⟩
  obtain ⟨i,s,rfl⟩ := mem_iUnion.mp hy
  let x : brick ε := ⟨((0,0),s.val),⟨⟨neg_nonpos.mpr nonneg,nonneg⟩,neg_nonpos.mpr nonneg,nonneg⟩,s.property⟩
  exact (value i x).trans ((A i).lift_axis nonneg s)

theorem marked_core_interior {r : Y → R3} (hr : IsLocalHomeomorph r) {K P : Set Y}
    (arcs : HasCoreArcs K) (width : 0 < ε) (chart : (K ×ˢ square ε) ≃ₜ P)
    (center : ∀ y : K, (chart ⟨(y.val,0),y.property,
      ⟨⟨neg_nonpos.mpr width.le,width.le⟩,neg_nonpos.mpr width.le,width.le⟩⟩).val = y.val) :
    K ⊆ interior P := by
  intro y hy
  let z : K ×ˢ square ε := ⟨(y,0),hy,⟨⟨neg_nonpos.mpr width.le,width.le⟩,neg_nonpos.mpr width.le,width.le⟩⟩
  have inside : z.val.2 ∈ interior (square ε) := by
    simp only [square,interior_prod_eq,interior_Icc]
    exact ⟨⟨neg_lt_zero.mpr width,width⟩,neg_lt_zero.mpr width,width⟩
  exact (congrArg (fun t => t ∈ interior P) (center ⟨y,hy⟩)).mp (tube_inner_mem hr arcs chart z inside)

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
