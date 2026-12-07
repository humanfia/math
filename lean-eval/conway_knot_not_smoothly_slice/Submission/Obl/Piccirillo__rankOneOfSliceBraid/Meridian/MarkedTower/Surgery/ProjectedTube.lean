-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/ProjectedTube.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/ProjectedTube.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/ProjectedTube.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.LiftedTubeChart

/-! Physical finite affine formulas above a locally projected double curve. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Function Topology
open Piccirillo__collarTriangulatedRegion (Formulas)
open SpatialPrism (square brick LiftedArc ArcChart LiftedGluing LiftedTubeChart liftedCore liftedTube liftedMark)

noncomputable section

variable {Y E : Type*} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]

def projectMark (q : Y → E) (x : Y × (ℝ × ℝ)) : E × (ℝ × ℝ) := (q x.1,x.2)

/-- In a cover the marked core and its physical projection can differ.
Both evaluations of the chart have finite affine formulas after projecting. -/
structure ProjectedTube (q : Y → E) (K P : Set Y) (ε : ℝ) where
  chart : (K ×ˢ square ε) ≃ₜ P
  forward : ∃ F : Finset ((E × (ℝ × ℝ)) →ᵃ[ℝ] E), ∀ x, ∃ L ∈ F, q (chart x).val = L (projectMark q x.val)
  backward : ∃ F : Finset (E →ᵃ[ℝ] (E × (ℝ × ℝ))), ∀ y, ∃ L ∈ F, projectMark q (chart.symm y).val = L (q y.val)

namespace SpatialPrism

variable {I : Type*} [Finite I] {q : Y → E} {C : I → SpatialPrism E}
    {L : (i : I) → LiftedArc q (C i)} {A : (i : I) → ArcChart (L i)} {next : I → I} {ε : ℝ}

omit [Finite I] in
theorem project_liftedMark (i : I) (x : brick ε) :
    projectMark q (liftedMark L i x).val = (C i).markParam x.val :=
  Prod.ext ((L i).projects _) rfl

theorem LiftedTubeChart.exists_projected (T : LiftedTubeChart A ε) (G : LiftedGluing next A ε) (width : 0 < ε) :
    ∃ U : ProjectedTube q (liftedCore L) (liftedTube A ε) ε, U.chart = T.chart := by
  classical
  let := Fintype.ofFinite I
  have proj (i : I) (x : brick ε) : q (T.chart (liftedMark L i x)).val = (C i).cell ε x.val :=
    (congrArg q (T.value i x)).trans ((A i).project_cell (G.inChart i x.property))
  refine ⟨⟨T.chart,?_,?_⟩,rfl⟩
  · have fml (i : I) : Formulas ((C i).cell ε ∘ (C i).readParam) :=
      ((C i).formulas_cell ε).comp (Formulas.affine (C i).readParam)
    choose F hs using fml
    refine ⟨Finset.univ.biUnion F,?_⟩
    rintro ⟨⟨v,w⟩,hv,hw⟩
    obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hv
    let x : brick ε := ⟨(w,t.val),hw,t.property⟩
    obtain ⟨M,hM,eq⟩ := hs i ((C i).markParam x.val)
    change (C i).cell ε ((C i).readParam ((C i).markParam x.val)) = M ((C i).markParam x.val) at eq
    rw [readParam_markParam] at eq
    refine ⟨M,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hM⟩,?_⟩
    exact (proj i x).trans (eq.trans (congrArg M (project_liftedMark (L := L) i x).symm))
  · have selections (i : I) : ∃ F : Finset (E →ᵃ[ℝ] PrismCoordinates),
        ∀ x : brick ε, ∃ M ∈ F, x.val = M ((C i).cell ε x.val) := by
      apply cell_inverse_formulas (C i) width
      intro x hx y hy eq
      have marks := (G.fibers width.le i i ⟨x,hx⟩ ⟨y,hy⟩).mp (congrArg (A i).chart.symm eq)
      have phys := congrArg (fun z : liftedCore L ×ˢ square ε => projectMark q z.val) marks
      change projectMark q (liftedMark L i ⟨x,hx⟩).val = projectMark q (liftedMark L i ⟨y,hy⟩).val at phys
      rw [project_liftedMark,project_liftedMark] at phys
      simpa only [readParam_markParam] using congrArg (C i).readParam phys
    choose F hs using selections
    refine ⟨Finset.univ.biUnion (fun i => (F i).image (fun M => (C i).markParam.comp M)),?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hy
    let z : brick ε := ⟨x,hx⟩
    have e : T.chart (liftedMark L i z) = ⟨_,mem_iUnion_of_mem i (mem_image_of_mem _ hx)⟩ := Subtype.ext (T.value i z)
    obtain ⟨M,hM,eq⟩ := hs i z
    refine ⟨_,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨M,hM,rfl⟩⟩,?_⟩
    rw [← e,T.chart.symm_apply_apply,proj,project_liftedMark]
    exact congrArg (C i).markParam eq

theorem LiftedTubeChart.projected (T : LiftedTubeChart A ε) (G : LiftedGluing next A ε) (width : 0 < ε) :
    Nonempty (ProjectedTube q (liftedCore L) (liftedTube A ε) ε) :=
  (T.exists_projected G width).nonempty

omit [Finite I] in
theorem LiftedTubeChart.centered (T : LiftedTubeChart A ε) (width : 0 ≤ ε)
    (z : liftedCore L) (zero : (0 : ℝ × ℝ) ∈ square ε) :
    (T.chart ⟨(z.val,0),z.property,zero⟩).val = z.val := by
  obtain ⟨y,hy⟩ := z
  obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hy
  let x : brick ε := ⟨(0,t.val),zero,t.property⟩
  exact (T.value i x).trans ((A i).lift_axis width t)

end SpatialPrism
end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
