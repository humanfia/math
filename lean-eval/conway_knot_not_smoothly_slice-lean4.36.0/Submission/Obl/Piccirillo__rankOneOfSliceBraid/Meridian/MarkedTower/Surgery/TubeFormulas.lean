-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/TubeFormulas.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/TubeFormulas.lean.
-- Adapted from LOT o011, branch x0254, d94b553, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/TubeFormulas.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.TubeChart

/-! Finite affine formulas in both directions of the marked tube chart. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian.SpatialPrism

open Set Function
open Piccirillo__collarTriangulatedRegion (Formulas)
open Piccirillo__plBallOfPolyhedralBoundaryImage (compactImageChart ChartFormulas inverse_formulas_of_regular_source)

noncomputable section

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite I]

def readParam (C : SpatialPrism E) : (E × (ℝ × ℝ)) →ᵃ[ℝ] PrismCoordinates :=
  AffineMap.snd.prod (C.height.comp AffineMap.fst)

def markParam (C : SpatialPrism E) : PrismCoordinates →ᵃ[ℝ] (E × (ℝ × ℝ)) :=
  (C.place.comp ((AffineMap.const ℝ PrismCoordinates (0 : ℝ × ℝ)).prod AffineMap.snd)).prod AffineMap.fst

theorem readParam_markParam (C : SpatialPrism E) (p : PrismCoordinates) :
    C.readParam (C.markParam p) = p := Prod.ext rfl (C.height_place ((0,0),p.2))

omit [Finite I] in
theorem TubeChart.mark {ε : ℝ} {C : I → SpatialPrism E} (T : TubeChart C ε) (i : I) (x : brick ε) :
    (T.chart.symm ⟨(C i).cell ε x.val,mem_iUnion_of_mem i (mem_image_of_mem _ x.property)⟩).val =
      (C i).markParam x.val := by
  let z : coreSet C ×ˢ square ε := ⟨((C i).core x.val.2,x.val.1),
    mem_iUnion_of_mem i (mem_image_of_mem _ x.property.2),x.property.1⟩
  have eq : T.chart z = ⟨_,mem_iUnion_of_mem i (mem_image_of_mem _ x.property)⟩ := Subtype.ext (T.value i x)
  exact congrArg Subtype.val (T.chart.symm_apply_eq.mpr eq.symm)

theorem TubeChart.formulas {ε : ℝ} {C : I → SpatialPrism E} (T : TubeChart C ε) :
    ChartFormulas T.chart := by
  classical
  let := Fintype.ofFinite I
  have fml (i : I) : Formulas ((C i).cell ε ∘ (C i).readParam) :=
    ((C i).formulas_cell ε).comp (Formulas.affine (C i).readParam)
  choose F affine using fml
  refine ⟨Finset.univ.biUnion F,?_⟩
  rintro ⟨⟨v,w⟩,hv,hw⟩
  obtain ⟨i,t,ht,rfl⟩ := mem_iUnion.mp hv
  let x : brick ε := ⟨(w,t),hw,ht⟩
  obtain ⟨L,hL,eq⟩ := affine i ((C i).markParam x.val)
  change (C i).cell ε ((C i).readParam ((C i).markParam x.val)) = L ((C i).markParam x.val) at eq
  rw [readParam_markParam] at eq
  exact ⟨L,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hL⟩,(T.value i x).trans eq⟩

theorem cell_inverse_formulas (C : SpatialPrism E) {ε : ℝ} (positive : 0 < ε)
    (inj : InjOn (C.cell ε) (brick ε)) : ∃ F : Finset (E →ᵃ[ℝ] PrismCoordinates),
      ∀ x : brick ε, ∃ L ∈ F, x.val = L (C.cell ε x.val) := by
  let h := compactImageChart (compact_brick ε) (C.cell ε) (C.continuous_at_width ε).continuousOn inj rfl
  obtain ⟨F,selection⟩ := C.formulas_cell ε
  obtain ⟨A,hA⟩ := inverse_formulas_of_regular_source h (compact_brick ε) (regular_brick positive) F
    (fun x => selection x.val)
  refine ⟨A,fun x => ?_⟩
  obtain ⟨L,hL,eq⟩ := hA (h x)
  rw [h.symm_apply_apply] at eq
  exact ⟨L,hL,eq⟩

theorem TubeChart.inverse_formulas {ε : ℝ} {next : I → I} {C : I → SpatialPrism E}
    (T : TubeChart C ε) (G : GluedAt next C ε) (positive : 0 < ε) : ChartFormulas T.chart.symm := by
  classical
  let := Fintype.ofFinite I
  have localInverse (i : I) : ∃ F : Finset (E →ᵃ[ℝ] PrismCoordinates),
      ∀ x : brick ε, ∃ L ∈ F, x.val = L ((C i).cell ε x.val) := by
    have inj : InjOn ((C i).cell ε) (brick ε) := by
      intro a ha b hb eq
      obtain ⟨core,transverse⟩ := (G.fibers positive.le i i a b ha hb).mp eq
      exact Prod.ext transverse ((C i).core_injective core)
    exact cell_inverse_formulas (C i) positive inj
  choose F selection using localInverse
  refine ⟨Finset.univ.biUnion (fun i => (F i).image (fun L => (C i).markParam.comp L)),?_⟩
  rintro ⟨y,hy⟩
  obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hy
  obtain ⟨L,hL,eq⟩ := selection i ⟨x,hx⟩
  refine ⟨_,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨L,hL,rfl⟩⟩,?_⟩
  exact (T.mark i ⟨x,hx⟩).trans (congrArg (C i).markParam eq)

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian.SpatialPrism
