-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/AdaptedNeighborhood.lean.
-- Adapted from o150/x0392 at 715ed45, AdaptedNeighborhood.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.MarkedRestrictions
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.WeightSheets

open Set Function Geometry Topology LeanEval.KnotTheory
open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

def HasSheetPresentation {Y : Type*} [TopologicalSpace Y] (q : Y → R3) (P : Set Y) : Prop :=
  ∃ (n : ℕ) (R : Fin n → PolyhedralSheet q), (⋃ i, (R i).image) = P

private theorem sheet_presentation_of_union {Y ι : Type*} [TopologicalSpace Y] [Fintype ι]
    {q : Y → R3} (R : ι → PolyhedralSheet q) : HasSheetPresentation q (⋃ i, (R i).image) := by
  classical
  let e := (Fintype.equivFin ι).symm
  exact ⟨_,fun i => R (e i),e.surjective.iUnion_comp (fun i : ι => (R i).image)⟩

/-- A continuous physical weight with finitely many affine formulas on all
sheets, cutting out the neighborhood at one half. -/
def HasAffineWeight {Y : Type*} [TopologicalSpace Y] (q : Y → R3) (D : Set Y) : Prop :=
  ∃ f : C(Y,ℝ), D = {y | 1/2 ≤ f y} ∧
    ∃ F : Finset (R3 →ᵃ[ℝ] ℝ), ∀ y, ∃ L ∈ F, f y = L (q y)

/-- One neighborhood works simultaneously on an arbitrary finite collection
of auxiliary sheets. Its intersection with each marked union is a strong
deformation neighborhood of the trace there. Its ambient frontier cuts out
the actual relative frontier of that intersection. -/
theorem adapted_sheet_neighborhood_weight {Y ι κ : Type*} [TopologicalSpace Y] [T2Space Y]
    [Finite ι] [Finite κ] {q : Y → R3} (hq : IsLocalHomeomorph q)
    (P : ι → PolyhedralSheet q) (Q : κ → PolyhedralSheet q) {U : Set Y}
    (op : IsOpen U) (inU : (⋃ i, (P i).image) ⊆ U) :
    ∃ N : CollaredNeighborhood (⋃ i, (P i).image) U, HasAffineWeight q N.carrier ∧
      HasHalfSpaceCharts N.carrier ∧
      HasSheetPresentation q N.carrier ∧ HasSheetPresentation q (frontier N.carrier) ∧
      ∀ J : Set κ, let W := ⋃ j ∈ J, (Q j).image
        ∃ V : CollaredNeighborhood (Subtype.val ⁻¹' (⋃ i, (P i).image) : Set W) (Subtype.val ⁻¹' U),
          V.carrier = Subtype.val ⁻¹' N.carrier ∧
          frontier V.carrier = Subtype.val ⁻¹' frontier N.carrier := by
  classical
  let S := ⋃ i, (P i).image
  have cS : IsCompact S := isCompact_iUnion (fun i => (P i).compact_image)
  obtain ⟨m,outer,so,out⟩ := PolyhedralSheet.patches_around hq cS op inU
  let O := ⋃ i, (outer i).image
  obtain ⟨n,inner,si,inO⟩ := PolyhedralSheet.patches_around hq cS isOpen_interior so
  let B := ⋃ i, (inner i).image
  let I := (ι ⊕ κ) ⊕ (Fin n ⊕ Fin m)
  let R : I → PolyhedralSheet q := Sum.elim (Sum.elim P Q) (Sum.elim inner outer)
  let family (J : Set I) := ⋃ j ∈ J, (R j).image
  let sI : ι → I := fun i => Sum.inl (Sum.inl i)
  let qI : κ → I := fun i => Sum.inl (Sum.inr i)
  let bI : Fin n → I := fun i => Sum.inr (Sum.inl i)
  let oI : Fin m → I := fun i => Sum.inr (Sum.inr i)
  have sJ : family (range sI) = S := by simp [family,sI,S,R]
  have bJ : family (range bI) = B := by simp [family,bI,B,R]
  have oJ : family (range oI) = O := by simp [family,oI,O,R]
  have qJ (J : Set κ) : family (qI '' J) = ⋃ j ∈ J, (Q j).image := by simp [family,qI,R]
  obtain ⟨G,hG⟩ := HasCutPlanes.finite_family (fun i => (R i).base) (fun i => (R i).cuts)
  let A := ofForms G
  have fit := hG A (fun _ hx => mem_ofForms hx)
  let F := PolyhedralSheet.triangulate R A fit
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  let perFace (i : I) : Fintype (complex A (R i).base).faces := (faces_finite ..).fintype
  let : Fintype (PolyhedralSheet.SimplexIndex R A) := inferInstanceAs (Fintype (Σ i : I, (complex A (R i).base).faces))
  let : Fintype F.vertices := F.finite_vertices.fintype
  have insideFamily (J) : family J ⊆ F.space := by
    rw [show F.space = _ from PolyhedralSheet.triangulate_space R A fit]
    exact iUnion₂_subset fun i _ => subset_iUnion (fun j : I => (R j).image) i
  obtain ⟨e,coords,form⟩ := F.realization hq.isLocallyInjective
  let V (J : Set I) := Finset.univ.filter (fun v : F.vertices => v.val ∈ family J)
  have recog (J : Set I) (w : body F.faces) : w.val ∈ face (V J) ↔ (e w).val ∈ family J := by
    exact PolyhedralSheet.induced_subfamily R A fit hq.isLocallyInjective J (V J)
      (fun v => by simp [V,family]) e form w
  let M := V (range sI)
  have marked (w : body F.faces) : w.val ∈ face M ↔ (e w).val ∈ S := sJ ▸ recog _ w
  have mask (w : body F.faces) : w.val ∈ face (V (range bI)) ↔ (e w).val ∈ B := bJ ▸ recog _ w
  have os : O ⊆ F.space := oJ ▸ insideFamily (range oI)
  have star (w : body F.faces) (hp : 0 < mass M w.val) : (e w).val ∈ interior F.space ∩ U := by
    have into := inO (positive_star_inside e M (V (range bI)) S B marked mask si w hp)
    exact ⟨interior_mono os into,out (interior_subset into)⟩
  obtain ⟨N,lev⟩ := collared_neighborhood_level e M S U (sJ ▸ insideFamily (range sI)) marked star
  have fr : frontier N.carrier = {y | ambientMass e M y = 1/2} := by
    rw [lev]
    exact frontier_superlevel e M (by constructor <;> norm_num) (fun w hw => (star w hw).1)
  obtain ⟨⟨sol,hs⟩,⟨bd,hb⟩⟩ := weight_half_sheets F M e form
  have wt : HasAffineWeight q N.carrier := by
    choose L law using weight_on_lifted_simplices F M e form
    refine ⟨⟨ambientMass e M,continuous_ambientMass e M (fun w hw => (star w hw).1)⟩,lev,
      insert 0 (Finset.univ.image L),fun y => ?_⟩
    by_cases hy : y ∈ F.space
    · obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hy
      exact ⟨L i,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
        (F.section_eq i x hx).symm ▸ law i x hx⟩
    · exact ⟨0,Finset.mem_insert_self _ _,by change ambientMass e M y = 0; simp [ambientMass,hy]⟩
  refine ⟨N,wt,?_,lev.symm ▸ hs ▸ sheet_presentation_of_union sol,
    fr.symm ▸ hb ▸ sheet_presentation_of_union bd,?_⟩
  · have inj (s) (hs : s ∈ F.faces) : InjOn F.pos (s : Set F.vertices) := by
      obtain ⟨i,rfl⟩ := F.in_faces.mp hs
      intro x hx y hy eq
      exact congrArg (fun j : F.lifts i => j.val) ((F.independent i).injective
        (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) eq)
    intro y hy
    have mid : ambientMass e M y ∈ Ioo (0:ℝ) 1 := by
      rw [show ambientMass e M y = 1/2 from fr.subset hy]; constructor <;> norm_num
    obtain ⟨ch,L,k,nz,cy,lin⟩ := ambient_plane_chart q hq e M F.pos coords inj
      (fun w hw => (star w hw).1) y mid
    refine ⟨ch,L,1/2+k,nz,cy,fun z hz => ?_⟩
    rw [fr,lev,lin z hz]
    exact ⟨(add_le_add_iff_right k).symm,(add_left_inj k).symm⟩
  · intro J W
    have matchW : family (qI '' J) = W := qJ J
    have wall (w : body F.faces) : w.val ∈ face (V (qI '' J)) ↔ (e w).val ∈ W :=
      matchW ▸ recog _ w
    obtain ⟨Z,hZ,hf⟩ := restrict_marked_neighborhood e M (V (qI '' J))
      (matchW ▸ insideFamily (qI '' J)) marked wall (fun w p => (star w p).2)
    exact ⟨Z,hZ.trans (by rw [lev]; rfl),hf.trans (by rw [fr]; rfl)⟩

/-- The regular neighborhood and all its marked restrictions. -/
theorem adapted_sheet_neighborhood {Y ι κ : Type*} [TopologicalSpace Y] [T2Space Y]
    [Finite ι] [Finite κ] {q : Y → R3} (hq : IsLocalHomeomorph q)
    (P : ι → PolyhedralSheet q) (Q : κ → PolyhedralSheet q) {U : Set Y}
    (op : IsOpen U) (inU : (⋃ i, (P i).image) ⊆ U) :
    ∃ N : CollaredNeighborhood (⋃ i, (P i).image) U, HasHalfSpaceCharts N.carrier ∧
      HasSheetPresentation q N.carrier ∧ HasSheetPresentation q (frontier N.carrier) ∧
      ∀ J : Set κ, let W := ⋃ j ∈ J, (Q j).image
        ∃ V : CollaredNeighborhood (Subtype.val ⁻¹' (⋃ i, (P i).image) : Set W) (Subtype.val ⁻¹' U),
          V.carrier = Subtype.val ⁻¹' N.carrier ∧
          frontier V.carrier = Subtype.val ⁻¹' frontier N.carrier := by
  obtain ⟨N,_,rest⟩ := adapted_sheet_neighborhood_weight hq P Q op inU
  exact ⟨N,rest⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
