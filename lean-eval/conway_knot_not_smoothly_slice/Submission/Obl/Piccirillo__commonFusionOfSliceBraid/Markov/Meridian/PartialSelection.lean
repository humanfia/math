import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.SelectionMesh
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.MotionSubdivision
import Submission.Lib.PolyhedralTorus

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.Meridian

open Set Geometry LeanEval.KnotTheory
open Piccirillo__extendProperDiskAcrossCutBall (selection_planes formula_on_selection_cell)
open Lib.AffineArrangement Lib.PolyhedralRegions Lib.PolyhedralTorus

/-- A continuous selection on a compact polyhedron of any dimension gives
an ambient scaled displacement there. -/
theorem displacement_of_selection {D : Set R3} (comp : IsCompact D) (poly : HasCutPlanes D)
    (p : R3 → R3) (cont : ContinuousOn p D) (F : Finset (R3 →ᵃ[ℝ] R3))
    (hf : ∀ x ∈ D, ∃ A ∈ F, p x = A x) : ScaledDisplacementOn p D := by
  classical
  obtain ⟨V,hV⟩ := selection_planes F
  obtain ⟨U,hU⟩ := poly
  let T := ofForms (V ∪ U)
  have domain := hU T (fun _ hu => mem_ofForms (Finset.mem_union_right _ hu))
  have ties := hV T (fun _ hv => mem_ofForms (Finset.mem_union_left _ hv))
  let K := complex T D
  let S (u : K.faces) := convexHull ℝ (u.val : Set R3)
  have cover : (⋃ u, S u) = D := by
    rw [← space_eq_of_cells comp.isBounded domain]
    ext x
    exact mem_iUnion.trans (by simpa [S,K] using (complex T D).mem_space_iff.symm)
  let := (faces_finite T D).to_subtype
  rw [← cover]
  apply scaled_displacement_of_polyhedra p S (fun u => u.val.finite_toSet.isCompact_convexHull ℝ) (fun u => cuts_convexHull u.val)
  intro u
  obtain ⟨x,hx,inside⟩ := hull_subset_cell_of_face u.property
  obtain ⟨A,_,agree⟩ := formula_on_selection_cell comp.isClosed p cont F hf T domain ties x hx
  exact ⟨A,agree.mono inside⟩

/-- Glue a proper embedded affine disk inside a closed patch to the original
map outside its interior. Each half has the prescribed mark on their overlap. -/
theorem glue_proper_trace (h : R3 ≃ₜ R3) {D B P : Set R3} (comp : IsCompact D) (poly : HasCutPlanes D)
    (closedB : IsClosed B) (j : (D ∩ B : Set R3) ≃ₜ P) (forms : HasAffineFormulas j (D ∩ B))
    (rim : ∀ x : (D ∩ B : Set R3), x.val ∈ frontier B → (j x).val = h x.val)
    (proper : ∀ x : (D ∩ B : Set R3), x.val ∉ frontier B → (j x).val ∈ h '' interior B)
    (reg : ∀ x ∈ D \ interior B, AffineGerm h x) :
    ∃ k : R3 → R3, ScaledDisplacementOn k D ∧ InjOn k D ∧ EqOn k h (D \ interior B) ∧
      MapsTo k (D ∩ interior B) (h '' interior B) := by
  classical
  let T := D ∩ B
  let Q := D \ interior B
  let k (x : R3) := if hx : x ∈ T then (j ⟨x,hx⟩).val else h x
  have kin (x : T) : k x.val = (j x).val := by simp [k,x.property]
  have extQ : EqOn k h Q := by
    intro x hx
    by_cases ht : x ∈ T
    · exact (kin ⟨x,ht⟩).trans (rim ⟨x,ht⟩ (closedB.frontier_eq ▸ ⟨ht.2,hx.2⟩))
    · simp [k,ht]
  have intB : MapsTo k (D ∩ interior B) (h '' interior B) := by
    intro x hx
    let u : T := ⟨x,hx.1,interior_subset hx.2⟩
    exact kin u ▸ proper u (fun hf => (closedB.frontier_eq ▸ hf).2 hx.2)
  have ct : ContinuousOn k T := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp j.continuous).congr (fun x => (kin x).symm))
  have cq : IsCompact Q := comp.diff isOpen_interior
  have cover : T ∪ Q = D := by
    ext x
    by_cases hb : x ∈ interior B
    · simp [T,Q,hb,interior_subset hb]
    · simp [T,Q,hb]
      exact fun h _ => h
  have ck : ContinuousOn k D := cover ▸ ct.union_of_isClosed (h.continuous.continuousOn.congr extQ)
    (comp.isClosed.inter closedB) cq.isClosed
  obtain ⟨F,hF⟩ := forms
  obtain ⟨G,hG⟩ := formulas_on_compact h cq reg
  have ds := displacement_of_selection comp poly k ck (F ∪ G) (by
    intro x hx
    rcases (cover.symm ▸ hx : x ∈ T ∪ Q) with ht | hq
    · obtain ⟨A,ha,eq⟩ := hF ⟨x,ht⟩ ht
      exact ⟨A,Finset.mem_union_left _ ha,(kin ⟨x,ht⟩).trans eq⟩
    · obtain ⟨A,ha,eq⟩ := hG x hq
      exact ⟨A,Finset.mem_union_right _ ha,(extQ hq).trans eq⟩)
  have sep {x y : R3} (hx : x ∈ D ∩ interior B) (hy : y ∈ Q) : k x ≠ k y := by
    obtain ⟨z,hz,eq⟩ := intB hx
    intro same
    exact hy.2 (h.injective (eq.trans (same.trans (extQ hy))) ▸ hz)
  refine ⟨k,ds,?_,extQ,intB⟩
  intro x hx y hy eq
  by_cases xi : x ∈ interior B
  · by_cases yi : y ∈ interior B
    · let a : T := ⟨x,hx,interior_subset xi⟩
      let b : T := ⟨y,hy,interior_subset yi⟩
      exact congrArg Subtype.val (j.injective (Subtype.ext ((kin a).symm.trans (eq.trans (kin b)))))
    · exact (sep ⟨hx,xi⟩ ⟨hy,yi⟩ eq).elim
  · by_cases yi : y ∈ interior B
    · exact (sep ⟨hy,yi⟩ ⟨hx,xi⟩ eq.symm).elim
    · exact h.injective ((extQ ⟨hx,xi⟩).symm.trans (eq.trans (extQ ⟨hy,yi⟩)))

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.Meridian
