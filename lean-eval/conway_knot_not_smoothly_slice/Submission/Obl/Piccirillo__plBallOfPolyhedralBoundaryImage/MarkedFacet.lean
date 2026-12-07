-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/MarkedFacet.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.FacetRoof
import Submission.Lib.PolyhedralTorus

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

open Set LeanEval.KnotTheory Submission.Lib.PolyhedralPairs Submission.Lib.PolyhedralTorus
open Submission.Obl.Piccirillo__collarTriangulatedRegion

/-- A finite affine selection on a closed chart can be evaluated on the entire
ambient space, with arbitrary values allowed off the chart's domain. -/
theorem extend_chart_formulas {P Q : Set R3} (q : P ≃ₜ Q) (hq : HasAffineFormulas q P) :
    ∃ w : R3 → R3, Formulas w ∧ ∀ x : P, w x.val = (q x).val := by
  classical
  obtain ⟨F,hF⟩ := hq
  let w (x : R3) : R3 := if h : x ∈ P then (q ⟨x,h⟩).val else 0
  have he (x : P) : w x.val = (q x).val := dite_eq_left x.2
  refine ⟨w,⟨insert (AffineMap.const ℝ R3 0) F,fun x => ?_⟩,he⟩
  by_cases h : x ∈ P
  · obtain ⟨a,ha,heq⟩ := hF ⟨x,h⟩ h
    exact ⟨a,Finset.mem_insert_of_mem ha,(he ⟨x,h⟩).trans heq⟩
  · exact ⟨_,Finset.mem_insert_self ..,dite_eq_right h⟩

namespace FacetRoof

theorem base_mem (b : AffineBasis (Fin 3) ℝ ModelPlane) (u : ModelPlane) :
    linkLift u ∈ solid (Pyramid.basis b) ↔ u ∈ convexHull ℝ (range b) := by
  rw [mem_iff,coords_base,b.convexHull_eq_nonneg_coord]
  change 0 ≤ (0:ℝ) ∧ 0 ≤ height b u ↔ _
  rw [le_height]
  simp

theorem foot_mem (b : AffineBasis (Fin 3) ℝ ModelPlane) (x : solid (Pyramid.basis b)) :
    (coords b x.val).1 ∈ convexHull ℝ (range b) := by
  have hx := (mem_iff b _).mp x.2
  exact (Set.ext_iff.mp b.convexHull_eq_nonneg_coord _).mpr ((le_height b _ _).mp (hx.1.trans hx.2))

/-- The face of a marked PL ball carries a disk chart whose inverse extends
to a finite affine selection on all ambient points. -/
theorem marked_facet_chart (b : AffineBasis (Fin 3) ℝ ModelPlane) {E B : Set R3}
    (q : solid (Pyramid.basis b) ≃ₜ B) (hq : HasAffineFormulas q.symm B)
    (hmark : ∀ x : solid (Pyramid.basis b), (q x).val ∈ E ↔ (coords b x.val).2 = 0) :
    ∃ (d : convexHull ℝ (range b) ≃ₜ (E ∩ B : Set R3)) (k : R3 → ModelPlane),
      Formulas k ∧ (∀ y : (E ∩ B : Set R3), k y.val = (d.symm y).val) ∧
      ∀ u : convexHull ℝ (range b), (d u).val = (q ⟨linkLift u.val,(base_mem b _).mpr u.2⟩).val := by
  let T := convexHull ℝ (range b)
  let M := solid (Pyramid.basis b)
  let D := E ∩ B
  let i (u : T) : M := ⟨linkLift u.val,(base_mem b _).mpr u.2⟩
  let j (y : D) : B := ⟨y.val,y.2.2⟩
  let d (u : T) : D := ⟨(q (i u)).val, (hmark _).mpr (congrArg Prod.snd (coords_base b u.val)),(q _).2⟩
  let k₀ (y : D) : T := ⟨(coords b (q.symm (j y)).val).1,foot_mem b _⟩
  have hd : Continuous d := by
    have hi : Continuous i := (Pyramid.lift.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
    exact (continuous_subtype_val.comp (q.continuous.comp hi)).subtype_mk _
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hkv : Continuous k₀ := (continuous_fst.comp ((coords b).toAffineMap.continuous_of_finiteDimensional.comp
    (continuous_subtype_val.comp (q.symm.continuous.comp hj)))).subtype_mk _
  have hleft (u : T) : k₀ (d u) = u := by
    apply Subtype.ext
    change (coords b (q.symm (q (i u))).val).1 = u.val
    rw [q.symm_apply_apply]
    exact congrArg Prod.fst (coords_base b u.val)
  have hright (y : D) : d (k₀ y) = y := by
    let x := q.symm (j y)
    have hx : (q x).val = y.val := congrArg (fun z : B => z.val) (q.apply_symm_apply (j y))
    have ht := (hmark x).mp (hx.symm ▸ y.2.1)
    have he : i (k₀ y) = x := Subtype.ext ((coords b).injective (by
      change coords b (linkLift (coords b x.val).1) = coords b x.val
      rw [coords_base]
      exact Prod.ext rfl ht.symm))
    apply Subtype.ext
    exact (congrArg (fun v : M => (q v).val) he).trans hx
  let f : T ≃ₜ D := ⟨⟨d,k₀,hleft,hright⟩,hd,hkv⟩
  obtain ⟨w,hw,hq'⟩ := extend_chart_formulas q.symm hq
  let k (y : R3) := (coords b (w y)).1
  refine ⟨f,k,((Formulas.affine (coords b).toAffineMap).comp hw).fst,fun y => ?_,fun _ => rfl⟩
  change (coords b (w y.val)).1 = (coords b (q.symm (j y)).val).1
  rw [hq' (j y)]

end FacetRoof
end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
