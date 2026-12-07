-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/RoofBlockChart.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.MarkedFacet
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.AbsorbRoof

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.FacetRoof

open Set LeanEval.KnotTheory Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion

/-- Pull a tetrahedron with its marked face back over a parametrized disk.
The chart agrees with that disk parametrization on the zero section. -/
theorem block_chart (b : AffineBasis (Fin 3) ℝ ModelPlane) {D : Set R3}
    (d : convexHull ℝ (range b) ≃ₜ D) (k : R3 → ModelPlane) (hk : Formulas k)
    (hkd : ∀ y : D, k y.val = (d.symm y).val)
    (h : R3 → ℝ) (hh : EqOn h (height b ∘ k) D) (hn : ∀ x, 0 ≤ h x) :
    ∃ (e : roofBlock D h ≃ₜ solid (Pyramid.basis b)) (v : R3 × ℝ → R3),
      Formulas v ∧ (∀ z : roofBlock D h, (e z).val = v z.val) ∧
      ∀ y : D, (e ⟨(y.val,0),y.2,le_rfl,hn y.val⟩).val = linkLift (d.symm y).val := by
  let T := convexHull ℝ (range b)
  let M := solid (Pyramid.basis b)
  let R := roofBlock D h
  let c := coords b
  let i (p : R) : D := ⟨p.val.1,p.2.1⟩
  let u (x : M) : T := ⟨(c x.val).1,foot_mem b _⟩
  have hi : Continuous i := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hu : Continuous u := (continuous_fst.comp (c.toAffineMap.continuous_of_finiteDimensional.comp
    continuous_subtype_val)).subtype_mk _
  have hhi (p : D) : h p.val = height b (d.symm p).val := (hh p.2).trans (congrArg (height b) (hkd p))
  let f (p : R) : M := ⟨c.symm ((d.symm (i p)).val,p.val.2),(mem_iff b _).mpr (by
    change (c (c.symm _)).2 ∈ Icc 0 (height b (c (c.symm _)).1)
    rw [AffineEquiv.apply_symm_apply]
    exact ⟨p.2.2.1,p.2.2.2.trans_eq (hhi (i p))⟩)⟩
  let g (x : M) : R := ⟨((d (u x)).val,(c x.val).2),(d _).2,by
    have hx := (mem_iff b x.val).mp x.2
    rw [hhi (d (u x)),d.symm_apply_apply]
    exact hx⟩
  have hf : Continuous f := (c.symm.toAffineMap.continuous_of_finiteDimensional.comp
    ((continuous_subtype_val.comp (d.symm.continuous.comp hi)).prodMk (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  have hg : Continuous g := ((continuous_subtype_val.comp (d.continuous.comp hu)).prodMk
    (continuous_snd.comp (c.toAffineMap.continuous_of_finiteDimensional.comp continuous_subtype_val))).subtype_mk _
  have hcf (p : R) : c (f p).val = ((d.symm (i p)).val,p.val.2) := c.apply_symm_apply _
  have hlf (p : R) : g (f p) = p := by
    have huf : u (f p) = d.symm (i p) := Subtype.ext (congrArg Prod.fst (hcf p))
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · change (d (u (f p))).val = p.val.1
      rw [huf,d.apply_symm_apply]
    · exact congrArg (fun a : ModelPlane × ℝ => a.2) (hcf p)
  have hrg (x : M) : f (g x) = x := by
    have hig : i (g x) = d (u x) := rfl
    apply Subtype.ext
    apply c.injective
    rw [hcf,hig,d.symm_apply_apply]
  let e : R ≃ₜ M := ⟨⟨f,g,hlf,hrg⟩,hf,hg⟩
  let v (p : R3 × ℝ) := c.symm (k p.1,p.2)
  let I := @Formulas.id (R3 × ℝ) _ _
  refine ⟨e,v,(Formulas.affine c.symm.toAffineMap).comp ((hk.comp I.fst).pair I.snd),fun p => ?_,fun y => ?_⟩
  · change c.symm ((d.symm (i p)).val,p.val.2) = c.symm (k p.val.1,p.val.2)
    rw [hkd (i p)]
  · apply c.injective
    exact (hcf _).trans (coords_base b _).symm

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.FacetRoof
