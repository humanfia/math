-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/DiskRoof.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.FacetRoof
import Submission.Obl.Piccirillo__collarTriangulatedRegion.OpenDisk

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

open Set LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion

/-- Extend the triangular roof of a parametrized disk by zero on the rest
of its containing surface. The roof can be read with finitely many ambient
affine formulas whenever the inverse disk chart has that property. -/
theorem roof_on_surface {S D : Set R3} [ChartedSpace ModelPlane S]
    (b : AffineBasis (Fin 3) ℝ ModelPlane) (d : convexHull ℝ (range b) ≃ₜ D)
    (hDS : D ⊆ S) (k : R3 → ModelPlane) (hk : Formulas k)
    (hkd : ∀ x : D, k x.val = (d.symm x).val) :
    ∃ h : R3 → ℝ, Formulas h ∧ ContinuousOn h S ∧ (∀ x, h x ∈ Icc 0 1) ∧
      EqOn h (FacetRoof.height b ∘ k) D ∧ EqOn h (fun _ => 0) Dᶜ := by
  classical
  let T := convexHull ℝ (range b)
  let h (x : R3) := if x ∈ D then FacetRoof.height b (k x) else 0
  have hD (x : D) : h x.val = FacetRoof.height b (d.symm x).val := by
    simp only [h,ite_eq_left x.2,hkd x]
  have hb (x : R3) : h x ∈ Icc 0 1 := by
    by_cases hx : x ∈ D
    · rw [hD ⟨x,hx⟩]
      apply And.intro _ (FacetRoof.height_le_one b _)
      rw [FacetRoof.le_height]
      have hm := (d.symm ⟨x,hx⟩).2
      exact (Set.ext_iff.mp b.convexHull_eq_nonneg_coord _).mp hm
    · simp [h,hx]
  have hf : Formulas h := ((FacetRoof.formulas_height b).comp hk).select (Formulas.const 0)
    (fun x => by by_cases hx : x ∈ D <;> simp [h,hx])
  refine ⟨h,hf,?_,hb,fun x hx => ite_eq_left hx,fun x hx => ite_eq_right hx⟩
  let i (u : interior T) : S := ⟨(d ⟨u.val,interior_subset u.2⟩).val,hDS (d _).2⟩
  have hi : Continuous i := by
    have hc : Continuous (fun u : interior T => (⟨u.val,interior_subset u.2⟩ : T)) :=
      continuous_subtype_val.subtype_mk _
    exact (continuous_subtype_val.comp (d.continuous.comp hc)).subtype_mk _
  have hin : Function.Injective i := by
    intro x y he
    have eqv : (⟨x.val,interior_subset x.2⟩ : T) = ⟨y.val,interior_subset y.2⟩ :=
      d.injective (Subtype.ext (congrArg (fun z : S => z.val) he))
    exact Subtype.ext (congrArg (fun z : T => z.val) eqv)
  have hopen := open_range_disk isOpen_interior i hi hin
  have hzero (x : S) (hx : x ∉ range i) : h x.val = 0 := by
    apply le_antisymm _ (hb _).1
    by_contra! hh
    by_cases hd : x.val ∈ D
    · let y : D := ⟨x.val,hd⟩
      rw [hD y,FacetRoof.height_pos] at hh
      apply hx
      exact ⟨⟨(d.symm y).val,hh⟩,Subtype.ext (congrArg (fun z : D => z.val) (d.apply_symm_apply y))⟩
    · simp only [h,ite_eq_right hd,lt_self_iff_false] at hh
  let C := (Subtype.val : S → R3) ⁻¹' D
  have hcomp : IsCompact D := by
    let _ : CompactSpace T := isCompact_iff_compactSpace.mp ((finite_range b).isCompact_convexHull ℝ)
    exact isCompact_iff_compactSpace.mpr d.compactSpace
  have hC : IsClosed C := hcomp.isClosed.preimage continuous_subtype_val
  have hcd : ContinuousOn h D := continuousOn_iff_continuous_domRestrict.mpr <|
    ((FacetRoof.continuous_height b).comp (continuous_subtype_val.comp d.symm.continuous)).congr
      (fun x => (hD x).symm)
  have hfirst : ContinuousOn (fun x : S => h x.val) C :=
    hcd.comp continuous_subtype_val.continuousOn (fun _ hx => hx)
  have hlast : ContinuousOn (fun x : S => h x.val) (range i)ᶜ :=
    continuousOn_const.congr (fun x hx => hzero x hx)
  have hcover : C ∪ (range i)ᶜ = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ range i
    · obtain ⟨u,rfl⟩ := hx
      exact Or.inl (d _).2
    · exact Or.inr hx
  exact continuousOn_iff_continuous_domRestrict.mpr <| continuousOn_univ.mp
    (hcover ▸ hfirst.union_of_isClosed hlast hC hopen.isClosed_compl)

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
