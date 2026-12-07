-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/TraceModel.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.FixedAxis
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.LocalCovers

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric Filter LeanEval.KnotTheory
open Submission.Lib.PolyhedralTorus Submission.Lib.TorusRegions
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage (HasAffineFormulasAt)
open scoped Topology ContDiff

private theorem smoothOffPL_of_germs (h : R3 ≃ₜ R3) {S : Set R3}
    (s : ∀ x ∈ S, PLAt h x ∨ SmoothNear h.toOpenPartialHomeomorph x) : SmoothOffPL h S := by
  let O := {x | SmoothNear h.toOpenPartialHomeomorph x}
  have oO : IsOpen O := isOpen_iff_mem_nhds.mpr fun _ hx => eventually_eventually_nhds.mpr hx
  refine ⟨O,oO,fun x hx => (mem_of_mem_nhds hx).forward.contDiffWithinAt,?_,s⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (mem_of_mem_nhds hx).backward.contDiffWithinAt

/-- Once the parametrized diameter has been fixed, no transverse control
beyond the two identity germs is needed for a relative PL germ replacement. -/
theorem straighten_fixed_axis
    (products : ∀ p : Chart tube, p.mark = core → HasBoundaryProduct p.carrier tube)
    (h : R3 ≃ₜ R3) (fix : EqOn h id openAxis)
    (poles : ∀ x ∈ closedAxis, x ∉ ball 0 1 → ⇑h =ᶠ[𝓝 x] id) :
    ∃ u : R3 ≃ₜ R3, SupportedIn u (ball 0 1) ∧ ∀ x ∈ closedAxis, PLAt (u.trans h) x := by
  obtain ⟨w,sw,sm⟩ := prepare_fixed_axis products h fix poles
  let g := w.trans h
  have out (x) (hx : x ∈ closedAxis) (no : x ∉ ball 0 1) : PLAt g x := by
    have near : ⇑g =ᶠ[𝓝 x] id := ((sw.eq_near no).fun_comp h).trans (poles x hx no)
    apply PLAt.congr (f := id) _ near
    refine ⟨{AffineMap.id ℝ R3},Eventually.of_forall fun y => ?_⟩
    exact ⟨_,Finset.mem_singleton_self _,rfl⟩
  have regular : SmoothOffPL g closedAxis := smoothOffPL_of_germs g (fun x hx => by
    by_cases hb : x ∈ ball 0 1
    · exact Or.inr (sm x ⟨hb,hx.2⟩)
    · exact Or.inl (out x hx hb))
  obtain ⟨p,D,hD,sub,eq,_,good⟩ := approximate_smooth_off_PL g closed_axis_compact isOpen_ball out regular zero_lt_one
  obtain ⟨K,hK,kb,wfix⟩ := sw
  refine ⟨p.trans h.symm,⟨D ∪ K,hD.union hK,union_subset sub kb,?_⟩,fun x hx => (good x hx).congr ?_⟩
  · intro x hx
    change h.symm (p x) = x
    rw [eq (fun hh => hx (Or.inl hh))]
    change h.symm (h (w x)) = x
    rw [h.symm_apply_apply,wfix (fun hh => hx (Or.inr hh))]
    rfl
  · exact Eventually.of_forall fun y => h.apply_symm_apply (p y)

/-- A candidate global PL chart only has to agree on the axis after a
supported change, together with full germs at both poles. -/
theorem straighten_axis_of_marked_trace
    (products : ∀ p : Chart tube, p.mark = core → HasBoundaryProduct p.carrier tube)
    (h w P : R3 ≃ₜ R3) (sw : SupportedIn w (ball 0 1)) (pl : FormulasOn P univ)
    (align : EqOn (w.trans h) P openAxis)
    (poles : ∀ x ∈ closedAxis, x ∉ ball 0 1 → ⇑(w.trans h) =ᶠ[𝓝 x] P) :
    ∃ u : R3 ≃ₜ R3, SupportedIn u (ball 0 1) ∧ ∀ x ∈ closedAxis, PLAt (u.trans h) x := by
  let g := (w.trans h).trans P.symm
  have fix : EqOn g id openAxis := fun x hx => P.symm_apply_eq.mpr (align hx)
  have idends (x) (hx : x ∈ closedAxis) (hb : x ∉ ball 0 1) : ⇑g =ᶠ[𝓝 x] id := by
    filter_upwards [poles x hx hb] with y hy using P.symm_apply_eq.mpr hy
  obtain ⟨v,sv,ax⟩ := straighten_fixed_axis products g fix idends
  obtain ⟨F,hF⟩ := pl
  have globalPL (x : R3) : HasAffineFormulasAt P x := ⟨F,Eventually.of_forall fun y => hF y trivial⟩
  refine ⟨v.trans w,sv.trans sw,fun x hx => ?_⟩
  have localPL : PLAt (P ∘ (v.trans g)) x :=
    (globalPL ((v.trans g) x)).comp (ax x hx) (v.trans g).continuous.continuousAt
  apply localPL.congr
  exact Eventually.of_forall fun y => (P.apply_symm_apply (h (w (v y)))).symm

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
