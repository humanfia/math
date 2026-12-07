-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/PartialTrace.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.Spindle
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.LineGerms
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.SmoothRelative

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric Filter EuclideanGeometry LeanEval.KnotTheory
open Submission.Lib.MarkedHandles (redCircle)
open Submission.Lib.PolyhedralTorus Submission.Lib.TorusRegions
open scoped Topology ContDiff

private theorem chart_transfer (h : R3 ≃ₜ R3) (e t : OpenPartialHomeomorph R3 R3)
    (es : e.source = univ) (ts : t.source = univ) {U : Set R3} (et : t.target ⊆ h '' U)
    (se : ContDiffOn ℝ ∞ e e.source) (si : ContDiffOn ℝ ∞ e.symm e.target)
    (st : ∀ y, SmoothNear t y)
    (j : OpenPartialHomeomorph R3 R3) (hj : j = (e.transHomeomorph h).trans t.symm)
    (a : R3 ≃ₜ R3) (sa : SupportedIn a univ) {A : Set R3}
    (dom : A ⊆ j.source) (reg : ∀ z ∈ A, SmoothNear (j.transHomeomorph a) z) :
    ∃ u : R3 ≃ₜ R3, SupportedIn u U ∧
      ∀ x ∈ e '' A, SmoothNear (u.trans h).toOpenPartialHomeomorph x := by
  have full (x : R3) : x ∈ e.source := es ▸ mem_univ x
  have tfull (x : R3) : x ∈ t.source := ts ▸ mem_univ x
  obtain ⟨K,hK,_,ka⟩ := sa
  obtain ⟨v,act,off⟩ := Submission.Lib.ChartMotion.transport_compact_support t a K hK (fun x _ => tfull x) ka
  let u := (h.trans v).trans h.symm
  have hL : IsCompact (t '' K) := hK.image_of_continuousOn (t.continuousOn.mono (fun x _ => tfull x))
  have sub : h ⁻¹' (t '' K) ⊆ U := by
    rintro x ⟨y,hy,eq⟩
    obtain ⟨z,hz,hez⟩ := et (eq ▸ t.map_source (tfull y))
    exact h.injective hez ▸ hz
  refine ⟨u,⟨h ⁻¹' (t '' K),h.isCompact_preimage.mpr hL,sub,fun x hx => ?_⟩,?_⟩
  · change h.symm (v (h x)) = x
    rw [off hx,id_eq,h.symm_apply_apply]
  · rintro _ ⟨z,hz,rfl⟩
    let w := j.transHomeomorph a
    have tz : e z ∈ e.target := e.map_source (full z)
    have s₁ := smoothNear_of_chart (e := e.symm) si se tz
    have h₂ : SmoothNear w (e.symm (e z)) := by rw [e.left_inv (full z)]; exact reg z hz
    have s₂ := SmoothNear.trans (e := e.symm) (g := w) s₁ h₂
    have s₃ := st ((e.symm.trans w) (e z))
    let g := (e.symm.trans w).trans t
    have sg : SmoothNear g (e z) := SmoothNear.trans (e := e.symm.trans w) (g := t) s₂ s₃
    apply SmoothNear.congr (e := g) (g := (u.trans h).toOpenPartialHomeomorph) sg trivial
    have th : h (e z) ∈ t.target := by
      have dz := dom hz
      rw [hj] at dz
      exact dz.2
    filter_upwards [e.open_target.mem_nhds tz,
      h.continuous.continuousAt.preimage_mem_nhds (t.open_target.mem_nhds th)] with x hx hh
    change h (h.symm (v (h x))) = t (a (j (e.symm x)))
    rw [h.apply_symm_apply,hj]
    change v (h x) = t (a (t.symm (h (e (e.symm x)))))
    rw [e.right_inv hx,← act _ (tfull _),t.right_inv hh]

/-- Uniformly compact exceptional points on a straight line permit
regularization by a compact target change in its full coordinate space. -/
theorem regularize_line_of_compact_exception
    (products : ∀ p : Chart tube, p.mark = core → HasBoundaryProduct p.carrier tube)
    (j : OpenPartialHomeomorph R3 R3) (jd : range axialPoint ⊆ j.source)
    (jf : EqOn j id (range axialPoint)) {K : Set R3} (hK : IsCompact K)
    (tails : ∀ z ∈ range axialPoint, z ∉ K → ⇑j =ᶠ[𝓝 z] id) :
    ∃ a : R3 ≃ₜ R3, SupportedIn a univ ∧ ∀ z ∈ range axialPoint, SmoothNear (j.transHomeomorph a) z := by
  let I := inversion puncturePoint (Real.sqrt 2)
  have away : Tendsto I (𝓝[≠] puncturePoint) (cocompact R3) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inversion_nhdsNE_center_cobounded circle_inversion_radius_ne
  obtain ⟨d,hd,miss⟩ := Metric.mem_nhdsWithin_iff.mp (away hK.compl_mem_cocompact)
  have endGerms (y) (hy : y ∈ redCircle \ {puncturePoint}) (hr : dist y puncturePoint < 2*(d/2)) :
      ⇑j =ᶠ[𝓝 (I y)] id :=
    tails (I y) (inverted_circle_eq_axis ▸ mem_image_of_mem _ hy) (miss ⟨mem_ball.mpr (by linarith),hy.2⟩)
  obtain ⟨a,sa,reg⟩ := regularize_inverted_core products puncture_mem circle_inversion_radius_ne j
    (inverted_circle_eq_axis ▸ jd) (inverted_circle_eq_axis ▸ jf) (half_pos hd) endGerms
  exact ⟨a,sa,inverted_circle_eq_axis ▸ reg⟩

/-- A smooth local chart for the marked trace suffices. The local chart can
have an arbitrary image and only needs to be defined along the diameter. -/
theorem prepare_smooth_trace
    (products : ∀ p : Chart tube, p.mark = core → HasBoundaryProduct p.carrier tube)
    (h : R3 ≃ₜ R3) (P : OpenPartialHomeomorph R3 R3) (pd : closedAxis ⊆ P.source)
    (pS : ContDiffOn ℝ ∞ P P.source) (pI : ContDiffOn ℝ ∞ P.symm P.target)
    (fix : EqOn h P openAxis) (poles : ∀ x ∈ closedAxis, x ∉ ball 0 1 → ⇑h =ᶠ[𝓝 x] P) :
    ∃ u : R3 ≃ₜ R3, SupportedIn u (ball 0 1) ∧
      ∀ x ∈ openAxis, SmoothNear (u.trans h).toOpenPartialHomeomorph x := by
  let O := {x | ⇑h =ᶠ[𝓝 x] P}
  have oO : IsOpen O := isOpen_iff_mem_nhds.mpr fun _ hx => eventually_eventually_nhds.mpr hx
  let W := (P.source ∩ P ⁻¹' (h '' ball 0 1)) ∪ (P.source ∩ O)
  have oW : IsOpen W := (P.isOpen_inter_preimage (h.isOpenMap _ isOpen_ball)).union (P.open_source.inter oO)
  have covers : closedAxis ⊆ W := by
    intro x hx
    by_cases hb : x ∈ ball 0 1
    · exact Or.inl ⟨pd hx,x,hb,fix ⟨hb,hx.2⟩⟩
    · exact Or.inr ⟨pd hx,poles x hx hb⟩
  obtain ⟨e,es,et,ea,se,si⟩ := thin_axis_chart oW covers
  have eP : e.target ⊆ P.source := fun _ hx => (et hx).2.elim And.left And.left
  let t := e.trans P
  have full (x : R3) : x ∈ e.source := es ▸ mem_univ x
  have tfull (x : R3) : x ∈ t.source := ⟨full x,eP (e.map_source (full x))⟩
  have small : t.target ⊆ h '' ball 0 1 := by
    intro y hy
    obtain ⟨bz,hi | hi⟩ := et hy.2
    · exact P.right_inv hy.1 ▸ hi.2
    · exact ⟨P.symm y,bz,hi.2.eq_of_nhds.trans (P.right_inv hy.1)⟩
  have st (y : R3) : SmoothNear t y :=
    SmoothNear.trans (e := e) (g := P) (smoothNear_of_chart se si (full y))
      (smoothNear_of_chart pS pI (tfull y).2)
  let j := (e.transHomeomorph h).trans t.symm
  have axis {x : R3} (hx : x ∈ range axialPoint) : e x ∈ openAxis := ea ▸ mem_image_of_mem _ hx
  have ht {x : R3} (hx : x ∈ range axialPoint) : h (e x) = t x := fix (axis hx)
  have jd : range axialPoint ⊆ j.source := by
    intro x hx
    exact ⟨full x,show h (e x) ∈ t.target by rw [ht hx]; exact t.map_source (tfull x)⟩
  have jf : EqOn j id (range axialPoint) := by
    intro x hx
    change t.symm (h (e x)) = x
    rw [ht hx,t.left_inv (tfull x)]
  let K := closedAxis \ O
  have hK : IsCompact K := closed_axis_compact.diff oO
  have inside : K ⊆ openAxis := fun x hx => ⟨by_contra fun hn => hx.2 (poles x hx.1 hn),hx.1.2⟩
  have targ : openAxis ⊆ e.target := ea ▸ image_subset_iff.mpr fun x _ => e.map_source (full x)
  have hS := hK.image_of_continuousOn (e.symm.continuousOn.mono (inside.trans targ))
  have tail (z) (hz : z ∈ range axialPoint) (nk : z ∉ e.symm '' K) : ⇑j =ᶠ[𝓝 z] id := by
    have hnear : ⇑h =ᶠ[𝓝 (e z)] P := by
      by_contra hn
      exact nk ⟨_,⟨⟨ball_subset_closedBall (axis hz).1,(axis hz).2⟩,hn⟩,e.left_inv (full z)⟩
    filter_upwards [(e.continuousAt (full z)).tendsto hnear] with x hx
    change t.symm (h (e x)) = x
    exact (congrArg t.symm hx).trans (t.left_inv (tfull x))
  obtain ⟨a,sa,reg⟩ := regularize_line_of_compact_exception products j jd jf hS tail
  obtain ⟨u,su,sm⟩ := chart_transfer h e t es (eq_univ_of_forall tfull) small se si st j rfl a sa jd reg
  exact ⟨u,su,ea ▸ sm⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
