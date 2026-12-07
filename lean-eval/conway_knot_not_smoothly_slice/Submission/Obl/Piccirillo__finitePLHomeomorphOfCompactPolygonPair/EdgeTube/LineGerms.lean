-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/LineGerms.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.RoundGerm
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.SmoothPoint
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.Puncture
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.GermPasting

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric Filter EuclideanGeometry LeanEval.KnotTheory
open Submission.Lib.MarkedHandles (redCircle)
open Submission.Lib.PolyhedralTorus Submission.Lib.TorusRegions
open scoped Topology ContDiff

structure SmoothChartAt (e : OpenPartialHomeomorph R3 R3) (x : R3) : Prop where
  src : x ∈ e.source
  forward : ContDiffAt ℝ ∞ e x
  backward : ContDiffAt ℝ ∞ e.symm (e x)

theorem SmoothChartAt.trans {e g : OpenPartialHomeomorph R3 R3} {x : R3}
    (he : SmoothChartAt e x) (hg : SmoothChartAt g (e x)) : SmoothChartAt (e.trans g) x := by
  refine ⟨⟨he.src,hg.src⟩,hg.forward.comp x he.forward,?_⟩
  change ContDiffAt ℝ ∞ (e.symm ∘ g.symm) (g (e x))
  have hf : ContDiffAt ℝ ∞ e.symm (g.symm (g (e x))) := by
    rw [g.left_inv hg.src]; exact he.backward
  exact hf.comp _ hg.backward

theorem SmoothChartAt.congr {e g : OpenPartialHomeomorph R3 R3} {x : R3}
    (he : SmoothChartAt e x) (hx : x ∈ g.source) (near : ⇑g =ᶠ[𝓝 x] e) : SmoothChartAt g x := by
  have inv : ⇑g.symm =ᶠ[𝓝 (g x)] e.symm := by
    rw [← g.map_nhds_eq hx]
    apply eventually_map.mpr
    filter_upwards [near,e.open_source.mem_nhds he.src,g.open_source.mem_nhds hx] with y hy hey hgy
    rw [g.left_inv hgy,hy,e.left_inv hey]
  have rev : ContDiffAt ℝ ∞ e.symm (g x) := near.eq_of_nhds ▸ he.backward
  exact ⟨hx,he.forward.congr_of_eventuallyEq near,rev.congr_of_eventuallyEq inv⟩

/-- Both coordinate functions are smooth on full neighborhoods. -/
def SmoothNear (e : OpenPartialHomeomorph R3 R3) (x : R3) : Prop :=
  ∀ᶠ y in 𝓝 x, SmoothChartAt e y

theorem SmoothNear.trans {e g : OpenPartialHomeomorph R3 R3} {x : R3}
    (he : SmoothNear e x) (hg : SmoothNear g (e x)) : SmoothNear (e.trans g) x := by
  have hx := (mem_of_mem_nhds he).src
  filter_upwards [he,(e.continuousAt hx).tendsto hg] with y hy hz using hy.trans hz

theorem SmoothNear.congr {e g : OpenPartialHomeomorph R3 R3} {x : R3}
    (he : SmoothNear e x) (hx : x ∈ g.source) (near : ⇑g =ᶠ[𝓝 x] e) : SmoothNear g x := by
  filter_upwards [he,g.open_source.mem_nhds hx,eventually_eventually_nhds.mpr near]
    with y hy hys hn using hy.congr hys hn

theorem smoothNear_of_chart {e : OpenPartialHomeomorph R3 R3}
    (s : ContDiffOn ℝ ∞ e e.source) (t : ContDiffOn ℝ ∞ e.symm e.target)
    {x : R3} (hx : x ∈ e.source) : SmoothNear e x := by
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  exact ⟨hy,s.contDiffAt (e.open_source.mem_nhds hy),t.contDiffAt (e.open_target.mem_nhds (e.map_source hy))⟩

private theorem smoothNear_sandwich (i w g : OpenPartialHomeomorph R3 R3) {x y : R3}
    (xy : i x = y) (s₁ : SmoothNear i x) (s₂ : SmoothNear w y) (s₃ : SmoothNear i (w y))
    (src : x ∈ g.source) (agree : ∀ z, g z = i (w (i z))) : SmoothNear g x := by
  subst y
  have sm := SmoothNear.trans (e := i) (g := w) (x := x) s₁ s₂
  have out : SmoothNear i ((i.trans w) x) := by simpa only [OpenPartialHomeomorph.trans_apply] using s₃
  have full := SmoothNear.trans (e := i.trans w) (g := i) (x := x) sm out
  exact SmoothNear.congr (e := (i.trans w).trans i) (g := g) (x := x) full src (Eventually.of_forall agree)

set_option maxHeartbeats 600000 in
/-- A proper line obtained by puncturing the round circle has no transverse
regularity requirement. The identity germs on its tails allow a global
compactly supported correction in the punctured coordinates. -/
theorem regularize_inverted_core
    (products : ∀ p : Chart tube, p.mark = core → HasBoundaryProduct p.carrier tube)
    {c : R3} (hc : c ∈ redCircle) {R : ℝ} (hR : R ≠ 0) (j : OpenPartialHomeomorph R3 R3)
    (dom : inversion c R '' (redCircle \ {c}) ⊆ j.source)
    (fix : EqOn j id (inversion c R '' (redCircle \ {c}))) {r : ℝ} (hr : 0 < r)
    (tails : ∀ y ∈ redCircle \ {c}, dist y c < 2*r → ⇑j =ᶠ[𝓝 (inversion c R y)] id) :
    ∃ u : R3 ≃ₜ R3, SupportedIn u univ ∧
      ∀ x ∈ inversion c R '' (redCircle \ {c}), SmoothNear (j.transHomeomorph u) x := by
  let i := inversionChart c hR
  let k := (i.trans j).trans i
  let C := redCircle \ {c}
  have ii (x : R3) : i (i x) = x := inversion_inversion c hR x
  have ic (x : R3) (hx : x ≠ c) : i x ≠ c := inversion_ne_center hR hx
  have dd {y} (hy : y ∈ C) : i y ∈ j.source := dom (mem_image_of_mem _ hy)
  have ff {y} (hy : y ∈ C) : j (i y) = i y := fix (mem_image_of_mem _ hy)
  have kd : C ⊆ k.source := by
    intro y hy
    refine ⟨⟨hy.2,dd hy⟩,?_⟩
    change j (i y) ≠ c
    rw [ff hy]
    exact ic y hy.2
  have kf : EqOn k id C := by
    intro y hy
    change i (j (i y)) = y
    rw [ff hy,ii]
  have tails' (y) (hy : y ∈ C) (hd : dist y c < 2*r) : ⇑k =ᶠ[𝓝 y] id := by
    filter_upwards [(i.continuousAt hy.2).tendsto (tails y hy hd)] with x hx
    change j (i x) = i x at hx
    change i (j (i x)) = x
    rw [hx,ii]
  obtain ⟨e,ed,ef,e0,ek⟩ := fill_chart_puncture red_compact k kd kf hr tails'
  obtain ⟨T,q,_,qs,_,_,sq,si,agree⟩ := round_germ_of_products products e ed
    (ef.image_eq.trans (image_id _)) isOpen_univ (subset_univ _)
  obtain ⟨B,sB,siB,Bq⟩ := realize_smooth_point q (qs hc) sq si
  let V := T.trans B.symm
  have v0 : ⇑V =ᶠ[𝓝 c] id := by
    filter_upwards [Bq,e0,q.open_source.mem_nhds (qs hc)] with z hb he hz
    change B.symm (T z) = z
    apply B.symm_apply_eq.mpr
    exact ((congrArg T he).symm.trans (agree hz)).trans hb.symm
  obtain ⟨u,su,ua⟩ := invert_fixed_germ hR V v0
  have reg {y : R3} (hy : y ∈ C) : SmoothNear (k.transHomeomorph V) y := by
    have HQ := smoothNear_of_chart sq si (qs hy.1)
    have HB : SmoothNear B.symm.toOpenPartialHomeomorph (q y) :=
      Eventually.of_forall fun _ => ⟨trivial,siB.contDiffAt,sB.contDiffAt⟩
    apply (HQ.trans HB).congr (g := k.transHomeomorph V) (kd hy)
    filter_upwards [ek y hy,q.open_source.mem_nhds (qs hy.1)] with z he hz
    change B.symm (T (k z)) = B.symm (q z)
    exact congrArg B.symm (((congrArg T he).symm).trans (agree hz))
  have ismooth {x : R3} (hx : x ≠ c) : SmoothNear i x :=
    smoothNear_of_chart (e := i) (inversion_smooth c R) (inversion_smooth c R) hx
  refine ⟨u,su,?_⟩
  rintro x ⟨y,hy,rfl⟩
  change SmoothNear (j.transHomeomorph u) (i y)
  let w := k.transHomeomorph V
  have off : w y ≠ c := by
    change V (k y) ≠ c
    rw [kf hy,id_eq]
    exact fun eq => hy.2 (V.injective (eq.trans v0.eq_of_nhds.symm))
  apply smoothNear_sandwich i w (j.transHomeomorph u) (ii y) (ismooth (ic y hy.2)) (reg hy)
    (ismooth off) (dd hy)
  intro z
  change u (j z) = i (V (i (j (i (i z)))))
  rw [ii,ua]
  rfl

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
