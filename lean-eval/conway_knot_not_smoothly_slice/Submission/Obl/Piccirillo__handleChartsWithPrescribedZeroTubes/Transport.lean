import Submission.Lib.KirbyStage
import Submission.Obl.Piccirillo__compressZeroFramingInCollar

namespace Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes

open Set Function LeanEval.KnotTheory
open Submission.Lib.KnotTrace
open Submission.Lib.MarkedHandles hiding Plane
open Submission.Lib.PantsBlock (Tube Admissible Charts)
open Submission.Lib.MeridianModels (narrow Compression)
open Submission.Lib.KirbyStage (carved_open attach_mem_tubeImage)
open Submission.Obl.Piccirillo__existsCollaredSliceDisk (radius_smul radius_nonneg)
open scoped ContDiff Topology

noncomputable section

/-- A smooth change of floor coordinates preserving the carved domain. -/
structure FloorEquiv where
  map : FourSpace ≃ₜ FourSpace
  smooth : ContDiff ℝ ∞ map
  smooth_inv : ContDiff ℝ ∞ map.symm
  mem_iff : ∀ x, map x ∈ carved ↔ x ∈ carved

namespace FloorEquiv

def refl : FloorEquiv := ⟨Homeomorph.refl _, contDiff_id, contDiff_id, fun _ => Iff.rfl⟩

def symm (e : FloorEquiv) : FloorEquiv :=
  ⟨e.map.symm, e.smooth_inv, e.smooth, fun x => by simpa using (e.mem_iff (e.map.symm x)).symm⟩

def trans (e f : FloorEquiv) : FloorEquiv :=
  ⟨e.map.trans f.map, f.smooth.comp e.smooth, e.smooth_inv.comp f.smooth_inv,
    fun x => (f.mem_iff _).trans (e.mem_iff x)⟩

private theorem precomp (e : FloorEquiv) {b : FourSpace → TraceSpace} (hb : IsChartOn carved b) :
    IsChartOn carved (b ∘ e.map) := by
  have hm : MapsTo e.map carved carved := fun x hx => (e.mem_iff x).mpr hx
  refine ⟨hb.1.comp e.smooth.contDiffOn hm,
    hb.2.1.comp (e.map.subtype (fun x => (e.mem_iff x).symm)).isEmbedding, fun x hx => ?_⟩
  have hd := e.smooth.differentiable (by decide) x
  have hder := fderiv_comp x (e.smooth_inv.differentiable (by decide) _) hd
  have he : ⇑e.map.symm ∘ e.map = id := funext e.map.symm_apply_apply
  rw [he, fderiv_id] at hder
  have hi : Injective (fderiv ℝ e.map x) := fun a b h =>
    have eq := congrArg (fderiv ℝ e.map.symm (e.map x)) h
    show a = b by
      change (fderiv ℝ e.map.symm (e.map x) ∘L fderiv ℝ e.map x) a =
        (fderiv ℝ e.map.symm (e.map x) ∘L fderiv ℝ e.map x) b at eq
      rwa [← hder] at eq
  rw [fderiv_comp x ((hb.1.contDiffAt (carved_open.mem_nhds (hm hx))).differentiableAt (by decide)) hd]
  exact (hb.2.2 _ (hm hx)).comp hi

/-- Pull back the base chart. The two handle images in the trace stay exactly the same. -/
theorem pull_charts (e : FloorEquiv) {u v : Bool → Tube} {T : Set TraceSpace}
    (he : ∀ i, EqOn (e.map ∘ attach (v i)) (attach (u i)) overlap)
    (h : Charts u T) : Charts v T := by
  obtain ⟨b, g, hb, hg, cov, ob, og, dg, seam⟩ := h
  have img : (b ∘ e.map) '' carved = b '' carved := by
    rw [image_comp]
    congr 1
    exact Subset.antisymm (image_subset_iff.mpr fun x hx => (e.mem_iff x).mpr hx)
      (fun x hx => ⟨e.map.symm x, (e.symm.mem_iff x).mpr hx, e.map.apply_symm_apply x⟩)
  refine ⟨_, g, e.precomp hb, hg, by rwa [img], by rwa [img], og, dg, fun i => ⟨?_, ?_⟩⟩
  · intro p hp
    apply (e.mem_iff _).mp
    change (e.map ∘ attach (v i)) p ∈ carved
    rw [he i hp]
    exact (seam i).1 hp
  · intro a ha p hp
    change b (e.map a) = g i p ↔ _
    rw [(seam i).2 _ ((e.mem_iff _).mpr ha) _ hp]
    exact and_congr_right fun hov => by rw [← he i hov]; exact e.map.injective.eq_iff

theorem charts_iff (e : FloorEquiv) {u v : Bool → Tube} {T : Set TraceSpace}
    (he : ∀ i, EqOn (e.map ∘ attach (u i)) (attach (v i)) overlap) :
    Charts u T ↔ Charts v T := by
  refine ⟨e.symm.pull_charts (fun i p hp => ?_), e.pull_charts he⟩
  exact e.map.symm_apply_eq.mpr (he i hp).symm

/-- A height-preserving diffeomorphism fixing the deleted disk pointwise
preserves its complement in the negative half-space. -/
def of_fixed_drill (e : FourSpace ≃ₜ FourSpace) (hs : ContDiff ℝ ∞ e)
    (ht : ContDiff ℝ ∞ e.symm) (hh : ∀ x, (e x).2 = x.2)
    (hr : ∀ x, x.1 ∈ redCircle → -2 ≤ x.2 → e x = x)
    (hc : ∀ x, x.2 = -2 → x.1 ∈ floorPoint '' disk2 → e x = x) : FloorEquiv := by
  let D : Set FourSpace := (redCircle ×ˢ Ici (-2)) ∪ ((floorPoint '' disk2) ×ˢ {(-2 : ℝ)})
  have fix : EqOn e id D := by
    intro x hx
    rcases hx with h | h
    · exact hr x h.1 h.2
    · exact hc x h.2 h.1
  have inv (x) : e x ∈ D ↔ x ∈ D := by
    constructor
    · intro hx
      exact e.injective (fix hx) ▸ hx
    · intro hx
      rwa [show e x = x from fix hx]
  exact ⟨e, hs, ht, fun x => and_congr (by change (e x).2 < 0 ↔ x.2 < 0; rw [hh])
    (not_congr (inv x))⟩

def of_compression {t : Tube} {k : ℝ} (c : Compression t k)
    (hr : Disjoint (tubeImage t) redCircle) : FloorEquiv :=
  of_fixed_drill c.map c.smooth c.smooth_inv c.height
    (fun x hx _ => c.outside x fun h => disjoint_left.mp hr h hx)
    (fun x hx _ => c.deep x hx.le)

end FloorEquiv

theorem tubeImage_narrow_subset (t : Tube) {k : ℝ} (hk : k ∈ Ioc 0 1) :
    tubeImage (narrow k t) ⊆ tubeImage t := by
  rintro _ ⟨⟨u,v⟩, hp, rfl⟩
  refine ⟨(u,k • v), ⟨hp.1, ?_⟩, rfl⟩
  change radius (k • v) ≤ 3/2
  rw [radius_smul, abs_of_pos hk.1]
  exact (mul_le_of_le_one_left (radius_nonneg v) hk.2).trans hp.2

/-- Simultaneous radial compression on the two disjoint attaching tubes. -/
theorem charts_narrow {J : Bool → Knot} {t : Bool → Tube} {T : Set TraceSpace}
    (ht : Admissible J t) {k : ℝ} (hk : k ∈ Ioc 0 1) :
    Charts t T ↔ Charts (fun i => narrow k (t i)) T := by
  let C (i) := ((Submission.Piccirillo.compressZeroFramingInCollar
    (J i) (t i) k (ht.1 i) hk).2).some
  let e (i) := FloorEquiv.of_compression (C i) (ht.2.2 i)
  apply ((e false).trans (e true)).charts_iff
  intro i p hp
  change (C true).map ((C false).map (attach (t i) p)) = attach (narrow k (t i)) p
  cases i
  · rw [(C false).collar _ hp]
    exact (C true).outside _ fun h => disjoint_left.mp ht.2.1
      (tubeImage_narrow_subset _ hk (attach_mem_tubeImage _ hp)) h
  · rw [(C false).outside _ (fun h => disjoint_left.mp ht.2.1 h (attach_mem_tubeImage _ hp))]
    exact (C true).collar _ hp

end
end Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes
