import Submission.Obl.Piccirillo__traceOfKirbyReductions.CarvedFloorMotion
import Submission.Obl.Piccirillo__traceOfKirbyReductions.FloorFraming
import Submission.Obl.Piccirillo__traceOfKirbyReductions.RationalMotion

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function LeanEval.KnotTheory
open Submission.Lib.KnotTrace Submission.Lib.MarkedHandles
open Submission.Obl.Piccirillo__handleAtlasOfMeridianCancellation
open scoped ContDiff

noncomputable section

/-- Reparametrize the base of a marked atlas by a compactly supported smooth
floor diffeomorphism, preserving its presented subset and both handle charts. -/
theorem handleAtlas_of_compact_floor {J L : Bool → Knot} {T : Set TraceSpace}
    (e : R3 ≃ₜ R3) (se : ContDiff ℝ ∞ e) (si : ContDiff ℝ ∞ e.symm)
    {K : Set R3} (kc : IsCompact K) (fix : EqOn e id Kᶜ) (red : e '' redCircle = redCircle)
    (cores : ∀ i, e '' range (J i).curve = range (L i).curve) (atlas : HandleAtlas J T) :
    HandleAtlas L T := by
  obtain ⟨t,ht,⟨c⟩⟩ := atlas_iff.mp atlas
  obtain ⟨d,ds,dt,smooth,collar⟩ := carved_floor_extension e se si kc fix red
  let u (i : Bool) := e ∘ t i
  have images (i) : tubeImage (u i) = e '' tubeImage (t i) := Set.image_comp ..
  have hu : MarkedTubes L u := by
    refine ⟨fun i => floor_zero_framing e se si (ht.framing i) (cores i),?_,?_⟩
    · rw [images,images]
      exact disjoint_image_of_injective e.injective ht.disjoint
    · intro i
      rw [images,← red]
      exact disjoint_image_of_injective e.injective (ht.red i)
  have dc : Chart carved carved d.symm := by
    simpa only [d.symm_source,d.symm_target,ds,dt] using smooth.symm.chart (Subset.rfl : d.symm.target ⊆ d.symm.target)
  have image : d.symm '' carved = carved := by
    simpa only [d.symm_source,d.symm_target,ds,dt] using d.symm.image_source_eq_target
  have act (i : Bool) (p : Handle) (hp : p ∈ overlap) : d (attach (t i) p) = attach (u i) p := by
    apply collar
    have lt : radius p.1 < 2 := hp.1.1
    change -1 ≤ 1 - radius p.1
    linarith
  apply atlas_iff.mpr
  refine ⟨u,hu,⟨⟨c.base ∘ d.symm,c.handle,c.base_chart.comp dc,c.handle_chart,?_,c.separate,?_⟩⟩⟩
  · rw [image_comp,image]
    exact c.cover
  · intro i x hx p hp
    change c.base (d.symm x) = c.handle i p ↔ _
    rw [c.meet i _ (dc.maps hx) p hp]
    refine and_congr_right fun hov => ?_
    have hsource : attach (t i) p ∈ d.source := ds ▸ attach_mem_carved (ht.red i) hov
    have htarget : x ∈ d.target := dt ▸ hx
    constructor
    · intro eq
      exact (d.right_inv htarget).symm.trans ((congrArg d eq).trans (act i p hov))
    · intro eq
      rw [eq,← act i p hov,d.left_inv hsource]

/-- A simultaneous smooth identification of the three normalized component
images transports the two-handle presentation in both directions. -/
theorem handleAtlas_iff_of_carry {J L : Bool → Knot} {T : Set TraceSpace}
    (h : CarriesIn univ ![redCircle,range (J false).curve,range (J true).curve]
      ![redCircle,range (L false).curve,range (L true).curve]) :
    HandleAtlas J T ↔ HandleAtlas L T := by
  suffices single : ∀ {J L : Bool → Knot}, CarriesIn univ
      ![redCircle,range (J false).curve,range (J true).curve]
      ![redCircle,range (L false).curve,range (L true).curve] → HandleAtlas J T → HandleAtlas L T from
    ⟨single h,single h.symm⟩
  intro J L carry
  obtain ⟨e,K,se,si,kc,_,fix,im⟩ := carry
  apply handleAtlas_of_compact_floor e se si kc fix (im 0)
  intro i
  cases i
  · exact im 1
  · exact im 2

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
