-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/CircuitStrands.lean.
-- Adapted from o004/x0003 ce9c957, Submission/Obl/Piccirillo__rankOneOfSliceBraid/CircuitStrands.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.CircuitClocks
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.ClockedStrands

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge

open LeanEval.KnotTheory Set Function
open Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass TubeCoords
open Lib.DiskMeridians Lib.ClosedBraidTrace Lib.RibbonBoundary
open Lib.OrientedBraidClosure (Carries)
open scoped unitInterval

noncomputable section

/-- Start a primitive component at any of its intersections with the zero
page. Its original parametrization is retained up to positive reparametrization. -/
theorem strand_at_page_zero {n : ℕ} {K : Lib.DiskMeridians.Conf n} {p : Path K K} (u : C(ℝ,R3))
    (per : Periodic u 1) (hi : InjOn u (Ico 0 1))
    (k : ℕ) (hk : 0 < k) (a : ℝ ≃o ℝ) (drift : ∀ s, a (s+1) = a s+k)
    (onPage : ∀ (s : ℝ) (t : I), phaseCircle (a s) = phaseCircle t → u s ∈ Lib.ClosedBraidTrace.page p t)
    (r : ℝ) (zero : phaseCircle (a r) = phaseCircle 0) :
    ∃ v : Lib.ClosedBraidTrace.Strand p, v.track 0 = u r ∧
      Carries id u (Lib.ClosedBraidTrace.component p v) := by
  obtain ⟨j,hj⟩ := phaseCircle_eq.mp zero
  rw [zero_add] at hj
  let v : C(ℝ,R3) := ⟨fun t => u (t+r),u.continuous.comp (continuous_id.add continuous_const)⟩
  let b := (OrderIso.addRight r).trans (a.trans (OrderIso.addRight (-(j:ℝ))))
  have b0 : b 0 = 0 := by
    change a (0+r) + -(j:ℝ) = 0
    rw [zero_add,hj,add_neg_cancel]
  have db (t : ℝ) : b (t+1) = b t+k := by
    change a ((t+1)+r) + -(j:ℝ) = (a (t+r) + -(j:ℝ)) + k
    rw [add_right_comm t 1 r,drift]
    ring
  have pv : Periodic v 1 := fun t => by
    change u ((t+1)+r) = u (t+r)
    rw [add_right_comm t 1 r,per]
  have iv : InjOn v (Ico (0:ℝ) 1) := by
    intro s hs t ht eq
    have inj := Lib.PolygonMotion.injOn_shift zero_lt_one per hi r
    exact add_right_cancel (inj ⟨by linarith [hs.1],by linarith [hs.2]⟩
      ⟨by linarith [ht.1],by linarith [ht.2]⟩ (show u (s+r) = u (t+r) from eq))
  have mem (t : I) (l : ℤ) : v (b.symm ((t:ℝ)+l)) ∈ Lib.ClosedBraidTrace.page p t := by
    apply onPage
    apply phaseCircle_eq.mpr
    refine ⟨l+j,?_⟩
    have e := b.apply_symm_apply ((t:ℝ)+l)
    change a (b.symm ((t:ℝ)+l)+r) + -(j:ℝ) = (t:ℝ)+l at e
    push_cast
    linarith
  obtain ⟨v',start,carry⟩ := strand_of_angular_clock v pv iv k hk b b0 db mem
  have ct : Carries id u v := Lib.RibbonBoundary.carries_translate (-r) (fun t => by
    change u t = u ((t + -r) + r); rw [neg_add_cancel_right])
  exact ⟨v',by simpa [v] using start,Lib.RibbonBoundary.carries_comp ct carry⟩

/-- A family of positive simple components meeting all pages gives the entire
oriented closed-braid trace, including all possible marked starting sheets. -/
theorem oriented_circuit_pages {ι : Type*} {n : ℕ} {K : Lib.DiskMeridians.Conf n} {p : Path K K}
    (u : ι → C(ℝ,R3)) (per : ∀ i, Periodic (u i) 1) (hi : ∀ i, InjOn (u i) (Ico 0 1))
    (clocks : ∀ i, ∃ (k : ℕ) (a : ℝ ≃o ℝ), 0 < k ∧ (∀ s, a (s+1) = a s+k) ∧
      ∀ s, phaseCircle (a s) = longitude (planar (u i s)))
    (allPages : ∀ t : I, Lib.ClosedBraidTrace.page p t =
      {x | ∃ i s, u i s = x ∧ longitude (planar x) = phaseCircle t}) :
    Lib.RibbonBoundary.LinkIsotopic (fun i => ⇑(u i)) (Lib.ClosedBraidTrace.component p) := by
  choose k a hk drift angle using clocks
  have mark (i : ι) (r : ℝ) (zero : phaseCircle (a i r) = phaseCircle 0) :=
    strand_at_page_zero (p := p) (u i) (per i) (hi i) (k i) (hk i) (a i) (drift i)
      (fun s t eq => by rw [allPages]; exact ⟨i,s,rfl,(angle i s).symm.trans eq⟩) r zero
  refine ⟨Lib.PolygonRounding.identityIsotopy,fun i => ?_,fun v => ?_⟩
  · obtain ⟨w,_,hw⟩ := mark i ((a i).symm 0) (by rw [OrderIso.apply_symm_apply])
    exact ⟨w,hw⟩
  · have h := v.onPage 0 0
    change v.track ((0:ℝ)+(0:ℤ)) ∈ Lib.ClosedBraidTrace.page p 0 at h
    rw [Int.cast_zero,zero_add,allPages] at h
    obtain ⟨i,r,hr,lon⟩ := h
    obtain ⟨w,hw,carry⟩ := mark i r ((angle i r).trans (hr ▸ lon))
    have track := strand_track_eq_at w v 0 (hw.trans hr)
    have turns := turns_eq_of_track_eq w v track
    have eq : Lib.ClosedBraidTrace.component p w = Lib.ClosedBraidTrace.component p v := by
      funext t; simp only [Lib.ClosedBraidTrace.component,track,turns]
    exact ⟨i,eq ▸ carry⟩

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge
