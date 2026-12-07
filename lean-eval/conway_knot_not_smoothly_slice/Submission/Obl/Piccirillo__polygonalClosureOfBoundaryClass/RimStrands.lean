import Submission.Lib.ClosedBraidTrace
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.RimTracks

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass

open LeanEval.KnotTheory Set Function
open Lib.BraidedSurface Lib.RibbonBoundary Lib.RibbonSurface Lib.DiskMeridians Lib.ClosedBraidTrace
open Lib.PolygonRounding

noncomputable section

namespace RimClocks

variable {d n : ℕ} {P : Projection d n} (A : RimClocks P)
variable {q : Plane → ℂ} (hq : FiberEmbedding P q) {K : Conf n} {p : Path K K}
variable (hp : ∀ t : unitInterval, ((p t).val : Set ℂ) =
  q '' {x | x ∈ domain d ∧ P.base x = phase t})

include hp in
theorem page_eq_track_range (t : unitInterval) (k : ℤ) :
    page p t = range (fun l => A.track hq l ((t : ℝ) + k)) := by
  calc
    page p t = tubePoint (phase t) '' (q '' {x | x ∈ domain d ∧ P.base x = phase t}) :=
      congrArg _ (hp t)
    _ = tubePoint (phase ((t : ℝ)+k)) ''
        (q '' {x | x ∈ domain d ∧ P.base x = phase ((t : ℝ)+k)}) := by rw [phase_add_int]
    _ = _ := by
      rw [← A.fiber_coordinates]
      exact (range_comp ..).symm

def strandOfRim (l : A.Label) : Strand p where
  track := A.track hq l
  onPage t k := A.page_eq_track_range hq hp t k ▸ mem_range_self l
  turns := A.degree l.1
  positive := A.positive l.1
  periodic := A.track_periodic hq l
  firstReturn := A.track_firstReturn hq l

end RimClocks

theorem turns_eq_of_track_eq {n : ℕ} {K : Conf n} {p : Path K K} (a b : Strand p)
    (he : a.track = b.track) : a.turns = b.turns := by
  have le (s v : Strand p) (h : s.track = v.track) : s.turns ≤ v.turns := by
    by_contra! hlt
    apply s.firstReturn v.turns v.positive hlt
    rw [h]
    simpa using v.periodic 0
  exact le_antisymm (le a b he) (le b a he.symm)

/-- The actual oriented rims give all primitive spatial lifts, including the
different starting laps of the same rim. -/
theorem linkIsotopic_rim_strands {d n : ℕ} {P : Projection d n} {q : Plane → ℂ}
    (hq : FiberEmbedding P q) {K : Conf n} {p : Path K K}
    (hp : ∀ t : unitInterval, ((p t).val : Set ℂ) = q '' {x | x ∈ domain d ∧ P.base x = phase t}) :
    LinkIsotopic (rims d (torusMap P.base q) false) (component p) := by
  let A := orientedClocks P
  apply (A.linkIsotopic_trace q).trans
  refine ⟨identityIsotopy, fun l => ⟨A.strandOfRim hq hp l, carries_id _⟩, ?_⟩
  intro s
  have covered (t : ℝ) : s.track t ∈ range (fun l => A.track hq l t) := by
    let u : unitInterval := ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have ht : (u : ℝ) + (⌊t⌋ : ℝ) = t := Int.fract_add_floor t
    simpa only [A.page_eq_track_range hq hp u ⌊t⌋, ht] using s.onPage u ⌊t⌋
  obtain ⟨l,hl⟩ := track_eq_of_mem_range (A.track hq) (A.track_injective hq) s.track covered
  have hd : s.turns = A.degree l.1 := turns_eq_of_track_eq s (A.strandOfRim hq hp l) hl
  refine ⟨l, OrderIso.refl ℝ, fun _ => rfl, fun t => ?_⟩
  change A.track hq l ((A.degree l.1 : ℝ) * t) = s.track ((s.turns : ℝ) * t)
  rw [hl, hd]

end
end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
