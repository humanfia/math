import Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames.SweepSeparation
import Submission.Obl.Piccirillo__pantsOfLongitudeSplice.Straight

namespace Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames
open Set Submission.Lib.KirbyBands Submission.Lib.KirbyEarChecks
open Submission.Obl.Piccirillo__pantsOfLongitudeSplice (locus_translate)
open Submission.Obl.Piccirillo__zeroLinkOfBalancedCone (zeroLink_of_face_sum face_clear)

/-- Fan triangles within a plane give a filling disjoint from a translate off that plane. -/
theorem planar_push_zeroLink {p : Loop} {n v : Point}
    (flat : SweepSeparation.flat n p = true) (shift : project n v ≠ 0) :
    ZeroLink p (p.map (· + v)) := by
  let plane := (IsLinearMap.mk' (project n) (project_linear n)).ker
  have ends (e : Edge) (he : e ∈ edges p) : e.1 ∈ plane ∧ e.2 ∈ plane :=
    of_decide_eq_true (p := project n e.1 = 0 ∧ project n e.2 = 0) (List.all_eq_true.mp flat e he)
  have original : locus p ⊆ plane := by
    rintro z ⟨e,he,hz⟩
    exact plane.convex.segment_subset (ends e he).1 (ends e he).2 hz
  apply zeroLink_of_face_sum (0 : Point)
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
  apply face_clear
  have vertices : ({0,e.1,e.2} : Set Point) ⊆ plane := by
    exact insert_subset plane.zero_mem (insert_subset (ends e he).1 (singleton_subset_iff.mpr (ends e he).2))
  have disk := convexHull_min vertices plane.convex
  rw [Set.disjoint_left,locus_translate]
  rintro _ hd ⟨q,hq,rfl⟩
  have hz : project n (q + v) = 0 := disk hd
  have hq' : project n q = 0 := original hq
  rw [(project_linear n).map_add,hq',zero_add] at hz
  exact shift hz

end Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames
