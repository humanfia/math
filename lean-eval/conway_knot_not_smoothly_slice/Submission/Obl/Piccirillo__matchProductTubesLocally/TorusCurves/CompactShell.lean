-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/CompactShell.lean.
import Submission.Lib.SquareTubeGeometry.Concentric
import Submission.Lib.TorusChartGluing

/-! Cut off a small standard neighborhood of the missing core. -/

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves

open Set LeanEval.KnotTheory Submission.Lib.PolyhedralTorus Submission.Lib.TorusRegions
  Submission.Lib.SquareTubeGeometry Submission.Lib.TorusChartGluing

/-- The positive depth shell with fixed outer end. -/
abbrev shell (r : ℝ) : Set R3 := tube \ interior (sublevel r)

theorem piOneInjective_of_factor {X : Type*} [TopologicalSpace X] {S U V : Set X}
    (h : PiOneInjective S V) (hSU : S ⊆ U) (hUV : U ⊆ V) : PiOneInjective S U := by
  obtain ⟨hSV, hinj⟩ := h
  refine ⟨hSU, fun x a b hab => hinj x ?_⟩
  have hh := congrArg (FundamentalGroup.map (ContinuousMap.inclusion hUV)
    (ContinuousMap.inclusion hSU x)) hab
  have comp (l : FundamentalGroup S x) :
      FundamentalGroup.map (ContinuousMap.inclusion hUV) _
          (FundamentalGroup.map (ContinuousMap.inclusion hSU) x l) =
        FundamentalGroup.map (ContinuousMap.inclusion hSV) x l := by
    apply congrArg FundamentalGroup.fromPath
    exact (Path.Homotopic.Quotient.map_comp ..).symm
  rwa [comp, comp] at hh

/-- A compact concentric product containing the entire chart frontier in its
interior. The inclusion into this smaller ambient space is still π₁-injective. -/
theorem exists_compact_shell (p : Chart tube)
    (hcore : core ⊆ interior p.carrier)
    (hπ : PiOneInjective (frontier p.carrier) (tube \ core)) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ sublevel r ⊆ interior p.carrier ∧
      frontier p.carrier ⊆ interior (shell r) ∧
      PiOneInjective (frontier p.carrier) (shell r) ∧ HasBoundaryProduct (sublevel r) tube := by
  obtain ⟨s, hs, _, hsP⟩ := exists_thicker_sublevel (r := 0) (by norm_num)
    isOpen_interior (sublevel_zero ▸ hcore)
  let r : ℝ := min s (1 / 2)
  have hr : 0 < r := lt_min hs (by norm_num)
  have hr₁ : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hr₂ : r < 2 := hr₁.trans (by norm_num)
  have hrP : sublevel r ⊆ interior p.carrier := (sublevel_mono (min_le_left _ _)).trans hsP
  have hPclosed := (chart_carrier_compact p).isClosed
  have hKclosed := (sublevel_compact hr₂).isClosed
  have hopen : IsOpen (interior tube \ sublevel r) := isOpen_interior.sdiff hKclosed
  have hside : interior tube \ sublevel r ⊆ shell r := fun _ h =>
    ⟨interior_subset h.1, fun hi => h.2 (interior_subset hi)⟩
  have hfront : frontier p.carrier ⊆ interior (shell r) := by
    intro x hx
    apply interior_maximal hside hopen
    exact ⟨p.inside (hPclosed.frontier_subset hx), fun h => hx.2 (hrP h)⟩
  have hpunct : shell r ⊆ tube \ core := by
    rintro x ⟨hx, hx'⟩
    refine ⟨hx, fun hc => hx' ?_⟩
    rw [interior_sublevel hr hr₂]
    exact (show depth x = 0 from hc).trans_lt hr
  exact ⟨r, hr, hr₁, hrP, hfront, piOneInjective_of_factor hπ
    (hfront.trans interior_subset) hpunct, concentric_product hr hr₁ (by norm_num)⟩

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves
