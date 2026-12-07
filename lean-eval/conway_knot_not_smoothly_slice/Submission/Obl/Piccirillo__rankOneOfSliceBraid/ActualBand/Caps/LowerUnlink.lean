-- Adapted from this LOT tree, o011/x0328 at 6b9377e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Caps/LowerUnlink.lean.
-- Adapted from o108/x0322, LowerUnlink.lean at ec54978.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.Caps.LowerCaps
import Submission.Obl.Piccirillo__matchSplitRims.RemoteCaps
import Submission.Obl.Piccirillo__roundUnusedRectangles

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Caps

open Set Function LeanEval.KnotTheory BraidClosure
open Submission.Lib.BandedUnlink Submission.Lib.RibbonBoundary Submission.Lib.OrientedBraidClosure
open Submission.Lib.PolygonRounding
open Submission.Obl.Piccirillo__matchSplitRims (Cap SimpleLoop carries_of_range_eq caps_to_remote)

noncomputable section

/-- A family of simple circuits that an isotopy puts onto disjoint cap boundaries
is the oriented empty braid, with any independent choice of the input clocks. -/
theorem empty_braid_of_caps {n : ℕ} {u : Fin n → ℝ → R3} (su : ∀ i, SimpleLoop (u i))
    (H : TopAmbientIsotopy) (C : Fin n → Cap)
    (dis : Pairwise fun i j => Disjoint (C i).disk (C j).disk)
    (img : ∀ i, H.H 1 '' range (u i) = (C i).boundary) :
    LinkIsotopic u (component ⟨n,[]⟩) := by
  have orients (i : Fin n) : ∃ b : Bool, Carries id ((C i).orient b).loop (H.H 1 ∘ u i) := by
    have s := (su i).map (subset_univ _) (H.continuous.uncurry_left 1).continuousOn
      (LeftInverse.injective (H.inv_left 1)).injOn
    obtain ⟨b,s',ps,es⟩ := carries_of_range_eq (C i).simpleLoop s (by
      rw [Cap.loop_range,range_comp,img])
    exact ⟨b,s',ps,fun t => by change ((C i).orient b).loop t = _; rw [Cap.orient_loop]; exact es t⟩
  choose b hb using orients
  let D (i : Fin n) := (C i).orient (b i)
  obtain ⟨q,hq⟩ := caps_to_remote (K := ∅) isCompact_empty (by simpa only [compl_empty] using (isPreconnected_univ : IsPreconnected (univ : Set R3))) D (by simp)
    (fun i j ne => by simpa only [D,Cap.orient_disk] using dis ne)
  obtain ⟨A,_,ha⟩ := hq q le_rfl
  let remote (i : Fin n) (t : ℝ) := mkR3 ((q+i.val+1 : ℕ):ℝ) (unitCircle t).1 (unitCircle t).2
  have sends (i : Fin n) : Carries ((composeIsotopies H A).H 1) (u i) (remote i) := by
    obtain ⟨s,ps,es⟩ := hb i
    refine ⟨s.symm,fun t => s.injective (by simp [ps]),fun t => ?_⟩
    have eq : (D i).loop (s.symm t) = H.H 1 (u i t) := by simpa [D] using es (s.symm t)
    exact (congrArg (A.H 1) eq.symm).trans (ha i _)
  have src : LinkIsotopic u remote :=
    ⟨composeIsotopies H A,fun i => ⟨i,sends i⟩,fun i => ⟨i,sends i⟩⟩
  obtain ⟨G,_,hg⟩ := Submission.Piccirillo.roundUnusedRectangles 0 1 n q (by decide) (Nat.zero_le _)
  have dest (i : Fin n) : Carries (G.H 1) (component ⟨n,[]⟩ i) (remote i) := by
    have eq : vertices ⟨n,[]⟩ i = rectangleVertices (0+i.val+1) 1 := by
      simp [vertices,rectangleVertices,List.range_succ]
    unfold component
    dsimp only
    rw [eq]
    exact hg i
  exact src.trans (LinkIsotopic.symm ⟨G,fun i => ⟨i,dest i⟩,fun i => ⟨i,dest i⟩⟩)

/-- The actual lower resolution of the spatial bands is an oriented unlink for
every simple choice of parametrizations of its disk boundaries. -/
theorem lower_unlink_of_ranges {d} (B : Presentation d) (hb : 0 < B.bands)
    (u : Fin B.disks → ℝ → R3) (su : ∀ i, SimpleLoop (u i))
    (range_eq : ∀ i, range (u i) = range (lowerLoop B i)) :
    LinkIsotopic u (component ⟨B.disks,[]⟩) := by
  obtain ⟨H,C,dis,img⟩ := lower_caps B hb
  exact empty_braid_of_caps su H C dis (fun i => range_eq i ▸ img i)

theorem lower_unlink {d} (B : Presentation d) (hb : 0 < B.bands) :
    LinkIsotopic (lowerLoop B) (component ⟨B.disks,[]⟩) :=
  lower_unlink_of_ranges B hb _ (lowerLoop_simple B) (fun _ => rfl)

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Caps
