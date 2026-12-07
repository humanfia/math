import Mathlib
import ChallengeDeps
import Submission.Lib.BraidLee
import Submission.Lib.RibbonBoundary
import Submission.Lib.RibbonSurface
import Submission.Obl.Piccirillo__matchSplitRims.RemoteCaps
import Submission.Obl.Piccirillo__matchSplitRims.BraidLoops
import Submission.Obl.Piccirillo__matchSplitRims.Endpoint
import Submission.Obl.Piccirillo__localizeTopAmbientEndpoint
import Submission.Obl.Piccirillo__roundUnusedRectangles

open LeanEval.KnotTheory Set Function
open Submission.Lib.BraidLee Submission.Lib.RibbonBoundary Submission.Lib.RibbonSurface
open Submission.Lib.OrientedBraidClosure Submission.Lib.PolygonRounding
open Submission.Obl.Piccirillo__matchSplitRims

private theorem carries_pointwise {g : R3 → R3} {u v : ℝ → R3}
    (h : ∀ t, g (u t) = v t) : Carries g u v :=
  ⟨OrderIso.refl ℝ, fun _ => rfl, h⟩

private theorem link_of_matching_indices {ι : Type*} {u v : ι → ℝ → R3} (H : TopAmbientIsotopy)
    (h : ∀ i, Carries (H.H 1) (u i) (v i)) : LinkIsotopic u v :=
  ⟨H, fun i => ⟨i, h i⟩, fun i => ⟨i, h i⟩⟩

theorem Submission.Piccirillo.matchSplitRims : ∀ (b : Submission.Lib.BraidLee.KnotBraid) (d : ℕ) (f : Submission.Lib.RibbonSurface.Plane → LeanEval.KnotTheory.R3), ContinuousOn f (Submission.Lib.RibbonSurface.rim d) → Set.InjOn f (Submission.Lib.RibbonSurface.rim d) → LeanEval.KnotTheory.Set.UnorientedTopAmbIsotopic (f '' LeanEval.KnotTheory.circle1) (LeanEval.KnotTheory.PLKnot.image (Submission.Lib.BraidLee.KnotBraid.toPL b)) → Submission.Lib.RibbonSurface.SplitInnerRims d f → ∃ rev : Bool, Submission.Lib.RibbonBoundary.LinkIsotopic (Submission.Lib.RibbonBoundary.splitLink b d) (Submission.Lib.RibbonBoundary.rims d f rev) := by
  intro b d f hc hi ⟨H, himage⟩ hsplit
  let K := f '' circle1
  have hK : IsCompact K :=
    Submission.Obl.Piccirillo__existsCollaredSliceDisk.circle_compact.image_of_continuousOn
      (hc.mono (show circle1 ⊆ rim d from subset_union_left))
  obtain ⟨h, L, hL, hfix, hk⟩ := Submission.Piccirillo.localizeTopAmbientEndpoint H K hK
  have hImage : h '' K = b.toPL.image := hk.image_eq.trans himage
  have hconn : IsPreconnected Kᶜ := by
    apply h.isPreconnected_image.mp
    change IsPreconnected (h.toEquiv '' Kᶜ)
    rw [h.toEquiv.image_compl]
    exact hImage.symm ▸ polygon_compl_preconnected b.toPL
  obtain ⟨J, N, hJK, hfar⟩ := endpoint_with_fixed_halfspace h hL hfix hK
  obtain ⟨rev, houter⟩ := outer_match b d hc hi J (hJK.image_eq.trans hImage) (braid_polygon_simple b)
  obtain ⟨q, hq, A, hAK, hinner⟩ := park_rims d f rev (max b.strands N) hc hi hsplit hconn
  have hnq : b.strands ≤ q := (le_max_left ..).trans hq
  obtain ⟨G, hG, hrect⟩ := Submission.Piccirillo.roundUnusedRectangles b.strands b.word.length d q
    (List.length_pos_iff.mpr b.nonempty) hnq

  let circ (i : Fin d) (t : ℝ) :=
    BraidClosure.mkR3 ((q + i.val + 1 : ℕ) : ℝ) (unitCircle t).1 (unitCircle t).2
  let C : Option (Fin d) → ℝ → R3
    | none => splitLink b d none
    | some i => circ i
  have hstation (i : Fin d) (t : ℝ) : J.H 1 (circ i t) = circ i t := by
    apply hfar
    change (N : ℝ) ≤ ((q + i.val + 1 : ℕ) : ℝ)
    exact_mod_cast (show N ≤ q + i.val + 1 by omega)
  have hR : LinkIsotopic (rims d f rev) C := by
    apply link_of_matching_indices (composeIsotopies A J)
    intro j
    cases j with
    | none =>
      apply carries_comp (f := A.H 1) (g := J.H 1) _ houter
      apply carries_pointwise
      intro t
      apply hAK
      exact mem_image_of_mem _ (unitCircle_range ▸ mem_range_self _)
    | some i =>
      exact carries_comp (f := A.H 1) (g := J.H 1) (hinner i) (carries_pointwise (hstation i))
  have hP : LinkIsotopic (splitLink b d) C := by
    apply link_of_matching_indices G
    intro j
    cases j with
    | none =>
      apply carries_pointwise
      intro t
      apply hG
      apply knot_image_bounded b
      rw [← polygon_loop_range]
      exact mem_range_self t
    | some i => exact hrect i
  exact ⟨rev, hP.trans hR.symm⟩
