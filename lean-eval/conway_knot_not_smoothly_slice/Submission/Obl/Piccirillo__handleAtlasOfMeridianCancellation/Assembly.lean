import Submission.Obl.Piccirillo__handleAtlasOfMeridianCancellation.Narrow
import Submission.Obl.Piccirillo__handleAtlasOfMeridianCancellation.Fiber

namespace Submission.Obl.Piccirillo__handleAtlasOfMeridianCancellation

open Set LeanEval.KnotTheory Lib.KnotTrace Lib.MarkedHandles
open Lib.MeridianModels (AxialPassage Compression narrow Placement FiberCancellation)

variable (compress : ∀ (K : Knot) (t : Tube) (k : ℝ), IsZeroFraming K t → k ∈ Ioc 0 1 →
  IsZeroFraming K (narrow k t) ∧ Nonempty (Compression t k))
variable (place : ∀ (J : Bool → Knot) (t : Bool → Tube), AxialPassage J →
  (∀ i, IsZeroFraming (J i) (t i)) → ∃ (k : ℝ) (u : Lib.KnotTrace.Plane),
  k ∈ Ioc 0 1 ∧ u ∈ circle1 ∧ Nonempty (Placement (fun i => narrow k (t i)) u))
variable (cancel : ∀ (K : Knot) (t : Tube) (u : Lib.KnotTrace.Plane), IsZeroFraming K t →
  u ∈ circle1 → Nonempty (FiberCancellation t u))

include compress place cancel

private theorem prepare {J : Bool → Knot} {t : Bool → Tube} (axial : AxialPassage J)
    (fr : ∀ i, IsZeroFraming (J i) (t i)) :
    ∃ k : ℝ, (∀ i, Nonempty (Compression (t i) k)) ∧ MarkedTubes J (fun i => narrow k (t i)) ∧
      Nonempty (CancellationCharts (fun i => narrow k (t i)) (narrow k (t true))) := by
  obtain ⟨k,u,hk,hu,⟨P⟩⟩ := place J t axial fr
  have shrunk (i : Bool) := compress (J i) (t i) k (fr i) hk
  obtain ⟨F⟩ := cancel (J false) _ u (shrunk false).1 hu
  exact ⟨k,fun i => (shrunk i).2,⟨fun i => (shrunk i).1,
    P.apart.mono_left (tubeImage_subset_outerTube _),P.clear⟩,⟨chartsOfFiber P F⟩⟩

theorem atlas_iff_of_axial {J : Bool → Knot} (axial : AxialPassage J)
    (blue : ∃ t, IsZeroFraming (J false) t) (T : Set TraceSpace) :
    HandleAtlas J T ↔ IsZeroTrace (J true) T := by
  rw [atlas_iff, trace_iff]
  constructor
  · rintro ⟨t,ht,⟨z⟩⟩
    obtain ⟨k,cs,hq,⟨M⟩⟩ := prepare compress place cancel axial ht.framing
    exact ⟨_,hq.framing true,M.cancel hq (z.narrow ht fun i => (cs i).some)⟩
  · rintro ⟨s,hs,⟨z⟩⟩
    obtain ⟨b,hb⟩ := blue
    let t (i : Bool) := if i then s else b
    have fr (i : Bool) : IsZeroFraming (J i) (t i) := by
      cases i
      · exact hb
      · exact hs
    obtain ⟨k,cs,hq,⟨M⟩⟩ := prepare compress place cancel axial fr
    exact ⟨_,hq,M.expand hq (z.narrow (cs true).some)⟩

end Submission.Obl.Piccirillo__handleAtlasOfMeridianCancellation
