/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedObservationRecovery.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MatchedObservationRecovery.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedObservationRecovery.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedFrameGridRecovery
import Submission.Obl.br3_selected_profile_affine_block_laws.PrefixedGridEventEntropy

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory
open Submission.Lib.BR3Transport
open Submission.Lib.BR3PacketFinite.Information
  (tableMeasure tableMeasure_probability conditional conditional_triangle)
open scoped Classical

variable {Ω G : Type*} [Fintype Ω] [Nonempty Ω] [Fintype G]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace G] [MeasurableSingletonClass G] {n : ℕ}

/-- Recover the ACTUAL canonical matched observation from an actual
aperture, its common prefix, and a finite grid tag. Angular exceptions
are charged by their original probability and the true observation
alphabet, rather than by conditioning away the bad samples. -/
theorem matchedGridObservation_recovery_entropy {ρ m i v b a d D : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hm : 0 ≤ m) (hi : 0 ≤ i) (hv : 0 ≤ v)
    (hd : 0 ≤ d) (hda : b + d ≤ a)
    (htangent : i - b ≤ D) (hnarrow : i + m * v - (b + d) ≤ D)
    (p : Ω → ℝ) (particle : Ω → Fin n) (old : Ω → G) (V A : Fin n → ℂ)
    (time normal : Ω → ℝ) (c : G → ℝ) (r z w : G → ℂ)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (hnormal : ∀ ω, |normal ω| ≤ 1) (hr : ∀ g, ‖r g‖ = 1)
    (hclock : ∀ ω, 0 < p ω → c (old ω) = scalarDepthRepresentative ρ v (time ω))
    (hcompat : ∀ ω, 0 < p ω →
      InRectangle (V (particle ω)) (z (old ω)) (r (old ω)) (ρ ^ b) (ρ ^ a) ∧
      InRectangle (A (particle ω) + c (old ω) • V (particle ω)) (w (old ω)) (r (old ω))
        (ρ ^ (b + v)) (ρ ^ (a + v)))
    (good : Ω → Prop) [DecidablePred good]
    (hangle : ∀ ω, 0 < p ω → good ω →
      |(r (old ω) * star (slopeFrame (scalarDepthRepresentative ρ (m * v) (normal ω)))).im| ≤ 48 * ρ ^ d) :
    conditional (tableMeasure p) (matchedGridObservation ρ m i v time normal particle V A) old ≤
      conditional (tableMeasure p) (finiteGridTag (matchedLabelGrid ρ m v time normal)) old +
        Real.log 2 + Real.log (((2 * gridRecoveryRadius ρ 256 D + 1) ^ 4 : ℕ) : ℝ) +
        (∑ ω, if good ω then 0 else p ω) *
          Real.log (Fintype.card (MatchedGridAlphabet ρ m i v time normal particle V A)) := by
  classical
  haveI := tableMeasure_probability p hp hp1
  let obs := matchedGridObservation ρ m i v time normal particle V A
  let pre := finiteGridTag (matchedLabelGrid ρ m v time normal)
  let decodeX (q : MatchedGridAlphabet ρ m i v time normal particle V A) := (q.2.val, q.1.val)
  let decodeY (q : MatchedGridLabel ρ m v time normal × G) :=
    (q.1.val, fun k => scalarDepthBin ρ (matchedApertureDepths m i v k)
      (matchedFramePrediction (matchedLabelSlope ρ m v q.1.val) (z q.2) (w q.2) k))
  have hinj : Function.Injective decodeX := by
    intro x y h
    have hh := Prod.mk.inj h
    exact Prod.ext (Subtype.ext hh.2) (Subtype.ext hh.1)
  have hclose (ω : Ω) (hω : 0 < p ω) (hg : good ω) :
      (decodeX (obs ω)).1 = (decodeY (pre ω, old ω)).1 ∧
      ∀ k, |(decodeX (obs ω)).2 k - (decodeY (pre ω, old ω)).2 k| ≤ (gridRecoveryRadius ρ 256 D : ℤ) := by
    refine ⟨rfl, ?_⟩
    have hR : |scalarDepthRepresentative ρ (m * v) (normal ω)| ≤ 1 := by
      simpa only [Nat.cast_one] using scalarDepthRepresentative_abs_le_nat ρ (m * v) (normal ω) 1
        (by simpa only [Nat.cast_one] using hnormal ω)
    have hgeom := hcompat ω hω
    rw [hclock ω hω] at hgeom
    have hgrid := matched_frame_grid_prediction hρ hρ1 hm hi hv hd hda htangent hnarrow hR (hr _)
      (hangle ω hω hg) hgeom.1 hgeom.2
    exact hgrid
  have h := conditional_le_prefixed_grid_event p hp hp1 obs (fun ω => (pre ω, old ω))
    decodeX decodeY hinj (gridRecoveryRadius ρ 256 D) good hclose
  have htri := conditional_triangle (tableMeasure p) (Measurable.of_discrete : Measurable obs)
    (Measurable.of_discrete : Measurable pre) (Measurable.of_discrete : Measurable old)
  exact (htri.trans (add_le_add le_rfl h)).trans_eq (by ring)

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
