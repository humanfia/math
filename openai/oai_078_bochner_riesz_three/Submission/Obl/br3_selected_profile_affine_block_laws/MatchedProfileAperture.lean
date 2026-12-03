/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedProfileAperture.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MatchedProfileAperture.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedProfileAperture.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedGridGeometry
import Submission.Obl.br3_selected_profile_affine_block_laws.ObservationApertureCover
import Submission.Obl.br3_selected_profile_affine_block_laws.TimeProfile

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory
open Submission.Lib.BR3Transport
open Submission.Lib.BR3RootSupremum
open Submission.Lib.BR3PacketFinite.Information
  (tableMeasure tableMeasure_probability mutualInformation conditional)
open scoped Classical

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {n : ℕ}

/-- The canonical matched physical profile produces an actual aperture on
the original particle law. Its score is the expected cap weight minus the
profile plus twice the SAME time profile, with only a fixed covering cost. -/
theorem exists_matchedProfile_aperture {ρ γ m i v L : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hm : 0 ≤ m) (hi : 0 ≤ i) (hv : 0 ≤ v)
    (hL : i + m * v + dyadicClockDepth ρ (parameterDepthLevel ρ v) ≤ L)
    (p : Ω → ℝ) (particle : Ω → Fin n) (V A : Fin n → ℂ) (time normal : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (hnorm : ∀ j, ‖V j‖ ≤ 2 ∧ ‖A j‖ ≤ 2)
    (htime : ∀ ω, time ω ∈ Set.Icc (0 : ℝ) 1) (hnormal : ∀ ω, |normal ω| ≤ 1) :
    ∃ F : ApertureData ρ (dyadicClockDepth ρ (parameterDepthLevel ρ v)) L,
      F.n = n ∧ HEq F.μ (fun j => fiberMass p particle j) ∧ HEq F.V V ∧ HEq F.A₀ A ∧
      2 * i + (1 - γ) * m * v -
          matchedPhysicalProfile (tableMeasure p) particle V A ρ m time normal (matchedAperturePoint m i v) +
          2 * finiteTimeProfile (tableMeasure p) particle ρ time v ≤
        F.score γ + 3 * Real.log 16 / Real.log (1 / ρ) := by
  classical
  letI : DecidableEq (MatchedGridAlphabet ρ m i v time normal particle V A) :=
    fun a b => Classical.propDecidable (a = b)
  haveI := tableMeasure_probability p hp hp1
  let obs := matchedGridObservation ρ m i v time normal particle V A
  let code := fun q : MatchedGridAlphabet ρ m i v time normal particle V A =>
    matchedGridTimeCode ρ m v time normal q.2
  let clock := matchedGridTimeClock ρ v time
  have hgeom := matchedGridObservation_geometry hρ hρ1 hm hi hv time normal particle V A hnormal
  dsimp only at hgeom
  obtain ⟨F, hn, hμ, hV, hA, hscore⟩ := exists_aperture_of_enlarged_observation
    (γ := γ) (t := dyadicClockDepth ρ (parameterDepthLevel ρ v)) (L := L) 3 hρ hρ1 p particle obs V A
    (fun _ => i) (fun _ => i + m * v)
    (fun q => slopeFrame (matchedLabelSlope ρ m v q.2.val))
    (fun q => matchedGridVelocityCenter ρ m i v q.1.val q.2.val)
    (fun q => matchedGridPositionCenter ρ m i v q.1.val q.2.val)
    code clock (matchedGridTimeClock_injective ρ v time) hp hp1 hnorm
    (fun _ => ⟨hi, by nlinarith only [mul_nonneg hm hv], hL⟩)
    (fun q => matchedGridLabel_time_unit ρ m v time normal htime q.2)
    (fun _ => slopeFrame_norm _)
    (fun q q' => matchedGridTimeClock_separated hρ hρ1 v time (code q) (code q'))
    (fun ω _ => by simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using hgeom ω)
  have hrow : (fun j => ∑ g, observationTransportTable p particle obs j g) =
      (fun j => fiberMass p particle j) := by
    funext j
    exact observationTransportTable_row p particle obs j
  rw [hrow] at hμ
  have hw : (∑ ω, p ω * apertureWeight γ i (i + m * v)) = 2 * i + (1 - γ) * m * v := by
    rw [← sum_mul, hp1, one_mul]
    unfold apertureWeight
    ring
  rw [hw] at hscore
  have hcode : (fun ω => code (obs ω)) =
      finiteGridTag (fun ω (_ : Fin 1) => scalarDepthBin ρ v (time ω)) := by
    funext ω
    exact matchedGridTimeCode_actual ρ m v time normal ω
  rw [hcode] at hscore
  have hprofile := matchedPhysicalProfile_at_aperture (tableMeasure p) particle V A ρ m i v time normal
  rw [← hprofile] at hscore
  have htimeProfile := finiteTimeProfile_eq_conditional (tableMeasure p) particle ρ time v
  have htimeScore :
      2 * conditional (tableMeasure p)
          (finiteGridTag (fun ω (_ : Fin 1) => scalarDepthBin ρ v (time ω))) particle / Real.log (1 / ρ) =
        2 * finiteTimeProfile (tableMeasure p) particle ρ time v := by
    rw [htimeProfile]
    ring
  rw [htimeScore] at hscore
  exact ⟨F, hn, hμ, hV, hA, hscore⟩

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
