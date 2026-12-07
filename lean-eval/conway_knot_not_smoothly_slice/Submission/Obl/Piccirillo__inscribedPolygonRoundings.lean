import Mathlib
import ChallengeDeps
import Submission.Lib.KnotMotion
import Submission.Obl.Piccirillo__projectVertexStep.PolygonParameter
import Submission.Obl.Piccirillo__inscribedPolygonRoundings.Ambient
import Submission.Obl.Piccirillo__inscribedPolygonRoundings.Sampling
import Submission.Obl.Piccirillo__inscribedPolygonRoundings.Rounding

open Function Set
open LeanEval.KnotTheory
open Submission.Lib.KnotMotion
open Submission.Obl.Piccirillo__inscribedPolygonRoundings
open scoped NNReal unitInterval

/-- Approximate a smooth knot by inscribed chords, with room in the displacement bound
for the additional error from rounding. -/
theorem Submission.Piccirillo.inscribedPolygonRoundings : ∀ J : LeanEval.KnotTheory.Knot, ∃ P : LeanEval.KnotTheory.PLKnot, P.IsSimple ∧ P.HasSmoothRepresentative J ∧ ∃ r : ℝ, 0 < r ∧ ∀ φ : ContDiffBump (0 : ℝ), φ.rOut < r → Submission.Lib.KnotMotion.SmoothMotion (Set.range J.curve) (Submission.Lib.KnotMotion.roundedImage P φ) := by
  intro J
  obtain ⟨k,hk,hspeed,hstable⟩ := stability_radius J
  let ε := k / 2
  have hε : 0 < ε := half_pos hk
  obtain ⟨P,hP⟩ := inscribed_lipschitz J ε hε
  have hper := parameter_periodic P
  obtain ⟨Φ,hΦ⟩ := hstable (parameter P - J.curve) (hper.sub J.periodic)
    (hP.weaken (half_le_self hk.le))
  have hend (s : ℝ) : Φ.H 1 (J.curve s) = parameter P s := by
    simpa using hΦ 1 s
  have hi : InjOn (parameter P) (Ico 0 period) := by
    intro s hs t ht he
    rw [← hend,← hend] at he
    exact J.injOn hs ht (LeftInverse.injective (Φ.inv_left 1) he)
  refine ⟨P,simple_of_parameter_injOn P hi,⟨Φ,?_⟩,?_⟩
  · rw [← Submission.Obl.Piccirillo__projectVertexStep.range_polygon_parameter, ← Set.range_comp']
    exact congrArg range (funext hend)
  · obtain ⟨r,hr,hround⟩ := rounding_error J ε hε
    refine ⟨r,hr,fun φ hφ => ?_⟩
    let g := roundedCurve (parameter P) φ
    have hg : LipschitzWith k (g - J.curve) := by
      simpa only [ε,add_halves] using hround φ hφ (parameter P) hP
    have hgp : Periodic g period := roundedCurve_periodic hper φ
    obtain ⟨Ψ,hΨ⟩ := hstable (g - J.curve) (hgp.sub J.periodic) hg
    exact smoothMotion_of_displacement J k hspeed g (roundedCurve_smooth (parameter_continuous P) φ)
      hgp hg Ψ hΨ
