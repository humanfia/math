import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.SmoothCorners

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function Filter LeanEval.KnotTheory
open Lib.OrientedPolygonMoves Lib.PolygonalMoves
open scoped Topology unitInterval ContDiff
noncomputable section

def spatialDerivative (f : ℝ → R3 → R3) (p : ℝ × R3) : R3 →L[ℝ] R3 :=
  (fderiv ℝ (uncurry f) p).comp (ContinuousLinearMap.inr ℝ ℝ R3)

theorem spatial_deriv {f : ℝ → R3 → R3} (h : ContDiff ℝ ∞ (uncurry f)) (t : ℝ) (x : R3) :
    HasFDerivAt (f t) (spatialDerivative f (t,x)) x :=
  (h.differentiable (by decide) (t,x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)

theorem continuous_spatialDerivative {f : ℝ → R3 → R3} (h : ContDiff ℝ ∞ (uncurry f)) :
    Continuous (spatialDerivative f) := (h.continuous_fderiv (by decide)).clm_comp continuous_const

theorem leftInverse_spatialDerivative (H : AmbientIsotopy) (t : ℝ) (x : R3) :
    LeftInverse (spatialDerivative H.Hinv (t,H.H t x)) (spatialDerivative H.H (t,x)) := by
  intro v
  have chain := (spatial_deriv H.smooth_inv t (H.H t x)).comp x (spatial_deriv H.smooth t x)
  have same : H.Hinv t ∘ H.H t = id := funext (H.inv_left t)
  rw [same] at chain
  have eq := chain.unique (hasFDerivAt_id x)
  exact congrArg (fun T : R3 →L[ℝ] R3 => T v) eq

theorem smooth_ambient_ordered (H : AmbientIsotopy) (P : PLKnot) (hs : P.IsSimple) :
    LocallyOrdered (fun (a : I) t => H.H a (Lib.OrientedPolygonMoves.loop P t)) := by
  let d (p : I × R3) := spatialDerivative H.H ((p.1:ℝ),p.2)
  have cont : Continuous d :=
    (continuous_spatialDerivative H.smooth).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  apply locally_ordered_of_derivative (fun (t : I) => H.H t) d cont (fun a x => spatial_deriv H.smooth a x) _ P hs
  exact fun p => ⟨_,leftInverse_spatialDerivative H p.1 p.2⟩

/-- A smooth ambient identification of arbitrary finite polygonal oriented links
is realized by a compactly supported finite PL homeomorphism. -/
theorem finitePL_of_smooth_ambient (L M : Set PLKnot) (hL : IsLink L) (hM : IsLink M)
    (H : AmbientIsotopy) (carry : CarriesLink (H.H 1) L M) :
    ∃ h : R3 ≃ₜ R3, FinitePL h ∧ CarriesLink h L M := by
  let G : TopAmbientIsotopy := ⟨H.H,H.Hinv,H.smooth.continuous,H.smooth_inv.continuous,H.inv_left,H.inv_right,H.start⟩
  exact finitePL_of_ordered_ambient L M hL hM G carry (fun P hp => smooth_ambient_ordered H P (hL.2.1 P hp))

theorem triangle_moves_of_smooth_ambient (L M : Set PLKnot) (hL : IsLink L) (hM : IsLink M)
    (H : AmbientIsotopy) (carry : CarriesLink (H.H 1) L M) : Relation.EqvGen Step L M := by
  obtain ⟨h,pl,match_⟩ := finitePL_of_smooth_ambient L M hL hM H carry
  exact Piccirillo.triangleMovesOfFinitePLLinkMap L M h hL hM pl match_

end
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
