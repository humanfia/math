import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.RoundedLinks
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.SmoothAmbient

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function Filter LeanEval.KnotTheory
open Lib.OrientedPolygonMoves Lib.OrientedBraidClosure Lib.PolygonalMoves
open scoped Topology unitInterval ContDiff
noncomputable section

private theorem transported_deriv (H : AmbientIsotopy) (J : Knot) (a s : ℝ) :
    HasDerivAt (H.H a ∘ J.curve) (spatialDerivative H.H (a,J.curve s) (deriv J.curve s)) s :=
  (spatial_deriv H.smooth a (J.curve s)).comp_hasDerivAt s
    ((J.smooth.differentiable (by decide) s).hasDerivAt)

def transportedKnot (H : AmbientIsotopy) (a : ℝ) (J : Knot) : Knot where
  curve := H.H a ∘ J.curve
  smooth := H.smooth.comp (contDiff_const.prodMk J.smooth)
  periodic s := congrArg (H.H a) (J.periodic s)
  injOn := ((show LeftInverse (H.Hinv a) (H.H a) from H.inv_left a).injective).injOn.comp J.injOn (mapsTo_univ ..)
  immersion s := by
    rw [(transported_deriv H J a s).deriv]
    exact fun zero => J.immersion s ((leftInverse_spatialDerivative H a (J.curve s)).injective
      (zero.trans (map_zero _).symm))

/-- A smooth ambient isotopy of the rounded components yields one finite PL
homeomorphism of the original polygons. The prescribed increasing marking may
be independent on every target component. -/
theorem matches_of_rounded_ambient {ι : Type} [Fintype ι] {P Q : ι → PLKnot} {J K : ι → Knot}
    (rP : Rounded P J) (rQ : Rounded Q K) (H : AmbientIsotopy)
    (carry : ∀ i, Carries (H.H 1) (unitClock (J i).curve) (unitClock (K i).curve)) :
    Matches P Q := by
  let V (a : I) (i : ι) := transportedKnot H a (J i)
  have hc (i : ι) : Continuous (fun p : I × ℝ => (V p.1 i).curve p.2) :=
    H.smooth.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk ((J i).smooth.continuous.comp continuous_snd))
  have hv (i : ι) : Continuous (fun p : I × ℝ => deriv (V p.1 i).curve p.2) := by
    have eval (a : I) (s : ℝ) : deriv (V a i).curve s = spatialDerivative H.H (a,(J i).curve s) (deriv (J i).curve s) :=
      (transported_deriv H _ a s).deriv
    simp only [eval]
    exact ((continuous_spatialDerivative H.smooth).comp ((continuous_subtype_val.comp continuous_fst).prodMk
      ((J i).smooth.continuous.comp continuous_snd))).clm_apply
      ((contDiff_infty_iff_deriv.mp (J i).smooth).2.continuous.comp continuous_snd)
  have apart (a : I) : Pairwise fun i j => Disjoint (range (V a i).curve) (range (V a j).curve) := by
    intro i j ne
    change Disjoint (range (H.H a ∘ (J i).curve)) (range (H.H a ∘ (J j).curve))
    rw [range_comp,range_comp]
    exact disjoint_image_of_injective (LeftInverse.injective (H.inv_left _)) (rP.disjoint ne)
  have first (i : ι) : Carries id (unitClock (V 0 i).curve) (unitClock (J i).curve) :=
    ⟨OrderIso.refl _,fun _ => rfl,fun s => by simp [V,transportedKnot,unitClock,H.start]⟩
  have rel := sample_related_of_smooth_motion_clocks V hc hv apart _ _ first carry
  exact ((rP.samples.trans rel).trans rQ.samples.symm).polygons

end
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
