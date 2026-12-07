-- Adapted from this LOT tree, o070/x0171 at deb4397, WallCoordinates.lean.
-- Adapted from this LOT tree, o063/935a6ef at 935a6ef, WallCoordinates.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.WallMetric
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.WallCritical

/-! Coordinate identity for the lifted Coulomb action and its stabilized index. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicWall

open StabilizedIndex Submission.Lib.FiniteMorseApproximation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {b c : ℕ}
  (e : V ≃L[ℝ] State b c)

def augmentedCoordinates : Lifted V ≃L[ℝ] State (b+1) c :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ V).trans
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr e)).trans (split b c).symm

theorem split_coordinates (x : Lifted V) :
    split b c (augmentedCoordinates e x) = (x.fst,e x.snd) :=
  (split b c).apply_symm_apply _

/-- Transferring the lifted metric action gives precisely the scalar stabilization
whose ordinary index and phase kernel were calculated in the testing coordinates. -/
theorem coordinates_action {A R η : ℝ} (p : Transition A R η) (f h : V → ℝ) :
    liftedAction p f h ∘ (augmentedCoordinates e).symm =
      stabilized p (f ∘ e.symm) (h ∘ e.symm) := by
  funext y
  obtain ⟨x,rfl⟩ := (augmentedCoordinates e).surjective y
  simp only [Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply,stabilized,split_coordinates]
  rfl

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicWall
