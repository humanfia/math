import Mathlib
import Submission.ConcreteConfigurationMorseReduction

/-!
# Exact-endpoint adapters for the concrete configuration reducer

The relative endpoint fields in `LocalHeadEventData` contain no work when the
current state is already definitionally the juxtaposed compact-model endpoint.
This file supplies the identity normalization and the resulting exact-event
constructor.  It isolates the genuine remaining task: arranging one coherent
family of states whose consecutive endpoints match, rather than repeatedly
rebuilding identity normalization records.
-/

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Topology ContDiff RealInnerProductSpace

namespace Submission
namespace ConcreteConfigurationMorseReduction

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- The identity ambient pullback has a constant defining-map homotopy back
to the original presentation. -/
def identityPullbackHomotopy (X : FramedLevelSet n) :
    DefiningMapHomotopy ((SmoothAmbientIsotopy.refl n).pullback X) X where
  H := fun _ => X.g
  smooth := X.smooth.comp contDiff_snd
  H_zero := rfl
  H_one := rfl
  fiber_eq := by
    intro _ _ _
    rfl
  regular := by
    intro _ _ _ x hx
    exact X.regular x hx

namespace NormalizationData

variable {X : FramedLevelSet n}

/-- Identity normalization of a signed presentation. -/
def refl (S : FiberSign X) : NormalizationData S S where
  ambient := SmoothAmbientIsotopy.refl n
  homotopy := identityPullbackHomotopy X
  signPattern := by
    intro _ _
    rfl

end NormalizationData

namespace RelativeNormalizationData

variable {X : FramedLevelSet n}

/-- Identity normalization is a literal product on every prescribed set. -/
def refl (S : FiberSign X) (K : Set E) :
    RelativeNormalizationData S S K where
  toNormalizationData := NormalizationData.refl S
  ambient_fixed := SmoothAmbientIsotopy.fixedOn_refl K
  homotopy_fixed := by
    intro _ _ _ _
    rfl
  target_fixed := by
    intro _ _
    rfl

end RelativeNormalizationData

namespace LocalHeadEventData

variable {bkg : EuclideanSpace ℝ (Fin n)}

/-- If the current endpoints are literally the compact head move with its
placed tail, the two relative endpoint normalizations are automatic. -/
def exact (M : SpatiallyFlatHeadMove n bkg)
    (tail : FlatSignedConfiguration n bkg) :
    LocalHeadEventData (M.sourceWithTailSign tail)
      (M.targetWithTailSign tail) M where
  tail := tail
  sourceNormalization :=
    RelativeNormalizationData.refl (M.sourceWithTailSign tail)
      (M.placedTail tail).X.fiber
  targetNormalization :=
    RelativeNormalizationData.refl (M.targetWithTailSign tail)
      (M.placedTail tail).X.fiber

end LocalHeadEventData

end ConcreteConfigurationMorseReduction
end Submission

