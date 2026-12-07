import Mathlib
import Submission.Delta
import Submission.PTAssembly

/-!
# Choice-free assembly target for the northern framed invariant

The geometric construction naturally evaluates a `BridgeData` using an auxiliary
tamed vector field.  This file removes those two harmless choices and exposes the
precise total function which the remaining Morse-cobordism argument must prove
bijective.
-/

noncomputable section

namespace Submission

open Function

variable {n : ℕ}

namespace BridgeData

variable {z : StableSpherePi n}

/-- A fixed tamed extension of the intrinsic unit tangent field. -/
def canonicalTamedField (B : BridgeData n z) : TamedField B.fls :=
  (B.fls.exists_tamedField).some

/-- The northern framed invariant with all auxiliary choices discharged. -/
def northDelta (B : BridgeData n z) : ZMod 2 :=
  B.northFramedDelta B.canonicalTamedField

/-- Any other tamed extension computes the same canonical value. -/
theorem northDelta_eq (B : BridgeData n z) (V : TamedField B.fls) :
    B.northDelta = B.northFramedDelta V :=
  B.northFramedDelta_eq_of_tamedField B.canonicalTamedField V

end BridgeData

/-- A fixed forward bridge for every stable sphere class. -/
def chosenBridge (hn : 0 < n) (z : StableSpherePi n) : BridgeData n z :=
  (exists_bridgeData hn z).some

/-- The actual two-valued candidate invariant.  The remaining geometric theorem is
exactly its bijectivity, not the construction of another function. -/
def stableNorthDelta (hn : 0 < n) :
    StableSpherePi n → Multiplicative (ZMod 2) :=
  fun z => Multiplicative.ofAdd ((chosenBridge hn z).northDelta)

@[simp]
theorem stableNorthDelta_apply (hn : 0 < n) (z : StableSpherePi n) :
    stableNorthDelta hn z =
      Multiplicative.ofAdd ((chosenBridge hn z).northDelta) :=
  rfl

/-- A bridge-level separation theorem implies injectivity of the chosen invariant.
This is the form supplied by inverse PT after the framed cobordism classification. -/
theorem stableNorthDelta_injective_of_bridge_separation (hn : 0 < n)
    (hsep : ∀ {z z' : StableSpherePi n}
      (B : BridgeData n z) (B' : BridgeData n z'),
      B.northDelta = B'.northDelta → z = z') :
    Injective (stableNorthDelta hn) := by
  intro z z' hzz'
  apply hsep (chosenBridge hn z) (chosenBridge hn z')
  exact Multiplicative.ofAdd.injective hzz'

/-- Hitting the two values `0` and `1` is enough for surjectivity.  The explicit
twist-zero and twist-one tube collapses are designed to provide these witnesses. -/
theorem stableNorthDelta_surjective_of_zero_one (hn : 0 < n)
    (z₀ z₁ : StableSpherePi n)
    (h₀ : stableNorthDelta hn z₀ = Multiplicative.ofAdd 0)
    (h₁ : stableNorthDelta hn z₁ = Multiplicative.ofAdd 1) :
    Surjective (stableNorthDelta hn) := by
  intro y
  change Multiplicative (ZMod 2) at y
  fin_cases y
  · refine ⟨z₀, ?_⟩
    convert h₀ using 1
    rfl
  · refine ⟨z₁, ?_⟩
    convert h₁ using 1
    rfl

/-- The final geometric obligations, stated in the concrete bridge language. -/
structure BridgeDeltaClassificationData (n : ℕ) (hn : 0 < n) where
  separates : ∀ {z z' : StableSpherePi n}
    (B : BridgeData n z) (B' : BridgeData n z'),
    B.northDelta = B'.northDelta → z = z'
  zeroClass : StableSpherePi n
  oneClass : StableSpherePi n
  zero_value : stableNorthDelta hn zeroClass = Multiplicative.ofAdd 0
  one_value : stableNorthDelta hn oneClass = Multiplicative.ofAdd 1

namespace BridgeDeltaClassificationData

variable {n : ℕ} {hn : 0 < n}

/-- Once the Morse-event and two tube computations fill the concrete contract, the
classification object required by `PTAssembly` is immediate. -/
def toStableSphereClassification (D : BridgeDeltaClassificationData n hn) :
    StableSphereClassification n where
  invariant := stableNorthDelta hn
  bijective :=
    ⟨stableNorthDelta_injective_of_bridge_separation hn D.separates,
      stableNorthDelta_surjective_of_zero_one hn D.zeroClass D.oneClass
        D.zero_value D.one_value⟩

end BridgeDeltaClassificationData

end Submission
