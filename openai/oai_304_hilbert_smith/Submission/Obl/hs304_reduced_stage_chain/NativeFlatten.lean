import Submission.Obl.hs304_reduced_stage_chain.SupportFlatten
import Submission.Obl.hs304_reduced_stage_chain.NativeNeighbor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 400000

namespace Submission.Obl.hs304_reduced_stage_chain

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304PoleRowInputs Submission.Lib.HS304SemialgebraicWitt
open Submission.Lib.HS304TranslatedDuality
open Submission.Obl.hs304_open_core_image_duality

noncomputable section

/-- Two displayed compact supports give a displayed compact support in their
intersection. -/
theorem compactSupportIn_inter {X : TopCat.{0}} [T2Space X] {A : Ambient X}
    {U V : Set X} (hU : CompactSupportIn U A) (hV : CompactSupportIn V A) :
    CompactSupportIn (U ∩ V) A := by
  obtain ⟨K, hK, hKU, hA⟩ := hU
  obtain ⟨L, hL, hLV, hB⟩ := hV
  refine ⟨K ∩ L, hK.inter hL, Set.inter_subset_inter hKU hLV, fun x hx n => ?_⟩
  by_cases hxK : x ∈ K
  · exact hB x (fun hxL => hx ⟨hxK, hxL⟩) n
  · exact hA x hxK n

local instance nativeFlattenT2 (d : ℕ) : T2Space (TestSpace.sphere d).top :=
  Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 _
local instance nativeFlattenFurtherTriangulated {j : ℕ} (s : Bool)
    (W U : Set (TestSpace.sphere (2 * j + 3)).top) :
    (furtherNativeSupport (j := j) s W U).IsTriangulated :=
  furtherNativeSupportTriangulated _ _ _

variable {j : ℕ} (T : Geometry j) (hT : SemialgebraicDuality T)
  (s : Bool) (W U : Set (TestSpace.sphere (2 * j + 3)).top) (m : ℕ)

/-- The further support condition inside `W` is the direct native category
on the actual intersection `W ∩ U`, with unchanged ambient pairings. -/
def nativeSupportFlattenFunctor :
    ExactDualityFunctor
      (SupportDuality.restrictedDuality (nativeDuality T hT s W m)
        (furtherNativeSupport (j := j) s W U) (furtherNativeSupport_dual T hT s W U m))
      (nativeDuality T hT s (W ∩ U) m) :=
  flattenSupportFunctor (degreeDuality T m (TestSpace.sphere (2 * j + 3)))
    (nativeProp (2 * j + 3) s W) (nativeProp (2 * j + 3) s (W ∩ U))
    (nativeProp_dual T hT s W m) (nativeProp_dual T hT s (W ∩ U) m)
    (furtherNativeSupport (j := j) s W U) (furtherNativeSupport_dual T hT s W U m)
    (fun A hA => ⟨A.property.1, compactSupportIn_inter A.property.2 hA⟩)

/-- Flattening is an equivalence on the actual intersection support carrier. -/
theorem nativeSupportFlatten_isEquivalence :
    (nativeSupportFlattenFunctor T hT s W U m).functor.IsEquivalence :=
  flattenSupportCarrier_isEquivalence
    (nativeProp (2 * j + 3) s W) (nativeProp (2 * j + 3) s (W ∩ U))
    (furtherNativeSupport (j := j) s W U)
    (fun A hA => ⟨A.property.1, compactSupportIn_inter A.property.2 hA⟩)
    (nativeProp_mono (le_refl _) Set.inter_subset_left)
    (fun A hA => compactSupportIn_mono Set.inter_subset_right A.obj hA.2)

/-- Integral transport from the nested support duality to the direct native
intersection duality, keeping the exact class map forward. -/
def nativeSupportFlattenWittEquivalence :
    WittGroup (SupportDuality.restrictedDuality (nativeDuality T hT s W m)
      (furtherNativeSupport (j := j) s W U) (furtherNativeSupport_dual T hT s W U m)) ≃+
      nativeWitt T hT s (W ∩ U) m := by
  let F := nativeSupportFlattenFunctor T hT s W U m
  haveI : F.functor.IsEquivalence := nativeSupportFlatten_isEquivalence T hT s W U m
  exact nativeWittEquivalence F

/-- The boundary's neighboring nested duality is integrally the direct
intersection group in the prescribed next degree. -/
def nativeSupportNeighborFlattenWittEquivalence :
    WittGroup (neighborDuality
      (SupportDuality.restrictedDuality (nativeDuality T hT s W m)
        (furtherNativeSupport (j := j) s W U) (furtherNativeSupport_dual T hT s W U m))
      (Verdier.coverRestricted_isExact (nativeDuality T hT s W m)
        (nativeDuality_exact T hT s W m) (furtherNativeSupport (j := j) s W U)
        (furtherNativeSupport_dual T hT s W U m))) ≃+
      nativeWitt T hT s (W ∩ U) (m + 1) := by
  let F := nativeSupportFlattenFunctor T hT s W U m
  let G := neighborFunctor
    (Verdier.coverRestricted_isExact (nativeDuality T hT s W m)
      (nativeDuality_exact T hT s W m) (furtherNativeSupport (j := j) s W U)
      (furtherNativeSupport_dual T hT s W U m))
    (nativeDuality_exact T hT s (W ∩ U) m) F
  haveI : G.functor.IsEquivalence := nativeSupportFlatten_isEquivalence T hT s W U m
  exact (nativeWittEquivalence G).trans (nativeNeighborWittEquivalence T hT s (W ∩ U) m)

end
end Submission.Obl.hs304_reduced_stage_chain
