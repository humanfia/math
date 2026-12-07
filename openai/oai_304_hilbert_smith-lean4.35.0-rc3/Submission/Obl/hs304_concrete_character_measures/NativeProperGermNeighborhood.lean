import Submission.Obl.hs304_concrete_character_measures.CanonicalNativeOpenPush
import Submission.Obl.hs304_concrete_character_measures.ProperGermNeighborhood
import Submission.Obl.hs304_concrete_character_measures.OpenTests
import Submission.Obl.hs304_compact_source_germ_calculus.CutoffClosure
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.CutoffPushRestriction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_compact_source_germ_calculus

noncomputable section

local instance nativeProperGermDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance nativeProperGermTests (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance nativeProperGermLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance nativeProperGermRestrictionAdditive {X : TopCat.{0}} (O : Opens X) :
    (topologicalRestriction ℝ O).Additive := ⟨by intros; rfl⟩
local instance nativeProperGermPreimageAdditive {X Y : TopCat.{0}} (q : X ⟶ Y) (O : Opens Y) :
    (sourcePreimageRestriction ℝ q O).Additive := ⟨by intros; rfl⟩

variable {j : ℕ} (T : Geometry j) (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsClosedMap f) (N : Opens X.top)
    {A B : TestCategory X.top} (s : A ⟶ B)
    (hN : IsIso ((restrictTo N).map ((testInclusion X.top).map s)))

include hf hN

/-- One source denominator is inverted by the native direct image on the
entire canonical kernel-image target open. This combines the ACCEPTED o184
restriction-shrinking/open-base-change results with the fixed native comparisons. -/
theorem nativeProperGermTarget_map_isIso :
    let O := properGermTargetOpen (TopCat.ofHom f) hf N
    IsIso ((nativeRestrictedCorePush T X Y (openTestSpace Y O) f
      (openTestInclusion Y O) (openTestInclusion_isOpenEmbedding Y O)).map s) := by
  let q := TopCat.ofHom f
  let O := properGermTargetOpen q hf N
  let k := openTestInclusion Y O
  have hk := openTestInclusion_isOpenEmbedding Y O
  have hs := isIso_restrictTo_of_le ((testInclusion X.top).map s)
    (show (Opens.map q).obj O ≤ N from properGermTargetOpen_preimage q hf N) hN
  letI : IsIso ((sourcePreimageRestriction ℝ q O).rightDerivedFunctorPlus.map
      ((testInclusion X.top).map s)) := hs
  have htop : IsIso ((topologicalRestriction ℝ O).rightDerivedFunctorPlus.map
      ((derivedPush q).map ((testInclusion X.top).map s))) :=
    Poly.derivedPush_isIso_on_open_of_source q O ((testInclusion X.top).map s)
  let e := derivedOpenRestrictionPullbackIso ℝ (TopCat.ofHom k) hk
  letI : IsIso ((Submission.Lib.HS304DerivedSheaves.derivedPullback (R := ℝ)
        (TopCat.ofHom k)).map
      ((derivedPush q).map ((testInclusion X.top).map s))) :=
    (NatIso.isIso_map_iff e ((derivedPush q).map ((testInclusion X.top).map s))).mp
      htop
  exact nativeRestrictedCorePush_map_isIso T X Y (openTestSpace Y O) f k hk s

/-- A single native denominator neighborhood contains an arbitrary WHOLE
target subset whose inverse image was covered by the source neighborhood. -/
theorem exists_native_denominator_neighborhood (K : Set Y.top) (hK : f ⁻¹' K ⊆ N) :
    ∃ O : Opens Y.top, K ⊆ O ∧
      IsIso ((nativeRestrictedCorePush T X Y (openTestSpace Y O) f
        (openTestInclusion Y O) (openTestInclusion_isOpenEmbedding Y O)).map s) :=
  ⟨properGermTargetOpen (TopCat.ofHom f) hf N,
    subset_properGermTargetOpen (TopCat.ofHom f) hf N K hK,
    nativeProperGermTarget_map_isIso T X Y f hf N s hN⟩

/-- The same neighborhood omits the marked target point if its fiber
contains a source point outside the chosen source neighborhood. -/
theorem exists_native_denominator_neighborhood_avoiding (K : Set Y.top) (hK : f ⁻¹' K ⊆ N)
    (x : X.top) (hx : x ∉ N) :
    ∃ O : Opens Y.top, K ⊆ O ∧ f x ∉ O ∧
      IsIso ((nativeRestrictedCorePush T X Y (openTestSpace Y O) f
        (openTestInclusion Y O) (openTestInclusion_isOpenEmbedding Y O)).map s) :=
  ⟨properGermTargetOpen (TopCat.ofHom f) hf N,
    subset_properGermTargetOpen (TopCat.ofHom f) hf N K hK,
    not_mem_properGermTargetOpen (TopCat.ofHom f) hf N x hx,
    nativeProperGermTarget_map_isIso T X Y f hf N s hN⟩

end

end Submission.Obl.hs304_concrete_character_measures
