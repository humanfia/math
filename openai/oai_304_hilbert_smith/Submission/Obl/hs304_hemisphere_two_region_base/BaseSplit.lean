-- Copied for o258 from this LOT tree, obligation o252 (hs304_reduced_stage_chain),
-- branch x1223 (sessions x1223/x1298 and, for the files it merged, x1218), file
-- Submission/Obl/hs304_reduced_stage_chain/BaseSplit.lean; only the namespace is renamed.
import Submission.Obl.hs304_hemisphere_two_region_base.Native
import Submission.Obl.hs304_hemisphere_two_region_base.Splitting
import Submission.Obl.hs304_hemisphere_two_region_base.SumSplitting

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-!
# Native categories over two disjoint open sets

For disjoint open sets `U` and `V` of the sphere and `W ⊆ U ∪ V`, every native object
supported in `W` is the biproduct of its two extensions by zero, which are native objects
supported in `U` and in `V`; there are no morphisms from the first kind into duals of the
second. Hence every native Witt class over `W` is a sum of classes from `U` and from `V`.
-/

namespace Submission.Obl.hs304_hemisphere_two_region_base

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304PoleRowInputs Submission.Lib.HS304SemialgebraicWitt
open Submission.Obl.hs304_compact_source_germ_calculus
open Submission.Obl.hs304_open_core_image_duality

noncomputable section

local instance baseSplitSphereRetracts (n : ℕ) (s : Bool) :
    (sphereObjects n s).IsStableUnderRetracts :=
  sphereObjects_retracts n s
local instance baseSplitTestRetracts (X : TopCat.{0}) : (testObjects X).IsStableUnderRetracts := by
  dsimp [testObjects]; infer_instance

/-- A retract of an object with a vanishing cohomology stalk has a vanishing stalk. -/
theorem stalkZero_of_retract {X : TopCat.{0}} {A B : Ambient X} (r : Retract B A) {x : X} {n : ℤ}
    (h : StalkZero X A x n) : StalkZero X B x n := by
  let F := DerivedCategory.Plus.homologyFunctor (RealSheaf X) n ⋙
    TopCat.Sheaf.forget (ModuleCat ℝ) X ⋙ TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) x
  change IsZero (F.obj B)
  rw [IsZero.iff_id_eq_zero, ← F.map_id, ← r.retract, F.map_comp, h.eq_of_src (F.map r.r) 0,
    comp_zero]

variable {n : ℕ} (U V : Opens (TestSpace.sphere n).top)

/-- The part supported in `U` of an object supported in a subset of `U ∪ V`, as a retract. -/
def openPartRetract (hUV : Disjoint (U : Set (TestSpace.sphere n).top) (V : Set _))
    (A : Ambient (TestSpace.sphere n).top) (S : Set (TestSpace.sphere n).top)
    (hA : SupportedIn _ A S) (hS : S ⊆ (U : Set _) ∪ (V : Set _)) :
    Retract ((openPart U).obj A) A :=
  haveI := isIso_splitMap U V hUV A S hA hS
  { i := biprod.inl ≫ splitMap U V A
    r := inv (splitMap U V A) ≫ biprod.fst
    retract := by simp }

theorem openPart_native (hUV : Disjoint (U : Set (TestSpace.sphere n).top) (V : Set _))
    (s : Bool) (W : Set (TestSpace.sphere n).top) (hW : W ⊆ (U : Set _) ∪ (V : Set _))
    (A : TestCategory (TestSpace.sphere n).top) (hA : nativeProp n s W A) :
    ∃ h : testObjects _ ((openPart U).obj A.obj),
      nativeProp n s (U : Set _) ⟨(openPart U).obj A.obj, h⟩ := by
  obtain ⟨K, hK, hKW, hAK⟩ := hA.2
  have hsupp : SupportedIn _ A.obj K := fun x hx r => hAK x hx r
  let ret := openPartRetract U V hUV A.obj K hsupp (hKW.trans hW)
  refine ⟨(testObjects _).prop_of_retract ret A.property, ?_, ?_⟩
  · exact (sphereObjects n s).prop_of_retract ret hA.1
  · refine ⟨K ∩ (V : Set _)ᶜ, hK.inter_right V.isOpen.isClosed_compl, ?_, ?_⟩
    · rintro x ⟨hxK, hxV⟩
      exact ((hKW.trans hW) hxK).resolve_right hxV
    · intro x hx r
      by_cases hxK : x ∈ K
      · have hxV : x ∈ V := by
          by_contra hxV
          exact hx ⟨hxK, hxV⟩
        exact stalkZero_openPart U A.obj x (Set.disjoint_right.mp hUV hxV) r
      · exact stalkZero_of_retract ret (hsupp x hxK r)

section Native

variable {j : ℕ} (T : Geometry j) (hT : SemialgebraicDuality T)
  (U V : Set (TestSpace.sphere (2 * j + 3)).top) (hUo : IsOpen U) (hVo : IsOpen V)
  (hUV : Disjoint U V)
  (s : Bool) (W : Set (TestSpace.sphere (2 * j + 3)).top) (hW : W ⊆ U ∪ V)

/-- The part supported in `U` of a native object supported in `W`. -/
def basePart (A : NativeCat j s W) : NativeCat j s U :=
  ⟨⟨(openPart (⟨U, hUo⟩ : Opens _)).obj A.obj.obj,
    (openPart_native ⟨U, hUo⟩ ⟨V, hVo⟩ hUV s W hW A.obj A.property).choose⟩,
    (openPart_native ⟨U, hUo⟩ ⟨V, hVo⟩ hUV s W hW A.obj A.property).choose_spec⟩

/-- The inclusion of a native category into the ambient derived category. -/
abbrev nativeAmbient : NativeCat j s W ⥤ Ambient (TestSpace.sphere (2 * j + 3)).top :=
  (nativeProp (2 * j + 3) s W).ι ⋙ testInclusion _

variable (hU : nativeProp (2 * j + 3) s U ≤ nativeProp (2 * j + 3) s W)
  (hV : nativeProp (2 * j + 3) s V ≤ nativeProp (2 * j + 3) s W) (m : ℕ)

/-- Every native object over `W` is the biproduct of its two parts. -/
def baseSplitIso (A : NativeCat j s W) :
    A ≅ (nativeNested T hT hU m).functor.obj (basePart U V hUo hVo hUV s W hW A) ⊞
      (nativeNested T hT hV m).functor.obj (basePart V U hVo hUo hUV.symm s W
        (hW.trans (Set.union_comm _ _).le) A) :=
  isoBiprodOfDesc (nativeAmbient s W)
    (openPartCounit (⟨U, hUo⟩ : Opens _) A.obj.obj) (openPartCounit (⟨V, hVo⟩ : Opens _) A.obj.obj)
    (isIso_splitMap ⟨U, hUo⟩ ⟨V, hVo⟩ hUV A.obj.obj A.property.2.choose
      (fun x hx r => A.property.2.choose_spec.2.2 x hx r)
      (A.property.2.choose_spec.2.1.trans hW))

include hUV in
/-- No morphisms from native objects over `U` into duals of native objects over `V`. -/
theorem baseCross (XU : NativeCat j s U) (XV : NativeCat j s V)
    (f : (nativeNested T hT hU m).functor.obj XU ⟶
      (nativeDuality T hT s W m).obj ((nativeNested T hT hV m).functor.obj XV)) : f = 0 := by
  apply (nativeAmbient s W).map_injective
  refine (hom_eq_zero_of_disjoint
    (fun x hx r => XU.property.2.choose_spec.2.2 x hx r)
    (fun x hx r => (nativeProp_dual T hT s V m XV.obj XV.property).2.choose_spec.2.2 x hx r)
    (@IsCompact.isClosed _ _ (Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 _) _
      (nativeProp_dual T hT s V m XV.obj XV.property).2.choose_spec.1)
    (Set.disjoint_of_subset XU.property.2.choose_spec.2.1
      (nativeProp_dual T hT s V m XV.obj XV.property).2.choose_spec.2.1 hUV) _).trans ?_
  exact ((nativeAmbient s W).map_zero ((nativeNested T hT hU m).functor.obj XU)
    ((nativeDuality T hT s W m).obj ((nativeNested T hT hV m).functor.obj XV))).symm

include hUo hVo hUV hW in
/-- Every native Witt class over `W ⊆ U ∪ V` is a sum of classes over `U` and over `V`. -/
theorem native_sum_surjective (x : nativeWitt T hT s W m) :
    ∃ (u : nativeWitt T hT s U m) (v : nativeWitt T hT s V m),
      x = nativeMapWittGroup (nativeNested T hT hU m) u +
        nativeMapWittGroup (nativeNested T hT hV m) v :=
  wittClass_sum_surjective (nativeNested T hT hU m) (nativeNested T hT hV m)
    (fun A => ⟨_, _, ⟨baseSplitIso T hT U V hUo hVo hUV s W hW hU hV m A⟩⟩)
    (baseCross T hT U V hUV s W hU hV m) x

end Native

end

end Submission.Obl.hs304_hemisphere_two_region_base
