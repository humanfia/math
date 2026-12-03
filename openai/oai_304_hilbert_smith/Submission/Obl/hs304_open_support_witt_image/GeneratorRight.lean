import Submission.Obl.hs304_open_support_witt_image.RightCutoff
import Submission.Obl.hs304_open_support_witt_image.ClosedRestriction
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.GeneratorCutoff
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.SubspaceConstants
import Submission.Obl.hs304_semialgebraic_sphere_duality.FiniteComplex
import Submission.Lib.HS304CompactSourceFunctors.CanonicalConstants

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

namespace Submission.Obl.hs304_open_support_witt_image

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CompactSourceFunctors
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304DerivedSheaves
open scoped Submission.Obl.hs304_open_support_witt_image
open scoped ZeroObject

noncomputable section

local instance generatorRightDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance generatorRightSiteChoice (Y : Type) [TopologicalSpace Y] :
    HasDerivedCategory (CategoryTheory.Sheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} ℝ)) :=
  derivedChoice (TopCat.of Y)
local instance generatorRightTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance generatorRightTestRetracts (X : TopCat.{0}) : (testObjects X).IsStableUnderRetracts := by
  dsimp [testObjects]
  infer_instance
local instance generatorRightRestrictionAdditive {X : TopCat.{0}} (V : Opens X) : (topologicalRestriction ℝ V).Additive where
  map_add := by intros; rfl
local instance generatorRightSourceRestrictionAdditive {X Y : TopCat.{0}} (q : X ⟶ Y) (V : Opens Y) :
    (sourcePreimageRestriction ℝ q V).Additive where
  map_add := by intros; rfl

/-- Finite compact-convex covers give a test constant on the covered space itself. -/
theorem constant_test_of_finite_convex_cover {n : ℕ} (C : Set (Fin n → ℝ))
    (hC : ∃ A : Finset (Set (Fin n → ℝ)),
      (∀ c ∈ A, Convex ℝ c ∧ IsCompact c) ∧ (⋃ c ∈ A, c) = C) :
    testObjects (TopCat.of C) (realConstantComplex (TopCat.of C)) := by
  have h := Submission.Obl.hs304_compact_source_germ_calculus.Poly.subsetConstant_mem_test_of_finite_convex_cover_on_subspace
      (Fin n → ℝ) C C Set.Subset.rfl hC
  have hp : (Subtype.val : C → Fin n → ℝ) ⁻¹' C = Set.univ := by
    ext x
    exact iff_true_intro x.property
  rw [hp] at h
  let J := DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C)) 0
  let e : Submission.Obl.hs304_compact_source_germ_calculus.Poly.subsetCoefficientComplex
      (TopCat.of C) Set.univ ≅ realConstantComplex (TopCat.of C) :=
    J.mapIso (Submission.Obl.hs304_semialgebraic_sphere_duality.subsetCoefficientSheafUnivIso
      (TopCat.of C)) ≪≫
      J.mapIso (Submission.Obl.hs304_compact_source_germ_calculus.Poly.realConstantLocallyConstantIso (TopCat.of C)).symm
  exact (testObjects (TopCat.of C)).prop_of_iso e h

/-- An actual homeomorphism transports constant-complex test membership. -/
theorem constant_test_of_homeomorph {X Y : TopCat.{0}} (e : X ≃ₜ Y)
    (hX : testObjects X (realConstantComplex X)) :
    testObjects Y (realConstantComplex Y) := by
  let f : X ⟶ Y := TopCat.ofHom ⟨e, e.continuous⟩
  haveI : IsIso (canonicalConstantPush f) :=
    canonicalConstantPush_isIso_of_iso (TopCat.isoOfHomeo e)
  exact (testObjects Y).prop_of_iso (asIso (canonicalConstantPush f)).symm
    (derivedPush_testObjects f _ hX)

/-- Closed-source restriction supplies a right cutoff of every literal generator. -/
theorem generator_rightCutoff (X : TestSpace) {n : ℕ}
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin n → ℝ)) (hK : K.faces.Finite)
    (f : C(↥K.space, X.top)) :
    rightCutoff X ((derivedPush (TopCat.ofHom f)).obj
      (realConstantComplex (TopCat.of ↥K.space))) := by
  haveI : T2Space X.top := testSpace_t2 X
  haveI : CompactSpace ↥K.space :=
    isCompact_iff_compactSpace.mp (polyhedron_isCompact n K hK)
  intro O L hL hLO
  let F : Set (Fin n → ℝ) := (Subtype.val : ↥K.space → Fin n → ℝ) '' (f ⁻¹' L)
  have hF : IsCompact F :=
    (hL.isClosed.preimage f.continuous).isCompact.image continuous_subtype_val
  have hFK : F ⊆ K.space := by rintro x ⟨y, hy, rfl⟩; exact y.property
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.mp (O.isOpen.preimage f.continuous)
  have hFV : F ⊆ V := by
    rintro x ⟨y, hy, rfl⟩
    change y ∈ (Subtype.val : ↥K.space → Fin n → ℝ) ⁻¹' V
    rw [hVeq]
    exact hLO hy
  obtain ⟨U₀, C₀, hU₀, hFU, hUC₀, hCV, hC₀, hCK, hcover, hboundary⟩ :=
    Submission.Obl.hs304_compact_source_germ_calculus.Poly.Cutoff.exists_finite_polyhedron_cutoff K hK F V hF hFK hV hFV
  let U : Set ↥K.space := Subtype.val ⁻¹' U₀
  let C : Set ↥K.space := Subtype.val ⁻¹' C₀
  have hU : IsOpen U := hU₀
  have hC : IsClosed C := hC₀.isClosed.preimage continuous_subtype_val
  have hUC : U ⊆ C := Set.preimage_mono hUC₀
  have hCO : C ⊆ f ⁻¹' (O : Set X.top) := by
    intro x hx
    have hxV : x ∈ (Subtype.val : ↥K.space → Fin n → ℝ) ⁻¹' V := hCV hx
    rw [hVeq] at hxV
    exact hxV
  let N : Opens X.top := ⟨(f '' Uᶜ)ᶜ,
    (f.continuous.isClosedMap _ hU.isClosed_compl).isOpen_compl⟩
  have hLN : L ⊆ N := by
    intro y hy
    change y ∉ f '' Uᶜ
    rintro ⟨x, hx, hxy⟩
    apply hx
    exact hFU ⟨x, by change f x ∈ L; rw [hxy]; exact hy, rfl⟩
  have hNC : f ⁻¹' (N : Set X.top) ⊆ C := by
    intro x hx
    apply hUC
    by_contra hxu
    exact hx ⟨x, hxu, rfl⟩
  let eC := Submission.Obl.hs304_compact_source_germ_calculus.Poly.nestedSubsetHomeomorph
    (TopCat.of (Fin n → ℝ)) K.space C₀ hCK
  have hconst : testObjects (TopCat.of C) (realConstantComplex (TopCat.of C)) :=
    constant_test_of_homeomorph eC.symm (constant_test_of_finite_convex_cover C₀ hcover)
  let c : TopCat.of C ⟶ TopCat.of ↥K.space := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let g : TopCat.of C ⟶ TopCat.of O := TopCat.ofHom
    ⟨fun x => ⟨f x.val, hCO x.property⟩, by fun_prop⟩
  let B := (derivedPush g).obj (realConstantComplex (TopCat.of C))
  have hB : testObjects (TopCat.of O) B := derivedPush_testObjects g _ hconst
  let E : (derivedPush (TopCat.ofHom f)).obj
      ((derivedPush c).obj (realConstantComplex (TopCat.of C))) ≅
      (derivedPush (openInclusion O)).obj B :=
    (derivedPushforwardCompIso ℝ c (TopCat.ofHom f)).symm.app _ ≪≫
      (derivedPushforwardCompIso ℝ g (openInclusion O)).app _
  let s := (derivedPush (TopCat.ofHom f)).map (closedConstantRestriction C hC)
  refine ⟨(derivedPush (openInclusion O)).obj B, ⟨B, hB, ⟨Iso.refl _⟩⟩,
    s ≫ E.hom, N, hLN, ?_⟩
  haveI : IsIso ((derivedPullback (R := ℝ) (openInclusion N)).map s) :=
    closedConstantRestriction_push_isIso_on (TopCat.ofHom f) C hC N hNC
  rw [Functor.map_comp]
  infer_instance

/-- The fixed generating family has right cutoffs, including zero and its isomorphic models. -/
theorem generators_rightCutoff (X : TestSpace) : generators X.top ≤ rightCutoff X := by
  rintro A (rfl | ⟨n, K, hK, f, ⟨e⟩⟩)
  · intro O L hL hLO
    exact ⟨0, (openImage X O).prop_zero, 𝟙 _, ⊤, Set.subset_univ _, by infer_instance⟩
  · exact (rightCutoff X).prop_of_iso e.symm (generator_rightCutoff X K hK f)

end
end Submission.Obl.hs304_open_support_witt_image
