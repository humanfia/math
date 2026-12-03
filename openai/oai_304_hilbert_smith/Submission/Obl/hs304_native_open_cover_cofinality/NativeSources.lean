import Submission.Obl.hs304_native_open_cover_cofinality.CutoffSystems
import Submission.Obl.hs304_native_cover_cofinality.ActualSemialgebraicCofinality
import Submission.Lib.HS304PoleRowInputs

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_native_open_cover_cofinality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304PoleRowInputs
open Submission.Obl.hs304_compact_source_germ_calculus
open Submission.Obl.hs304_compact_source_germ_calculus.Poly
open Submission.Obl.hs304_native_cover_cofinality
open Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource
open Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels
open scoped ZeroObject

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance {X Y : TopCat.{0}} (q : X ⟶ Y) : (derivedPush q).CommShift ℤ := by
  dsimp [derivedPush]; infer_instance
local instance {X Y : TopCat.{0}} (q : X ⟶ Y) : (derivedPush q).IsTriangulated := by
  dsimp [derivedPush]; infer_instance
local instance (d : ℕ) (s : Bool) : (sphereObjects d s).IsTriangulated := by
  cases s
  · exact testObjects_triangulated _
  · exact semiCoverTriangulated d
local instance (d : ℕ) (s : Bool) : (sphereObjects d s).IsClosedUnderIsomorphisms := by
  cases s
  · dsimp [sphereObjects, testObjects]; infer_instance
  · exact semiCoverIso d
local instance (d : ℕ) : T2Space (TestSpace.sphere d).top :=
  Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 _

/-- The graph condition is imposed only in the semialgebraic category. -/
def nativeGraph {N : ℕ} (d : ℕ) (s : Bool)
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (f : C(↥K.space, (TestSpace.sphere d).top)) : Prop :=
  s = true → PolynomialSet (Fin N ⊕ Fin (d + 1)) (sphereGraph K f)

def nativeGenerators (d : ℕ) (s : Bool) :
    ObjectProperty (Ambient (TestSpace.sphere d).top) :=
  if s then semialgebraicGenerators d else generators (TestSpace.sphere d).top

theorem nativeGenerators_envelope (d : ℕ) (s : Bool) :
    (nativeGenerators d s).triangEnvelope = sphereObjects d s := by
  cases s <;> rfl

theorem native_generator_mem {N : ℕ} (d : ℕ) (s : Bool)
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (hK : K.faces.Finite)
    (f : C(↥K.space, (TestSpace.sphere d).top)) (hf : nativeGraph d s K f) :
    sphereObjects d s ((derivedPush (TopCat.ofHom f)).obj
      (realConstantComplex (TopCat.of ↥K.space))) := by
  cases s
  · exact (generators _).le_triangEnvelope _ (Or.inr ⟨N, K, hK, f, ⟨Iso.refl _⟩⟩)
  · exact (semialgebraicGenerators d).le_triangEnvelope _
      (Or.inr ⟨N, K, hK, f, hf rfl, ⟨Iso.refl _⟩⟩)

/-- Retain the actual model isomorphism, rather than just its native membership. -/
def sourceModelPushIso {N d : ℕ} {X : TopCat.{0}} [T2Space X]
    (A : Set X) (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (hK : K.faces.Finite) (e : ↥K.space ≃ₜ A)
    (f : C(X, (TestSpace.sphere d).top)) :
    (derivedPush (TopCat.ofHom (f.comp (polyhedronSubsetInclusion (K := K) A e)))).obj
        (realConstantComplex (TopCat.of ↥K.space)) ≅
      (derivedPush (TopCat.ofHom f)).obj (subsetCoefficientComplex X A) := by
  let Y := TopCat.of ↥K.space
  let i := polyhedronSubsetInclusion (K := K) A e
  letI : CompactSpace Y := isCompact_iff_compactSpace.mp
    (Submission.Lib.HS304CompactSourceFunctors.polyhedron_isCompact N K hK)
  have hi : IsClosedMap (TopCat.ofHom i) := i.continuous.isClosedMap
  have hinj : Function.Injective (TopCat.ofHom i) := by
    intro x y hxy
    exact e.injective (Subtype.ext hxy)
  let a : (derivedPush (TopCat.ofHom i)).obj (realConstantComplex Y) ≅
      subsetCoefficientComplex X A :=
    closedConstantDerivedIso (TopCat.ofHom i) hi hinj ≪≫
      (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).mapIso
        (Submission.Obl.hs304_semialgebraic_sphere_duality.locallyConstantPushIsoOfHomeomorph e (TopCat.ofHom i)
          (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) (fun _ => rfl))
  exact ((Submission.Lib.HS304DerivedSheaves.derivedPushforwardCompIso (R := ℝ)
    (TopCat.ofHom i) (TopCat.ofHom f)).app _) ≪≫ (derivedPush (TopCat.ofHom f)).mapIso a

/-- An arbitrary thick property of native generators with image in W also
contains the actual pushed constant on each compact halfspace cell over W. -/
theorem cell_constant_of_generators (d : ℕ) (s : Bool)
    (P : ObjectProperty (Ambient (TestSpace.sphere d).top))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (W : Set (TestSpace.sphere d).top)
    (hgen : ∀ (N : ℕ) (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
      (hK : K.faces.Finite) (f : C(↥K.space, (TestSpace.sphere d).top)),
      nativeGraph d s K f → (∀ x, f x ∈ W) →
      P ((derivedPush (TopCat.ofHom f)).obj (realConstantComplex (TopCat.of ↥K.space))))
    {N : ℕ} (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (T : Set (Fin N → ℝ)) (hTK : T ⊆ K.space)
    (hTpoly : HasFiniteHalfspaces T) (hTk : IsCompact T)
    (f : C(↥K.space, (TestSpace.sphere d).top)) (hf : nativeGraph d s K f)
    (hTW : ∀ x : ↥K.space, x.val ∈ T → f x ∈ W) :
    P ((derivedPush (TopCat.ofHom f)).obj
      (subsetCoefficientComplex (TopCat.of ↥K.space) (Subtype.val ⁻¹' T))) := by
  rcases Set.eq_empty_or_nonempty T with rfl | hTne
  · have : (derivedPush (TopCat.ofHom f)).Additive := by dsimp [derivedPush]; infer_instance
    exact P.prop_of_isZero ((derivedPush (TopCat.ofHom f)).map_isZero
      (subsetCoefficientComplex_empty_isZero (TopCat.of ↥K.space)))
  · obtain ⟨ι, hι, a, c, hT⟩ := hTpoly
    letI : Fintype ι := hι
    obtain ⟨M, L, hL, h, u, hu, hpoly⟩ := finite_halfspace_model T a c hT hTk hTne
    let S : Set (TopCat.of ↥K.space) := Subtype.val ⁻¹' T
    let e : ↥L.space ≃ₜ S :=
      h.trans (nestedSubsetHomeomorph (TopCat.of (Fin N → ℝ)) K.space T hTK).symm
    let i := polyhedronSubsetInclusion (K := L) S e
    have hg : nativeGraph d s L (f.comp i) := by
      intro hs
      exact polynomialSet_sphereGraph_parametrize L K hL i u hu hpoly f (hf hs)
    have hW : ∀ x, (f.comp i) x ∈ W := fun x => hTW (i x) (e x).property
    exact P.prop_of_iso (sourceModelPushIso S L hL e f) (hgen M L hL (f.comp i) hg hW)

/-- The same property extends across finite closed covers of source cells. -/
theorem cell_cover_of_generators (d : ℕ) (s : Bool)
    (P : ObjectProperty (Ambient (TestSpace.sphere d).top))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (W : Set (TestSpace.sphere d).top)
    (hgen : ∀ (N : ℕ) (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
      (hK : K.faces.Finite) (f : C(↥K.space, (TestSpace.sphere d).top)),
      nativeGraph d s K f → (∀ x, f x ∈ W) →
      P ((derivedPush (TopCat.ofHom f)).obj (realConstantComplex (TopCat.of ↥K.space))))
    {N : ℕ} (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (C : Set (Fin N → ℝ)) (hCK : C ⊆ K.space) (hC : FiniteCompactHalfspaceCover C)
    (f : C(↥K.space, (TestSpace.sphere d).top)) (hf : nativeGraph d s K f)
    (hCW : ∀ x : ↥K.space, x.val ∈ C → f x ∈ W) :
    P ((derivedPush (TopCat.ofHom f)).obj
      (subsetCoefficientComplex (TopCat.of ↥K.space) (Subtype.val ⁻¹' C))) := by
  obtain ⟨A, hA, rfl⟩ := hC
  let X := TopCat.of ↥K.space
  let Q := P.inverseImage (derivedPush (TopCat.ofHom f))
  let F : Set (Fin N → ℝ) → Prop := fun B => B ⊆ K.space →
    (∀ x : ↥K.space, x.val ∈ B → f x ∈ W) →
      Q (subsetCoefficientComplex X (Subtype.val ⁻¹' B))
  let cells : Set (Set (Fin N → ℝ)) := {B | IsCompact B ∧ HasFiniteHalfspaces B}
  apply Submission.Obl.hs304_semialgebraic_sphere_duality.finite_union_of_intersection_closed F cells (fun B hB => hB.1.isClosed)
    ?_ ?_ ?_ ?_ A id hA hCK hCW
  · intro B hB D hD
    exact ⟨hB.1.inter_right hD.1.isClosed, hB.2.inter hD.2⟩
  · intro B hB hBK hBW
    exact cell_constant_of_generators d s P W hgen K B hBK hB.2 hB.1 f hf hBW
  · intro hzero _
    exact Q.prop_of_isZero (subsetCoefficientComplex_empty_isZero X)
  · intro B D hB hD hPB hPD hPBD hBDK hBDW
    have hBK : B ⊆ K.space := Set.subset_union_left.trans hBDK
    have hDK : D ⊆ K.space := Set.subset_union_right.trans hBDK
    simpa only [Set.preimage_union, Set.preimage_inter] using
      subsetCoefficientComplex_union X Q (Subtype.val ⁻¹' B) (Subtype.val ⁻¹' D)
        (hB.preimage continuous_subtype_val) (hD.preimage continuous_subtype_val)
        (hPB hBK (fun x hx => hBDW x (Or.inl hx)))
        (hPD hDK (fun x hx => hBDW x (Or.inr hx)))
        (hPBD (Set.inter_subset_left.trans hBK) (fun x hx => hBDW x (Or.inl hx.1)))

/-- The cutoff kernel belongs to any thick property containing its two
closed coefficient pieces after direct image. -/
theorem pushed_kernel_of_closed_pieces {X Y : TopCat.{0}}
    (P : ObjectProperty (Ambient Y)) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (f : X ⟶ Y) (C U : Set X) (hB : IsClosed (C \ U))
    (hC : P ((derivedPush f).obj (subsetCoefficientComplex X C)))
    (hboundary : P ((derivedPush f).obj (subsetCoefficientComplex X (C \ U)))) :
    P ((derivedPush f).obj (cutoffCoefficientComplex X C U)) := by
  let r := subsetCoefficientRestriction ℝ X C (C \ U) Set.sdiff_subset
  haveI : Epi r := subsetCoefficientRestriction_epi ℝ X C (C \ U) Set.sdiff_subset hB
  have hS : (ShortComplex.kernelSequence r).ShortExact :=
    { exact := ShortComplex.kernelSequence_exact r
      mono_f := by change Mono (kernel.ι r); infer_instance
      epi_g := by change Epi r; infer_instance }
  exact Submission.Obl.hs304_semialgebraic_sphere_duality.triangulated_property_of_shortExact (P.inverseImage (derivedPush f)) hS hC hboundary

end
end Submission.Obl.hs304_native_open_cover_cofinality
