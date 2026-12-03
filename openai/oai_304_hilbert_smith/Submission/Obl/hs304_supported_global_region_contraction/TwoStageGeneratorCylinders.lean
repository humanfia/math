-- Adapted from this LOT tree, o250 session x1221, commit dc79c2a434.
-- Source: Submission/Obl/hs304_translated_region_contraction/TwoStageGeneratorCylinders.lean. Existing attributions below are retained.
-- The face-cylinder assembly follows our attributed CenteredGeneratorCylinders.lean.
-- Adapted from this LOT tree, o242/x1074, Submission/Obl/hs304_translated_pole_localization_data/PoleGeneratorCylinders.lean.
-- Existing provenance follows; the contraction is now centered at an arbitrary unit vector.
-- Adapted from this LOT tree, o194 session x0978, commit 1a770f83.
-- Source: Submission/Obl/hs304_geometric_pole_rows/PoleGeneratorCylinders.lean.
import Submission.Obl.hs304_supported_global_region_contraction.TwoStageModels
import Submission.Obl.hs304_supported_global_region_contraction.CenteredGeneratorCylinders
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SemialgebraicCutoff
import Submission.Obl.hs304_semialgebraic_sphere_duality.FiniteClosedCover
import Submission.Obl.hs304_semialgebraic_sphere_duality.FiniteComplex

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_supported_global_region_contraction

open CategoryTheory CategoryTheory.Limits Set
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Obl.hs304_semialgebraic_sphere_duality
open Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels
open scoped ZeroObject

noncomputable section

local instance twoStageGeneratorDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance twoStageGeneratorSemiNonempty (n : ℕ) : (semialgebraicGenerators n).Nonempty :=
  ⟨0, Or.inl rfl⟩
local instance twoStageGeneratorSemiTriangulated (n : ℕ) : (semialgebraicObjects n).IsTriangulated := by
  dsimp [semialgebraicObjects]
  infer_instance
local instance twoStageGeneratorSemiIsoClosed (n : ℕ) :
    (semialgebraicObjects n).IsClosedUnderIsomorphisms := by
  dsimp [semialgebraicObjects]
  infer_instance
local instance twoStageGeneratorPushAdditive {X Y : TopCat.{0}} (q : X ⟶ Y) :
    (derivedPush q).Additive := by dsimp [derivedPush]; infer_instance
local instance twoStageGeneratorPushShift {X Y : TopCat.{0}} (q : X ⟶ Y) :
    (derivedPush q).CommShift ℤ := by dsimp [derivedPush]; infer_instance
local instance twoStageGeneratorPushTriangulated {X Y : TopCat.{0}} (q : X ⟶ Y) :
    (derivedPush q).IsTriangulated := by dsimp [derivedPush]; infer_instance

variable {n : ℕ} (W : TopologicalSpace.Opens (TestSpace.sphere n).top)
  (c p : (TestSpace.sphere n).top) (hW : (W : Set _) ⊆ centerChart n c)
  (hp : p ∈ centerChart n c)
  (H : C(unitInterval × (TestSpace.sphere n).top, (TestSpace.sphere n).top))
  (hH : TwoStageOn W c p H)

include hW hp hH

/-- The closed coefficient piece of a pole cylinder has semialgebraic
direct image, with exactly its literal support in the cylinder. -/
theorem semialgebraic_supported_twoStageCell_cylinder {m : ℕ}
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin m → ℝ))
    (g : C(↥K.space, W))
    (hg : PolynomialSet (Fin m ⊕ Fin (n + 1))
      (coordinateGraph K.space (fun x i => (g x).val.val i)))
    (s : Set (Fin m → ℝ)) (hsk : s ⊆ K.space)
    (hs : HasFiniteHalfspaces s) (hk : IsCompact s) :
    semialgebraicObjects n ((derivedPush (TopCat.ofHom (regionCylinderAlong H g))).obj
      (subsetCoefficientComplex (TopCat.of (unitInterval × ↥K.space)) (prismSourceSubset K s))) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · have hzero : prismSourceSubset K ∅ = ∅ := rfl
    rw [hzero]
    exact (semialgebraicObjects n).prop_of_isZero
      ((derivedPush (TopCat.ofHom (regionCylinderAlong H g))).map_isZero
        (subsetCoefficientComplex_empty_isZero _))
  · let i : C(s, ↥K.space) := ⟨fun y => ⟨y.val, hsk y.property⟩,
        continuous_subtype_val.subtype_mk _⟩
    let gs : C(s, W) := g.comp i
    have hsp := polynomialSet_of_finiteHalfspaces s hs
    have hgs : PolynomialSet (Fin m ⊕ Fin (n + 1))
        (coordinateGraph s (fun x k => (gs x).val.val k)) :=
      polynomialSet_coordinateGraph_restrict K.space s (fun x k => (g x).val.val k)
        hsk hsp hg
    obtain ⟨N, L, hL, e, he⟩ := finite_twoStage_model W c p hW hp H hH s hs hsp hk hne gs hgs
    exact Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.semialgebraic_push_subset_of_model
      (X := TopCat.of (unitInterval × ↥K.space)) (prismSourceSubset K s) L hL
      (e.trans (prismSourceSubsetHomeomorph K s hsk)) (regionCylinderAlong H g) he

-- The closed-cover induction follows the same-tree source-cell assembly in
-- o194/x0692/6673ca8 SemialgebraicSource/SourceModels/SemialgebraicCellUnions.lean,
-- adapted there from o173/x0756/db2b3e7 and o165/x0610/7f573f3.
/-- Finite closed unions of the actual supported cylinder pieces remain
semialgebraic after the given cylinder direct image. -/
theorem semialgebraic_supported_twoStageCell_union {m : ℕ} {ι : Type*}
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin m → ℝ))
    (g : C(↥K.space, W))
    (hg : PolynomialSet (Fin m ⊕ Fin (n + 1))
      (coordinateGraph K.space (fun x i => (g x).val.val i)))
    (a : Finset ι) (C : ι → Set (Fin m → ℝ))
    (hC : ∀ i ∈ a, IsCompact (C i) ∧ HasFiniteHalfspaces (C i))
    (hCK : (⋃ i ∈ a, C i) ⊆ K.space) :
    semialgebraicObjects n ((derivedPush (TopCat.ofHom (regionCylinderAlong H g))).obj
      (subsetCoefficientComplex (TopCat.of (unitInterval × ↥K.space))
        (prismSourceSubset K (⋃ i ∈ a, C i)))) := by
  let X := TopCat.of (unitInterval × ↥K.space)
  let F := derivedPush (TopCat.ofHom (regionCylinderAlong H g))
  let P : ObjectProperty (Ambient X) := (semialgebraicObjects n).inverseImage F
  have : P.IsTriangulated := by dsimp [P, F]; infer_instance
  have : P.IsClosedUnderIsomorphisms := by dsimp [P]; infer_instance
  let Q : Set (Fin m → ℝ) → Prop := fun B => B ⊆ K.space →
    P (subsetCoefficientComplex X (prismSourceSubset K B))
  let D : Set (Set (Fin m → ℝ)) := {B | IsCompact B ∧ HasFiniteHalfspaces B}
  apply finite_union_of_intersection_closed Q D (fun B hB => hB.1.isClosed)
    ?_ ?_ ?_ ?_ a C hC hCK
  · intro B hB E hE
    exact ⟨hB.1.inter_right hE.1.isClosed, hB.2.inter hE.2⟩
  · intro B hB hBK
    exact semialgebraic_supported_twoStageCell_cylinder W c p hW hp H hH K g hg B hBK hB.2 hB.1
  · intro hzero
    exact semialgebraic_supported_twoStageCell_cylinder W c p hW hp H hH K g hg ∅ hzero
      hasFiniteHalfspaces_empty isCompact_empty
  · intro B E hB hE hPB hPE hPBE hBEK
    have hBK : B ⊆ K.space := Set.subset_union_left.trans hBEK
    have hEK : E ⊆ K.space := Set.subset_union_right.trans hBEK
    simpa only [prismSourceSubset, Set.preimage_union, Set.preimage_inter] using
      subsetCoefficientComplex_union X P (prismSourceSubset K B) (prismSourceSubset K E)
        (hB.preimage (continuous_subtype_val.comp continuous_snd))
        (hE.preimage (continuous_subtype_val.comp continuous_snd))
        (hPB hBK) (hPE hEK) (hPBE (Set.inter_subset_left.trans hBK))

/-- The actual cylinder of EVERY finite-polyhedron polynomial-graph
generator inside a pole chart has semialgebraic constant direct image.
The empty source and all lower-dimensional faces are included. -/
theorem semialgebraic_twoStageGenerator_cylinder {m : ℕ}
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin m → ℝ)) (hK : K.faces.Finite)
    (g : C(↥K.space, W))
    (hg : PolynomialSet (Fin m ⊕ Fin (n + 1))
      (coordinateGraph K.space (fun x i => (g x).val.val i))) :
    semialgebraicObjects n ((derivedPush (TopCat.ofHom (regionCylinderAlong H g))).obj
      (realConstantComplex (TopCat.of (unitInterval × ↥K.space)))) := by
  classical
  let C : Finset (Fin m → ℝ) → Set (Fin m → ℝ) := fun s => convexHull ℝ (s : Set (Fin m → ℝ))
  have hC : ∀ s ∈ hK.toFinset, IsCompact (C s) ∧ HasFiniteHalfspaces (C s) := by
    intro s hs
    exact ⟨s.finite_toSet.isCompact_convexHull ℝ,
      simplex_hasFiniteHalfspaces s (K.indep (hK.mem_toFinset.mp hs))⟩
  have hcover : (⋃ s ∈ hK.toFinset, C s) = K.space := by
    ext x
    rw [_root_.Geometry.SimplicialComplex.mem_space_iff]
    simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨s, hs, hx⟩ => ⟨s, hK.mem_toFinset.mp hs, hx⟩,
      fun ⟨s, hs, hx⟩ => ⟨s, hK.mem_toFinset.mpr hs, hx⟩⟩
  have h := semialgebraic_supported_twoStageCell_union W c p hW hp H hH K g hg hK.toFinset C hC
    (by rw [hcover])
  rw [hcover] at h
  have hfull : prismSourceSubset K K.space = univ := by
    ext x
    exact iff_true_intro x.2.property
  rw [hfull] at h
  let X := TopCat.of (unitInterval × ↥K.space)
  exact (semialgebraicObjects n).prop_of_iso
    ((derivedPush (TopCat.ofHom (regionCylinderAlong H g))).mapIso
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).mapIso
        (subsetCoefficientSheafUnivIso X ≪≫ (realConstantLCIso X).symm))) h

end

end Submission.Obl.hs304_supported_global_region_contraction
