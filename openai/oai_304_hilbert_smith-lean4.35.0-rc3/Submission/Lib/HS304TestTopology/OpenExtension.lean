-- Adapted from: here:o028
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.PEmpty
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-!
# Exact extension by zero for open embeddings

The left adjoint to the actual naive open restriction is sheafification of
the left Kan extension along the open-image functor. Its section indexing
categories are either empty or have a terminal object. Module colimits over
both shapes are exact. This proves exactness of extension by zero and
preservation of injectives by open restriction.
-/

namespace Submission.Lib.HS304TestTopology

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite Set

noncomputable section

/-- Every section-index category of open extension by zero has exact
module colimits: it is either empty or has a terminal object. -/
theorem openImage_exactColimits (R : Type) [Ring R] {X Y : TopCat.{0}}
    (i : X ⟶ Y) (hi : IsOpenEmbedding i) (O : (Opens Y)ᵒᵖ) :
    HasExactColimitsOfShape (CostructuredArrow hi.functor.op O) (ModuleCat.{0} R) := by
  letI : Mono i := (TopCat.mono_iff_injective i).mpr hi.injective
  by_cases h : Nonempty (CostructuredArrow hi.functor.op O)
  · obtain ⟨a⟩ := h
    let P : Opens X := (Opens.map i).obj O.unop
    have he : hi.functor.obj P = O.unop := by
      ext y
      change (∃ x : X, i x ∈ O.unop ∧ i x = y) ↔ y ∈ O.unop
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        obtain ⟨x, hx, hxy⟩ := a.hom.unop.le hy
        exact ⟨x, by rw [hxy]; exact hy, hxy⟩
    letI : IsFiltered (CostructuredArrow hi.functor.op (hi.functor.op.obj (op P))) :=
      IsFiltered.of_isTerminal _
        (CostructuredArrow.mkIdTerminal (S := hi.functor.op) (Y := op P))
    let e : hi.functor.op.obj (op P) ≅ O := eqToIso (congrArg op he)
    letI : IsFiltered (CostructuredArrow hi.functor.op O) :=
      IsFiltered.of_equivalence (CostructuredArrow.mapIso e)
    infer_instance
  · letI : IsEmpty (CostructuredArrow hi.functor.op O) := not_nonempty_iff.mp h
    letI : HasFiniteBiproducts (ModuleCat.{0} R) := Abelian.hasFiniteBiproducts
    exact HasExactColimitsOfShape.of_domain_equivalence (ModuleCat.{0} R)
      (equivalenceOfIsEmpty (Discrete PEmpty.{1}) (CostructuredArrow hi.functor.op O))

/-- The actual presheaf extension by zero preserves finite limits. -/
theorem openImageLan_preservesFiniteLimits (R : Type) [Ring R] {X Y : TopCat.{0}}
    (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    PreservesFiniteLimits (hi.functor.op.lan :
      ((Opens X)ᵒᵖ ⥤ ModuleCat.{0} R) ⥤ ((Opens Y)ᵒᵖ ⥤ ModuleCat.{0} R)) := by
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0}
  intro J _ _
  apply preservesLimitsOfShape_of_evaluation
    (hi.functor.op.lan : ((Opens X)ᵒᵖ ⥤ ModuleCat.{0} R) ⥤
      ((Opens Y)ᵒᵖ ⥤ ModuleCat.{0} R)) J
  intro O
  letI := openImage_exactColimits R i hi O
  exact preservesLimitsOfShape_of_natIso
    (lanEvaluationIsoColim (ModuleCat.{0} R) hi.functor.op O).symm

/-- Ordinary module-sheaf extension by zero, with its actual Kan-extension
and sheafification construction. -/
def openExtensionByZero (R : Type) [Ring R] {X Y : TopCat.{0}}
    (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    CategoryTheory.Sheaf (Opens.grothendieckTopology X) (ModuleCat.{0} R) ⥤
      CategoryTheory.Sheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} R) :=
  Functor.sheafPullbackConstruction.sheafPullback hi.functor (ModuleCat.{0} R)
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)

/-- Extension by zero is left adjoint to the actual sectionwise open
restriction, rather than to an unrelated comparison functor. -/
def openExtensionRestrictionAdjunction (R : Type) [Ring R] {X Y : TopCat.{0}}
    (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    openExtensionByZero R i hi ⊣ hi.sheafPullback (ModuleCat.{0} R) := by
  letI := hi.functor_isContinuous
  exact Functor.sheafPullbackConstruction.sheafAdjunctionContinuous hi.functor
    (ModuleCat.{0} R) (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)

local instance openExtensionByZero_leftAdjoint (R : Type) [Ring R] {X Y : TopCat.{0}}
    (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    (openExtensionByZero R i hi).IsLeftAdjoint :=
  (openExtensionRestrictionAdjunction R i hi).isLeftAdjoint

theorem openExtensionByZero_preservesFiniteLimits (R : Type) [Ring R] {X Y : TopCat.{0}}
    (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    PreservesFiniteLimits (openExtensionByZero R i hi) := by
  letI := openImageLan_preservesFiniteLimits R i hi
  dsimp [openExtensionByZero, Functor.sheafPullbackConstruction.sheafPullback]
  infer_instance

/-- Ordinary module-sheaf extension by zero is exact. -/
theorem openExtensionByZero_exact (R : Type) [Ring R] {X Y : TopCat.{0}}
    (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    (openExtensionByZero R i hi).PreservesHomology := by
  letI := (openExtensionRestrictionAdjunction R i hi).isLeftAdjoint
  letI := openExtensionByZero_preservesFiniteLimits R i hi
  letI : (openExtensionByZero R i hi).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- Actual open restriction takes injective module sheaves to injective
module sheaves. This is the input for derived open base change. -/
theorem openRestriction_preservesInjectiveObjects (R : Type) [Ring R] {X Y : TopCat.{0}}
    (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    (hi.sheafPullback (ModuleCat.{0} R)).PreservesInjectiveObjects := by
  letI := openExtensionByZero_preservesFiniteLimits R i hi
  letI : PreservesLimitsOfShape WalkingCospan (openExtensionByZero R i hi) :=
    (openExtensionByZero_preservesFiniteLimits R i hi).preservesFiniteLimits WalkingCospan
  letI : (openExtensionByZero R i hi).PreservesMonomorphisms :=
    CategoryTheory.preservesMonomorphisms_of_preservesLimitsOfShape _
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (F := openExtensionByZero R i hi) (openExtensionRestrictionAdjunction R i hi)

local instance openModuleRestriction_additive (R : Type) [Ring R] {X Y : TopCat.{0}}
    (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    (hi.sheafPullback (ModuleCat.{0} R)).Additive where
  map_add := by intros; rfl

/-- Actual open restriction is exact. The two adjunctions preserve its
finite limits and colimits. -/
theorem openRestriction_exact (R : Type) [Ring R] {X Y : TopCat.{0}}
    (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    (hi.sheafPullback (ModuleCat.{0} R)).PreservesHomology := by
  letI := (openExtensionRestrictionAdjunction R i hi).isRightAdjoint
  letI : PreservesLimitsOfSize.{0, 0} (hi.sheafPullback (ModuleCat.{0} R)) :=
    (openExtensionRestrictionAdjunction R i hi).rightAdjoint_preservesLimits
  letI := ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} R) i).ofNatIsoLeft
    (hi.sheafPullbackIso (ModuleCat.{0} R))).isLeftAdjoint
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

end

end Submission.Lib.HS304TestTopology
