-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/RelativeConstant.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.RelativeAcyclic
import Submission.Obl.hs304_verdier_core_stability.VanishingSheaf
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.CutoffRestriction

/-! Ordinary relative constant cohomology, using the accepted vanishing sheaf. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters
open Submission.Obl.hs304_verdier_core_stability
open scoped Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

noncomputable section

variable {X : TopCat.{0}}

/-- The coefficient-one map identifies ambient locally constant functions
with the direct-image constant sheaf of the whole subspace. -/
def ambientToUnivIso (X : TopCat.{0}) : locallyConstantModuleSheaf ℝ X ≅ L (Set.univ : Set X) := by
  let a : locallyConstantModuleSheaf ℝ X ⟶ L (Set.univ : Set X) :=
    Submission.Obl.hs304_compact_source_germ_calculus.Poly.ambientCoefficientRestriction ℝ X Set.univ
  letI (V : (Opens X)ᵒᵖ) : IsIso (a.hom.app V) :=
    Submission.Obl.hs304_compact_source_germ_calculus.Poly.ambientCoefficientRestriction_app_isIso
      X Set.univ V.unop (Set.subset_univ _)
  letI : IsIso a.hom := NatIso.isIso_of_isIso_app _
  letI : IsIso ((TopCat.Sheaf.forget (ModuleCat.{0} ℝ) X).map a) :=
    show IsIso a.hom from inferInstance
  letI : IsIso a := isIso_of_fully_faithful (TopCat.Sheaf.forget (ModuleCat.{0} ℝ) X) a
  exact asIso a

/-- The identification preserves the literal restriction of coefficient functions. -/
theorem ambientToUnivIso_comp_closedRestriction {Z : Set X} (hZ : IsClosed Z) :
    (ambientToUnivIso X).hom ≫ res (Set.subset_univ Z) = closedRestriction hZ := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  apply LocallyConstant.ext
  intro z
  rfl

variable [CompactSpace X] [T2Space X]

/-- Canonical degree-zero restriction is an isomorphism for a nonempty
preconnected closed subset in a preconnected ambient space. -/
theorem closedRestriction_H0_bijective {Z : Set X} (hZ : IsClosed Z)
    (hX : _root_.IsPreconnected (Set.univ : Set X)) (hcZ : _root_.IsPreconnected Z) (z : Z) :
    Function.Bijective ((H 0 X).map (closedRestriction hZ)) := by
  rw [← ambientToUnivIso_comp_closedRestriction hZ, Functor.map_comp]
  exact (H0_res_bijective_preconnected (Set.subset_univ Z) hX hcZ z).comp
    (ConcreteCategory.bijective_of_isIso ((H 0 X).map (ambientToUnivIso X).hom))

/-- If the compact ambient space and its nonempty closed complement have
acyclic constant cohomology, the actual relative vanishing sheaf is acyclic. -/
theorem vanishingSheaf_cohomology_isZero {Z : Set X} (hZ : IsClosed Z)
    (hX : _root_.IsPreconnected (Set.univ : Set X)) (hcZ : _root_.IsPreconnected Z) (z : Z)
    (hXacy : ∀ q : ℤ, 0 < q →
      IsZero ((H q X).obj (locallyConstantModuleSheaf ℝ X)))
    (hZacy : ∀ q : ℤ, 0 < q → IsZero ((H q X).obj (L Z))) (q : ℤ) :
    IsZero ((H q X).obj (vanishingSheaf Z)) :=
  H_acyclic_of_shortExact (vanishingShortComplex_shortExact hZ)
    (closedRestriction_H0_bijective hZ hX hcZ z) hXacy hZacy q

/-- A global locally constant function on a preconnected ambient space
vanishing on a nonempty subset is zero. This is the actual derived H0 statement. -/
theorem vanishingSheaf_H0_isZero {Z : Set X}
    (hX : _root_.IsPreconnected (Set.univ : Set X)) (z : Z) :
    IsZero ((H 0 X).obj (vanishingSheaf Z)) := by
  letI : PreconnectedSpace (⊤ : Opens X) :=
    isPreconnected_iff_preconnectedSpace.mp hX
  letI : Subsingleton ((vanishingSheaf Z).obj.obj (op ⊤)) := by
    change Subsingleton (vanishingSubmodule Z ⊤)
    apply _root_.subsingleton_of_forall_eq 0
    intro s
    apply Subtype.ext
    apply LocallyConstant.ext
    intro w
    exact (s.val.isLocallyConstant.apply_eq_of_preconnectedSpace w ⟨z.val, trivial⟩).trans
      (s.property ⟨z.val, trivial⟩ z.property)
  rw [ModuleCat.isZero_iff_subsingleton]
  exact (H0GlobalSectionLinearEquiv (vanishingSheaf Z)).symm.injective.subsingleton

/-- A connected nonempty closed complement and ambient H1-acyclicity
force relative H1 to vanish, with no higher acyclicity assumption on the complement. -/
theorem vanishingSheaf_H1_isZero {Z : Set X} (hZ : IsClosed Z)
    (hX : _root_.IsPreconnected (Set.univ : Set X)) (hcZ : _root_.IsPreconnected Z) (z : Z)
    (hX1 : IsZero ((H 1 X).obj (locallyConstantModuleSheaf ℝ X))) :
    IsZero ((H 1 X).obj (vanishingSheaf Z)) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  apply _root_.subsingleton_of_forall_eq 0
  intro v
  have hS := vanishingShortComplex_shortExact hZ
  obtain ⟨x, rfl⟩ := H_exact₁ hS 0 1 (by norm_num) v
    ((ModuleCat.isZero_iff_subsingleton.mp hX1).elim _ _)
  obtain ⟨y, rfl⟩ := (closedRestriction_H0_bijective hZ hX hcZ z).surjective x
  exact H_comp_δ hS 0 1 (by norm_num) y

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
