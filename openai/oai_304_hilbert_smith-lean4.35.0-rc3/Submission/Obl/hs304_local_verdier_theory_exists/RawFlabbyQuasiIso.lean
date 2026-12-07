-- Adapted from this LOT tree, o164, session x0609, commit
-- d26ea03f58e5c0d6100ef0096b3420323e028436,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/{FlabbyComplex,Unbounded}.lean.
-- The finite-dimensional acyclicity premise is discharged by the actual
-- compact-section theorem carried here from o180/x0660.
import Submission.Obl.hs304_local_verdier_theory_exists.RawDualBound
import Submission.Obl.hs304_local_verdier_theory_exists.OrdinarySectionAcyclicity
import Mathlib.Algebra.Homology.Functor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304Transgression.FieldCohomology
open CompactSectionModels

noncomputable section

section General

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- The actual degree-reversing opposite-cochain equivalence preserves
quasi-isomorphisms in every degree. -/
theorem cochainOpposite_quasiIso {L M : CochainComplex C ℤ} (f : L ⟶ M) [QuasiIso f] :
    QuasiIso ((CochainComplex.opEquivalence C).functor.map f.op) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)]
  have h := (quasiIsoAt_iff' f (-(n + 1)) (-n) (-(n - 1))
    (by simp; omega) (by simp; omega)).mp (inferInstance : QuasiIsoAt f (-n))
  exact (ShortComplex.quasiIso_opMap_iff _).mpr h

theorem contravariantComplexFunctor_quasiIso (F : Cᵒᵖ ⥤ D) [F.Additive]
    [F.PreservesHomology] {L M : CochainComplex C ℤ} (f : L ⟶ M) [QuasiIso f] :
    QuasiIso ((contravariantComplexFunctor F).map f.op) := by
  letI := cochainOpposite_quasiIso f
  change QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map
    ((CochainComplex.opEquivalence C).functor.map f.op))
  infer_instance

end General

variable {X : TopCat.{0}} [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

local instance rawQuasiFieldAdditive : (vectorDualFunctor ℝ).Additive where
  map_add := by
    intro A B f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    change (f + g).unop.hom.dualMap φ =
      f.unop.hom.dualMap φ + g.unop.hom.dualMap φ
    apply LinearMap.ext
    intro x
    exact φ.map_add _ _

local instance rawQuasiFieldPreservesHomology : (vectorDualFunctor ℝ).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _
    (fun S hS => (vectorDual_exact_iff ℝ S.unop).mpr hS.unop)

local instance rawQuasiSectionsAdditive (U : Opens X) :
    (compactSectionsFunctor (R := ℝ) U).Additive := compactSectionsFunctor_additive U

local instance rawQuasiPresheafAdditive :
    (compactDualPresheafFunctor (K := ℝ) (X := X)).Additive := compactDualPresheafFunctor_additive

local instance rawQuasiFunctorAdditive :
    (rawCompactDualFunctor (K := ℝ) (X := X)).Additive := rawCompactDualFunctor_additive

/-- Actual compact sections preserve quasi-isomorphisms of arbitrary
flabby complexes; the complexes may be unbounded in both directions. -/
theorem compactSections_map_quasiIso
    (N : ℕ) (φ : X → (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    {L M : CochainComplex (RealSheaf X) ℤ} (f : L ⟶ M) [QuasiIso f]
    (hL : ∀ n : ℤ, (L.X n).IsFlasque) (hM : ∀ n : ℤ, (M.X n).IsFlasque)
    (U : Opens X) :
    QuasiIso (((compactSectionsFunctor U).mapHomologicalComplex (.up ℤ)).map f) := by
  have hfl := Submission.Lib.HS304SheafCharacters.mappingCone_terms_property
    TopCat.Sheaf.IsFlasque
    (fun e h => by
      letI := h
      exact Submission.Obl.hs304_compact_source_bounded.moduleSheaf_isFlasque_of_retract
        ⟨e.inv, e.hom, e.inv_hom_id⟩)
    (fun A B hA hB => by
      letI := hA
      letI := hB
      exact ordinary_flabby_biprod A B) f hL hM
  have hc := compactSections_map_acyclic N φ hφ hinj (CochainComplex.mappingCone f) hfl
    ((Submission.Lib.HS304SheafCharacters.quasiIso_iff_mappingCone_acyclic f).mp inferInstance) U
  apply (Submission.Lib.HS304SheafCharacters.quasiIso_iff_mappingCone_acyclic _).mpr
  intro n
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
    ((hc n).isZero_homology.of_iso
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℝ) (.up ℤ) n).mapIso
        (CochainComplex.mappingCone.mapHomologicalComplexIso f (compactSectionsFunctor U))).symm)

/-- The SAME sheafification-based raw compact dual preserves all flabby
quasi-isomorphisms, without a boundedness hypothesis. -/
theorem rawCompactDualComplex_map_quasiIso
    (N : ℕ) (φ : X → (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    {L M : CochainComplex (RealSheaf X) ℤ} (f : L ⟶ M) [QuasiIso f]
    (hL : ∀ n : ℤ, (L.X n).IsFlasque) (hM : ∀ n : ℤ, (M.X n).IsFlasque) :
    QuasiIso ((contravariantComplexFunctor rawCompactDualFunctor).map f.op) := by
  have hp : QuasiIso ((contravariantComplexFunctor compactDualPresheafFunctor).map f.op) := by
    apply (HomologicalComplex.quasiIso_iff_evaluation _).mpr
    intro U
    letI := compactSections_map_quasiIso N φ hφ hinj f hL hM U.unop
    exact contravariantComplexFunctor_quasiIso (vectorDualFunctor ℝ)
      (((compactSectionsFunctor U.unop).mapHomologicalComplex (.up ℤ)).map f)
  change QuasiIso (((presheafToSheaf (Opens.grothendieckTopology X)
    (ModuleCat.{0} ℝ)).mapHomologicalComplex (.up ℤ)).map
      ((contravariantComplexFunctor compactDualPresheafFunctor).map f.op))
  infer_instance

end
end Submission.Obl.hs304_local_verdier_theory_exists
