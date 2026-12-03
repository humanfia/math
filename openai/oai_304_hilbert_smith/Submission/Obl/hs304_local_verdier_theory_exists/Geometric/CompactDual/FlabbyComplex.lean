-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/FlabbyComplex.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.FlabbyComplex
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.Complex
import Mathlib.Algebra.Homology.Functor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section

section General

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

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

variable {K : Type} [Field K] {X : TopCat.{0}} [T2Space X]

local instance compactDualFieldAdditive :
    (Submission.Lib.HS304Transgression.FieldCohomology.vectorDualFunctor K).Additive where
  map_add := by
    intro A B f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    change (f + g).unop.hom.dualMap φ = f.unop.hom.dualMap φ + g.unop.hom.dualMap φ
    apply LinearMap.ext
    intro x
    exact φ.map_add _ _

local instance compactDualFieldPreservesHomology :
    (Submission.Lib.HS304Transgression.FieldCohomology.vectorDualFunctor K).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ (fun S hS =>
    (Submission.Lib.HS304Transgression.FieldCohomology.vectorDual_exact_iff K S.unop).mpr hS.unop)

local instance compactDualFlabbySectionsAdditive (U : Opens X) :
    (compactSectionsFunctor (R := K) U).Additive := compactSectionsFunctor_additive U

local instance compactDualFlabbyPresheafAdditive :
    (compactDualPresheafFunctor (K := K) (X := X)).Additive := compactDualPresheafFunctor_additive

local instance compactDualFlabbyRawAdditive :
    (rawCompactDualFunctor (K := K) (X := X)).Additive := rawCompactDualFunctor_additive

theorem compactSections_map_quasiIso_flabby
    {L M : CochainComplex (X.Sheaf (ModuleCat.{0} K)) ℤ} (f : L ⟶ M) [QuasiIso f]
    (b : ℤ) [L.IsStrictlyGE b] [M.IsStrictlyGE b]
    (hL : ∀ n : ℤ, TopCat.Sheaf.IsFlasque (L.X n))
    (hM : ∀ n : ℤ, TopCat.Sheaf.IsFlasque (M.X n)) (U : Opens X) :
    QuasiIso (((compactSectionsFunctor U).mapHomologicalComplex (.up ℤ)).map f) := by
  apply Submission.Lib.HS304SheafCharacters.map_quasiIso_of_extensionClass
    (compactSectionsFunctor U) TopCat.Sheaf.IsFlasque
    (fun A hA => by letI := hA.injective; exact injectiveSheaf_isFlasque A)
    (fun e h => by
      letI := h
      exact sheaf_isFlasque_of_retract e.inv e.hom e.inv_hom_id)
    (fun A B hA hB => by
      letI := hA
      letI := hB
      exact sheaf_isFlasque_biprod A B)
    (fun S hS h₁ h₂ => by
      letI := h₁
      letI := h₂
      exact moduleSheaf_quotient_isFlasque hS)
    (fun S hS h₁ => by
      letI := h₁
      exact compactSections_shortExact_of_flabby_kernel hS U) f b hL hM

/-- The actual compact-dual presheaf complex respects flabby quasi-isomorphisms. -/
theorem compactDualPresheafComplex_map_quasiIso_flabby
    {L M : CochainComplex (X.Sheaf (ModuleCat.{0} K)) ℤ} (f : L ⟶ M) [QuasiIso f]
    (b : ℤ) [L.IsStrictlyGE b] [M.IsStrictlyGE b]
    (hL : ∀ n : ℤ, TopCat.Sheaf.IsFlasque (L.X n))
    (hM : ∀ n : ℤ, TopCat.Sheaf.IsFlasque (M.X n)) :
    QuasiIso ((contravariantComplexFunctor compactDualPresheafFunctor).map f.op) := by
  apply (HomologicalComplex.quasiIso_iff_evaluation _).mpr
  intro U
  letI := compactSections_map_quasiIso_flabby f b hL hM U.unop
  exact contravariantComplexFunctor_quasiIso
    (Submission.Lib.HS304Transgression.FieldCohomology.vectorDualFunctor K)
    (((compactSectionsFunctor U.unop).mapHomologicalComplex (.up ℤ)).map f)

/-- Sheafification preserves that actual comparison, so the raw compact dual can
be computed using bounded below flabby complexes. -/
theorem rawCompactDualComplex_map_quasiIso_flabby
    {L M : CochainComplex (X.Sheaf (ModuleCat.{0} K)) ℤ} (f : L ⟶ M) [QuasiIso f]
    (b : ℤ) [L.IsStrictlyGE b] [M.IsStrictlyGE b]
    (hL : ∀ n : ℤ, TopCat.Sheaf.IsFlasque (L.X n))
    (hM : ∀ n : ℤ, TopCat.Sheaf.IsFlasque (M.X n)) :
    QuasiIso ((contravariantComplexFunctor rawCompactDualFunctor).map f.op) := by
  letI := compactDualPresheafComplex_map_quasiIso_flabby f b hL hM
  change QuasiIso (((presheafToSheaf (Opens.grothendieckTopology X)
    (ModuleCat.{0} K)).mapHomologicalComplex (.up ℤ)).map
      ((contravariantComplexFunctor compactDualPresheafFunctor).map f.op))
  infer_instance

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
