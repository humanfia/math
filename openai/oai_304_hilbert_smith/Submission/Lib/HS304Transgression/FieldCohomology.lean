-- Adapted from: here:o040
import Mathlib
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Algebra.Homology.Opposite

/-!
# Field coefficients and the full algebraic dual

Dualizing vector spaces is exact, also in infinite dimension. Consequently
the cohomology of the dual of a chain complex is the full linear dual of
its homology, and cohomology detects vanishing of homology. These are the
coefficient facts needed after the rational cohomological transgression
calculation.
-/

namespace Submission.Lib.HS304Transgression

open CategoryTheory CategoryTheory.Limits Opposite

namespace FieldCohomology

universe u

variable (K : Type) [Field K]

/-- The full algebraic dual, as a contravariant functor on vector spaces. -/
def vectorDualFunctor : (ModuleCat.{u} K)ᵒᵖ ⥤ ModuleCat.{u} K where
  obj V := ModuleCat.of K (Module.Dual K V.unop)
  map f := ModuleCat.ofHom f.unop.hom.dualMap
  map_id V := by ext φ x; rfl
  map_comp f g := by ext φ x; rfl

local instance : (vectorDualFunctor.{u} K).Additive where
  map_add := by
    intro X Y f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    change (f + g).unop.hom.dualMap φ =
      f.unop.hom.dualMap φ + g.unop.hom.dualMap φ
    apply LinearMap.ext
    intro x
    exact φ.map_add _ _

/-- An exact sequence of vector spaces remains exact under the full dual,
and conversely. The proof uses annihilators and does not use finite rank. -/
theorem vectorDual_exact_iff (S : ShortComplex (ModuleCat.{u} K)) :
    (S.op.map (vectorDualFunctor K)).Exact ↔ S.Exact := by
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker,
    ShortComplex.moduleCat_exact_iff_range_eq_ker]
  change LinearMap.range S.g.hom.dualMap = LinearMap.ker S.f.hom.dualMap ↔
    LinearMap.range S.f.hom = LinearMap.ker S.g.hom
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    LinearMap.ker_dualMap_eq_dualAnnihilator_range, Subspace.dualAnnihilator_inj]
  exact eq_comm

local instance : (vectorDualFunctor.{u} K).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ (fun S hS =>
    (vectorDual_exact_iff K S.unop).mpr hS.unop)

local instance : (vectorDualFunctor.{u} K).ReflectsIsomorphisms where
  reflects f _ := by
    have hb : Function.Bijective f.unop.hom.dualMap :=
      (ConcreteCategory.isIso_iff_bijective ((vectorDualFunctor K).map f)).mp inferInstance
    have hi : IsIso f.unop := (ConcreteCategory.isIso_iff_bijective f.unop).mpr
      (LinearMap.dualMap_bijective_iff.mp hb)
    exact (isIso_unop_iff f).mp hi

/-- The cochain complex obtained by taking full linear duals. -/
def dualComplex {ι : Type*} {c : ComplexShape ι}
    (A : HomologicalComplex (ModuleCat.{u} K) c) :
    HomologicalComplex (ModuleCat.{u} K) c.symm :=
  ((vectorDualFunctor K).mapHomologicalComplex c.symm).obj A.op

/-- Full linear duality on complexes, with the differential reversed. -/
def dualComplexFunctor {ι : Type*} (c : ComplexShape ι) :
    (HomologicalComplex (ModuleCat.{u} K) c)ᵒᵖ ⥤
      HomologicalComplex (ModuleCat.{u} K) c.symm :=
  HomologicalComplex.opFunctor _ c ⋙ (vectorDualFunctor K).mapHomologicalComplex c.symm

/-- The map of dual complexes, with its contravariant direction explicit. -/
def dualComplexMap {ι : Type*} {c : ComplexShape ι}
    {A B : HomologicalComplex (ModuleCat.{u} K) c} (f : A ⟶ B) :
    dualComplex K B ⟶ dualComplex K A :=
  (dualComplexFunctor K c).map f.op

/-- Duality preserves and detects homology isomorphisms, degree by degree. -/
theorem dualComplexMap_quasiIsoAt_iff {ι : Type*} {c : ComplexShape ι}
    {A B : HomologicalComplex (ModuleCat.{u} K) c} (f : A ⟶ B) (i : ι) :
    QuasiIsoAt (dualComplexMap K f) i ↔ QuasiIsoAt f i := by
  exact (HomologicalComplex.quasiIsoAt_map_iff_of_preservesHomology
    ((HomologicalComplex.opFunctor _ c).map f.op) (vectorDualFunctor K) i).trans
      (HomologicalComplex.quasiIsoAt_opFunctor_map_iff f i)

/-- Universal coefficients over a field, with no finite-dimensionality
assumption. -/
noncomputable def dualHomologyIso {ι : Type*} {c : ComplexShape ι}
    (A : HomologicalComplex (ModuleCat.{u} K) c) (i : ι) :
    (dualComplex K A).homology i ≅ ModuleCat.of K (Module.Dual K (A.homology i)) :=
  (A.op.sc i).mapHomologyIso (vectorDualFunctor K) ≪≫
    (vectorDualFunctor K).mapIso (A.homologyOp i)

/-- Cohomology vanishes exactly when homology vanishes over a field,
including for infinite-dimensional homology. -/
theorem dualHomology_isZero_iff {ι : Type*} {c : ComplexShape ι}
    (A : HomologicalComplex (ModuleCat.{u} K) c) (i : ι) :
    IsZero ((dualComplex K A).homology i) ↔ IsZero (A.homology i) := by
  rw [(dualHomologyIso K A i).isZero_iff, ModuleCat.isZero_iff_subsingleton,
    ModuleCat.isZero_iff_subsingleton]
  exact Module.subsingleton_dual_iff K

/-- Singular chains with coefficients in the coefficient field. -/
noncomputable abbrev singularChains (X : TopCat.{0}) : ChainComplex (ModuleCat.{0} K) ℕ :=
  ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} K)).obj
    (ModuleCat.of K K)).obj X

/-- Singular cohomology computed from the full dual of the singular chains. -/
noncomputable def singularCohomologyFunctor (i : ℕ) : TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} K :=
  (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} K)).obj
      (ModuleCat.of K K)).op ⋙ dualComplexFunctor K (.down ℕ)) ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{0} K) (ComplexShape.down ℕ).symm i

/-- The field universal-coefficient vanishing criterion for Mathlib's
literal singular homology functor. -/
theorem singularCohomology_isZero_iff (X : TopCat.{0}) (i : ℕ) :
    IsZero ((singularCohomologyFunctor K i).obj (op X)) ↔
      IsZero ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} K) i).obj
        (ModuleCat.of K K)).obj X)) :=
  dualHomology_isZero_iff K (singularChains K X) i

/-- A map is an isomorphism on field cohomology exactly when it is an
isomorphism on field homology. No finiteness hypothesis is needed. -/
theorem singularCohomology_map_isIso_iff {X Y : TopCat.{0}} (f : X ⟶ Y) (i : ℕ) :
    IsIso ((singularCohomologyFunctor K i).map f.op) ↔
      IsIso ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} K) i).obj
        (ModuleCat.of K K)).map f)) := by
  exact (quasiIsoAt_iff_isIso_homologyMap _ i).symm.trans
    ((dualComplexMap_quasiIsoAt_iff K
      (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} K)).obj
        (ModuleCat.of K K)).map f) i).trans (quasiIsoAt_iff_isIso_homologyMap _ i))

end FieldCohomology

end Submission.Lib.HS304Transgression
