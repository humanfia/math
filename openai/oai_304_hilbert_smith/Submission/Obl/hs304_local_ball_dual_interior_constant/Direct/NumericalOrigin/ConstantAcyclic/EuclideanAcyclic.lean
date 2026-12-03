-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/NumericalOrigin/ConstantAcyclic/EuclideanAcyclic.lean. Original source credits are retained below.
-- Adapted from this LOT tree, obligation o225, session x0880, commit f239a3257911, Submission/Obl/hs304_euclidean_origin_costalk/ConstantAcyclic/EuclideanAcyclic.lean.
-- Adapted from this LOT tree, o201/session x0734, commit 2ffd69c,
-- Submission/Lib/HS304ConstantSheafAcyclic/EuclideanAcyclic.lean.
-- Accepted o167 helpers are imported rather than copied.
-- Adapted from: here:o201, session x0734, commit f099211;
-- Submission/Obl/hs304_local_point_normalization/EuclideanAcyclic.lean.
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.ConstantAcyclic.ConvexExhaustion
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.ConstantAcyclic.ResolutionAcyclic
import Submission.Lib.HS304CoefficientSheaf.Basic
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.ConstantAcyclic.ExhaustionAcyclic
import Submission.Obl.hs304_compact_source_bounded.DerivedSingleCohomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.ConstantAcyclic

open Submission.Obl.hs304_compact_source_bounded

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafCharacters Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CoefficientSheaf
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A countable convex exhaustion gives a global primitive in an actual
injective resolution of the canonical real constant sheaf. -/
theorem constantResolution_global_primitive_of_convex_exhaustion
    (R : InjectiveResolution (realConstant (TopCat.of E)))
    {N : ℕ} (φ : E →ₗ[ℝ] (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    (K : ℕ → Set E) (hKmono : Monotone K)
    (hKcompact : ∀ n, IsCompact (K n)) (hKconvex : ∀ n, Convex ℝ (K n))
    (U : Opens E) (hKU : ∀ n, K n ⊆ U)
    (V : ℕ → Opens E) (hVK : ∀ n, (V n : Set E) ⊆ K n) (hcover : U ≤ iSup V)
    {p q : ℤ} (hpq : p + 1 = q) (hq : 0 < q)
    (s : (R.cochainComplex.X q).obj.obj (op U)) (hs : IsCocycle R.cochainComplex s) :
    ∃ a : (R.cochainComplex.X p).obj.obj (op U),
      (R.cochainComplex.d p q).hom.app (op U) a = s := by
  apply global_primitive_of_exhaustion (constantResolutionAugmentation R)
    (constantResolutionAugmentation_comp_d R) (constantResolution_zeroCocycle_lift R)
    (fun n => injective_moduleSheaf_isFlasque _) K hKmono
    (fun n => (hKconvex n).isPreconnected) _ U hKU V hVK hcover hpq hq s hs
  intro n p q hpq hq W hKW t ht
  exact constantResolution_coboundary_near_compact_convex R φ hφ hinj
    (K n) (hKcompact n) (hKconvex n) p q hpq hq W hKW t ht

/-- Exhaustion by closed balls proves positive-degree acyclicity of the
actual constant-sheaf resolution on finite-dimensional real Euclidean space. -/
theorem constantResolution_global_primitive [ProperSpace E]
    (R : InjectiveResolution (realConstant (TopCat.of E)))
    {N : ℕ} (φ : E →ₗ[ℝ] (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    {p q : ℤ} (hpq : p + 1 = q) (hq : 0 < q)
    (s : (R.cochainComplex.X q).obj.obj (op (⊤ : Opens E)))
    (hs : IsCocycle R.cochainComplex s) :
    ∃ a : (R.cochainComplex.X p).obj.obj (op (⊤ : Opens E)),
      (R.cochainComplex.d p q).hom.app (op (⊤ : Opens E)) a = s := by
  let K : ℕ → Set E := fun n => Metric.closedBall 0 (n + 1 : ℝ)
  let V : ℕ → Opens E := fun n => ⟨Metric.ball 0 (n + 1 : ℝ), Metric.isOpen_ball⟩
  apply constantResolution_global_primitive_of_convex_exhaustion R φ hφ hinj K _ _ _
    ⊤ (fun n => Set.subset_univ _) V (fun n => Metric.ball_subset_closedBall) _ hpq hq s hs
  · intro n m hnm
    exact Metric.closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right hnm 1)
  · intro n
    exact isCompact_closedBall _ _
  · intro n
    exact convex_closedBall 0 _
  · intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    refine Opens.mem_iSup.mpr ⟨n, ?_⟩
    change dist x 0 < n + 1
    rw [dist_zero_right]
    linarith

/-- The global section complex of an actual constant-sheaf injective
resolution is exact in every positive degree on Euclidean space. -/
theorem constantResolution_globalSections_exactAt [ProperSpace E]
    (R : InjectiveResolution (realConstant (TopCat.of E)))
    {N : ℕ} (φ : E →ₗ[ℝ] (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    (q : ℤ) (hq : 0 < q) :
    ((moduleSheafGlobalSections (K := ℝ) (TopCat.of E)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj R.cochainComplex |>.ExactAt q := by
  let L := ((moduleSheafGlobalSections (K := ℝ) (TopCat.of E)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj R.cochainComplex
  apply (HomologicalComplex.exactAt_iff' L (q - 1) q (q + 1) (by simp) (by simp)).mpr
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro s hs
  have hc : IsCocycle R.cochainComplex s := by
    intro r
    by_cases hr : q + 1 = r
    · rw [← hr]
      exact hs
    · exact d_shape hr s
  exact constantResolution_global_primitive R φ hφ hinj (by ring) hq s hc


/-- Actual constant-sheaf resolutions are acyclic on every convex open
subset of a finite-dimensional real normed space. -/
theorem constantResolution_convexOpen_primitive [ProperSpace E]
    (R : InjectiveResolution (realConstant (TopCat.of E)))
    {N : ℕ} (φ : E →ₗ[ℝ] (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    (U : Opens E) (hUc : Convex ℝ (U : Set E))
    {p q : ℤ} (hpq : p + 1 = q) (hq : 0 < q)
    (s : (R.cochainComplex.X q).obj.obj (op U)) (hs : IsCocycle R.cochainComplex s) :
    ∃ a : (R.cochainComplex.X p).obj.obj (op U),
      (R.cochainComplex.d p q).hom.app (op U) a = s := by
  obtain ⟨K, V, hKmono, hKcompact, hKconvex, hKU, hVK, hcover⟩ :=
    convexOpen_compact_exhaustion U hUc
  exact constantResolution_global_primitive_of_convex_exhaustion R φ hφ hinj
    K hKmono hKcompact hKconvex U hKU V hVK hcover hpq hq s hs

local instance sections_additive (A : Type) [TopologicalSpace A] (U : Opens A) :
    (coefficientSectionFunctor ℝ (TopCat.of A) U).Additive where
  map_add := by intros; rfl

/-- Sectionwise positive-degree exactness over any convex Euclidean open. -/
theorem constantResolution_sections_exactAt [ProperSpace E]
    (R : InjectiveResolution (realConstant (TopCat.of E)))
    {N : ℕ} (φ : E →ₗ[ℝ] (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    (U : Opens E) (hUc : Convex ℝ (U : Set E)) (q : ℤ) (hq : 0 < q) :
    ((coefficientSectionFunctor ℝ (TopCat.of E) U).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj R.cochainComplex |>.ExactAt q := by
  let L := ((coefficientSectionFunctor ℝ (TopCat.of E) U).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj R.cochainComplex
  apply (HomologicalComplex.exactAt_iff' L (q - 1) q (q + 1) (by simp) (by simp)).mpr
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro s hs
  have hc : IsCocycle R.cochainComplex s := by
    intro r
    by_cases hr : q + 1 = r
    · rw [← hr]
      exact hs
    · exact d_shape hr s
  exact constantResolution_convexOpen_primitive R φ hφ hinj U hUc (by ring) hq s hc

local instance euclideanDerivedChoice (A : Type) [TopologicalSpace A] :
    HasDerivedCategory.{1}
      (CategoryTheory.Sheaf (Opens.grothendieckTopology A) (ModuleCat.{0} ℝ)) :=
  derivedChoice (TopCat.of A)
local instance vectorDerivedChoice : HasDerivedCategory.{1} (ModuleCat.{0} ℝ) :=
  HasDerivedCategory.standard _

/-- Positive cohomology of actual derived sections of the canonical
constant sheaf vanishes over a convex Euclidean open. -/
theorem constant_derivedSections_positive_isZero [ProperSpace E]
    {N : ℕ} (φ : E →ₗ[ℝ] (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    (U : Opens E) (hUc : Convex ℝ (U : Set E)) (r : ℤ) (hr : 0 < r) :
    IsZero ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℝ) r).obj
      ((coefficientSectionFunctor ℝ (TopCat.of E) U).rightDerivedFunctorPlus.obj
        (realConstantComplex (TopCat.of E)))) := by
  let R := injectiveResolution (realConstant (TopCat.of E))
  exact (constantResolution_sections_exactAt R φ hφ hinj U hUc r hr).isZero_homology.of_iso
    (derivedSingleHomologyIso (coefficientSectionFunctor ℝ (TopCat.of E) U) _ R r)


/-- Sections of the actual real constant sheaf on a nonempty
preconnected open set form the real coefficient line. -/
def constantSectionsIso (X : TopCat.{0}) (U : Opens X)
    [PreconnectedSpace U] (u : U) :
    (coefficientSectionFunctor ℝ X U).obj (realConstant X) ≅ ModuleCat.of ℝ ℝ := by
  let e : LocallyConstant U ℝ ≃ₗ[ℝ] ℝ :=
    { toFun := fun f => f u
      invFun := LocallyConstant.const U
      left_inv := by
        intro f
        apply LocallyConstant.ext
        intro x
        exact f.apply_eq_of_preconnectedSpace u x
      right_inv := by intro c; rfl
      map_add' := by intro f g; rfl
      map_smul' := by intro c f; rfl }
  exact (coefficientSectionFunctor ℝ X U).mapIso (constantSheafLocallyConstantIso ℝ X) ≪≫
    e.toModuleIso

end

end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.ConstantAcyclic
