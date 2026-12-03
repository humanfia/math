import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304CoefficientSheaf

/-!
Locally constant coefficient sheaves on subspaces, restriction to a closed
subspace, and two section-level tools for actual module sheaves.

`subsetCoefficientSheaf`, `ambientCoefficientRestriction`, the epimorphism
proof and `sheaf_exact_and_mono_of_sections` are adapted from session x0610
of this LOT tree (obligation o165, branch x0610, files
Submission/Lib/HS304PolyhedronCutoff/{ClosedSubsetSheaf,ClosedSubsetSurjection,
SheafKernels}.lean), specialized to real coefficients.
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_sphere_duality

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CoefficientSheaf

noncomputable section

variable {X : TopCat.{0}}

/-- A section whose stalk at `x` is zero vanishes near `x`. -/
lemma exists_res_eq_zero_of_isZero_stalk (F : RealSheaf X) {W : Opens X}
    (t : F.obj.obj (op W)) (x : X) (hx : x ∈ W) (h : IsZero (sheafStalk X F x)) :
    ∃ (V : Opens X) (_ : x ∈ V) (hVW : V ≤ W), F.obj.map (homOfLE hVW).op t = 0 := by
  have hgerm : TopCat.Presheaf.germ F.obj W x hx t = TopCat.Presheaf.germ F.obj W x hx 0 := by
    have hs := ModuleCat.subsingleton_of_isZero h
    exact @Subsingleton.elim _ hs _ _
  obtain ⟨V, hxV, iU, iV, e⟩ := TopCat.Presheaf.germ_eq F.obj x hx hx t 0 hgerm
  refine ⟨V, hxV, iU.le, ?_⟩
  have : homOfLE iU.le = iU := rfl
  rw [this, e, map_zero]

lemma res_res (F : RealSheaf X) {U V W : Opens X} (h₁ : V ≤ U) (h₂ : W ≤ V)
    (t : F.obj.obj (op U)) :
    F.obj.map (homOfLE h₂).op (F.obj.map (homOfLE h₁).op t) =
      F.obj.map (homOfLE (h₂.trans h₁)).op t := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- The sheaf of real locally constant functions. -/
abbrev LC (X : TopCat.{0}) : RealSheaf X := locallyConstantModuleSheaf ℝ ℝ X

/-- Sections of `LC` are locally constant functions. -/
abbrev toLC {U : Opens X} (g : (LC X).obj.obj (op U)) : LocallyConstant U ℝ := g

lemma LC_map_apply {U V : Opens X} (h : V ≤ U) (g : (LC X).obj.obj (op U)) (y : V) :
    toLC ((LC X).obj.map (homOfLE h).op g) y = toLC g ⟨y.1, h y.2⟩ := rfl

/-- The actual direct image of constant coefficients on a subspace. -/
def subsetCoefficientSheaf (A : Set X) : RealSheaf X :=
  locallyConstantPushforward ℝ ℝ
    (show TopCat.of A ⟶ X from TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)

/-- Sections of a subspace coefficient sheaf are locally constant functions. -/
abbrev toSubLC {A : Set X} {U : Opens X} (f : (subsetCoefficientSheaf A).obj.obj (op U)) :
    LocallyConstant {y : A | (y.1 : X) ∈ U} ℝ := f

/-- Restriction from ambient locally constant coefficients to a subspace. -/
def ambientCoefficientRestriction (A : Set X) : LC X ⟶ subsetCoefficientSheaf A where
  hom := {
    app U := ModuleCat.ofHom (LocallyConstant.comapₗ ℝ
      (show C({x : A | (x.1 : X) ∈ U.unop}, U.unop) from
        ⟨fun x => ⟨x.1.1, x.2⟩, by fun_prop⟩))
    naturality := by intro U V i; ext f; rfl }

/-- Constant coefficients on a closed subspace extend locally, so restriction
to a closed subspace is an epimorphism of actual sheaves. -/
theorem ambientCoefficientRestriction_epi (A : Set X) (hA : IsClosed A) :
    Epi (ambientCoefficientRestriction A) := by
  classical
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro U t x hxU
  change LocallyConstant {y : A | (y.1 : X) ∈ U} ℝ at t
  let q : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let D : Set A := q ⁻¹' (U : Set X)
  have hD : IsOpen D := U.isOpen.preimage q.continuous
  have hDx : q ⁻¹' {x} ⊆ D := by
    intro y hy
    change (y.1 : X) ∈ U
    change (y.1 : X) = x at hy
    rw [hy]
    exact hxU
  let a : ℝ := if hxA : x ∈ A then t ⟨⟨x, hxA⟩, hxU⟩ else 0
  have heq : ∀ y : q ⁻¹' {x},
      t ⟨y.1, hDx y.2⟩ = (LocallyConstant.const D a) ⟨y.1, hDx y.2⟩ := by
    intro y
    have hy : (y.1.1 : X) = x := y.2
    have hxA : x ∈ A := hy ▸ y.1.2
    change t ⟨y.1, hDx y.2⟩ = a
    dsimp only [a]
    rw [dite_eq_left hxA]
    apply congrArg t
    exact Subtype.ext (Subtype.ext hy)
  obtain ⟨V, hV, hxV, hVD, hconst⟩ := locallyConstant_equal_near_fiber q
    hA.isClosedMap_subtype_val x D hD hDx t (LocallyConstant.const D a) heq
  let W : Opens X := ⟨V ∩ U, hV.inter U.isOpen⟩
  have hWU : W ≤ U := fun _ hz => hz.2
  refine ⟨W, hWU, ⟨LocallyConstant.const W a, ?_⟩, hxV, hxU⟩
  apply LocallyConstant.ext
  intro y
  exact (hconst ⟨y.1, y.2.1⟩).symm

/-- Exactness with an injective first map on every section module gives the
actual kernel in the category of sheaves. -/
theorem sheaf_exact_and_mono_of_sections (S : ShortComplex (RealSheaf X))
    (h : ∀ U, Function.Exact (S.f.hom.app U).hom (S.g.hom.app U).hom)
    (hinj : ∀ U, Function.Injective (S.f.hom.app U).hom) : S.Exact ∧ Mono S.f := by
  apply S.exact_and_mono_f_iff_f_is_kernel.mpr
  refine ⟨?_⟩
  apply isLimitOfReflects (TopCat.Sheaf.forget (ModuleCat.{0} ℝ) X)
  apply (KernelFork.isLimitMapConeEquiv _ _).2
  apply evaluationJointlyReflectsLimits _
  intro U
  apply (KernelFork.isLimitMapConeEquiv _ _).2
  exact ModuleCat.isLimitKernelFork _ _ (h U) (hinj U)

end
end Submission.Obl.hs304_semialgebraic_sphere_duality
