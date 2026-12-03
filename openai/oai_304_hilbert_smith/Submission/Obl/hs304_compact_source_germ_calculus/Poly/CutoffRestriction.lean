-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165 (hs304_concrete_sphere_lattice),
-- session x0610, commit 231100d, file Submission/Obl/hs304_concrete_sphere_lattice/CutoffRestriction.lean;
-- only the namespace was moved to Submission.Obl.hs304_compact_source_germ_calculus.Poly.
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.CutoffInclusion
import Submission.Lib.HS304TestTopology.OpenRestriction

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_germ_calculus.Poly

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304CoefficientSheaf

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

/-- Restriction to a subspace containing an open set is an isomorphism on
the coefficient sections over that open set. -/
theorem ambientCoefficientRestriction_app_isIso (X : TopCat.{0}) (C : Set X)
    (W : Opens X) (hWC : (W : Set X) ⊆ C) :
    IsIso ((ambientCoefficientRestriction ℝ X C).hom.app (op W)) := by
  let e : {x : C | (x.1 : X) ∈ W} ≃ₜ W := {
    toFun := fun x => ⟨x.1.1, x.2⟩
    invFun := fun x => ⟨⟨x.1, hWC x.2⟩, x.2⟩
    left_inv := by intro x; rfl
    right_inv := by intro x; rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  change IsIso ((LocallyConstant.congrLeftₗ ℝ (Z := ℝ) e.symm).toModuleIso.hom)
  infer_instance

/-- The actual cutoff inclusion is an isomorphism on every open section
module contained in its relative open piece. -/
theorem cutoffCoefficientInclusion_app_isIso (X : TopCat.{0}) (C U : Set X)
    (hC : IsClosed C) (hU : IsOpen U) (hUC : U ⊆ C)
    (W : Opens X) (hWU : (W : Set X) ⊆ U) :
    IsIso ((cutoffCoefficientInclusion X C U hC hU hUC).hom.app (op W)) := by
  let E := coefficientSectionFunctor ℝ X W
  let r := subsetCoefficientRestriction ℝ X C (C \ U) Set.sdiff_subset
  have : E.PreservesZeroMorphisms := ⟨by intros; rfl⟩
  have : PreservesLimit (parallelPair r 0) E := by
    have : PreservesLimitsOfSize.{0,0} (TopCat.Sheaf.forget (ModuleCat.{0} ℝ) X) := by
      infer_instance
    have : PreservesLimitsOfSize.{0,0}
        ((evaluation (Opens X)ᵒᵖ (ModuleCat.{0} ℝ)).obj (op W)) := by infer_instance
    change PreservesLimit (parallelPair r 0)
      (TopCat.Sheaf.forget (ModuleCat.{0} ℝ) X ⋙
        (evaluation (Opens X)ᵒᵖ (ModuleCat.{0} ℝ)).obj (op W))
    infer_instance
  have hBzero : IsZero (E.obj (subsetCoefficientSheaf ℝ X (C \ U))) := by
    rw [IsZero.iff_id_eq_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply LocallyConstant.ext
    intro x
    exact False.elim (x.1.2.2 (hWU x.2))
  have hr0 : E.map r = 0 := hBzero.eq_of_tgt _ _
  have : IsIso (E.map (kernel.ι r)) :=
    KernelFork.IsLimit.isIso_ι _ (KernelFork.mapIsLimit _ (kernelIsKernel r) E) hr0
  have : IsIso (E.map (ambientCoefficientRestriction ℝ X C)) :=
    ambientCoefficientRestriction_app_isIso X C W (hWU.trans hUC)
  have hcomp : E.map (cutoffCoefficientInclusion X C U hC hU hUC) ≫
      E.map (ambientCoefficientRestriction ℝ X C) = E.map (kernel.ι r) := by
    rw [← E.map_comp, cutoffCoefficientInclusion_comp]
  have : IsIso (E.map (cutoffCoefficientInclusion X C U hC hU hUC) ≫
      E.map (ambientCoefficientRestriction ℝ X C)) := hcomp.symm ▸ inferInstance
  exact (isIso_comp_right_iff _ _).mp this

/-- The actual sheaf restriction of the cutoff inclusion to its open piece
is an isomorphism. -/
theorem cutoffCoefficientInclusion_restriction_isIso_of_le (X : TopCat.{0}) (C U : Set X)
    (hC : IsClosed C) (hU : IsOpen U) (hUC : U ⊆ C)
    (W : Opens X) (hWU : (W : Set X) ⊆ U) :
    IsIso ((Submission.Lib.HS304TestTopology.coefficientRestriction ℝ W).map
      (cutoffCoefficientInclusion X C U hC hU hUC)) := by
  let O : Opens X := W
  let R := Submission.Lib.HS304TestTopology.coefficientRestriction ℝ O
  let f := cutoffCoefficientInclusion X C U hC hU hUC
  change IsIso (R.map f)
  have h (V : (Opens O)ᵒᵖ) : IsIso ((R.map f).hom.app V) := by
    let W : Opens X := (Submission.Lib.HS304TestTopology.openInclusion_isOpenEmbedding O).functor.obj V.unop
    have hWU : (W : Set X) ⊆ U := by
      rintro x ⟨y, hy, rfl⟩
      exact hWU y.2
    exact cutoffCoefficientInclusion_app_isIso X C U hC hU hUC W hWU
  let (V : (Opens O)ᵒᵖ) : IsIso ((R.map f).hom.app V) := h V
  have : IsIso ((R.map f).hom) := NatIso.isIso_of_isIso_app _
  have : IsIso ((TopCat.Sheaf.forget (ModuleCat.{0} ℝ) (TopCat.of O)).map (R.map f)) := by
    change IsIso ((R.map f).hom)
    infer_instance
  exact isIso_of_fully_faithful (TopCat.Sheaf.forget (ModuleCat.{0} ℝ) (TopCat.of O)) (R.map f)

theorem cutoffCoefficientInclusion_restriction_isIso (X : TopCat.{0}) (C U : Set X)
    (hC : IsClosed C) (hU : IsOpen U) (hUC : U ⊆ C) :
    IsIso ((Submission.Lib.HS304TestTopology.coefficientRestriction ℝ ⟨U, hU⟩).map
      (cutoffCoefficientInclusion X C U hC hU hUC)) :=
  cutoffCoefficientInclusion_restriction_isIso_of_le X C U hC hU hUC ⟨U, hU⟩ Set.Subset.rfl

end

end Submission.Obl.hs304_compact_source_germ_calculus.Poly
