-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165 (hs304_concrete_sphere_lattice),
-- session x0610, commit 231100d, file Submission/Obl/hs304_concrete_sphere_lattice/CutoffInclusion.lean;
-- only the namespace was moved to Submission.Obl.hs304_compact_source_germ_calculus.Poly.
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.CutoffKernel
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.ClosedCoverSheaf

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_germ_calculus.Poly

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304CoefficientSheaf

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

/-- Extension by zero of the cutoff kernel into the ambient constant sheaf,
constructed by the actual closed-cover kernel universal property. -/
theorem exists_cutoffCoefficientInclusion (X : TopCat.{0}) (C U : Set X)
    (hC : IsClosed C) (hU : IsOpen U) (hUC : U ⊆ C) :
    ∃ f : cutoffCoefficientSheaf X C U ⟶ locallyConstantModuleSheaf ℝ ℝ X,
      f ≫ ambientCoefficientRestriction ℝ X C =
        kernel.ι (subsetCoefficientRestriction ℝ X C (C \ U) Set.sdiff_subset) := by
  have hcover : C ∪ Uᶜ = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
    by_cases hx : x ∈ U
    · exact Or.inl (hUC hx)
    · exact Or.inr hx
  let S := closedCoverSheafComplex ℝ X C Uᶜ
  have hS := closedCoverSheafComplex_shortExact ℝ X C Uᶜ hC hU.isClosed_compl hcover
  let := hS.mono_f
  let r := subsetCoefficientRestriction ℝ X C (C \ U) Set.sdiff_subset
  let k : cutoffCoefficientSheaf X C U ⟶ S.X₂ := biprod.lift (kernel.ι r) 0
  have hk : k ≫ S.g = 0 := by
    dsimp only [k, S, closedCoverSheafComplex]
    simp only [Preadditive.comp_sub, ← Category.assoc, biprod.lift_fst, biprod.lift_snd,
      zero_comp, sub_zero]
    exact kernel.condition r
  refine ⟨hS.exact.lift k hk, ?_⟩
  have hf := congrArg (fun m => m ≫ (biprod.fst : S.X₂ ⟶ subsetCoefficientSheaf ℝ X C))
    (hS.exact.lift_f k hk)
  simpa only [Category.assoc, S, closedCoverSheafComplex, k, biprod.lift_fst, r] using hf

def cutoffCoefficientInclusion (X : TopCat.{0}) (C U : Set X)
    (hC : IsClosed C) (hU : IsOpen U) (hUC : U ⊆ C) :
    cutoffCoefficientSheaf X C U ⟶ locallyConstantModuleSheaf ℝ ℝ X :=
  (exists_cutoffCoefficientInclusion X C U hC hU hUC).choose

theorem cutoffCoefficientInclusion_comp (X : TopCat.{0}) (C U : Set X)
    (hC : IsClosed C) (hU : IsOpen U) (hUC : U ⊆ C) :
    cutoffCoefficientInclusion X C U hC hU hUC ≫ ambientCoefficientRestriction ℝ X C =
      kernel.ι (subsetCoefficientRestriction ℝ X C (C \ U) Set.sdiff_subset) :=
  (exists_cutoffCoefficientInclusion X C U hC hU hUC).choose_spec

theorem cutoffCoefficientInclusion_mono (X : TopCat.{0}) (C U : Set X)
    (hC : IsClosed C) (hU : IsOpen U) (hUC : U ⊆ C) :
    Mono (cutoffCoefficientInclusion X C U hC hU hUC) := by
  let r := subsetCoefficientRestriction ℝ X C (C \ U) Set.sdiff_subset
  have : Mono (kernel.ι r) := inferInstance
  exact mono_of_mono_fac (cutoffCoefficientInclusion_comp X C U hC hU hUC)

end

end Submission.Obl.hs304_compact_source_germ_calculus.Poly
