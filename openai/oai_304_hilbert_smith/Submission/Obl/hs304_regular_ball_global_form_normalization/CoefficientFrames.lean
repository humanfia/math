import Submission.Obl.hs304_regular_ball_global_form_normalization.LineFrames
import Submission.Lib.HS304FiniteCoefficientForms.FiniteDiagonal

/-! Sylvester coordinates as an actual finite line-coordinate resolution. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304FiniteConstantForms

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A finite linear coordinate equivalence gives actual line injections and
projections in the fixed finite real coefficient category. -/
def coefficientFrame (V : FGModuleCat.{0} ℝ) (e : V ≃ₗ[ℝ] (ι → ℝ)) :
    LineFrame realLine V ι where
  inclusion i := FGModuleCat.ofHom
    (e.symm.toLinearMap.comp (LinearMap.single ℝ (fun _ : ι => ℝ) i))
  projection i := FGModuleCat.ofHom ((LinearMap.proj i).comp e.toLinearMap)
  total := by
    apply FGModuleCat.hom_ext
    change ((forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ)).map
      (∑ i, FGModuleCat.ofHom ((LinearMap.proj i).comp e.toLinearMap) ≫
        FGModuleCat.ofHom (e.symm.toLinearMap.comp (LinearMap.single ℝ (fun _ : ι => ℝ) i)))).hom =
      LinearMap.id
    rw [Functor.map_sum, ModuleCat.hom_sum]
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    change (∑ i, e.symm (Pi.single i (e x i))) = x
    apply e.injective
    simp only [map_sum, e.apply_symm_apply]
    ext j
    simp
  component i j := by
    split_ifs with hij
    · subst j
      apply FGModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (e (e.symm (Pi.single i x))) i = x
      simp
    · apply FGModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (e (e.symm (Pi.single i x))) j = 0
      simp [hij]

/-- The Gram entries of signed real diagonal coordinates are the actual
positive or negative coefficient-line pairings. -/
theorem coefficientFrame_gram (V : FGModuleCat.{0} ℝ)
    (b : V ≅ finiteVectorDual.obj (op V)) (e : V ≃ₗ[ℝ] (ι → ℝ)) (s : ι → Bool)
    (hcoord : ∀ x y : V, b.hom.hom.hom x y =
      ∑ k, (if s k then (-1 : ℝ) else 1) * e x k * e y k) (i j : ι) :
    (coefficientFrame V e).inclusion i ≫ b.hom ≫
        finiteVectorDual.map ((coefficientFrame V e).inclusion j).op =
      if i = j then (if s i then -positiveLineIso.hom else positiveLineIso.hom) else 0 := by
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    cases hs : s i
    · apply FGModuleCat.hom_ext
      apply LinearMap.ext₂
      intro x y
      change b.hom.hom.hom (e.symm (Pi.single i x)) (e.symm (Pi.single i y)) = x * y
      rw [hcoord]
      simp [hs, Pi.single_apply]
    · apply FGModuleCat.hom_ext
      apply LinearMap.ext₂
      intro x y
      change b.hom.hom.hom (e.symm (Pi.single i x)) (e.symm (Pi.single i y)) = -(x * y)
      rw [hcoord]
      simp [hs, Pi.single_apply]
  · rw [ite_eq_right hij]
    apply FGModuleCat.hom_ext
    apply LinearMap.ext₂
    intro x y
    change b.hom.hom.hom (e.symm (Pi.single i x)) (e.symm (Pi.single j y)) = 0
    rw [hcoord]
    simp [Pi.single_apply, hij, Ne.symm hij]

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
