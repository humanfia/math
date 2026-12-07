-- Adapted from this LOT tree, o058/x0145 at 24ef1c8, LocalCylinder.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.InteriorSpectrum
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.TangentCylinder

/-! # An interior cylinder estimate stable under differentiation -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate

open Submission.Obl.Weinstein__hessianSpectralWindows
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open Set Filter Real Function UniformSpace
open scoped Topology ContDiff

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Interior control at one time. Only the weak field norm has an inverse
power of the slab width; the forcing at the center has a fixed coefficient. -/
structure LocalCylinder (J T : X →L[ℝ] Y) : Prop where
  injective : Injective J
  estimate : ∀ (x : ℝ → X) (f : ℝ → Y), Continuous f → Solves J T x f →
    ∀ {t h U M H : ℝ}, 0 < h → 0 ≤ U → 0 ≤ M → 0 ≤ H →
      (∀ s, |s-t| ≤ h → ‖J (x s)‖ ≤ U) → ‖f t‖ ≤ M →
      (∀ s, |t-s| ≤ h → ‖f t-f s‖ ≤ H*|t-s|^(1/4:ℝ)) →
      ‖x t‖ ≤ (1+2*h⁻¹)*U+4*M+8*H*h^(1/4:ℝ)

theorem local_spectral {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] {A : V →ₗ[ℝ] V}
    (b : DiscreteSpectral.Resolution A) (F : Completion V ≃ₗᵢ[ℝ] Z) (hA : A.IsSymmetric) :
    LocalCylinder (F.toContinuousLinearEquiv.toContinuousLinearMap.comp (GraphHilbert.inclusion A))
      (F.toContinuousLinearEquiv.toContinuousLinearMap.comp (GraphHilbert.action A)) := by
  refine ⟨F.injective.comp (GraphHilbert.inclusion_injective A hA),?_⟩
  intro x f cf flow t h U M H hh hU hM hH val fm mod
  have act := InteriorSpectrum.norm_of_signed_blocks b F (F (GraphHilbert.action A (x t)))
    (D := h⁻¹*U+2*M+H*(h^(1/4:ℝ)/(1/4))) (by positivity) fun S σ sign freq =>
      InteriorSpectrum.block_from_field b F hA x f cf flow S sign freq hh (by norm_num : 0 < (1/4:ℝ)) val fm mod
  have value := val t (by simpa only [sub_self,abs_zero] using hh.le)
  change ‖F (GraphHilbert.inclusion A (x t))‖ ≤ U at value
  have decomp : ‖x t‖ ≤ ‖F (GraphHilbert.inclusion A (x t))‖+‖F (GraphHilbert.action A (x t))‖ := by
    simp only [F.norm_map]
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [GraphHilbert.completed_norm_sq A (x t),
      mul_nonneg (norm_nonneg (GraphHilbert.inclusion A (x t))) (norm_nonneg (GraphHilbert.action A (x t)))]
  linarith only [value,act,decomp]

theorem LocalCylinder.prod {J T : X →L[ℝ] Y} (op : LocalCylinder J T) :
    LocalCylinder (J.prodMap J) (T.prodMap T) := by
  refine ⟨fun x y e => Prod.ext (op.injective (congrArg Prod.fst e)) (op.injective (congrArg Prod.snd e)),?_⟩
  intro x f cf flow t h U M H hh hU hM hH val fm mod
  have part (P : X × X →L[ℝ] X) (Q : Y × Y →L[ℝ] Y) (q : ∀ y, ‖Q y‖ ≤ ‖y‖)
      (j : ∀ z, J (P z) = Q (J.prodMap J z)) (a : ∀ z, T (P z) = Q (T.prodMap T z)) :
      ‖P (x t)‖ ≤ (1+2*h⁻¹)*U+4*M+8*H*h^(1/4:ℝ) := by
    have s : Solves J T (fun s => P (x s)) (fun s => Q (f s)) := by
      intro b
      simpa only [j,a,Function.comp_def,map_neg,map_add] using Q.hasFDerivAt.comp_hasDerivAt b (flow b)
    exact op.estimate _ _ (Q.continuous.comp cf) s hh hU hM hH
      (fun s hs => (j _).symm ▸ (q _).trans (val s hs)) ((q _).trans fm)
      (fun s hs => by simp only [Function.comp_apply]; rw [← Q.map_sub]; exact (q _).trans (mod s hs))
  exact max_le
    (part (.fst ℝ X X) (.fst ℝ Y Y) (fun _ => le_max_left ..) (fun _ => rfl) (fun _ => rfl))
    (part (.snd ℝ X X) (.snd ℝ Y Y) (fun _ => le_max_right ..) (fun _ => rfl) (fun _ => rfl))

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate
