import Mathlib
import ChallengeDeps

/-!
# Pullback of a tangential vector field

Differentiate the pushforward identity near each nonzero point. After taking
traces, the second derivative of the immersion contributes exactly the term
from differentiating the density.
-/

open Filter
open scoped Topology RealInnerProductSpace

namespace Submission.Obl.Clifford__tangentDivergencePullback

variable {E H : Type*} [NormedAddCommGroup E] [NormedAddCommGroup H]

/-- A radius-preserving map preserves the radial pairing under differentiation. -/
theorem inner_fderiv_of_norm_eq [InnerProductSpace ℝ E] [InnerProductSpace ℝ H]
    {F : E → H} {u : E} (hn : ∀ v, ‖F v‖ = ‖v‖) (hF : DifferentiableAt ℝ F u) (w : E) :
    ⟪u, w⟫ = ⟪F u, fderiv ℝ F u w⟫ := by
  have he := hF.hasFDerivAt.norm_sq.fderiv
  simp only [hn, fderiv_norm_sq_apply] at he
  simpa using DFunLike.congr_fun he w

variable [NormedSpace ℝ E] [NormedSpace ℝ H] [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]

/-- In the divergence product rule, the rank-one term has trace `dD[V]`. -/
theorem divergence_smul {D : E → ℝ} {V : E → E} {u : E}
    (hD : DifferentiableAt ℝ D u) (hV : DifferentiableAt ℝ V u) :
    LinearMap.trace ℝ E (fderiv ℝ (D • V) u).toLinearMap =
      D u * LinearMap.trace ℝ E (fderiv ℝ V u).toLinearMap + fderiv ℝ D u (V u) := by
  rw [fderiv_smul hD hV]
  change LinearMap.trace ℝ E (D u • (fderiv ℝ V u).toLinearMap +
    (fderiv ℝ D u).toLinearMap.smulRight (V u)) = _
  rw [map_add, map_smul, LinearMap.trace_smulRight]
  rfl

/-- Differentiate a local pushforward identity and take the trace after applying
the left inverse of the differential. -/
theorem trace_pushforward {F : E → H} {V : E → E} {Y : H → H} {u : E} {R : H →L[ℝ] E}
    (hF : ContDiffAt ℝ 2 F u) (hV : DifferentiableAt ℝ V u) (hY : DifferentiableAt ℝ Y (F u))
    (hR : Function.LeftInverse R (fderiv ℝ F u))
    (hpush : (fun v => fderiv ℝ F v (V v)) =ᶠ[𝓝 u] Y ∘ F) :
    LinearMap.trace ℝ E (fderiv ℝ V u).toLinearMap +
      LinearMap.trace ℝ E (R.comp (fderiv ℝ (fderiv ℝ F) u (V u))).toLinearMap =
    LinearMap.trace ℝ H (((fderiv ℝ F u).comp R).comp (fderiv ℝ Y (F u))).toLinearMap := by
  have hA : ContDiffAt ℝ 1 (fderiv ℝ F) u := hF.fderiv_right (by norm_num)
  have he := hpush.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_clm_apply (hA.differentiableAt one_ne_zero) hV,
      fderiv_comp u hY (hF.differentiableAt (by norm_num))] at he
  have hm : (fderiv ℝ V u).toLinearMap +
      (R.comp (fderiv ℝ (fderiv ℝ F) u (V u))).toLinearMap =
      ((R.comp (fderiv ℝ Y (F u))).comp (fderiv ℝ F u)).toLinearMap := by
    apply LinearMap.ext
    intro w
    have hw := congrArg R (DFunLike.congr_fun he w)
    rw [add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, (hF.isSymmSndFDerivAt (by simp)).eq w (V u),
        map_add, hR] at hw
    exact hw
  rw [← map_add, hm]
  exact LinearMap.trace_comp_cycle' (fderiv ℝ Y (F u)).toLinearMap R.toLinearMap
    (fderiv ℝ F u).toLinearMap

end Submission.Obl.Clifford__tangentDivergencePullback

open Submission.Obl.Clifford__tangentDivergencePullback

theorem Submission.Clifford.tangentDivergencePullback :
    ∀ (k : ℕ)
      (F : EuclideanSpace ℝ (Fin (k + 4)) → EuclideanSpace ℝ (Fin 5 ⊕ Fin k))
      (R : EuclideanSpace ℝ (Fin (k + 4)) →
        EuclideanSpace ℝ (Fin 5 ⊕ Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (k + 4)))
      (D : EuclideanSpace ℝ (Fin (k + 4)) → ℝ)
      (Y : EuclideanSpace ℝ (Fin 5 ⊕ Fin k) → EuclideanSpace ℝ (Fin 5 ⊕ Fin k)),
    (∀ u : EuclideanSpace ℝ (Fin (k + 4)), ‖F u‖ = ‖u‖) →
    (∀ u : EuclideanSpace ℝ (Fin (k + 4)), u ≠ 0 →
      ContDiffAt ℝ 2 F u ∧ ContDiffAt ℝ 1 R u ∧ Function.LeftInverse (R u) (fderiv ℝ F u) ∧
      ContDiffAt ℝ 1 D u ∧
      (∀ w : EuclideanSpace ℝ (Fin (k + 4)), fderiv ℝ D u w =
        D u * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (k + 4)))
          ((R u).comp (fderiv ℝ (fderiv ℝ F) u w)).toLinearMap) ∧
      ContDiffAt ℝ 1 Y (F u) ∧ inner ℝ (F u) (Y (F u)) = 0 ∧
      ((fderiv ℝ F u).comp (R u)) (Y (F u)) = Y (F u)) →
    ∃ Z : EuclideanSpace ℝ (Fin (k + 4)) → EuclideanSpace ℝ (Fin (k + 4)),
      ∀ u : EuclideanSpace ℝ (Fin (k + 4)), u ≠ 0 →
        ContDiffAt ℝ 1 Z u ∧ inner ℝ u (Z u) = 0 ∧
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (k + 4))) (fderiv ℝ Z u).toLinearMap =
          D u * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 5 ⊕ Fin k))
            (((fderiv ℝ F u).comp (R u)).comp (fderiv ℝ Y (F u))).toLinearMap := by
  intro k F R D Y hn h
  let V := fun v => R v (Y (F v))
  refine ⟨D • V, fun u hu => ?_⟩
  obtain ⟨hF, hR, hleft, hD, hdensity, hY, horth, htang⟩ := h u hu
  have hV : ContDiffAt ℝ 1 V u :=
    hR.clm_apply (hY.comp u (hF.of_le (by norm_num)))
  refine ⟨hD.smul hV, ?_, ?_⟩
  · change fderiv ℝ F u (V u) = Y (F u) at htang
    change ⟪u, D u • V u⟫ = 0
    rw [inner_smul_right,
        inner_fderiv_of_norm_eq hn (hF.differentiableAt (by norm_num)), htang, horth, mul_zero]
  · have hpush : (fun v => fderiv ℝ F v (V v)) =ᶠ[𝓝 u] Y ∘ F := by
      filter_upwards [eventually_ne_nhds hu] with v hv
      obtain ⟨_, _, _, _, _, _, _, htan⟩ := h v hv
      exact htan
    have hdV := hV.differentiableAt one_ne_zero
    rw [divergence_smul (hD.differentiableAt one_ne_zero) hdV, hdensity, ← mul_add,
        trace_pushforward hF hdV (hY.differentiableAt one_ne_zero) hleft hpush]
