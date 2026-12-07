/-
Adapted from the same LOT tree, obligation o017, session x0044, commit b04cbd5,
Submission/Obl/hs304_connected_abelian_padic/Averaging.lean.
Only the module path and namespace have been changed.
-/

import Submission.Obl.hs304_compact_characters_separate.AbstractCharacters
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral

namespace Submission.Obl.hs304_compact_characters_separate

open scoped Topology InnerProductSpace
open MeasureTheory InnerProductSpace ContinuousLinearMap

noncomputable section

variable {K E : Type*} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem continuous_rankOne {X : Type*} [TopologicalSpace X] {f g : X → E}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => rankOne ℂ (f x) (g x) := by
  simp only [rankOne_def']
  exact ((toSpanSingletonLIE ℂ E).continuous.comp hf).clm_comp ((innerSL ℂ).continuous.comp hg)

variable (μ : Measure K) [IsFiniteMeasure μ]
  (ρ : K →* (E →L[ℂ] E)) (hcρ : ∀ v, Continuous fun g => ρ g v)

/-- Haar average of the rank-one operator associated to an orbit vector. -/
def averagedRankOne (v : E) : E →L[ℂ] E :=
  ∫ y, rankOne ℂ (ρ y v) (ρ y v) ∂μ

include hcρ μ

theorem integrable_rankOne (v : E) :
    Integrable (fun y => rankOne ℂ (ρ y v) (ρ y v)) μ :=
  (continuous_rankOne (hcρ v) (hcρ v)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem averagedRankOne_selfAdjoint (v : E) : IsSelfAdjoint (averagedRankOne μ ρ v) := by
  change (averagedRankOne μ ρ v).adjoint = averagedRankOne μ ρ v
  have h := integral_comp_commSL (by simp)
    (adjoint.toContinuousLinearEquiv.toContinuousLinearMap :
      (E →L[ℂ] E) →L⋆[ℂ] (E →L[ℂ] E)) (integrable_rankOne μ ρ hcρ v)
  change (∫ y, (rankOne ℂ (ρ y v) (ρ y v)).adjoint ∂μ) =
    (averagedRankOne μ ρ v).adjoint at h
  simpa only [adjoint_rankOne, averagedRankOne] using h.symm

variable [μ.IsMulLeftInvariant]

theorem averagedRankOne_conjugate (hρ : ∀ g, ρ g ∈ unitary (E →L[ℂ] E)) (v : E) (g : K) :
    ρ g * averagedRankOne μ ρ v * star (ρ g) = averagedRankOne μ ρ v := by
  have hf := integrable_rankOne μ ρ hcρ v
  calc
    ρ g * averagedRankOne μ ρ v * star (ρ g) =
        ∫ y, ρ g * rankOne ℂ (ρ y v) (ρ y v) * star (ρ g) ∂μ := by
      rw [integral_mul_const_of_integrable (hf.const_mul _),
        integral_const_mul_of_integrable hf]
      rfl
    _ = ∫ y, rankOne ℂ (ρ (g * y) v) (ρ (g * y) v) ∂μ := by
      congr 1
      ext y
      simp only [map_mul, mul_apply, mul_def, comp_rankOne, rankOne_comp,
        star_eq_adjoint, adjoint_adjoint, comp_apply]
    _ = averagedRankOne μ ρ v := integral_mul_left_eq_self (μ := μ)
      (fun y => rankOne ℂ (ρ y v) (ρ y v)) g

theorem averagedRankOne_commute (hρ : ∀ g, ρ g ∈ unitary (E →L[ℂ] E)) (v : E) (g : K) :
    Commute (ρ g) (averagedRankOne μ ρ v) := by
  have h := congrArg (fun T => T * ρ g) (averagedRankOne_conjugate μ ρ hcρ hρ v g)
  change ρ g * averagedRankOne μ ρ v = averagedRankOne μ ρ v * ρ g
  simpa only [mul_assoc, (hρ g).1, mul_one] using h

theorem continuous_mul_averagedRankOne (v : E) :
    Continuous fun g => ρ g * averagedRankOne μ ρ v := by
  let F : C(K, C(K, E →L[ℂ] E)) :=
    (⟨fun q : K × K => rankOne ℂ (ρ (q.2 * q.1) v) (ρ q.1 v),
      continuous_rankOne ((hcρ v).comp (continuous_snd.mul continuous_fst))
        ((hcρ v).comp continuous_fst)⟩ : C(K × K, E →L[ℂ] E)).curry
  have hFint : Integrable (fun y => F y) μ :=
    F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcont : Continuous fun g => ∫ y, rankOne ℂ (ρ (g * y) v) (ρ y v) ∂μ := by
    exact (∫ y, F y ∂μ).continuous.congr fun g => ContinuousMap.integral_apply hFint g
  apply hcont.congr
  intro g
  rw [averagedRankOne, ← integral_const_mul_of_integrable (integrable_rankOne μ ρ hcρ v)]
  congr 1
  ext y
  simp only [map_mul, mul_apply, mul_def, comp_rankOne, comp_apply]

variable [μ.IsOpenPosMeasure]

theorem sub_one_mul_averagedRankOne_ne_zero (v : E) (x : K) (hx : ρ x v ≠ v) :
    (ρ x - 1) * averagedRankOne μ ρ v ≠ 0 := by
  let a := ρ x - 1
  let b := averagedRankOne μ ρ v
  have hb : star b = b := averagedRankOne_selfAdjoint μ ρ hcρ v
  have hv : a v ≠ 0 := by
    change ρ x v - v ≠ 0
    exact sub_ne_zero.mpr hx
  intro hz
  change a * b = 0 at hz
  have hstar : b * star a = 0 := by simpa only [star_mul, hb, star_zero] using congrArg star hz
  let u := star a (a v)
  have hbu : b u = 0 := by
    change (b * star a) (a v) = 0
    rw [hstar, zero_apply]
  let L : (E →L[ℂ] E) →L[ℂ] ℂ := (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ E u)
  have heq : ∫ y, ‖inner ℂ (ρ y v) u‖ ^ 2 ∂μ = 0 := by
    have h := L.integral_comp_comm (integrable_rankOne μ ρ hcρ v)
    have hL (y : K) : L (rankOne ℂ (ρ y v) (ρ y v)) =
        ((‖inner ℂ (ρ y v) u‖ ^ 2 : ℝ) : ℂ) := by
      simp only [L, coe_comp, Function.comp_apply, innerSL_apply_apply,
        ContinuousLinearMap.apply_apply, rankOne_apply, inner_smul_right]
      rw [← inner_conj_symm, Complex.conj_mul']
      simp [norm_inner_symm]
    simp only [hL, integral_complex_ofReal] at h
    have hzL : L b = 0 := by simp [L, hbu]
    have h' : ((∫ y, ‖inner ℂ (ρ y v) u‖ ^ 2 ∂μ : ℝ) : ℂ) = 0 := h.trans hzL
    exact_mod_cast h'
  have hcont : Continuous fun y => ‖inner ℂ (ρ y v) u‖ ^ 2 :=
    ((hcρ v).inner continuous_const).norm.pow 2
  have hpos : 0 < ∫ y, ‖inner ℂ (ρ y v) u‖ ^ 2 ∂μ :=
    integral_pos_of_integrable_nonneg_nonzero hcont
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun y => sq_nonneg _) (x := 1) (by
        simp only [map_one, one_apply_eq_self, ne_eq, pow_eq_zero_iff (by decide : 2 ≠ 0), norm_eq_zero]
        change inner ℂ v (a.adjoint (a v)) ≠ 0
        rw [adjoint_inner_right, inner_self_ne_zero]
        exact hv)
  exact (ne_of_gt hpos) heq

/-- A strongly continuous unitary representation separates any element which moves a vector
by a continuous circle-valued character. -/
theorem character_of_unitary_representation
    (hρ : ∀ g, ρ g ∈ unitary (E →L[ℂ] E))
    (v : E) (x : K) (hx : ρ x v ≠ v) :
    ∃ χ : K →ₜ* Circle, χ x ≠ 1 :=
  character_of_smoothing ρ hρ (averagedRankOne μ ρ v)
    (averagedRankOne_selfAdjoint μ ρ hcρ v)
    (averagedRankOne_commute μ ρ hcρ hρ v)
    (continuous_mul_averagedRankOne μ ρ hcρ v) x
    (sub_one_mul_averagedRankOne_ne_zero μ ρ hcρ v x hx)

end
end Submission.Obl.hs304_compact_characters_separate
