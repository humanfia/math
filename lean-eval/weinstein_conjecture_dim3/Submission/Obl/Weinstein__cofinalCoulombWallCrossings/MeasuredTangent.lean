-- Adapted from this LOT tree, o070/x0182 at c39ddc1, MeasuredTangent.lean.
-- Adapted from this LOT tree, o063/x0159 at 0409187, MeasuredTangent.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombForcing
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

/-! The measured Coulomb velocity as a principal term, a compact source,
and the actual additional finite gradient. -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric

open scoped RealInnerProductSpace
variable {Y V G : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

theorem included_tangent (j : V →L[ℝ] Y) (e : G →L[ℝ] Y) (σ : Y →L[ℝ] Y) (w : V) :
    j (tangent (j.adjoint.comp (σ.comp e)) w) =
      j w + j (j.adjoint (σ (e (e.adjoint (σ.adjoint (j w)))))) := by
  simp [tangent,scalar,ContinuousLinearMap.adjoint_comp]

/-- A horizontal physical residual has the same principal term after the
finite Coulomb correction. The displayed last term is the entire change
caused by an arbitrary Morse gradient, including its based phase. -/
theorem measured_tangent_decomposition (j : V →L[ℝ] Y) (e : G →L[ℝ] Y) (σ : Y →L[ℝ] Y) (a b : Y)
    (w : V) (space : j (j.adjoint a) = a) (perp : e (e.adjoint a) = 0)
    (horizontal : ∀ z : G, ⟪a+b,e z+σ (e z)⟫ = 0) :
    let L := j.adjoint.comp (σ.comp e)
    j (tangent L (j.adjoint (a+b)+w)) = a +
      CoulombForcing.lower (j.comp j.adjoint) (e.comp e.adjoint) σ b + j (tangent L w) := by
  let C := j.comp j.adjoint
  let E := e.comp e.adjoint
  have self : E.adjoint = E := by simp [E,ContinuousLinearMap.adjoint_comp]
  have hor := CoulombForcing.gauge E σ self (a+b) (fun y => horizontal (e.adjoint y))
  have rel := CoulombForcing.tangent_eq C E σ a b space perp hor
  dsimp only
  rw [← rel]
  simp only [included_tangent,C,E,ContinuousLinearMap.comp_apply,map_add,map_neg,sub_neg_eq_add]
  abel

/-- An arbitrary additional gradient contributes a uniformly small
velocity on a bounded family of phase operators. -/
theorem tangent_bound (L : G →L[ℝ] V) (w : V) :
    ‖tangent L w‖ ≤ (1+‖L‖^2)*‖w‖ := by
  rw [tangent,scalar,map_neg,sub_neg_eq_add]
  calc
    _ ≤ ‖w‖+‖L (L.adjoint w)‖ := norm_add_le ..
    _ ≤ ‖w‖+‖L‖*(‖L.adjoint‖*‖w‖) :=
      add_le_add_right ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (L.adjoint.le_opNorm _) (norm_nonneg L))) _
    _ = _ := by rw [ContinuousLinearMap.adjoint.norm_map]; ring

/-- Variation of the finite metric correction has a uniform modulus on
bounded sets of phase operators and gradient values. -/
theorem tangent_difference (L M : G →L[ℝ] V) (x y : V) {R K : ℝ}
    (hL : ‖L‖ ≤ R) (hM : ‖M‖ ≤ R) (hy : ‖y‖ ≤ K) :
    ‖tangent L x-tangent M y‖ ≤ (1+R^2)*‖x-y‖+2*R*K*‖L-M‖ := by
  have hR := (norm_nonneg L).trans hL
  have eqn : tangent L x-tangent M y =
      tangent L (x-y) + L ((L-M).adjoint y) + (L-M) (M.adjoint y) := by
    simp only [tangent,scalar,map_neg,sub_neg_eq_add,map_sub,sub_apply]
    abel
  have t₀ : ‖tangent L (x-y)‖ ≤ (1+R^2)*‖x-y‖ :=
    (tangent_bound L _).trans (mul_le_mul_of_nonneg_right
      (add_le_add_right (pow_le_pow_left₀ (norm_nonneg L) hL 2) 1) (norm_nonneg _))
  have r₁ : ‖(L-M).adjoint y‖ ≤ ‖L-M‖*K := by
    apply ((L-M).adjoint.le_opNorm y).trans
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  have r₂ : ‖M.adjoint y‖ ≤ R*K :=
    (M.adjoint.le_opNorm y).trans (by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul hM hy (norm_nonneg _) hR)
  have t₁ := (L.le_opNorm ((L-M).adjoint y)).trans (mul_le_mul hL r₁ (norm_nonneg _) hR)
  have t₂ := ((L-M).le_opNorm (M.adjoint y)).trans (mul_le_mul_of_nonneg_left r₂ (norm_nonneg _))
  rw [eqn]
  calc
    _ ≤ (‖tangent L (x-y)‖+‖L ((L-M).adjoint y)‖)+‖(L-M) (M.adjoint y)‖ :=
      (norm_add_le ..).trans (add_le_add_left (norm_add_le ..) _)
    _ ≤ _ := by linarith only [t₀,t₁,t₂]

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
