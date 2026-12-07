-- Adapted from this LOT tree, o070/x0182 at c39ddc1, MetricMorseSource.lean.
-- Adapted from this LOT tree, o063/x0159 at 5d40615, MetricMorseSource.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.MeasuredTangent
import Mathlib.Analysis.Calculus.MeanValue

/-! Smallness of the complete measured Morse force on each finite trial block. -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric

open Set Metric
open scoped NNReal

variable {G V Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Before choosing a Morse perturbation, its gradient tolerance can be chosen to
control both the full measured velocity and its Lipschitz constant. This works with
a different phase operator on every trial window. -/
theorem small_metric_source (j : V →L[ℝ] Y) (contract : ∀ v, ‖j v‖ ≤ ‖v‖)
    (P : V →L[ℝ] G →L[ℝ] V) {N : Set V} (compact : IsCompact N) (convex : Convex ℝ N)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ (w : V → V), (∀ x ∈ N, DifferentiableAt ℝ w x) →
      (∀ x ∈ N, ‖w x‖ ≤ δ ∧ ‖fderiv ℝ w x‖ ≤ δ) →
      let f := fun x => j (tangent (P x) (w x))
      IsCompact (f '' N) ∧ (∀ x ∈ N, ‖f x‖ ≤ ε) ∧ LipschitzOnWith ε.toNNReal f N := by
  obtain ⟨B,hB⟩ := compact.exists_bound_of_continuousOn (f := P) P.continuous.continuousOn
  let R := max B 0
  have hR : 0 ≤ R := le_max_right ..
  have bound (x : V) (hx : x ∈ N) : ‖P x‖ ≤ R := (hB x hx).trans (le_max_left ..)
  let D := 1+R^2+2*R*‖P‖
  have pos : 0 < D := by dsimp only [D]; positivity
  let δ := ε/D
  have hδ : 0 < δ := div_pos hε pos
  have total : D*δ = ε := mul_div_cancel₀ ε pos.ne'
  refine ⟨δ,hδ,?_⟩
  intro w hw small f
  have lipW : LipschitzOnWith δ.toNNReal w N := by
    apply convex.lipschitzOnWith_of_nnNorm_fderiv_le hw
    intro x hx
    change ‖fderiv ℝ w x‖ ≤ (δ.toNNReal : ℝ)
    simpa only [Real.coe_toNNReal _ hδ.le] using (small x hx).2
  have lip : LipschitzOnWith ε.toNNReal f N := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have dw := lipW.dist_le_mul x hx y hy
    rw [dist_eq_norm,dist_eq_norm,Real.coe_toNNReal _ hδ.le] at dw
    have dP : ‖P x-P y‖ ≤ ‖P‖*‖x-y‖ := by simpa only [map_sub] using P.le_opNorm (x-y)
    rw [dist_eq_norm,dist_eq_norm,Real.coe_toNNReal _ hε.le]
    change ‖j _-j _‖ ≤ ε*‖x-y‖
    rw [← j.map_sub]
    calc
      _ ≤ _ := contract _
      _ ≤ (1+R^2)*‖w x-w y‖+2*R*δ*‖P x-P y‖ :=
        tangent_difference _ _ _ _ (bound x hx) (bound y hy) (small y hy).1
      _ ≤ (1+R^2)*(δ*‖x-y‖)+2*R*δ*(‖P‖*‖x-y‖) :=
        add_le_add (mul_le_mul_of_nonneg_left dw (by positivity))
          (mul_le_mul_of_nonneg_left dP (by positivity))
      _ = ε*‖x-y‖ := by rw [← total]; dsimp only [D]; ring
  refine ⟨compact.image_of_continuousOn lip.continuousOn,?_,lip⟩
  intro x hx
  have fac : 1+‖P x‖^2 ≤ D := by
    have sq := pow_le_pow_left₀ (norm_nonneg (P x)) (bound x hx) 2
    dsimp only [D]
    linarith only [sq,mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) hR) (norm_nonneg P)]
  exact (contract _).trans ((tangent_bound _ _).trans
    ((mul_le_mul fac (small x hx).1 (norm_nonneg _) pos.le).trans_eq total))

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
