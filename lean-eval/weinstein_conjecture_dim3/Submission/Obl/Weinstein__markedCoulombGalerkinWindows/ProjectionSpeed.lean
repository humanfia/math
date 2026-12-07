-- Adapted from this LOT tree, o070/x0171 at deb4397, ProjectionSpeed.lean.
-- Adapted from this LOT tree, o060/0bf9bda at 0bf9bda, ProjectionSpeed.lean.
-- Adapted from this LOT tree, o060/x0157 at f64f0df, ProjectionSpeed.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicPenalty
import Mathlib.Analysis.Calculus.MeanValue

/-! # Time variation of the harmonic penalty -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicForce

open scoped RealInnerProductSpace NNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Weak time derivatives tested only on the harmonic space bound the speed of
the harmonic lift. The original field may have large velocity in other modes. -/
theorem projection_speed (Y : Submodule ℝ V) [Y.HasOrthogonalProjection]
    (u f : ℝ → V) (K : ℝ≥0)
    (tested : ∀ v ∈ Y, ∀ t, HasDerivAt (fun s => ⟪v,u s⟫) ⟪v,f t⟫ t)
    (force : ∀ t, ‖Y.starProjection (f t)‖ ≤ K) :
    LipschitzWith K (fun t => Y.starProjection (u t)) := by
  have inner_proj {v : V} (hv : v ∈ Y) (w : V) : ⟪v,w⟫ = ⟪v,Y.starProjection w⟫ := by
    have h := Submodule.starProjection_inner_eq_zero (K := Y) w v hv
    rw [inner_sub_left,sub_eq_zero] at h
    rw [real_inner_comm w v,real_inner_comm (Y.starProjection w) v]
    exact h
  apply LipschitzWith.of_dist_le_mul
  intro s t
  let v := Y.starProjection (u s) - Y.starProjection (u t)
  have hv : v ∈ Y := Y.sub_mem (Y.starProjection_apply_mem _) (Y.starProjection_apply_mem _)
  have diff (r : ℝ) : ‖⟪v,f r⟫‖ ≤ ‖v‖ * K := by
    rw [inner_proj hv]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (force r) (norm_nonneg v))
  have m := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (tested v hv r).hasDerivWithinAt) (fun r _ => diff r) (x := t) (y := s) trivial trivial
  change ‖⟪v,u s⟫ - ⟪v,u t⟫‖ ≤ _ at m
  rw [inner_proj hv (u s),inner_proj hv (u t),← inner_sub_right,show Y.starProjection (u s) -
    Y.starProjection (u t) = v from rfl,real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg _),sq,mul_assoc] at m
  simp only [dist_eq_norm]
  change ‖v‖ ≤ K * ‖s-t‖
  by_cases h : v = 0
  · rw [h,norm_zero]; positivity
  exact le_of_mul_le_mul_left m (norm_pos_iff.mpr h)

/-- The derivative bound for the radial height is global on the measured Hilbert metric. -/
theorem force_lipschitz : LipschitzWith 2 (HarmonicPenalty.force (V := V)) := by
  apply lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ) (fun x => (HarmonicPenalty.force_derivative x).differentiableAt)
  intro x
  exact_mod_cast HarmonicPenalty.norm_force_derivative x

/-- A Lipschitz penalty coefficient and bounded weak harmonic speed suffice for
the temporal modulus of the full magnetic penalty. -/
theorem ramp_force_speed (Y : Submodule ℝ V) [Y.HasOrthogonalProjection]
    (u f : ℝ → V) (μ : ℝ → ℝ) (K D L : ℝ≥0)
    (tested : ∀ v ∈ Y, ∀ t, HasDerivAt (fun s => ⟪v,u s⟫) ⟪v,f t⟫ t)
    (bound : ∀ t, ‖Y.starProjection (f t)‖ ≤ K) (lip : LipschitzWith D μ) (coeff : ∀ t, |μ t| ≤ L) :
    LipschitzWith (D+L*(2*K)) (fun t => μ t • HarmonicPenalty.force (Y.starProjection (u t))) := by
  let y (t : ℝ) := HarmonicPenalty.force (Y.starProjection (u t))
  have ly : LipschitzWith (2*K) y := force_lipschitz.comp (projection_speed Y u f K tested bound)
  apply LipschitzWith.of_dist_le_mul
  intro s t
  have dec : μ s • y s - μ t • y t = (μ s-μ t) • y s + μ t • (y s-y t) := by
    rw [sub_smul,smul_sub]; abel
  rw [dist_eq_norm]
  change ‖μ s • y s - μ t • y t‖ ≤ _
  rw [dec]
  have h₁ := lip.dist_le_mul s t
  have h₂ := ly.dist_le_mul s t
  rw [dist_eq_norm] at h₁ h₂
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul]
  have m := mul_le_mul h₁ (HarmonicPenalty.norm_force (Y.starProjection (u s))) (norm_nonneg _) (by positivity)
  have n := mul_le_mul (coeff t) h₂ (norm_nonneg _) L.coe_nonneg
  change ‖μ s-μ t‖ * ‖y s‖ + |μ t| * ‖y s-y t‖ ≤ _
  simp only [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat,add_mul,mul_assoc]
  exact add_le_add (by simpa only [mul_one] using m) (by simpa only [NNReal.coe_mul,NNReal.coe_ofNat,mul_assoc] using n)

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicForce
