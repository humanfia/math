import Submission.Obl.Root.WeakDerivativeLimit

open MeasureTheory Filter Topology
open scoped BigOperators

namespace Submission.Obl.Root

noncomputable def coordinateJacobian {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => (fderiv ℝ F x (PiLp.single 2 j 1)) i

lemma coordinateJacobian_eq_scalar_fderiv {m : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hF : ContDiff ℝ 1 F) (x : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    coordinateJacobian F x i j = fderiv ℝ (fun y => F y i) x (PiLp.single 2 j 1) := by
  have h := (EuclideanSpace.proj i).hasFDerivAt.comp x
    ((hF.differentiable one_ne_zero).differentiableAt.hasFDerivAt)
  change HasFDerivAt (fun y => F y i) _ x at h
  rw [h.fderiv]
  rfl

lemma continuous_coordinateJacobian {m : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hF : ContDiff ℝ 1 F) : Continuous (coordinateJacobian F) := by
  unfold coordinateJacobian
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (EuclideanSpace.proj i).continuous.comp
    ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const)

/-- Locally uniform transport maps have weakly convergent Jacobians against
arbitrary compact `C¹` matrix tests, with the full noncommuting trace pairing. -/
theorem tendsto_integral_jacobian_trace_of_locallyUniform
    {m : ℕ} {α : Type*} {l : Filter α}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {Fn : α → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {Ψ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    (hF : ContDiff ℝ 1 F) (hFn : ∀ n, ContDiff ℝ 1 (Fn n))
    (hΨ : ∀ i j, ContDiff ℝ 1 (fun x => Ψ x i j))
    (hΨc : ∀ i j, HasCompactSupport (fun x => Ψ x i j))
    (hlim : TendstoLocallyUniformly Fn F l) :
    Tendsto (fun n => ∫ x, (Ψ x * coordinateJacobian (Fn n) x).trace) l
      (𝓝 (∫ x, (Ψ x * coordinateJacobian F x).trace)) := by
  have ht (i j : Fin m) :
      Tendsto (fun n => ∫ x, Ψ x i j * coordinateJacobian (Fn n) x j i) l
        (𝓝 (∫ x, Ψ x i j * coordinateJacobian F x j i)) := by
    have h := tendsto_integral_fderiv_mul_of_locallyUniform
      (μ := volume) (fun n => (EuclideanSpace.proj j).contDiff.comp (hFn n))
      ((EuclideanSpace.proj j).contDiff.comp hF) (hΨ i j) (hΨc i j)
      ((EuclideanSpace.proj j).uniformContinuous.comp_tendstoLocallyUniformly hlim)
      (PiLp.single 2 i 1)
    change Tendsto (fun n => ∫ x,
      fderiv ℝ (fun y => Fn n y j) x (PiLp.single 2 i 1) * Ψ x i j) l
      (𝓝 (∫ x, fderiv ℝ (fun y => F y j) x (PiLp.single 2 i 1) * Ψ x i j)) at h
    simpa only [← coordinateJacobian_eq_scalar_fderiv (hFn _),
      ← coordinateJacobian_eq_scalar_fderiv hF, mul_comm] using h
  have hi (G) (hG : ContDiff ℝ 1 G) (i j : Fin m) :
      Integrable (fun x => Ψ x i j * coordinateJacobian G x j i) volume := by
    apply ((hΨ i j).continuous.mul
      ((continuous_apply i).comp ((continuous_apply j).comp
        (continuous_coordinateJacobian hG)))).integrable_of_hasCompactSupport
    exact (hΨc i j).mul_right
  have he (G) (hG : ContDiff ℝ 1 G) :
      (∫ x, (Ψ x * coordinateJacobian G x).trace) =
        ∑ i, ∑ j, ∫ x, Ψ x i j * coordinateJacobian G x j i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi G hG i j))]
    apply Finset.sum_congr rfl
    intro i _
    exact integral_finsetSum _ (fun j _ => hi G hG i j)
  simp_rw [he _ (hFn _), he _ hF]
  exact tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ => ht i j))

end Submission.Obl.Root
