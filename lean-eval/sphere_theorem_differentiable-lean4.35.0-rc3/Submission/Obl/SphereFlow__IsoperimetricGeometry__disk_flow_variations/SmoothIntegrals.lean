import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.SetIntegrals

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasureOnCompacts μ]

theorem continuous_setIntegral_of_joint_continuous
    {f : ℝ × X → ℝ} (hf : Continuous f) {K : Set X} (hK : IsCompact K) :
    Continuous (fun s : ℝ => ∫ x in K, f (s, x) ∂μ) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hc := continuousOn_setIntegral_of_compact_cylinder μ hK
    (S := Icc (t - 1) (t + 1)) isCompact_Icc (F := fun s x => f (s, x)) hf.continuousOn
  exact hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

theorem hasDerivAt_setIntegral_of_joint_contDiff
    {f : ℝ × X → ℝ} (hf : ContDiff ℝ 2 f)
    {K : Set X} (hK : IsCompact K) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x in K, f (s, x) ∂μ)
      (∫ x in K, fderiv ℝ f (t, x) (1, 0) ∂μ) t := by
  have hD : Continuous (fun z => fderiv ℝ f z (1, 0)) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  apply hasDerivAt_setIntegral_of_compact_cylinder μ hK
    (F := fun s x => f (s, x)) (D := fun s x => fderiv ℝ f (s, x) (1, 0))
    (t := t) (a := t - 1) (b := t + 1) (by constructor <;> linarith)
    hf.continuous.continuousOn hD.continuousOn
  intro s hs x hx
  exact (hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))

/-- A smooth scalar integrand stays smooth after integrating over a fixed
compact set. Compactness supplies the uniform bounds needed for each derivative. -/
theorem contDiff_setIntegral_of_joint_contDiff
    {f : ℝ × X → ℝ} (hf : ContDiff ℝ ∞ f) {K : Set X} (hK : IsCompact K) :
    ContDiff ℝ ∞ (fun s : ℝ => ∫ x in K, f (s, x) ∂μ) := by
  have hfinite : ∀ n : ℕ, ∀ f : ℝ × X → ℝ, ContDiff ℝ ∞ f →
      ContDiff ℝ n (fun s : ℝ => ∫ x in K, f (s, x) ∂μ) := by
    intro n
    induction n with
    | zero =>
        intro f hf
        exact contDiff_zero.mpr (continuous_setIntegral_of_joint_continuous μ hf.continuous hK)
    | succ n ih =>
        intro f hf
        have hf' : ContDiff ℝ ∞ (fun z => fderiv ℝ f z (1, 0)) :=
          (hf.fderiv_right (by simp)).clm_apply contDiff_const
        have hd (s : ℝ) := hasDerivAt_setIntegral_of_joint_contDiff μ
          (hf.of_le (by simp)) hK s
        have he : deriv (fun s : ℝ => ∫ x in K, f (s, x) ∂μ) =
            (fun s : ℝ => ∫ x in K, fderiv ℝ f (s, x) (1, 0) ∂μ) :=
          funext (fun s => (hd s).deriv)
        rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
          contDiff_succ_iff_deriv]
        refine ⟨fun s => (hd s).differentiableAt, ?_, ?_⟩
        · simp
        · rw [he]
          exact ih _ hf'
  exact contDiff_infty.mpr (fun n => hfinite n f hf)

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
