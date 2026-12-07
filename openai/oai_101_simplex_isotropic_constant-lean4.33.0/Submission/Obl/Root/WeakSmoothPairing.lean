import Submission.Obl.Root.WeakL2Convergence

/-! Smooth distributional tests determine weak L2 convergence. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology ContDiff

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.WeakL2Derivative

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

theorem pairing_tendsto_of_compact_smooth_tests {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {κ : Type*} {l : Filter κ} {u : κ → E → ℝ} {g : E → ℝ}
    (hu : ∀ n, MemLp (u n) 2 μ) (hg : MemLp g 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ n, (∫ x, (u n x)^2 ∂μ) ≤ C)
    (hlim : ∀ z : E → ℝ, ContDiff ℝ ∞ z → HasCompactSupport z →
      Tendsto (fun n => ∫ x, u n x*z x ∂μ) l (𝓝 (∫ x, g x*z x ∂μ)))
    {y : E → ℝ} (hy : MemLp y 2 μ) :
    Tendsto (fun n => ∫ x, u n x*y x ∂μ) l (𝓝 (∫ x, g x*y x ∂μ)) := by
  let T := {z : E → ℝ // ContDiff ℝ ∞ z ∧ HasCompactSupport z}
  have hz (z : T) : MemLp z.1 2 μ := z.2.1.continuous.memLp_of_hasCompactSupport z.2.2
  let Z (z : T) := (hz z).toLp z.1
  have hb : ∀ᶠ n in l, ‖(hu n).toLp (u n)‖ ≤ Real.sqrt C := Eventually.of_forall fun n => by
    apply (Real.le_sqrt (norm_nonneg _) hC).mpr
    rw [norm_toLp_sq (hu n)]
    exact hbound n
  have hsep : ∀ a b : Lp ℝ 2 μ, (∀ z : T, inner ℝ a (Z z) = inner ℝ b (Z z)) → a = b := by
    intro a b hab
    apply Lp.ext
    apply ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp a).locallyIntegrable (by norm_num)) ((Lp.memLp b).locallyIntegrable (by norm_num))
    intro z hzs hzK
    simpa only [Z,inner_Lp_toLp,smul_eq_mul,mul_comm] using hab (⟨z,hzs,hzK⟩ : T)
  have ht (z : T) : Tendsto (fun n => inner ℝ ((hu n).toLp (u n)) (Z z)) l
      (𝓝 (inner ℝ (hg.toLp g) (Z z))) := by
    simpa only [Z,inner_toLp] using hlim z.1 z.2.1 z.2.2
  simpa only [inner_toLp] using
    WeakHilbertLimit.tendsto_inner_of_separating_tests hb hsep ht (hy.toLp y)

end Submission.Obl.Root.WeakL2Derivative
