import Submission.Obl.Root.GaussianWeakDerivativeLimit

/-! Pointwise convergence with a common Lipschitz constant implies Gaussian
mean-square convergence. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.GaussianL2MapLimit

variable {m : ℕ} {α Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E

lemma norm_le_growth {F : E → Y} {K : NNReal} (hF : LipschitzWith K F) (x : E) :
    ‖F x‖ ≤ (K:ℝ)*‖x‖+‖F 0‖ := by
  calc
    _ ≤ ‖F x-F 0‖+‖F 0‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := by simpa only [sub_zero] using! add_le_add (hF.norm_sub_le x 0) (le_refl ‖F 0‖)

/-- Every globally Lipschitz map has a finite Gaussian second moment. -/
theorem memLp_of_lipschitz {F : E → Y} {K : NNReal} (hF : LipschitzWith K F) :
    MemLp F 2 γ := by
  have hi : MemLp (fun x : E => ‖x‖) 2 γ := IsGaussian.memLp_two_id.norm
  have hb : MemLp (fun x : E => (K:ℝ)*‖x‖+‖F 0‖) 2 γ :=
    (hi.const_mul (K:ℝ)).add (memLp_const _)
  exact hb.mono' hF.continuous.aestronglyMeasurable (Eventually.of_forall (norm_le_growth hF))

/-- The Gaussian tails turn pointwise convergence of uniformly Lipschitz maps
into convergence in mean square. -/
theorem integral_sq_tendsto {l : Filter α} [l.IsCountablyGenerated]
    {F : α → E → Y} {G : E → Y} {K : NNReal}
    (hF : ∀ n, LipschitzWith K (F n)) (hG : LipschitzWith K G)
    (hlim : ∀ x, Tendsto (fun n => F n x) l (𝓝 (G x))) :
    Tendsto (fun n => ∫ x, ‖F n x-G x‖^2 ∂γ) l (𝓝 0) := by
  have hzero : ∀ᶠ n in l, ‖F n 0‖ ≤ ‖G 0‖+1 :=
    ((hlim 0).norm.eventually (eventually_le_nhds (by linarith : ‖G 0‖ < ‖G 0‖+1)))
  let B : E → ℝ := fun x => 2*(K:ℝ)*‖x‖+2*‖G 0‖+1
  have hB : MemLp B 2 γ := by
    have hi : MemLp (fun x : E => ‖x‖) 2 γ := IsGaussian.memLp_two_id.norm
    exact ((hi.const_mul (2*(K:ℝ))).add (memLp_const (2*‖G 0‖))).add (memLp_const 1)
  have hbound : ∀ᶠ n in l, ∀ᵐ x ∂γ, ‖‖F n x-G x‖^2‖ ≤ B x^2 := by
    filter_upwards [hzero] with n hn
    exact Eventually.of_forall fun x => by
      have hb : ‖F n x-G x‖ ≤ B x := by
        have hnF := norm_le_growth (hF n) x
        have hnG := norm_le_growth hG x
        have ht := norm_sub_le (F n x) (G x)
        dsimp [B]
        linarith
      have hb0 : 0 ≤ B x := (norm_nonneg _).trans hb
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact (sq_le_sq₀ (norm_nonneg _) hb0).mpr hb
  have hh := tendsto_integral_filter_of_dominated_convergence (fun x => B x^2)
    (μ := γ) (F := fun n x => ‖F n x-G x‖^2) (f := fun _ => (0:ℝ))
    (Eventually.of_forall fun n => ((hF n).continuous.sub hG.continuous).norm.pow 2 |>.aestronglyMeasurable)
    hbound hB.integrable_sq (Eventually.of_forall fun x => by
      simpa only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using
        ((hlim x).sub (tendsto_const_nhds (x := G x))).norm.pow 2)
  simpa only [integral_zero] using hh

end Submission.Obl.Root.GaussianL2MapLimit
