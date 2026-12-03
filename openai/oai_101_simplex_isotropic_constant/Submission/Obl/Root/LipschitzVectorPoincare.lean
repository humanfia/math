import Submission.Obl.Root.LipschitzGaussianCovariance
import Submission.Obl.Root.GaussianL2MapLimit

/-! Vector-valued Gaussian Poincare for Lipschitz maps. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Submission.Obl.Root.LipschitzVectorPoincare

open Submission.Obl.Entropy__continuous_jacobian_of_l2_limit

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E

lemma memLp_fderiv {F : E → E} {K : NNReal} (hF : LipschitzWith K F) :
    MemLp (fderiv ℝ F) 2 γ := by
  apply MemLp.of_bound (measurable_fderiv ℝ F).aestronglyMeasurable (K:ℝ)
  exact Eventually.of_forall fun x =>
    norm_fderiv_le_of_lip' ℝ K.property (Eventually.of_forall fun y => hF.norm_sub_le y x)

/-- An explicit finite constant suffices for completeness of centered weak
Gaussian gradients. -/
theorem centered_poincare {F : E → E} {K : NNReal} (hF : LipschitzWith K F)
    (hmean : (∫ x, F x ∂γ)=0) :
    (∫ x, ‖F x‖^2 ∂γ) ≤ ((m:ℝ)^2+1)*∫ x, ‖fderiv ℝ F x‖^2 ∂γ := by
  have hF2 := GaussianL2MapLimit.memLp_of_lipschitz hF
  have hD2 := memLp_fderiv hF
  have hp (i : Fin m) : (∫ x, (F x i)^2 ∂γ) ≤
      (m:ℝ)*∫ x, ‖fderiv ℝ F x‖^2 ∂γ := by
    let L : E →L[ℝ] ℝ := EuclideanSpace.proj i
    have hi : (∫ x, L (F x) ∂γ)=0 := by
      rw [L.integral_comp_comm (hF2.integrable (by norm_num)),hmean,map_zero]
    have h := LipschitzGaussianPoincare.centered_poincare (L.lipschitz.comp hF)
      (hF2.continuousLinearMap_comp L) hi
    simp only [Function.comp_def] at h
    have hb (j : Fin m) :
        (∫ x, (fderiv ℝ (fun y => L (F y)) x (PiLp.single 2 j (1:ℝ)))^2 ∂γ) ≤
          ∫ x, ‖fderiv ℝ F x‖^2 ∂γ := by
      apply integral_mono_ae
        (LipschitzGaussianIBP.memLp_coordinate_derivative (L.lipschitz.comp hF) j).integrable_sq
        hD2.norm.integrable_sq
      filter_upwards [LipschitzGaussianCovariance.ae_scalar_derivative hF L j] with x hx
      simp only [Function.comp_def]
      rw [hx]
      rw [← sq_abs (L (fderiv ℝ F x (PiLp.single 2 j (1:ℝ))))]
      apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr
      have he := (PiLp.norm_apply_le (fderiv ℝ F x (PiLp.single 2 j (1:ℝ))) i).trans
        ((fderiv ℝ F x).le_opNorm (PiLp.single 2 j (1:ℝ)))
      simpa only [L,EuclideanSpace.coe_proj,Real.norm_eq_abs,PiLp.norm_single,
        norm_one,mul_one] using he
    exact h.trans (by simpa using! Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb j))
  have he : (∫ x, ‖F x‖^2 ∂γ)=∑ i, ∫ x, (F x i)^2 ∂γ := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    exact integral_finsetSum _ (fun i _ =>
      (hF2.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)).integrable_sq)
  rw [he]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)
  have hz : 0≤∫ x, ‖fderiv ℝ F x‖^2 ∂γ := integral_nonneg fun _ => sq_nonneg _
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  nlinarith

end Submission.Obl.Root.LipschitzVectorPoincare
