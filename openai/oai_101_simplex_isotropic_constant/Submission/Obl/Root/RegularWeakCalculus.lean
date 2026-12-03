import Submission.Obl.Root.NormalizedWeakFields
import Submission.Obl.Root.HessianTaylor
import Submission.Obl.Root.FiniteDifferenceSupport

/-! Discharging the score and ellipticity hypotheses of weak transport calculus. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.RegularWeakCalculus

open Submission.Obl.Entropy__smooth_approximation

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "γ" => stdGaussian E

/-- The regular-potential assumptions imply convexity and a globally Lipschitz
score, exactly as required by the Gaussian weak derivative construction. -/
theorem regular_score {V : E → ℝ} (hV : Regular V) :
    ContDiff ℝ 1 V ∧ ConvexOn ℝ univ V ∧ ∃ B : NNReal, LipschitzWith B (fderiv ℝ V) := by
  have hV1 : ContDiff ℝ 1 V := hV.1.1.of_le (by simp)
  have hV2 : ContDiff ℝ 2 V := hV.1.1.of_le
    (by exact WithTop.coe_le_coe.mpr (le_top : (2:ENat) ≤ ⊤))
  obtain ⟨c,C,hc,hcC,hbounds⟩ := hV.1.2
  have hC : 0<C := hc.trans_le hcC
  have ht (x z : E) : V x+fderiv ℝ V x (z-x)≤V z := by
    have hh := HessianTaylor.quadratic_lower hV2 (fun x v => (hbounds x v).1) x (z-x)
    rw [add_sub_cancel] at hh
    have hn : 0≤c/2*‖z-x‖^2 := mul_nonneg (by positivity) (sq_nonneg _)
    linarith
  have hconv : ConvexOn ℝ univ V := by
    apply LipschitzSupport.convexOn_of_monotone_fderiv (hV1.differentiable one_ne_zero)
    intro x y
    have hh := ht x y
    have he : y-x=-(x-y) := by abel
    rw [he,map_neg] at hh
    simp only [ContinuousLinearMap.sub_apply]
    linarith [ht y x]
  have hg : LipschitzWith (Real.toNNReal (2*C)) (gradient V) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_eq_norm,Real.coe_toNNReal (2*C) (by positivity)] using
      FiniteDifferenceSupport.supporting_vectors_lipschitz hC
        (HessianTaylor.central_upper hV2 (fun x v => (hbounds x v).2))
        (fun z => by rw [inner_gradient_left]; exact ht x z)
        (fun z => by rw [inner_gradient_left]; exact ht y z)
  refine ⟨hV1,hconv,Real.toNNReal (2*C),?_⟩
  have hh := (InnerProductSpace.toDual ℝ E).lipschitz.comp hg
  simpa only [one_mul,toDual_comp_gradient] using hh

/-- Every packaged normalized weak transport supplies the measurable uniformly
elliptic Jacobian required by the weak parameter chain theorem. -/
theorem normalized_jacobian {V : E → ℝ} (T : NormalizedWeakTransport V) :
    ∃ c L : ℝ, 0<c ∧ 0≤L ∧
      AEStronglyMeasurable (coordinateJacobian (gradient T.potential)) volume ∧
      ∀ᵐ x ∂volume,
        HasFDerivAt T.transport
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (coordinateJacobian (gradient T.potential) x)) x ∧
        (coordinateJacobian (gradient T.potential) x).PosDef ∧
        c • (1:Mat)≤coordinateJacobian (gradient T.potential) x ∧
        ‖coordinateJacobian (gradient T.potential) x‖≤L := by
  obtain ⟨c,L,hc,hs⟩ := T.spectral_bounds
  refine ⟨c,L,hc,L.coe_nonneg,(stronglyMeasurable_coordinateJacobian _).aestronglyMeasurable,?_⟩
  apply WeakGaussianTransport.volume_absolutelyContinuous_gaussian.ae_le
  filter_upwards [hs,T.derivative,T.jacobian_ae_eq] with x hx hd he
  refine ⟨?_,hx.1,?_,matrix_norm_le_of_positive_spectrum hx.1.isHermitian hc L.coe_nonneg hx.2⟩
  · rw [T.transport_eq,he]
    exact hd
  · have hh : algebraMap ℝ Mat c≤coordinateJacobian (gradient T.potential) x :=
      (algebraMap_le_iff_le_spectrum hx.1.isHermitian.isSelfAdjoint).mpr
        (fun z hz => (hx.2 hz).1)
    simpa only [Algebra.algebraMap_eq_smul_one] using hh

end Submission.Obl.Root.RegularWeakCalculus
