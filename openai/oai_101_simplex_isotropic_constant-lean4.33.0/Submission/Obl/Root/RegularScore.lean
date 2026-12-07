import Submission.Obl.Root.HessianGradient
import Submission.Obl.Root.HessianTaylor
import Submission.Obl.Entropy__smooth_approximation.Normalization

open Set InnerProductSpace
open scoped NNReal

namespace Submission.Obl.Root
open Submission.Obl.Entropy__smooth_approximation

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

/-- A regular potential is convex, with globally Lipschitz differential. -/
theorem regular_convex_lipschitz_differential {V : E → ℝ} (hV : Regular V) :
    ConvexOn ℝ univ V ∧ ∃ L : NNReal, LipschitzWith L (fderiv ℝ V) := by
  obtain ⟨c,C,hc,hcC,hb⟩ := hV.1.2
  have hC : 0 < C := hc.trans_le hcC
  have hV2 : ContDiff ℝ 2 V :=
    hV.1.1.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤))
  have hlo (x v : E) : 0 ≤ fderiv ℝ (fderiv ℝ V) x v v :=
    (mul_nonneg hc.le (sq_nonneg _)).trans (hb x v).1
  have hgrad : LipschitzWith (Real.toNNReal C) (gradient V) := by
    apply HessianGradient.lipschitz_gradient hV2 hlo
    simpa only [Real.coe_toNNReal C hC.le] using fun x v => (hb x v).2
  constructor
  · refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb' hab
    let z := a • x+b • y
    have hx := HessianTaylor.quadratic_lower hV2
      (c := 0) (by simpa using hlo) z (x-z)
    have hy := HessianTaylor.quadratic_lower hV2
      (c := 0) (by simpa using hlo) z (y-z)
    simp only [add_sub_cancel,zero_div,zero_mul,add_zero] at hx hy
    have hz : a • (x-z)+b • (y-z)=0 := by
      calc
        _ = (a • x+b • y)-(a+b) • z := by module
        _ = 0 := by simp [hab,z]
    have he := congrArg (fderiv ℝ V z) hz
    simp only [map_add,map_smul,map_zero,smul_eq_mul] at he
    change V z ≤ a*V x+b*V y
    have hew := congrArg (fun t : ℝ => t*V z) hab
    nlinarith [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb']
  · refine ⟨Real.toNNReal C,?_⟩
    simpa only [Function.comp_def,toDual_gradient,one_mul] using
      (InnerProductSpace.toDual ℝ E).isometry.lipschitz.comp hgrad

end Submission.Obl.Root
