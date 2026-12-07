import Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse.Parameters

namespace Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse

open Submission.Obl.SphereFlow__PIC2__shifted_cone_step

variable {n : ℕ}

lemma continuous_kn : Continuous (kn : Tensor n → Tensor n) := by
  unfold kn kulkarni ric
  fun_prop

lemma continuous_scal : Continuous (scal : Tensor n → ℝ) := by
  unfold scal
  fun_prop

lemma continuous_deformation (hn : 4 ≤ n) :
    Continuous (fun z : ℝ × Tensor n => deformation (paramA n z.1) (paramB z.1) z.2) := by
  have ha := continuous_paramA hn
  have hb := continuous_paramB
  have hkn := continuous_kn (n := n)
  have hscal := continuous_scal (n := n)
  unfold deformation
  fun_prop

lemma continuousOn_inverse (hn : 4 ≤ n) :
    ContinuousOn (fun z : ℝ × Tensor n => inverse (paramA n z.1) (paramB z.1) z.2)
      (Set.prod (Set.Ioi 0) Set.univ) := by
  have ha := continuous_paramA hn
  have hb := continuous_paramB
  have hkn := continuous_kn (n := n)
  have hscal := continuous_scal (n := n)
  intro z hz
  have hu : 1 + ((n : ℝ) - 2) * paramB z.1 ≠ 0 := (denomB_pos hn hz.1).ne'
  have hk : 1 + 2 * ((n : ℝ) - 1) * paramA n z.1 ≠ 0 := (denomA_pos hn hz.1).ne'
  apply ContinuousAt.continuousWithinAt
  unfold inverse
  fun_prop (disch := assumption)

end Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse
