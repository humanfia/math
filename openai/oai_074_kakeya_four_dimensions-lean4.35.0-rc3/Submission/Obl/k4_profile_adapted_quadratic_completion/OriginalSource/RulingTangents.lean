import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.QuadraticRows
import Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.Tangency

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open MeasureTheory Set MvPolynomial
open Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
open Submission.Lib.K4CubicTests
noncomputable section

def AtlasData.rulingResidual {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (v : Fin a.n) : Poly := residualTest (p.test (a.original v)) (a.potential v) 0

section Actual
variable {W : ℕ} {p : OriginalPath W} {a : AtlasData p}
    {Nk L : ℝ} {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ}
    {m : ℕ} {s : ℕ → ℝ} {gain : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s gain Mf Df 2 α e H)

include ha in
theorem AtlasData.Valid.rulingResidual_degree (v : Fin a.n) :
    (a.rulingResidual v).totalDegree ≤ 2 := by
  have hc := (ha.2.2.2.2.2.2.2.2.1 v).2
  exact residualTest_degree hc.1.2.2.2.2.1 hc.2.2.2.2.2.1 0

include ha in
/-- The ACTUAL frozen counted derivative floor supplies the homogeneous
ruling tangent's hidden denominator. No later conditional prior is used. -/
theorem AtlasData.Valid.ruling_hidden_tangent_floor (hNk : 0 < Nk)
    (v : Fin a.n) (z : Incidence) (hz : z ∈ a.counted v) :
    B (p.world (a.original v))/(2*Nk^α) ≤
      |tangentCoefficient (a.rulingResidual v) (point z.1 z.2) 3| := by
  have hc := (ha.2.2.2.2.2.2.2.2.1 v).2.1
  have hsource := (hc.2.2.2.2.2.2.2.2.2.2.1 z hz).2.2.2
  have hderiv : pderiv (3 : Fin 4) (a.rulingResidual v) = pderiv 3 (p.test (a.original v)) := by
    exact Submission.Lib.K4ContactNormalization.pderiv_baseCalibratedTest _ _
  apply tangent_hidden_floor (a.rulingResidual v) (ha.rulingResidual_degree v)
    (point z.1 z.2) (Real.rpow_pos_of_pos hNk α)
  rwa [hderiv]

include ha in
/-- The actual atlas own-fit supplies a small homogeneous tangent on
EVERY original line and at EVERY original block time. -/
theorem AtlasData.Valid.ruling_tangent_bound (v : Fin a.n) (l : Trajectory)
    (hl : l ∈ a.assigned v) (t : ℝ)
    (ht : t ∈ Icc ((p.bin (a.original v) : ℝ)/(2:ℝ)^p.T a.level)
      (((p.bin (a.original v):ℝ)+1)/(2:ℝ)^p.T a.level)) :
    |∑ i, tangentCoefficient (a.rulingResidual v) (point l t) i*trajectoryDirection l i| ≤
      13*(Nk^α*delta Nk (p.r a.level+e*(Real.log ((2:ℝ)^p.T a.level)/Real.log Nk)))*
        (2:ℝ)^p.T a.level := by
  have hf := ha.quadratic_own_first_test v l hl t ht
  rw [residualTest_directional_independent] at hf
  have he : eval (point l t)
      (polynomialDirectionalDerivative (trajectoryDirection l) (a.rulingResidual v)) =
      2*∑ i, tangentCoefficient (a.rulingResidual v) (point l t) i*trajectoryDirection l i := by
    simp only [polynomialDirectionalDerivative,map_sum,map_mul,eval_C]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← two_tangentCoefficient (a.rulingResidual v) (ha.rulingResidual_degree v) (point l t) i]
    ring
  change |eval (point l t)
    (polynomialDirectionalDerivative (trajectoryDirection l) (a.rulingResidual v))| ≤ _ at hf
  rw [he,abs_mul] at hf
  norm_num only [abs_of_pos (by norm_num : (0:ℝ)<2)] at hf
  nlinarith

end Actual
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
