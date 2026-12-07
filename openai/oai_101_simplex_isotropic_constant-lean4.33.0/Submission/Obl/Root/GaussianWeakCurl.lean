import Submission.Obl.Root.GaussianWeakGradient

open MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.GaussianH1Duality

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E
local notation "e" => fun r : Fin m => (PiLp.single 2 r (1 : ℝ) : E)

noncomputable def adjointTest (r : Fin m) (z : E → ℝ) (x : E) : ℝ :=
  x r*z x-fderiv ℝ z x (e r)

lemma contDiff_adjointTest {z : E → ℝ} (hz : ContDiff ℝ ∞ z) (r : Fin m) :
    ContDiff ℝ ∞ (adjointTest r z) :=
  (((EuclideanSpace.proj r).contDiff.mul hz).sub
    ((hz.fderiv_right (by simp)).clm_apply contDiff_const))

lemma hasCompactSupport_adjointTest {z : E → ℝ} (hz : HasCompactSupport z) (r : Fin m) :
    HasCompactSupport (adjointTest r z) := hz.mul_left.sub (hz.fderiv_apply ℝ (e r))

lemma partial_adjointTest {z : E → ℝ} (hz : ContDiff ℝ ∞ z)
    (a b : Fin m) (x : E) :
    fderiv ℝ (adjointTest b z) x (e a) =
      (if b=a then 1 else 0)*z x + x b*fderiv ℝ z x (e a) -
        fderiv ℝ (fderiv ℝ z) x (e a) (e b) := by
  have hd := hz.differentiable (by simp)
  have hdd : Differentiable ℝ (fderiv ℝ z) :=
    (hz.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have he := ((EuclideanSpace.proj b).hasFDerivAt.mul (hd x).hasFDerivAt).sub
    ((hdd x).hasFDerivAt.clm_apply (hasFDerivAt_const (e b) x))
  change HasFDerivAt (adjointTest b z) _ x at he
  rw [he.fderiv]
  change x b*fderiv ℝ z x (e a) + z x*(e a) b -
    (fderiv ℝ z x 0+fderiv ℝ (fderiv ℝ z) x (e a) (e b)) = _
  simp only [map_zero,zero_add,PiLp.single_apply]
  split_ifs <;> ring

/-- The coordinate Gaussian adjoints commute on compact smooth tests. -/
lemma adjointTest_commute {z : E → ℝ} (hz : ContDiff ℝ ∞ z) (a b : Fin m) :
    adjointTest a (adjointTest b z) = adjointTest b (adjointTest a z) := by
  funext x
  simp only [adjointTest,partial_adjointTest hz]
  have hz2 : ContDiff ℝ 2 z := hz.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤))
  have hs := (hz2.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) (e a) (e b)
  by_cases hab : a=b
  · subst b
    rfl
  · simp only [if_neg hab,if_neg (Ne.symm hab)]
    rw [hs]
    ring

/-- Weak first derivatives have zero Gaussian curl in the distributional sense. -/
lemma weak_gradient_curl {f : E → ℝ} {D : Fin m → E → ℝ}
    (hw : HasWeakGradient f D) (a b : Fin m) {z : E → ℝ}
    (hz : ContDiff ℝ ∞ z) (hzc : HasCompactSupport z) :
    (∫ x, D a x * adjointTest b z x ∂γ) =
      ∫ x, D b x * adjointTest a z x ∂γ := by
  rw [hw a _ (contDiff_adjointTest hz b) (hasCompactSupport_adjointTest hzc b),
    hw b _ (contDiff_adjointTest hz a) (hasCompactSupport_adjointTest hzc a)]
  change (∫ x, f x*adjointTest a (adjointTest b z) x ∂γ) =
    ∫ x, f x*adjointTest b (adjointTest a z) x ∂γ
  rw [adjointTest_commute hz]

end Submission.Obl.Root.GaussianH1Duality
