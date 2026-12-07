-- Adapted from this LOT tree, o070/x0171 at deb4397, HarmonicTransition.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, HarmonicTransition.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CappedProfile
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicWall

/-! A broad harmonic transition and its time-dependent force coefficient. -/

noncomputable section

namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows
namespace HarmonicWall

open Set Filter
open scoped Topology ContDiff

/-- The height of the outer wall is prescribed first. Broadening the
transition controls the additional harmonic force and its first derivative. -/
structure Transition (A R η : ℝ) where
  outer : ℝ
  outer_gt : R < outer
  k : ℝ → ℝ
  smooth : ContDiff ℝ ∞ k
  inner_eq : ∀ h ≤ R, k h = 0
  outer_eq : ∀ h ≥ outer, k h = 2*A
  range : ∀ h, k h ∈ Icc 0 (2*A)
  slope : ∀ h, deriv k h ∈ Icc 0 η
  curvature : ∀ h, |deriv (deriv k) h| ≤ η

theorem transition_of_bound (A R : ℝ) (hA : 0 < A) {η : ℝ} (hη : 0 < η) {J : ℝ}
    (hJ : ∀ h, |deriv (deriv CappedProfile.step) h| ≤ J) : Nonempty (Transition A R η) := by
  let M := max 2 J
  have hM : 2 ≤ M := le_max_left _ _
  have hAM : 0 < 2*A*M := by positivity
  let d := min 1 (η / (2*A*M))
  have hd : 0 < d := lt_min one_pos (div_pos hη hAM)
  have hd1 : d ≤ 1 := min_le_left _ _
  have hde : 2*A*M*d ≤ η := by
    rw [mul_comm,← le_div_iff₀ hAM]
    exact min_le_right _ _
  let p (h : ℝ) := d*(h-R)
  let k (h : ℝ) := 2*A*CappedProfile.step (p h)
  have dp (h : ℝ) : HasDerivAt p d h := by simpa [p] using ((hasDerivAt_id h).sub_const R).const_mul d
  have dstep (t : ℝ) := (CappedProfile.smooth.differentiable (by simp) t).hasDerivAt
  have dk (h : ℝ) : deriv k h = 2*A*(deriv CappedProfile.step (p h)*d) :=
    ((dstep (p h)).comp h (dp h) |>.const_mul (2*A)).deriv
  have ddstep := (CappedProfile.smooth.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).differentiable_deriv_two
  have ddk (h : ℝ) : deriv (deriv k) h = 2*A*(deriv (deriv CappedProfile.step) (p h)*d*d) := by
    rw [funext dk]
    exact ((((ddstep (p h)).hasDerivAt.comp h (dp h)).mul_const d).const_mul (2*A)).deriv
  refine ⟨⟨R+1/d, by linarith [one_div_pos.mpr hd], k, contDiff_const.mul
    (CappedProfile.smooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))), ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro h hh
    simp [k,CappedProfile.left (show p h ≤ 0 from mul_nonpos_of_nonneg_of_nonpos hd.le (by linarith))]
  · intro h hh
    have h1 : 1 ≤ (h-R)*d := (div_le_iff₀ hd).mp (by linarith)
    simp [k,CappedProfile.right (show 1 ≤ p h by simpa only [p,mul_comm d] using h1)]
  · intro h
    obtain ⟨hn,h1⟩ := CappedProfile.range_step (p h)
    exact ⟨mul_nonneg (by positivity) hn,(mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*A)).trans_eq
      (mul_one _)⟩
  · intro h
    rw [dk]
    obtain ⟨hn,h1⟩ := CappedProfile.speed (p h)
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ 2*A*(M*d) := by gcongr; exact h1.trans hM
      _ ≤ η := by linarith only [hde]
  · intro h
    simp only [ddk,abs_mul,abs_of_nonneg hd.le,abs_of_nonneg hA.le,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    calc
      _ ≤ 2*A*(M*d*1) := by gcongr; exact (hJ _).trans (le_max_right _ _)
      _ ≤ η := by linarith only [hde]

/-- Along a constrained auxiliary trajectory the new radial multiplier has
a uniform derivative bound even when the cubic barrier is very high. -/
theorem coefficient_derivative {A R η : ℝ} (p : Transition A R η) (hA : 0 ≤ A)
    {s h : ℝ → ℝ} {t v D : ℝ} (hs : s t ∈ Icc (-2:ℝ) 2)
    (ds : HasDerivAt s (velocity A (p.k (h t)) (s t)) t) (dh : HasDerivAt h v t)
    (hv : |v| ≤ D) :
    |(s t+2)*deriv p.k (h t)| ≤ 4*η ∧
    |deriv (fun u => (s u+2)*deriv p.k (h u)) t| ≤ 5*A*η+4*η*D := by
  obtain ⟨hn,hη⟩ := p.slope (h t)
  have hη₀ : 0 ≤ η := hn.trans hη
  have hD : 0 ≤ D := (abs_nonneg _).trans hv
  have hspos : 0 ≤ s t+2 := by linarith [hs.1]
  have hs4 : s t+2 ≤ 4 := by linarith [hs.2]
  have hsq : (s t)^2 ≤ 4 := by nlinarith [mul_nonneg (show 0 ≤ 2-s t by linarith [hs.2]) hspos]
  have hspeed : |velocity A (p.k (h t)) (s t)| ≤ 5*A := by
    rw [abs_le,velocity]
    obtain ⟨hk0,hk1⟩ := p.range (h t)
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hsq hA, mul_nonneg hA (sq_nonneg (s t))]
  have dk := ((p.smooth.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).differentiable_deriv_two (h t)).hasDerivAt
  have db := ((ds.add_const 2).mul (dk.comp t dh)).deriv
  change deriv (fun u => (s u+2)*deriv p.k (h u)) t = _ at db
  simp only [Function.comp_apply] at db
  rw [db,abs_mul,abs_of_nonneg hspos,abs_of_nonneg hn]
  refine ⟨by gcongr,?_⟩
  apply (abs_add_le ..).trans
  simp only [abs_mul,abs_of_nonneg hn,abs_of_nonneg hspos]
  calc
    _ ≤ 5*A*η+4*(η*D) := by gcongr; exact p.curvature _
    _ = _ := by ring

end HarmonicWall
end Submission.Obl.Weinstein__markedCoulombGalerkinWindows
