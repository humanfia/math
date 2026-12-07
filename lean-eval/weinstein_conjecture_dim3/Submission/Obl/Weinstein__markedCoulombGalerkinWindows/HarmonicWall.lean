-- Adapted from this LOT tree, o070/x0171 at deb4397, HarmonicWall.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, HarmonicWall.lean.
import Mathlib

/-! An auxiliary real Morse coordinate confines the harmonic lift. Its
coupling to the harmonic equation can be made arbitrarily small. -/

noncomputable section

namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows
namespace HarmonicWall

open Set Filter Function
open scoped ContDiff Topology

/-- Contribution to the base action. Here `k` is zero in the tested harmonic
region and constant equal to `2*A` outside a broad transition interval. -/
def potential (A k s : ℝ) := A * (s-1)^2 * (s+2) / 3 + (s+2)*k

def velocity (A k s : ℝ) := -(A * (s^2-1) + k)

theorem nonneg {A k s : ℝ} (hA : 0 ≤ A) (hk : 0 ≤ k) (hs : -2 ≤ s) :
    0 ≤ potential A k s := by
  unfold potential
  have := show 0 ≤ s+2 by linarith
  positivity

theorem derivative (A k s : ℝ) :
    HasDerivAt (potential A k) (-velocity A k s) s := by
  unfold potential velocity
  convert ((((hasDerivAt_id s).sub_const 1).pow 2).const_mul A |>.mul ((hasDerivAt_id s).add_const 2)
    |>.div_const 3).add (((hasDerivAt_id s).add_const 2).mul_const k) using 1 <;> first | rfl | (dsimp; ring)

theorem second_derivative (A k s : ℝ) : deriv (deriv (potential A k)) s = 2*A*s := by
  rw [show deriv (potential A k) = fun z => -velocity A k z from funext (fun z => (derivative A k z).deriv)]
  simp [velocity]
  ring

@[simp] theorem physical_value (A : ℝ) : potential A 0 1 = 0 := by simp [potential]

@[simp] theorem upper_value (A : ℝ) : potential A 0 (-1) = 4*A/3 := by unfold potential; ring

theorem low_critical {A μ₀ μ R h k s v D V : ℝ} (hA : 0 < A) (hμ₀ : 0 < μ₀)
    (hμ : μ₀ ≤ μ) (hh : 0 ≤ h) (hk : 0 ≤ k) (hinner : h < R → k = 0)
    (hs : -2 ≤ s) (hv : -D ≤ v) (hR : V+D < μ₀*R) (hhigh : V+D < 4*A/3)
    (hc : velocity A k s = 0) (hlow : v + μ*h + potential A k s ≤ V) :
    h < R ∧ s = 1 ∧ potential A k s = 0 ∧ 0 < deriv (deriv (potential A k)) s := by
  have hμh : μ₀*h ≤ μ*h := by gcongr
  have hwall := nonneg hA.le hk hs
  have hinside : h < R := by
    by_contra! hout
    have := mul_le_mul_of_nonneg_left hout hμ₀.le
    linarith
  obtain rfl := hinner hinside
  have hroot : s = -1 ∨ s = 1 := by
    simp only [velocity,add_zero,neg_eq_zero,mul_eq_zero,hA.ne',false_or,sub_eq_zero] at hc
    rcases sq_eq_one_iff.mp hc with h | h <;> simp [h]
  have hpen : 0 ≤ μ*h := mul_nonneg (hμ₀.le.trans hμ) hh
  rcases hroot with rfl | rfl
  · rw [upper_value] at hlow
    linarith
  · exact ⟨hinside,rfl,physical_value _,by rw [second_derivative]; positivity⟩

/-- Both faces of the scalar interval are transverse. Far outside the
transition interval the scalar drops by at least five in one unit of time.
The harmonic speed bound turns this observation into an interior radius for
every entire trajectory confined to the closed block. -/
theorem interior_of_entire {A R D : ℝ} (hA : 5 ≤ A) (hD : 0 ≤ D)
    {height s k : ℝ → ℝ} (hk : ∀ t, 0 ≤ k t)
    (outer : ∀ t, R ≤ height t → k t = 2*A)
    (speed : ∀ t u, |height t - height u| ≤ D * |t-u|)
    (hs : ∀ t, s t ∈ Icc (-2:ℝ) 2)
    (ode : ∀ t, HasDerivAt s (velocity A (k t) (s t)) t) (t : ℝ) :
    s t ∈ Ioo (-2:ℝ) 2 ∧ height t < R+D := by
  have hneg (heq : s t = -2 ∨ s t = 2) : velocity A (k t) (s t) < 0 := by
    rcases heq with h | h <;> rw [velocity,h] <;> nlinarith [hk t]
  refine ⟨⟨lt_of_le_of_ne (hs t).1 ?_, lt_of_le_of_ne (hs t).2 ?_⟩, ?_⟩
  · intro heq
    have hmin : IsLocalMin s t := Eventually.of_forall (fun u => heq ▸ (hs u).1)
    exact (hneg (.inl heq.symm)).ne (hmin.hasDerivAt_eq_zero (ode t))
  · intro heq
    have hmax : IsLocalMax s t := Eventually.of_forall (fun u => heq.symm ▸ (hs u).2)
    exact (hneg (.inr heq)).ne (hmax.hasDerivAt_eq_zero (ode t))
  by_contra! hout
  have hcont : Continuous s := continuous_iff_continuousAt.mpr (fun u => (ode u).continuousAt)
  obtain ⟨u,hu,hslope⟩ := exists_hasDerivAt_eq_slope s
    (fun u => velocity A (k u) (s u)) (show t < t+1 by linarith) hcont.continuousOn (fun u _ => ode u)
  have hb := (abs_le.mp (speed t u)).2
  rw [abs_of_nonpos (by linarith [hu.1] : t-u ≤ 0)] at hb
  have hdist := mul_le_mul_of_nonneg_left (show -(t-u) ≤ 1 by linarith [hu.2]) hD
  have hku := outer u (by linarith)
  simp only [velocity,hku,add_sub_cancel_left,div_one] at hslope
  nlinarith [(hs t).2, (hs (t+1)).1, mul_nonneg (show 0 ≤ A by linarith) (sq_nonneg (s u))]

/-- The coupling throughout the scalar block adds at most four times the
slope of the outer transition to the coefficient of the harmonic force. -/
theorem force_bound {s k' η : ℝ} (hs : s ∈ Icc (-2:ℝ) 2) (hk : |k'| ≤ η/4) :
    |(s+2)*k'| ≤ η := by
  rw [abs_mul,abs_of_nonneg (by linarith [hs.1] : 0 ≤ s+2)]
  calc
    _ ≤ 4 * |k'| := mul_le_mul_of_nonneg_right (by linarith [hs.2]) (abs_nonneg _)
    _ ≤ η := by linarith

end HarmonicWall
end Submission.Obl.Weinstein__markedCoulombGalerkinWindows
