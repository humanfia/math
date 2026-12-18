import Submission.Obl.Clifford__gaussianFirstBarrier.Load
import Submission.Obl.Clifford__gaussianFirstBarrier.TransferRim

/-! ## The radial sign test at a prospective contact -/
open Set
open Submission.Lib.CliffordAngular.Angular (Function2 Jet)
open Submission.Lib.CliffordTriangle.Cylinder (radial)
open Submission.Lib.CliffordStripPrincipal hiding split
open Submission.Lib.CliffordStripVariation (line)
open Submission.Lib.CliffordStripDrive (Reference)
open Submission.Lib.CliffordStripCommute (res)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Spoke
open Angle (shift raise increase action)
open scoped Angle.Step

variable {x : Input ℝ} {t : ℝ} {a f : Function2}

theorem cost_bound {σ k y J d d' g g' : ℝ}
    (hs : |σ| ≤ 1) (hk : |k| ≤ 10^9)
    (hh : 0 < y) (hu : y ≤ 20) (hv : |J| ≤ 10^6)
    (hd : |d| ≤ 2e-13) (hd' : |d'| ≤ 2e-13)
    (hg : |g| ≤ 1e-34) (hg' : |g'| ≤ 1e-34) :
    σ*(y*(d-d') - (k*y+J)*(g-g')) < 1e-11 := by
  have h₅ : |k*y+J| ≤ 3*10^10 := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_pos hh]
    exact (add_le_add (mul_le_mul hk hu hh.le (by norm_num)) hv).trans (by norm_num)
  apply lt_of_le_of_lt (le_abs_self _)
  rw [abs_mul]
  apply lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hs)
  apply lt_of_le_of_lt (abs_sub ..)
  rw [abs_mul,abs_mul _ (g-g'),abs_of_pos hh]
  have ha := (abs_sub d d').trans (add_le_add hd hd')
  have hb := (abs_sub g g').trans (add_le_add hg hg')
  calc
    _ ≤ 20*(2e-13+2e-13)+3*10^10*(1e-34+(1e-34:ℝ)) := by gcongr
    _ < _ := by norm_num

theorem gain_lower (u : Frame x) (h : Limits x) (hB : 0 ≤ radial 0 x.R₀)
    (hp : Positive x) :
    1e-11 ≤ x.z*score x + 2*(1-x.z^2)*(sample x).Y.finish^2*x.τ := by
  rw [h.tilt]
  have hz := h.angle
  have hn := hz.1
  have hm := mul_le_mul_of_nonneg_left hp.margin hn
  by_cases hx : 1e-8 ≤ x.z
  · have hl : 0 ≤ 1-x.z^2 := by nlinarith [hz.2]
    exact le_add_of_le_of_nonneg (by linarith) (by positivity)
  have hz' : x.z^2 ≤ 0.01 := by nlinarith
  have hl : 0.99 ≤ 1-x.z^2 := by linarith
  have hh := h.both.2.y
  have hh' : x.after.y^4 ≤ 3 := by
    rw [show x.after.y^4 = |x.after.y|^4 by rw [← abs_pow,abs_of_nonneg (by positivity)]]
    exact (pow_le_pow_left₀ (abs_nonneg _) hh 4).trans (by norm_num)
  have hP : 0.9 ≤ P x.z x.after := by
    unfold P
    linarith [mul_le_mul hz' hh' (by positivity) (by norm_num)]
  have hy : 3 ≤ (sample x).Y.finish := by
    rw [u.coeff.1,Y]
    have hv : 1 ≤ Submission.Lib.CliffordStripPrincipal.h x.after := le_add_of_nonneg_right (sq_nonneg _)
    have hw : 0 ≤ Submission.Lib.CliffordStripPrincipal.h x.after := zero_le_one.trans hv
    rw [mul_assoc _ x.after.a x.after.a,← sq]
    have hi := le_add_of_nonneg_right (a := P x.z x.after)
      (show 0 ≤ radial 0 x.R₀*x.z^2*Submission.Lib.CliffordStripPrincipal.h x.after*x.after.a^2 by positivity)
    exact le_trans (by norm_num : (3:ℝ) ≤ 4*1*0.9)
      (mul_le_mul (by linarith) (hP.trans hi) (by norm_num) (by positivity))
  have hi := mul_le_mul hl (pow_le_pow_left₀ (by norm_num) hy 2) (by norm_num) (by linarith)
  linarith only [hm,hn,hi]

theorem exclude (hr : x.R₀ ∈ Ioc (0.93:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hf : Reference 1 a f) (hζ : ∀ p, |f p| ≤ 1/10^37) (u : Frame x) (h : Limits x)
    (hz : 0 < x.z)
    (hb : 0 < P x.z x.before) (hp : 0 < P x.z x.after)
    (h₀ : Critical f 1 x.R₀ x.z x.before x.initial)
    {i j e : ℝ} {L : Jet}
    (h₁ : Critical f t x.R₀ x.z (shift x.after i (2*j) e)
      (raise (increase x.later x.k i j e L) i j))
    (hi : x.R₀ = 1 ∨ i = 0) (hj : x.z = 1 ∨ j = 0)
    (hi' : 0 ≤ x.σ*i) (hj' : 0 ≤ x.σ*j)
    (hL : x.σ*action x.R₀ x.z x.after L ≤ -μ*form (radial 0 x.R₀) x.z x.after x.α x.β
      + 10^6*rr (radial 0 x.R₀) x.z x.after) :
    False := by
  have hB := (Angle.parameters hr).1
  obtain ⟨d₀,hd₀,hy₀,hv₀⟩ := small_rhs h.both.1 h.radius hB h.angle hb hf ⟨zero_le_one,le_rfl⟩ hζ
  obtain ⟨d₁,hd₁,hy₁,hv₁⟩ := small_rhs h.both.2 h.radius hB h.angle hp hf ht hζ
  have hx := certify h
  have hm := gain_lower u h hB.1 hx
  have hc := cost_bound h.sign h.price hx.positive hx.upper hx.speed hv₁ hv₀ hy₁ hy₀
  obtain ⟨ho₀,ho₁,ho⟩ := u.rates
  have he : leftRate x - d₀ = 0 := h₀.stationary.unique (ho₀.fun_sub hd₀) |>.symm
  have ha : HasDerivAt (path f t x.R₀ x.z x.after x.later) (rightRate x - d₁) 0 :=
    ho₁.fun_sub hd₁
  have hh := discard h₁ ha u.coeff.2 hi hj hi' hj' hL hp.le ⟨hz,h.angle.2⟩
    (hx.positive.trans_eq u.coeff.1)
  have hE : res 0 f t x.R₀ x.z x.after = cost x -
      (rhs f t x.R₀ x.z x.after x.later 0 - rhs f 1 x.R₀ x.z x.before x.initial 0) := by
    have he' := h₀.at_zero
    rw [← ho]
    simp only [res,rhs,zero_mul,add_zero,M,show ∀ p q, line p q 0 = p by intros; simp [line]] at he' ⊢
    linarith only [he']
  dsimp only at hh
  rw [hE,← u.coeff.1,← u.gain_eq] at hh
  rw [← eq_of_sub_eq_zero he] at hc
  have hI := u.identity
  dsimp only at hI
  linarith only [hh,hm,hc,hI]

end Submission.Obl.Clifford__gaussianFirstBarrier.Spoke
