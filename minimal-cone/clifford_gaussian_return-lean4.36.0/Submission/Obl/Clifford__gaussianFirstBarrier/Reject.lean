import Submission.Obl.Clifford__gaussianFirstBarrier.Gain
import Submission.Obl.Clifford__gaussianFirstBarrier.Prescription

/-! ## Exclusion of a stationary pair with controlled forcing -/
open Submission.Lib.CliffordAngular.Angular (Function2 jet)
open Submission.Lib.CliffordStripDrive (Reference)
open Submission.Lib.CliffordStripTrials (domain Margins)
open Submission.Lib.CliffordDrivenTriangle (length_bound)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
open scoped N

structure Safe (r q : ℝ) (p z : Grid) : Prop where
  base : |p.a| ≤ 9
  rate : |z.a| ≤ 1000
  support : |q*p.a| ≤ 2
  positive : 0 < size r q p

theorem safe {A : Function2} {r q : ℝ} (hp : (r,q) ∈ domain) (hm : Margins (1/100) A)
    (ha : |A (r,q)| ≤ 9) (hd : |dx A (r,q)| ≤ 1000) :
    Safe r q (read A (r,q)) (read (dx A) (r,q)) := by
  have h := length_bound (l := 0) le_rfl hp (jet A (r,q)) (hm.upper _ hp)
  refine ⟨ha,hd,?_,?_⟩
  · change |q*A (r,q)| ≤ _
    have hq : |q| ≤ 1 := (show |q| ≤ r from hp.1).trans hp.2
    have hu : |q| * A (r,q)^2 ≤ 1-1/100 := hm.upper _ hp
    have hl := mul_le_of_le_one_left (mul_nonneg (abs_nonneg q) (sq_nonneg (A (r,q)))) hq
    rw [← mul_assoc,← sq,sq_abs,← mul_pow] at hl
    nlinarith only [hu,hl,sq_abs (q*A (r,q))]
  · rw [read,size_eq]
    exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.0199) (h.1.trans h.2)

theorem N.Has.limit {u : N} {x y : ℝ} {n : ℕ} (h : u.Has x)
    (hn : u.val ≤ (OfNat.ofNat n : N).val) (hy : (n:ℝ) ≤ y) : |x| ≤ y :=
  h.bound.trans ((N.mono hn).trans ((N.num n).le.trans hy))

namespace Fit
variable {a : Data} {z : Row} {f A : Function2} {t : ℝ} (h : Fit z a)
include h

theorem k_abs : |a.k| ≤ 1e13 := by
  apply h.k.bound.trans
  unfold Row.κ
  split
  · exact (N.num 6600000000).le.trans (by norm_num)
  · exact (N.num 1560000000000).le.trans (by norm_num)

theorem lengths :
    Cartesian.size a.r a.q a.p ≤ 1e4 ∧ Cartesian.size a.r a.q a.after ≤ 1e4 ∧
    |a.result.L.rate| ≤ 1e16 ∧ |a.result.L.slope| ≤ 1e16 := by
  have ht := a.tracksL h.angle
  have h₁ : Cartesian.size a.r a.q a.p = a.result.L.start := by
    have hl := ht.first
    change Cartesian.size (a.r+0) (a.q+0) (line a.p a.z 0) = _ at hl
    simpa only [line,zero_mul,add_zero] using hl
  have h₂ : Cartesian.size a.r a.q a.after = a.result.L.finish := by
    have hl := ht.last
    change Cartesian.size (a.r+0) (a.q+0) (line a.after a.later 0) = _ at hl
    simpa only [line,zero_mul,add_zero] using hl
  obtain ⟨hu,hv,hd,he,_⟩ := h.ok.2.2.2.2.2
  rw [h₁,h₂]
  exact ⟨(le_abs_self _).trans (h.output.L.start.limit hu (by norm_num)),
    (le_abs_self _).trans ((h.output.L.finish h.e).limit hv (by norm_num)),
    h.output.L.rate.limit hd (by norm_num),(h.output.L.slope h.e h.k).limit he (by norm_num)⟩

theorem loads (hf : Reference 1 A f) (hh : ∀ p, |f p| ≤ 2/10^30 * |p.2|)
    (ht : |t| ≤ 1) (hu : Safe a.r a.q a.p a.z) (hv : Safe a.r a.q a.after a.later) :
    ∃ u v, HasDerivAt (a.force₀ f) u 0 ∧ HasDerivAt (a.force₁ f t) v 0 ∧
      |a.forcing f t u v| ≤ 0.05 := by
  have hr : |a.r| ≤ 1 := by
    rw [abs_of_nonneg ((abs_nonneg a.q).trans (show |a.q| ≤ a.r from h.dom.1))]
    exact h.radius.le
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.lengths
  have hd := a.tracksL h.angle
  obtain ⟨u,hdu,hfu,hbu⟩ := small_force hf hh hr h.angle hu.base hu.rate hu.support
    (by norm_num : |(1:ℝ)| ≤ 1) hu.positive h₁ h₃ hd.df
  obtain ⟨v,hdv,hfv,hbv⟩ := small_force hf hh hr h.angle hv.base hv.rate hv.support
    ht hv.positive h₂ h₄ hd.dg
  exact ⟨u,v,hdu,hdv,force_cost hfu hfv hbu hbv h.k_abs h.g_abs⟩

attribute [local irreducible] Data.error Data.result

theorem reject {σ i j w : ℝ} {L : Grid} (hf : Reference 1 A f)
    (hh : ∀ p, |f p| ≤ 2/10^30 * |p.2|) (ht : |t| ≤ 1)
    (hu : Safe a.r a.q a.p a.z) (hv : Safe a.r a.q a.after a.later)
    (hs : σ*a.e = |a.e|) (hσ : |σ| = 1)
    (hp : Critical f 1 a.r a.q a.p a.z)
    (hq : Critical f t a.r a.q (shift a.after i j w) (raise a.later i j w a.k L))
    (hx : Cartesian.x a.r a.q = 0 ∨ i = 0) (hy : Cartesian.y a.r a.q = 0 ∨ j = 0)
    (hi : σ*i ≤ 0) (hj : σ*j ≤ 0)
    (hl : σ*form a.r a.q a.after L.i L.j L.h ≤ 6.4*form a.r a.q a.after 1 1 1 -
      z.μ.real*4*0.0199*(1-a.r)^2*(Cartesian.x a.r a.q*a.e^2+Cartesian.y a.r a.q*(a.e*a.b)^2)) :
    False := by
  obtain ⟨u,v,h₁,h₂,h₃⟩ := h.loads hf hh ht hu hv
  have hb := a.balance h.angle h.dom h.radius h.gap hp hq hx hy hi hj h₁ h₂
  have hc : σ*a.forcing f t u v ≤ 0.05 :=
    (le_abs_self _).trans (by rw [abs_mul,hσ,one_mul]; exact h₃)
  exact h.impossible hs hc hb hl

end Fit
end Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
