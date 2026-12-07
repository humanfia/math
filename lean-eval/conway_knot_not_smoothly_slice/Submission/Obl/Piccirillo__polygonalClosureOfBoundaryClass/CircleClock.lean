-- Adapted from o004 x0003, 7199164.
import Mathlib

open Function Set Complex
open scoped Real Topology ContDiff ComplexConjugate

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass

theorem surjective_of_positive_drift (f : ℝ → ℝ) (hf : Continuous f)
    {d : ℝ} (hd : 0 < d) (hs : ∀ x, f (x+1) = f x + d) : Surjective f := by
  have move (n : ℕ) (x : ℝ) : f (x+n) = f x + n*d := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ← add_assoc, hs, ih]; ring
  intro y
  obtain ⟨a, ha⟩ := exists_nat_gt ((f 0-y)/d)
  obtain ⟨b, hb⟩ := exists_nat_gt ((y-f 0)/d)
  have lo := move a (-(a:ℝ))
  have hi := move b 0
  simp only [neg_add_cancel, zero_add] at lo hi
  exact mem_range_of_exists_le_of_exists_ge hf
    ⟨-(a:ℝ),by linarith [(div_lt_iff₀ hd).mp ha]⟩
    ⟨(b:ℝ),by linarith [(div_lt_iff₀ hd).mp hb]⟩

/-- Integrating a positive periodic angular speed lifts a closed curve to an
increasing clock. Its drift over one source period is a positive integer. -/
theorem clock_of_angular_velocity (g : ℝ → ℂ) (v : ℝ → ℝ) (hv : Continuous v)
    (vp : Periodic v 1) (gp : Periodic g 1) (gn : ‖g 0‖ = 1)
    (pos : ∀ t, 0 < v t) (vel : ∀ t, HasDerivAt g (g t * ((v t : ℂ)*I)) t) :
    ∃ (m : ℕ) (a : ℝ ≃o ℝ), 0 < m ∧ (∀ t, a (t+1) = a t + m) ∧
      ∀ t, g t = exp ((2*π*a t : ℝ)*I) := by
  let θ (t : ℝ) := (g 0).arg + ∫ x in (0:ℝ)..t, v x
  have dθ (t : ℝ) : HasDerivAt θ (v t) t := (intervalIntegral.integral_hasDerivAt_right
    (hv.intervalIntegrable 0 t) hv.aestronglyMeasurable.stronglyMeasurableAtFilter
    hv.continuousAt).const_add _
  have mono : StrictMono θ := strictMono_of_deriv_pos fun t => (dθ t).deriv.symm ▸ pos t
  have first : exp ((θ 0 : ℂ)*I) = g 0 := by
    simpa [θ,gn] using norm_mul_exp_arg_mul_I (g 0)
  let f (t : ℝ) := g t * exp (-((θ t : ℂ)*I))
  have df (t : ℝ) : HasDerivAt f 0 t := by
    have h := (vel t).mul (((dθ t).ofReal_comp.mul_const I).neg.cexp)
    convert h using 1
    ring
  have eq (t : ℝ) : g t = exp ((θ t : ℂ)*I) := by
    have h := is_const_of_deriv_eq_zero (fun t => (df t).differentiableAt)
      (fun t => (df t).deriv) t 0
    change g t * exp (-((θ t:ℂ)*I)) = g 0 * exp (-((θ 0:ℂ)*I)) at h
    rw [← first, exp_neg, exp_neg, mul_inv_cancel₀ (exp_ne_zero _)] at h
    exact (mul_inv_eq_one₀ (exp_ne_zero _)).mp h
  let τ := 2*π
  have hτ : 0 < τ := Real.two_pi_pos
  have hper : exp ((θ 1 : ℂ)*I) = exp ((θ 0:ℂ)*I) := by
    simpa only [← eq,zero_add] using gp 0
  obtain ⟨k,hk⟩ := exp_eq_exp_iff_exists_int.mp hper
  have drift : θ 1 = θ 0 + (k:ℝ)*τ := by
    have h := congrArg Complex.im hk
    simpa [τ,Complex.mul_im] using h
  have kp : 0 < (k:ℝ) := by
    have h := mono (show (0:ℝ)<1 by norm_num)
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn hτ.le]
  have kn : 0 < k := by exact_mod_cast kp
  have shift (t : ℝ) : θ (t+1) = θ t + (k:ℝ)*τ := by
    have h := vp.intervalIntegral_add_eq_add 0 t hv.intervalIntegrable
    dsimp [θ] at drift ⊢
    simp only [zero_add,intervalIntegral.integral_same, add_zero] at drift h
    linarith
  let α (t : ℝ) := θ t / τ
  have hα (t : ℝ) : α (t+1) = α t + k := by
    dsimp [α]
    rw [shift,add_div,mul_div_cancel_right₀ _ hτ.ne']
  have sm : StrictMono α := fun _ _ h => div_lt_div_of_pos_right (mono h) hτ
  have ca : Continuous α := (continuous_iff_continuousAt.mpr fun t => (dθ t).continuousAt).div_const τ
  let a := sm.orderIsoOfSurjective α (surjective_of_positive_drift α ca kp hα)
  have ck : (k.toNat:ℝ) = (k:ℝ) := by exact_mod_cast Int.toNat_of_nonneg kn.le
  refine ⟨k.toNat,a,by omega,fun t => ?_,fun t => ?_⟩
  · change α (t+1) = α t + k.toNat
    rw [ck,hα]
  · have ha : 2 * π * a t = θ t := by
      change τ * (θ t / τ) = θ t
      field_simp
    rw [ha,eq t]

/-- The oriented tangent coordinate of a velocity at a point on the unit circle. -/
def angular (z w : ℂ) : ℝ := (w * conj z).im

theorem unit_tangent {g : ℝ → ℂ} {t : ℝ} {w : ℂ} (hg : HasDerivAt g w t)
    (hn : ∀ s, ‖g s‖ = 1) :
    (w * conj (g t)).re = 0 ∧ w = g t * ((angular (g t) w : ℂ)*I) := by
  have constNorm : (fun s => ‖g s‖^2) = fun _ => (1 : ℝ) := by simp [hn]
  have hd := hg.norm_sq.deriv
  rw [constNorm,deriv_const] at hd
  have orth : inner ℝ (g t) w = 0 := by linarith
  have hre : (w * conj (g t)).re = 0 := by
    rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply] at orth
    exact orth
  have ht : w * conj (g t) = (angular (g t) w : ℂ)*I := by
    apply Complex.ext <;> simp [angular,hre]
  refine ⟨hre,?_⟩
  rw [← ht,mul_left_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hn]
  simp

theorem clock_of_positive_unit_curve (g : ℝ → ℂ) (hg : ContDiff ℝ 1 g)
    (hp : Periodic g 1) (hn : ∀ t, ‖g t‖ = 1)
    (hv : ∀ t, 0 < angular (g t) (deriv g t)) :
    ∃ (m : ℕ) (a : ℝ ≃o ℝ), 0 < m ∧ (∀ t, a (t+1) = a t + m) ∧
      ∀ t, g t = exp ((2*π*a t : ℝ)*I) := by
  let v (t : ℝ) := angular (g t) (deriv g t)
  have cv : Continuous v :=
    continuous_im.comp ((hg.continuous_deriv le_rfl).mul (continuous_conj.comp hg.continuous))
  have dp : Periodic (deriv g) 1 := by
    intro t
    rw [← deriv_comp_add_const]
    exact congrArg (fun f => deriv f t) (funext hp)
  apply clock_of_angular_velocity g v cv (fun t => by dsimp only [v]; rw [hp,dp]) hp (hn 0) hv
  intro t
  have d := (hg.differentiable (by simp) t).hasDerivAt
  exact (unit_tangent d hn).2 ▸ d

end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
