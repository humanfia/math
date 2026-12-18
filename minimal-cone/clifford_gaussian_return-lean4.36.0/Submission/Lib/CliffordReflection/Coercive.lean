import Submission.Lib.CliffordGaussianGap

/-! # Reflecting the two negative directions for every profile in the window

The same involution tests the Hessian at every point of a segment, so
one can integrate the estimate with no change of test function. -/

open MeasureTheory Set
open scoped ContDiff
open Submission.Lib.CliffordAngular.Angular (Function2)
open Submission.Lib.CliffordTriangle.Triangle (Data)
open Submission.Lib.CliffordEnergy
open Submission.Lib.CliffordWindow (Window strip energy)
open Submission.Lib.CliffordSecant
open Submission.Lib.CliffordNegative (trial test negative)
open Submission.Lib.CliffordGaussianGap (N upper mass_nonneg parallelogram)
noncomputable section
set_option autoImplicit false
namespace Submission.Lib.CliffordReflection

variable {A B F : Function2}

def Common (obs : Function2 →ₗ[ℝ] (Fin 2 → ℝ)) : Prop :=
  ∀ A, Data A → Window A → ∀ F, Test F → obs F = 0 → N F / 100 ≤ energy A F

structure Reflects (R : Function2 →ₗ[ℝ] Function2) : Prop where
  twice : Function.Involutive R
  maps : ∀ F, Test F → Test (R F)
  estimate : ∀ F, Test F → ∀ A, Data A → Window A → (N F + N (R F))/200 ≤ form A F (R F)

theorem reflects_of_common (ha : Data A) (hw : Window A)
    {obs : Function2 →ₗ[ℝ] (Fin 2 → ℝ)} (ho : Common obs) :
    ∃ R, Reflects R := by
  have hi : Function.Injective (obs.comp trial) := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro e he
    by_contra h
    exact (negative ha hw e h).not_ge
      ((div_nonneg (mass_nonneg _) (by norm_num)).trans (ho _ ha hw _ (test e) he))
  let S := LinearEquiv.ofBijective (obs.comp trial)
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  let T := -(S.symm.toLinearMap.comp obs)
  let Y := trial.comp T
  have hz (F : Function2) : obs (Y F) = -obs F := by
    change S (-(S.symm (obs F))) = _
    rw [map_neg,LinearEquiv.apply_symm_apply]
  have hy (F : Function2) : Test (Y F) := test (T F)
  have ht (F G : Function2) (hf : Test F) (hg : Test G) : Test (F+G) :=
    ⟨hf.1.add hg.1,fun r z => by simp only [Pi.add_apply,hf.2,hg.2]⟩
  refine ⟨LinearMap.id + Y + Y,?_,?_,?_⟩
  · intro F
    change F+Y F+Y F+Y (F+Y F+Y F)+Y (F+Y F+Y F) = F
    have he : Y (Y F) = -Y F := by
      change trial (-(S.symm (obs (Y F)))) = -trial (-(S.symm (obs F)))
      simp only [hz,map_neg,neg_neg]
    rw [map_add Y,map_add Y,he]
    abel
  · intro F hf
    exact ht _ _ (ht _ _ hf (hy F)) (hy F)
  intro F hf B hb wb
  change (N F + N (F + Y F + Y F))/200 ≤ form B F (F + Y F + Y F)
  have hu : energy B (Y F) ≤ -(N (Y F) / 100) := upper hb wb (T F)
  have hv := ho _ hb wb _ (ht _ _ hf (hy F)) (by rw [map_add,hz,add_neg_cancel])
  have hd := (hy F).1
  rw [energy_add hb hf.1 hd,energy_eq hb hf.1] at hv
  rw [parallelogram hf.1.continuous hd.continuous,Submission.Lib.CliffordEnergy.symm hb F,
    add_left (F := F + Y F) hb (hf.1.add hd) hd hf.1,add_left hb hf.1 hd hf.1,Submission.Lib.CliffordEnergy.symm hb (Y F)]
  linarith only [hu,hv]

theorem Reflects.secant {R : Function2 →ₗ[ℝ] Function2} (h : Reflects R)
    (ha : Data A) (hb : Data B) (wa : Window A) (wb : Window B) :
    (N (diff A B) + N (R (diff A B))) / 200 ≤
      (∫ p in strip, gradient B (R (diff A B)) p) -
      (∫ p in strip, gradient A (R (diff A B)) p) := by
  have hd : Test (diff A B) := ⟨diff_smooth ha hb,diff_even ha hb⟩
  have hv := (h.maps _ hd).1
  rw [← average ha hb hv]
  let c := (N (diff A B) + N (R (diff A B))) / 200
  have he : c = ∫ _ in Icc (0:ℝ) 1, c := by simp [Real.volume_real_Icc]
  refine he.trans_le (setIntegral_mono_on (integrableOn_const (measure_Icc_lt_top.ne))
    (form_int ha hb hd.1 hv) measurableSet_Icc ?_)
  exact fun t h' => h.estimate _ hd _ (blend_data ha hb h') (blend_window ha hb wa wb h')

open Submission.Lib.CliffordGaussianGap (component component_integrable density_pos
  density_integrable density_bound)
open Submission.Lib.CliffordGaussianGap (N_eq)
local notation "μ" => Submission.Lib.CliffordGaussianGap.density

def Represents (A J : Function2) : Prop :=
  ∀ V, Test V →
    IntegrableOn (fun p => μ p * J p * component V p) strip ∧
    (∫ p in strip, gradient A V p) = ∫ p in strip, μ p * J p * component V p

/-- A uniform residual costs at most 110 times as much in the weighted
norm, even if the right hand side also has a small Lipschitz term. -/
theorem Reflects.error {R : Function2 →ₗ[ℝ] Function2} (h : Reflects R)
    (ha : Data A) (hb : Data B) (wa : Window A) (wb : Window B)
    {I J : Function2} (hi : Represents A I) (hj : Represents B J) {C : ℝ}
    (he : ∀ p ∈ strip, |J p - I p| ≤ C + |component (diff A B) p| / 10000) :
    N (diff A B) ≤ (110*C)^2 := by
  let D := diff A B
  let V := R D
  have hd : Test D := ⟨diff_smooth ha hb,diff_even ha hb⟩
  have hv := h.maps D hd
  have hs := h.secant ha hb wa wb
  obtain ⟨li,ei⟩ := hi V hv
  obtain ⟨lj,ej⟩ := hj V hv
  change (N D + N V)/200 ≤ (∫ p in strip, gradient B V p) - (∫ p in strip, gradient A V p) at hs
  rw [ei,ej,← integral_sub lj li] at hs
  let P := fun p : Point => μ p * (component D p)^2
  let Q := fun p : Point => μ p * (component V p)^2
  have lp : IntegrableOn P strip := component_integrable hd.1.continuous
  have lq : IntegrableOn Q strip := component_integrable hv.1.continuous
  have hu : (∫ p in strip, μ p * J p * component V p - μ p * I p * component V p) ≤
      ∫ p in strip, μ p * (51*C^2) + P p / 10000 + Q p / 200 := by
    refine setIntegral_mono_on (lj.sub li)
      (((density_integrable.mul_const _).add (lp.div_const _)).add (lq.div_const _))
      strip_measurable ?_
    intro p hp
    have e : (J p-I p)*component V p ≤ (C + |component D p| / 10000)*|component V p| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (he _ hp) (abs_nonneg _)
    have e' : (J p-I p)*component V p ≤
        51*C^2 + (component D p)^2 / 10000 + (component V p)^2 / 200 := by
      have a := sq_nonneg (102*C-|component V p|)
      have b := sq_nonneg (|component D p|-|component V p|)
      rw [sub_sq,sq_abs] at a
      rw [sub_sq,sq_abs,sq_abs] at b
      linarith only [a,b,e,sq_nonneg (component D p),sq_nonneg (component V p)]
    dsimp only [P,Q]
    linear_combination mul_le_mul_of_nonneg_left e' (density_pos p hp).le
  rw [integral_add ((density_integrable.mul_const _).fun_add (lp.div_const _)) (lq.div_const _),
    integral_add (density_integrable.mul_const _) (lp.div_const _),integral_mul_const,
    integral_div,integral_div] at hu
  have hl := hs.trans hu
  change (N D + N V)/200 ≤ (∫ p in strip, μ p) * (51*C^2) +
    Submission.Lib.CliffordGaussianGap.normSq (component D)/10000 +
    Submission.Lib.CliffordGaussianGap.normSq (component V)/200 at hl
  rw [← N_eq,← N_eq] at hl
  change N D ≤ _
  linarith only [hl,mul_le_mul_of_nonneg_right density_bound (sq_nonneg C),sq_nonneg C]

end Submission.Lib.CliffordReflection
