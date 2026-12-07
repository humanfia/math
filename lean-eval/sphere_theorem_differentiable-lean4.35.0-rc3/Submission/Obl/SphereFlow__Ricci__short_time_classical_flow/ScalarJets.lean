import Mathlib

/-! Directional first and second derivative rules on open smooth domains. -/

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.ScalarJet

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

noncomputable def D (v : X) (f : X → ℝ) : X → ℝ := fun x => fderiv ℝ f x v

lemma D_const (v : X) (c : ℝ) : D v (fun _ : X => c) = fun _ => 0 := by
  funext x
  simp [D]

lemma smooth_D {U : Set X} (hU : IsOpen U) {f : X → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (v : X) : ContDiffOn ℝ ∞ (D v f) U :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hf).2.clm_apply contDiffOn_const

lemma D_congr {U : Set X} (hU : IsOpen U) {f g : X → ℝ}
    (heq : EqOn f g U) (v : X) : EqOn (D v f) (D v g) U := by
  intro x hx
  exact congrArg (fun L : X →L[ℝ] ℝ => L v)
    ((heq.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq)

lemma D_add {U : Set X} (hU : IsOpen U) {f g : X → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (v : X) :
    EqOn (D v (fun x => f x + g x)) (fun x => D v f x + D v g x) U := by
  intro x hx
  unfold D
  rw [fderiv_fun_add ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
    ((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]
  rfl

lemma D_mul {U : Set X} (hU : IsOpen U) {f g : X → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (v : X) :
    EqOn (D v (fun x => f x * g x)) (fun x => D v f x * g x + f x * D v g x) U := by
  intro x hx
  unfold D
  rw [fderiv_fun_mul ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
    ((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma D_sub {U : Set X} (hU : IsOpen U) {f g : X → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (v : X) :
    EqOn (D v (fun x => f x - g x)) (fun x => D v f x - D v g x) U := by
  intro x hx
  unfold D
  rw [fderiv_fun_sub ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
    ((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]
  rfl

lemma D_const_mul {U : Set X} (hU : IsOpen U) {f : X → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (c : ℝ) (v : X) :
    EqOn (D v (fun x => c * f x)) (fun x => c * D v f x) U := by
  intro x hx
  simpa only [D_const, zero_mul, zero_add] using D_mul hU (f := fun _ => c) contDiffOn_const hf v hx

lemma D_sum {U : Set X} (hU : IsOpen U) {κ : Type*} [Fintype κ]
    (f : κ → X → ℝ) (hf : ∀ a, ContDiffOn ℝ ∞ (f a) U) (v : X) :
    EqOn (D v (fun x => ∑ a, f a x)) (fun x => ∑ a, D v (f a) x) U := by
  intro x hx
  unfold D
  rw [fderiv_fun_sum (fun a _ =>
    ((hf a).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]
  simp only [ContinuousLinearMap.sum_apply]

lemma smooth_sum {U : Set X} {κ : Type*} [Fintype κ]
    (f : κ → X → ℝ) (hf : ∀ a, ContDiffOn ℝ ∞ (f a) U) :
    ContDiffOn ℝ ∞ (fun x => ∑ a, f a x) U := by
  intro x hx
  exact ContDiffWithinAt.sum (fun a _ => hf a x hx)

lemma D_mul_three {U : Set X} (hU : IsOpen U) {f g h : X → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (hh : ContDiffOn ℝ ∞ h U) (v : X) :
    EqOn (D v (fun x => f x * g x * h x))
      (fun x => D v f x * g x * h x + f x * D v g x * h x + f x * g x * D v h x) U := by
  intro x hx
  rw [D_mul hU (hf.mul hg) hh v hx]
  dsimp only
  rw [D_mul hU hf hg v hx]
  dsimp only
  ring

lemma DD_sum {U : Set X} (hU : IsOpen U) {κ : Type*} [Fintype κ]
    (f : κ → X → ℝ) (hf : ∀ a, ContDiffOn ℝ ∞ (f a) U) (v w : X) :
    EqOn (D w (D v (fun x => ∑ a, f a x))) (fun x => ∑ a, D w (D v (f a)) x) U := by
  apply (D_congr hU (D_sum hU f hf v) w).trans
  exact D_sum hU (fun a => D v (f a)) (fun a => smooth_D hU (hf a) v) w

lemma DD_mul {U : Set X} (hU : IsOpen U) {f g : X → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (v w : X) :
    EqOn (D w (D v (fun x => f x * g x)))
      (fun x => D w (D v f) x * g x + D v f x * D w g x +
        D w f x * D v g x + f x * D w (D v g) x) U := by
  intro x hx
  rw [D_congr hU (D_mul hU hf hg v) w hx,
    D_add hU ((smooth_D hU hf v).mul hg) (hf.mul (smooth_D hU hg v)) w hx]
  dsimp only
  rw [D_mul hU (smooth_D hU hf v) hg w hx, D_mul hU hf (smooth_D hU hg v) w hx]
  dsimp only
  ring

/-- The second derivative of a triple product, with the middle Hessian
separated from terms involving only its value and first derivatives. -/
lemma DD_mul_three {U : Set X} (hU : IsOpen U) {f g h : X → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (hh : ContDiffOn ℝ ∞ h U) (v w : X) :
    EqOn (D w (D v (fun x => f x * g x * h x)))
      (fun x => f x * D w (D v g) x * h x +
        (D w (D v f) x * g x * h x + f x * g x * D w (D v h) x +
          D v f x * D w g x * h x + D w f x * D v g x * h x +
          D v f x * g x * D w h x + D w f x * g x * D v h x +
          f x * D v g x * D w h x + f x * D w g x * D v h x)) U := by
  intro x hx
  rw [DD_mul hU (hf.mul hg) hh v w hx]
  dsimp only
  rw [DD_mul hU hf hg v w hx, D_mul hU hf hg v hx, D_mul hU hf hg w hx]
  dsimp only
  ring

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.ScalarJet
