import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.RayForms

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, CylinderTransgression.lean. -/

/-!
# The cylinder joining a form to an exact perturbation

Add the exterior derivative of time times the pulled-back primitive to the
constant family. The traces on a time-independent face depend only on the
two tangential pullbacks, including at boundaries of the testing domain.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CylinderTransgression

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Set
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
open scoped ContDiff

noncomputable section

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {k : ℕ}

def weighted (B : Prism.Form Y k) (z : ℝ × Y) := z.1 • Prism.pull Prod.snd B z

def form (A : Prism.Form Y (k+1)) (B : Prism.Form Y k) : Prism.Form (ℝ × Y) (k+1) :=
  Prism.pull Prod.snd A + extDeriv (weighted B)

theorem smooth_weighted {B : Prism.Form Y k} {z : ℝ × Y} (hb : ContDiffAt ℝ ∞ B z.2) :
    ContDiffAt ℝ ∞ (weighted B) z := contDiffAt_fst.smul (Prism.smooth_pull contDiffAt_snd hb)

theorem smooth_form {A : Prism.Form Y (k+1)} {B : Prism.Form Y k} {z : ℝ × Y}
    (ha : ContDiffAt ℝ ∞ A z.2) (hb : ContDiffAt ℝ ∞ B z.2) : ContDiffAt ℝ ∞ (form A B) z :=
  (Prism.smooth_pull contDiffAt_snd ha).add (IntervalPrimitive.smooth_d (smooth_weighted hb))

theorem closed {A : Prism.Form Y (k+1)} {B : Prism.Form Y k} {z : ℝ × Y}
    (ha : ContDiffAt ℝ ∞ A z.2) (hb : ContDiffAt ℝ ∞ B z.2) (hc : extDeriv A z.2 = 0) :
    extDeriv (form A B) z = 0 := by
  rw [form,extDeriv_add ((Prism.smooth_pull contDiffAt_snd ha).differentiableAt (by simp))
    ((IntervalPrimitive.smooth_d (smooth_weighted hb)).differentiableAt (by simp)),
    Prism.extDeriv_pull contDiffAt_snd ha,Prism.pull_eq_zero hc,extDeriv_extDeriv_apply (smooth_weighted hb) (by simp),add_zero]

theorem slice_snd (C : Prism.Form Y k) (a : ℝ) :
    Prism.pull (Prod.mk a) (Prism.pull Prod.snd C) = C := by
  funext y
  rw [Prism.pull_comp C (hasFDerivAt_prodMk_right a y).differentiableAt differentiableAt_snd]
  exact congrFun (RayForms.pull_identity C) y

theorem slice_weighted (B : Prism.Form Y k) (a : ℝ) : Prism.pull (Prod.mk a) (weighted B) = a • B := by
  funext y
  change Prism.pull (Prod.mk a) (fun z : ℝ × Y ↦ Prod.fst z • Prism.pull Prod.snd B z) y = _
  rw [RayForms.pull_weight,slice_snd]
  rfl

theorem slice (A : Prism.Form Y (k+1)) {B : Prism.Form Y k} (a : ℝ) {x : Y} (hb : ContDiffAt ℝ ∞ B x) :
    Prism.pull (Prod.mk a) (form A B) x = A x + a • extDeriv B x := by
  rw [form,RayForms.pull_add,Pi.add_apply,slice_snd,← Prism.extDeriv_pull
    (f := Prod.mk a) (contDiffAt_const.prodMk contDiffAt_id) (smooth_weighted (z := (a,x)) hb),
    slice_weighted,extDeriv_smul]

theorem cylinder_snd (C : Prism.Form Y k) {f : X → Y} {w : ℝ × X} (hf : DifferentiableAt ℝ f w.2) :
    Prism.pull (Prism.cylinder f) (Prism.pull Prod.snd C) w = Prism.pull Prod.snd (Prism.pull f C) w := by
  have h := differentiableAt_fst.prodMk (hf.comp w differentiableAt_snd)
  exact (Prism.pull_comp (f := Prism.cylinder f) (g := Prod.snd) C h differentiableAt_snd).trans
    (Prism.pull_comp C differentiableAt_snd hf).symm

theorem cylinder_weighted (B : Prism.Form Y k) {f : X → Y} {w : ℝ × X} (hf : DifferentiableAt ℝ f w.2) :
    Prism.pull (Prism.cylinder f) (weighted B) w = w.1 • Prism.pull Prod.snd (Prism.pull f B) w := by
  change Prism.pull (Prism.cylinder f) (fun z : ℝ × Y ↦ Prod.fst z • Prism.pull Prod.snd B z) w = _
  rw [RayForms.pull_weight,cylinder_snd B hf]
  rfl

theorem test_eq {A : Prism.Form Y (k+1)} {B : Prism.Form Y k}
    {C : Prism.Form Z (k+1)} {D : Prism.Form Z k} {f : X → Y} {g : X → Z}
    {S : Set X} {w : ℝ × X} (hw : w.2 ∈ S) (hS : UniqueDiffOn ℝ S)
    (hf : ∀ x ∈ S, ContDiffAt ℝ ∞ f x) (hg : ∀ x ∈ S, ContDiffAt ℝ ∞ g x)
    (hb : ContDiffAt ℝ ∞ B (f w.2)) (hd : ContDiffAt ℝ ∞ D (g w.2))
    (hA : Prism.pull f A w.2 = Prism.pull g C w.2) (hB : EqOn (Prism.pull f B) (Prism.pull g D) S) :
    Prism.pull (Prism.cylinder f) (form A B) w = Prism.pull (Prism.cylinder g) (form C D) w := by
  have hf' := hf w.2 hw
  have hg' := hg w.2 hw
  have hb' := smooth_weighted (z := Prism.cylinder f w) hb
  have hd' := smooth_weighted (z := Prism.cylinder g w) hd
  have he (y : ℝ × X) (hy : y ∈ univ ×ˢ S) :
      Prism.pull (Prism.cylinder f) (weighted B) y = Prism.pull (Prism.cylinder g) (weighted D) y := by
    rw [cylinder_weighted B ((hf y.2 hy.2).differentiableAt (by simp)),
      cylinder_weighted D ((hg y.2 hy.2).differentiableAt (by simp)),RayForms.pull_value Prod.snd (hB hy.2)]
  have hw' : w ∈ univ ×ˢ S := ⟨trivial,hw⟩
  have he' := IntervalPrimitive.extDeriv_congr hw' ((uniqueDiffOn_univ.prod hS) w hw')
    (Prism.smooth_pull (Prism.smooth_cylinder hf') hb')
    (Prism.smooth_pull (Prism.smooth_cylinder hg') hd') he
  rw [form,form,RayForms.pull_add,RayForms.pull_add,Pi.add_apply,Pi.add_apply,cylinder_snd A (hf'.differentiableAt (by simp)),
    cylinder_snd C (hg'.differentiableAt (by simp)),RayForms.pull_value Prod.snd hA,
    ← Prism.extDeriv_pull (Prism.smooth_cylinder hf') hb',← Prism.extDeriv_pull (Prism.smooth_cylinder hg') hd',he']

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CylinderTransgression
