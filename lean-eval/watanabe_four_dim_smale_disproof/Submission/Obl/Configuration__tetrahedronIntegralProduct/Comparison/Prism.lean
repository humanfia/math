-- Adapted from o003/x0014, f48839f, Submission/Obl/Disk__nontrivialFundamentalGroup/Prism.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CylinderForms

/-!
# Primitives from smooth homotopies

These constructions commute with restriction to parameter faces. Their
values are local along individual time segments, so integrating a homotopy
that preserves the midpoint also preserves midpoint support.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.Prism

open Set Filter Topology MeasureTheory ContinuousAlternatingMap
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CylinderForms
open scoped ContDiff

noncomputable section

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {k : ℕ}

abbrev Form (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (d : ℕ) := V → Covectors V d

def pull (f : X → Y) (a : Form Y k) : Form X k := fun x ↦
  (a (f x)).compContinuousLinearMap (fderiv ℝ f x)

theorem pull_comp {f : X → Y} {g : Y → Z} (a : Form Z k) {x : X}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) :
    pull f (pull g a) x = pull (g ∘ f) a x := by
  unfold pull
  rw [fderiv_comp x hg hf]
  rfl

theorem smooth_pull {f : X → Y} {a : Form Y k} {x : X}
    (hf : ContDiffAt ℝ ∞ f x) (ha : ContDiffAt ℝ ∞ a (f x)) :
    ContDiffAt ℝ ∞ (pull f a) x := by
  have h : ContDiffAt ℝ ∞ (compContinuousLinearMapCLM :
       (X →L[ℝ] Y) → Covectors Y k →L[ℝ] Covectors X k) (fderiv ℝ f x) :=
    (analyticAt_compContinuousLinearMapCLM _).contDiffAt
  exact (h.comp x (hf.fderiv_right (by simp))).clm_apply (ha.comp x hf)

theorem extDeriv_pull {f : X → Y} {a : Form Y k} {x : X}
    (hf : ContDiffAt ℝ ∞ f x) (ha : ContDiffAt ℝ ∞ a (f x)) :
    extDeriv (pull f a) x = pull f (extDeriv a) x :=
  extDeriv_pullback (ha.differentiableAt (by simp)) hf (by simp)

theorem pull_eq_zero {f : X → Y} {a : Form Y k} {x : X} (h : a (f x) = 0) :
    pull f a x = 0 := by
  unfold pull
  rw [h]
  rfl

/-- Integration of the pullback of a form over the time coordinate. -/
def primitive (H : ℝ × X → Y) (a : Form Y (k+1)) : Form X k :=
  homotopyIntegral (pull H a) 0 1

theorem smooth_primitive {H : ℝ × X → Y} {a : Form Y (k+1)} {x : X}
    (hH : ∀ t ∈ Icc 0 1, ContDiffAt ℝ ∞ H (t,x))
    (ha : ∀ t ∈ Icc 0 1, ContDiffAt ℝ ∞ a (H (t,x))) :
    ContDiffAt ℝ ∞ (primitive H a) x := by
  apply contDiffAt_homotopyIntegral
  rw [uIcc_of_le zero_le_one]
  exact fun t ht ↦ smooth_pull (hH t ht) (ha t ht)

theorem horizontal_pull {H : ℝ × X → Y} (a : Form Y k) {x : X} {t : ℝ}
    (hH : DifferentiableAt ℝ H (t,x)) :
    horizontal X k (pull H a (t,x)) = pull (fun y ↦ H (t,y)) a x := by
  calc
    _ = pull (Prod.mk t) (pull H a) x := by
      unfold pull
      rw [(hasFDerivAt_prodMk_right t x).fderiv]
      rfl
    _ = _ := pull_comp a (hasFDerivAt_prodMk_right t x).differentiableAt hH

theorem extDeriv_primitive {H : ℝ × X → Y} {a : Form Y (k+1)} {x : X}
    (hH : ∀ t ∈ Icc 0 1, ContDiffAt ℝ ∞ H (t,x))
    (ha : ∀ t ∈ Icc 0 1, ContDiffAt ℝ ∞ a (H (t,x)))
    (hc : ∀ t ∈ Icc 0 1, extDeriv a (H (t,x)) = 0) :
    extDeriv (primitive H a) x =
      pull (fun y ↦ H (1,y)) a x - pull (fun y ↦ H (0,y)) a x := by
  have hs : ∀ t ∈ uIcc 0 1, ContDiffAt ℝ ∞ (pull H a) (t,x) := by
    rw [uIcc_of_le zero_le_one]
    exact fun t ht ↦ smooth_pull (hH t ht) (ha t ht)
  have hd : ∀ t ∈ uIcc 0 1, extDeriv (pull H a) (t,x) = 0 := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    rw [extDeriv_pull (hH t ht) (ha t ht)]
    exact pull_eq_zero (hc t ht)
  exact (extDeriv_homotopyIntegral hs hd).trans (congrArg₂ (· - ·)
    (horizontal_pull a ((hH 1 (by simp)).differentiableAt (by simp)))
    (horizontal_pull a ((hH 0 (by simp)).differentiableAt (by simp))))

theorem primitive_zero {H : ℝ × X → Y} {a : Form Y (k+1)} {x : X}
    (hz : ∀ t ∈ Icc 0 1, a (H (t,x)) = 0) : primitive H a x = 0 := by
  unfold primitive homotopyIntegral
  trans ∫ _ : ℝ in 0..1, (0 : Covectors X k)
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    change temporal X k (pull H a (t,x)) = 0
    rw [pull_eq_zero (hz t ht), _root_.map_zero]
  · simp

/-- Extend a spatial map to cylinders by keeping time fixed. -/
def cylinder (f : X → Y) (w : ℝ × X) : ℝ × Y := (w.1,f w.2)

theorem smooth_cylinder {f : X → Y} {w : ℝ × X} (hf : ContDiffAt ℝ ∞ f w.2) :
    ContDiffAt ℝ ∞ (cylinder f) w := contDiffAt_fst.prodMk (hf.comp w contDiffAt_snd)

theorem temporal_pull_cylinder {f : X → Y} (a : Form (ℝ × Y) (k+1)) {x : X} (t : ℝ)
    (hf : DifferentiableAt ℝ f x) :
    temporal X k (pull (cylinder f) a (t,x)) =
      (temporal Y k (a (t,f x))).compContinuousLinearMap (fderiv ℝ f x) := by
  let L := fderiv ℝ f x
  have hD : HasFDerivAt (cylinder f) ((ContinuousLinearMap.id ℝ ℝ).prodMap L) (t,x) :=
    (hasFDerivAt_id t).prodMap (p := (t,x)) hf.hasFDerivAt
  ext v
  change a (t,f x)
    (fun j ↦ fderiv ℝ (cylinder f) (t,x) (Fin.cons (α := fun _ ↦ ℝ × X) (1,0) (fun i ↦ (0,v i)) j)) =
    a (t,f x) (Fin.cons (α := fun _ ↦ ℝ × Y) (1,0) (fun i ↦ (0,L (v i))))
  rw [hD.fderiv]
  congr 1
  funext j
  refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [ContinuousLinearMap.prodMap]

/-- Naturality of the homotopy primitive under pullback in the spatial
variables. In particular the identity applies to the inclusion of a face. -/
theorem pull_primitive {f : X → Y} {H : ℝ × Y → Z} {a : Form Z (k+1)} {x : X}
    (hf : ContDiffAt ℝ ∞ f x)
    (hH : ∀ t ∈ Icc 0 1, ContDiffAt ℝ ∞ H (t,f x))
    (ha : ∀ t ∈ Icc 0 1, ContDiffAt ℝ ∞ a (H (t,f x))) :
    pull f (primitive H a) x = primitive (H ∘ cylinder f) a x := by
  let L : Covectors Y k →L[ℝ] Covectors X k := compContinuousLinearMapCLM (fderiv ℝ f x)
  let g (t : ℝ) := temporal Y k (pull H a (t,f x))
  have hg : ContinuousOn g (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    apply (temporal Y k).continuous.continuousAt.comp_continuousWithinAt
    exact ((smooth_pull (hH t ht) (ha t ht)).continuousAt.comp (f := fun r : ℝ ↦ (r,f x))
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have hi := ContinuousOn.intervalIntegrable (E := Covectors Y k) (μ := volume) hg
  change L (∫ t in 0..1, g t) = _
  refine (ContinuousLinearMap.intervalIntegral_comp_comm (𝕜 := ℝ) L hi).symm.trans ?_
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  change L (g t) = temporal X k (pull (H ∘ cylinder f) a (t,x))
  rw [← pull_comp a ((smooth_cylinder (w := (t,x)) hf).differentiableAt (by simp))
    ((hH t ht).differentiableAt (by simp))]
  exact (temporal_pull_cylinder (pull H a) t (hf.differentiableAt (by simp))).symm

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.Prism
