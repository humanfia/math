-- Adapted from o003/x0014, 7af6a85, Submission/Obl/Disk__nontrivialFundamentalGroup/IntervalPrimitive.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.Prism

/-!
# Removing one interval coordinate

Integrating a closed form whose bottom trace vanishes gives a primitive.
When its top trace has a primitive of its own, an exact correction makes
both endpoint restrictions zero.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.IntervalPrimitive

open Set Filter Topology ContinuousAlternatingMap
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CylinderForms
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.Prism
open scoped ContDiff

noncomputable section

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {k : ℕ}

def band (S : Set X) : Set (ℝ × X) := Icc 0 1 ×ˢ S

def Regular (a : Form X k) (S : Set X) := ∀ x ∈ S, ContDiffAt ℝ ∞ a x

def Closed (a : Form X k) (S : Set X) := ∀ x ∈ S, extDeriv a x = 0

def trace (b : ℝ) (a : Form (ℝ × X) k) : Form X k := pull (Prod.mk b) a

theorem smooth_trace {a : Form (ℝ × X) k} {b : ℝ} {x : X} (h : ContDiffAt ℝ ∞ a (b,x)) :
    ContDiffAt ℝ ∞ (trace b a) x := smooth_pull (contDiffAt_const.prodMk contDiffAt_id) h

theorem extDeriv_trace {a : Form (ℝ × X) k} {b : ℝ} {x : X} (h : ContDiffAt ℝ ∞ a (b,x)) :
    extDeriv (trace b a) x = trace b (extDeriv a) x :=
  extDeriv_pull (contDiffAt_const.prodMk contDiffAt_id) h

theorem smooth_d {a : Form X k} {x : X} (h : ContDiffAt ℝ ∞ a x) :
    ContDiffAt ℝ ∞ (extDeriv a) x :=
  (alternatizeUncurryFinCLM ℝ X ℝ (n := k)).contDiff.contDiffAt.comp x (h.fderiv_right (by simp))

theorem extDeriv_sub {a b : Form X k} {x : X} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) : extDeriv (a-b) x = extDeriv a x - extDeriv b x := by
  change (alternatizeUncurryFinCLM ℝ X ℝ) (fderiv ℝ (a-b) x) = _
  rw [fderiv_sub ha hb, _root_.map_sub]
  rfl

theorem extDeriv_congr {a b : Form X k} {x : X} {S : Set X}
    (hx : x ∈ S) (hS : UniqueDiffWithinAt ℝ S x)
    (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) (he : EqOn a b S) :
    extDeriv a x = extDeriv b x := by
  unfold extDeriv
  rw [← (ha.differentiableAt (by simp)).fderivWithin hS,
    ← (hb.differentiableAt (by simp)).fderivWithin hS, fderivWithin_congr' he hx]

theorem extDeriv_zero_of_eqOn {a : Form X k} {x : X} {S : Set X}
    (hx : x ∈ S) (hS : UniqueDiffWithinAt ℝ S x) (ha : ContDiffAt ℝ ∞ a x)
    (he : EqOn a 0 S) : extDeriv a x = 0 := by
  rw [extDeriv_congr hx hS ha contDiffAt_const he]
  change (alternatizeUncurryFinCLM ℝ X ℝ) (fderiv ℝ (fun _ : X ↦ (0 : Covectors X k)) x) = 0
  rw [fderiv_fun_const]
  exact (alternatizeUncurryFinCLM ℝ X ℝ).map_zero

theorem primitive_comp {J : ℝ × X → Y} {f : Y → Z} (a : Form Z (k+1)) {x : X}
    (hJ : ∀ t ∈ Icc 0 1, DifferentiableAt ℝ J (t,x))
    (hf : ∀ t ∈ Icc 0 1, DifferentiableAt ℝ f (J (t,x))) :
    primitive (f ∘ J) a x = primitive J (pull f a) x := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  exact congrArg (temporal X k) (pull_comp a (hJ t ht) (hf t ht)).symm

def scale (w : ℝ × ℝ × X) : ℝ × X := (w.1*w.2.1,w.2.2)

theorem smooth_scale : ContDiff ℝ ∞ (scale (X := X)) := by unfold scale; fun_prop

def integrate (a : Form (ℝ × X) (k+1)) : Form (ℝ × X) k := primitive scale a

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem scale_mem {S : Set X} {z : ℝ × X} (hz : z ∈ band S) {u : ℝ} (hu : u ∈ Icc 0 1) :
    scale (u,z) ∈ band S :=
  ⟨⟨mul_nonneg hu.1 hz.1.1, (mul_le_mul_of_nonneg_right hu.2 hz.1.1).trans (by simpa only [one_mul] using hz.1.2)⟩, hz.2⟩

theorem regular_integrate {S : Set X} {a : Form (ℝ × X) (k+1)} (ha : Regular a (band S)) :
    Regular (integrate a) (band S) := fun _ hz ↦
  smooth_primitive (fun _ _ ↦ smooth_scale.contDiffAt) (fun _ ht ↦ ha _ (scale_mem hz ht))

theorem extDeriv_integrate {S : Set X} {a : Form (ℝ × X) (k+1)} (ha : Regular a (band S))
    (hc : Closed a (band S)) (h₀ : EqOn (trace 0 a) 0 S) :
    EqOn (extDeriv (integrate a)) a (band S) := by
  intro z hz
  have h := extDeriv_primitive (H := scale) (x := z) (fun _ _ ↦ smooth_scale.contDiffAt)
    (fun _ ht ↦ ha _ (scale_mem hz ht)) (fun _ ht ↦ hc _ (scale_mem hz ht))
  have e₁ : (fun y : ℝ × X ↦ scale (1,y)) = id := by funext y; simp [scale]
  have e₀ : (fun y : ℝ × X ↦ scale (0,y)) = Prod.mk (0:ℝ) ∘ Prod.snd := by funext y; simp [scale]
  rw [e₁, e₀, ← pull_comp a differentiableAt_snd
    ((contDiffAt_const.prodMk contDiffAt_id : ContDiffAt ℝ ∞ (Prod.mk (0:ℝ)) z.2).differentiableAt (by simp))] at h
  change _ = pull id a z - pull Prod.snd (trace 0 a) z at h
  rw [pull_eq_zero (f := Prod.snd) (x := z) (h₀ hz.2), sub_zero] at h
  refine h.trans ?_
  unfold pull
  rw [fderiv_id]
  rfl

theorem bottom_integrate {S : Set X} {a : Form (ℝ × X) (k+1)} (ha : Regular a (band S))
    (h₀ : EqOn (trace 0 a) 0 S) : EqOn (trace 0 (integrate a)) 0 S := by
  intro x hx
  have hmem (t : ℝ) (ht : t ∈ Icc 0 1) : scale (t,0,x) ∈ band S :=
    scale_mem (z := (0,x)) ⟨by simp,hx⟩ ht
  have h := pull_primitive (f := Prod.mk (0:ℝ)) (H := scale) (a := a) (x := x)
    (contDiffAt_const.prodMk contDiffAt_id) (fun _ _ ↦ smooth_scale.contDiffAt)
    (fun t ht ↦ ha _ (hmem t ht))
  have e : scale ∘ cylinder (Prod.mk (0:ℝ) : X → ℝ × X) = Prod.mk (0:ℝ) ∘ Prod.snd := by
    funext w; simp [scale,cylinder]
  rw [e, primitive_comp a (fun _ _ ↦ differentiableAt_snd)
    (fun _ _ ↦ (contDiffAt_const.prodMk contDiffAt_id : ContDiffAt ℝ ∞ (Prod.mk (0:ℝ)) x).differentiableAt (by simp))] at h
  exact h.trans (primitive_zero (fun _ _ ↦ h₀ hx))

/-- A zero tangential face remains zero after integrating a transverse
interval coordinate. -/
theorem integrate_on_face {S : Set X} {T : Set Y} {f : X → Y} (hf : ContDiff ℝ ∞ f)
    (hfT : MapsTo f S T) {a : Form (ℝ × Y) (k+1)} (ha : Regular a (band T))
    (he : EqOn (pull (cylinder f) a) 0 (band S)) :
    EqOn (pull (cylinder f) (integrate a)) 0 (band S) := by
  intro z hz
  have hmem : cylinder f z ∈ band T := ⟨hz.1,hfT hz.2⟩
  have h := pull_primitive (f := cylinder f) (H := scale) (a := a) (x := z)
    (smooth_cylinder hf.contDiffAt) (fun _ _ ↦ smooth_scale.contDiffAt)
    (fun t ht ↦ ha _ (scale_mem hmem ht))
  change _ = primitive (cylinder f ∘ scale) a z at h
  rw [primitive_comp a (fun _ _ ↦ smooth_scale.differentiable (by simp) _)
    (fun _ _ ↦ (smooth_cylinder hf.contDiffAt).differentiableAt (by simp))] at h
  exact h.trans (primitive_zero (fun t ht ↦ he (scale_mem hz ht)))

theorem integrate_zero {a : Form (ℝ × X) (k+1)} {z : ℝ × X}
    (hz : z.1 ∈ Icc 0 1) (he : ∀ t ∈ Icc 0 1, a (t,z.2) = 0) : integrate a z = 0 :=
  primitive_zero (fun _ ht ↦ he _ (scale_mem (S := univ) (z := z) ⟨hz,trivial⟩ ht).1)

/-- Linear interpolation of a form on the end face, pulled back from space. -/
def weighted (b : Form X k) (z : ℝ × X) : Covectors (ℝ × X) k :=
  z.1 • pull Prod.snd b z

theorem smooth_weighted {b : Form X k} {z : ℝ × X} (hb : ContDiffAt ℝ ∞ b z.2) :
    ContDiffAt ℝ ∞ (weighted b) z := contDiffAt_fst.smul (smooth_pull contDiffAt_snd hb)

theorem trace_weighted (b : Form X k) (t : ℝ) : trace t (weighted b) = t • b := by
  funext x
  change (compContinuousLinearMapCLM (fderiv ℝ (Prod.mk t) x))
    (t • (b x).compContinuousLinearMap (fderiv ℝ Prod.snd (t,x))) = _
  rw [_root_.map_smul, (hasFDerivAt_prodMk_right t x).fderiv, fderiv_snd]
  rfl

theorem pull_weighted {b : Form Y k} {f : X → Y} (hf : ContDiff ℝ ∞ f) :
    pull (cylinder f) (weighted b) = weighted (pull f b) := by
  funext z
  change (compContinuousLinearMapCLM (fderiv ℝ (cylinder f) z))
    (z.1 • pull Prod.snd b (cylinder f z)) = z.1 • pull Prod.snd (pull f b) z
  rw [_root_.map_smul]
  apply congrArg (fun v : Covectors (ℝ × X) k ↦ z.1 • v)
  change pull (cylinder f) (pull Prod.snd b) z = pull Prod.snd (pull f b) z
  rw [pull_comp b ((smooth_cylinder (w := z) hf.contDiffAt).differentiableAt (by simp)) differentiableAt_snd,
    pull_comp b differentiableAt_snd (hf.differentiable (by simp) z.2)]
  rfl

theorem pull_sub (f : X → Y) (a b : Form Y k) : pull f (a-b) = pull f a - pull f b := by
  funext x
  exact (compContinuousLinearMapCLM (fderiv ℝ f x)).map_sub (a (f x)) (b (f x))

theorem uniqueDiff_band {S : Set X} (hS : UniqueDiffOn ℝ S) : UniqueDiffOn ℝ (band S) :=
  uniqueDiffOn_Icc_zero_one.prod hS

/-- If the upper trace of the integrated form has a primitive `b`, this
corrected primitive has zero tangential trace at both ends. -/
def relative (a : Form (ℝ × X) (k+2)) (b : Form X k) : Form (ℝ × X) (k+1) :=
  integrate a - extDeriv (weighted b)

theorem regular_relative {a : Form (ℝ × X) (k+2)} {b : Form X k} {S : Set X}
    (ha : Regular a (band S)) (hb : Regular b S) : Regular (relative a b) (band S) :=
  fun z hz ↦ (regular_integrate ha z hz).sub (smooth_d (smooth_weighted (hb _ hz.2)))

theorem extDeriv_relative {a : Form (ℝ × X) (k+2)} {b : Form X k} {S : Set X}
    (ha : Regular a (band S)) (hb : Regular b S) (hc : Closed a (band S))
    (h₀ : EqOn (trace 0 a) 0 S) :
    EqOn (extDeriv (relative a b)) a (band S) := by
  intro z hz
  have hwb := smooth_weighted (z := z) (hb _ hz.2)
  unfold relative
  rw [extDeriv_sub ((regular_integrate ha _ hz).differentiableAt (by simp))
    ((smooth_d hwb).differentiableAt (by simp)), extDeriv_extDeriv_apply hwb (by simp), sub_zero]
  exact extDeriv_integrate ha hc h₀ hz

theorem trace_relative {a : Form (ℝ × X) (k+2)} {b : Form X k} {t : ℝ} {x : X}
    (hb : ContDiffAt ℝ ∞ b x) :
    trace t (relative a b) x = trace t (integrate a) x - t • extDeriv b x := by
  change pull (Prod.mk t) (integrate a - extDeriv (weighted b)) x = _
  rw [pull_sub]
  change trace t (integrate a) x - trace t (extDeriv (weighted b)) x = _
  rw [← extDeriv_trace (smooth_weighted (z := (t,x)) hb), trace_weighted, extDeriv_smul]

theorem bottom_relative {a : Form (ℝ × X) (k+2)} {b : Form X k} {S : Set X}
    (ha : Regular a (band S)) (hb : Regular b S) (h₀ : EqOn (trace 0 a) 0 S) :
    EqOn (trace 0 (relative a b)) 0 S := by
  intro x hx
  rw [trace_relative (hb _ hx), zero_smul, sub_zero]
  exact bottom_integrate ha h₀ hx

theorem top_relative {a : Form (ℝ × X) (k+2)} {b : Form X k} {S : Set X}
    (hb : Regular b S) (h₁ : EqOn (extDeriv b) (trace 1 (integrate a)) S) :
    EqOn (trace 1 (relative a b)) 0 S := by
  intro x hx
  rw [trace_relative (hb _ hx), one_smul, h₁ hx, sub_self]
  rfl

theorem trace_face {a : Form (ℝ × Y) k} {f : X → Y} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    pull f (trace t a) = trace t (pull (cylinder f) a) := by
  funext x
  change pull f (pull (Prod.mk t) a) x = pull (Prod.mk t) (pull (cylinder f) a) x
  rw [pull_comp a (hf.differentiable (by simp) x) (hasFDerivAt_prodMk_right t (f x)).differentiableAt,
    pull_comp a (hasFDerivAt_prodMk_right t x).differentiableAt
      ((smooth_cylinder (w := (t,x)) hf.contDiffAt).differentiableAt (by simp))]
  rfl

theorem relative_on_face {a : Form (ℝ × Y) (k+2)} {b : Form Y k} {S : Set X} {T : Set Y}
    (hS : UniqueDiffOn ℝ S) {f : X → Y} (hf : ContDiff ℝ ∞ f) (hfT : MapsTo f S T)
    (ha : Regular a (band T)) (hb : Regular b T)
    (hea : EqOn (pull (cylinder f) a) 0 (band S)) (heb : EqOn (pull f b) 0 S) :
    EqOn (pull (cylinder f) (relative a b)) 0 (band S) := by
  intro z hz
  change pull (cylinder f) (integrate a - extDeriv (weighted b)) z = 0
  rw [pull_sub]
  change pull (cylinder f) (integrate a) z - pull (cylinder f) (extDeriv (weighted b)) z = 0
  rw [integrate_on_face hf hfT ha hea hz,
    ← extDeriv_pull (smooth_cylinder hf.contDiffAt) (smooth_weighted (z := cylinder f z) (hb _ (hfT hz.2))),
    pull_weighted hf]
  have hzero : EqOn (weighted (pull f b)) 0 (band S) := by
    intro w hw
    change w.1 • pull Prod.snd (pull f b) w = 0
    rw [pull_eq_zero (heb hw.2), smul_zero]
  have hwb : ContDiffAt ℝ ∞ (weighted (pull f b)) z :=
    smooth_weighted (smooth_pull hf.contDiffAt (hb _ (hfT hz.2)))
  rw [extDeriv_zero_of_eqOn hz (uniqueDiff_band hS z hz) hwb hzero, sub_zero]
  rfl

theorem relative_zero {a : Form (ℝ × X) (k+2)} {b : Form X k} {U : Set X}
    (hU : UniqueDiffOn ℝ U) (hb : Regular b U) (hb₀ : EqOn b 0 U)
    (ha₀ : EqOn a 0 (band U)) : EqOn (relative a b) 0 (band U) := by
  intro z hz
  have hw₀ : EqOn (weighted b) 0 (band U) := by
    intro w hw
    change w.1 • pull Prod.snd b w = 0
    rw [pull_eq_zero (hb₀ hw.2), smul_zero]
  change integrate a z - extDeriv (weighted b) z = 0
  rw [integrate_zero hz.1 (fun t ht ↦ ha₀ ⟨ht,hz.2⟩),
    extDeriv_zero_of_eqOn hz (uniqueDiff_band hU z hz) (smooth_weighted (hb _ hz.2)) hw₀, sub_zero]

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.IntervalPrimitive
