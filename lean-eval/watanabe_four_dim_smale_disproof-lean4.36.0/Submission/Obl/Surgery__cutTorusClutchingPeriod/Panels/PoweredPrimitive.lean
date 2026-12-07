import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.RayExtension
import Submission.Lib.TetrahedronDegree
import Mathlib.Analysis.Quaternion

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, PoweredPrimitive.lean. -/

/-! # Boundary primitives for quaternion powers of angular directions -/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PoweredPrimitive

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Set Filter Topology NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronDegree
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.RayForms
open scoped ContDiff

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

abbrev alpha := DiskAngular.normalizedAngular

theorem power_eq (d : ℕ) (x : E) : poweredDirection d x = Quaternion.linearIsometryEquivTuple
    ((Quaternion.linearIsometryEquivTuple.symm (normalize x)) ^ d) := rfl

theorem smooth_power (d : ℕ) {x : E} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (poweredDirection d) x :=
  Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv.contDiff.contDiffAt.comp x
    ((Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x
      (AngularPullback.smooth_normalize hx)).pow d)

theorem power_unit (d : ℕ) {x : E} (hx : x ≠ 0) : ‖poweredDirection d x‖ = 1 := by
  rw [power_eq,LinearIsometryEquiv.norm_map,norm_pow,LinearIsometryEquiv.norm_map,norm_normalize hx,one_pow]

theorem power_ne (d : ℕ) {x : E} (hx : x ≠ 0) : poweredDirection d x ≠ 0 := by
  intro h
  simpa [h] using power_unit d hx

theorem power_normalize (d : ℕ) : poweredDirection d ∘ NormedSpace.normalize = poweredDirection d := by
  funext x
  simp only [Function.comp_apply,power_eq,normalize_normalize]

theorem power_neg {d : ℕ} (hd : Even d) : poweredDirection d ∘ reflected = poweredDirection d := by
  funext x
  simp only [Function.comp_apply,reflected,power_eq,normalize_neg,map_neg,hd.neg_pow]

def powered (d : ℕ) := Prism.pull (poweredDirection d) alpha

def difference (d : ℕ) : Prism.Form E 3 := (d : ℝ) • alpha - powered d

theorem reflection_alpha {x : E} (hx : x ≠ 0) : Prism.pull reflected alpha x = alpha x :=
  (AngularPullback.pull_angular_neg (f := id) (x := x) hx).trans (congrFun (pull_identity alpha) x)

theorem normalize_alpha {x : E} (hx : x ≠ 0) : Prism.pull NormedSpace.normalize alpha x = alpha x := by
  have hu := (normalize_eq_zero_iff _).not.mpr hx
  have h := AngularPullback.pull_angular_eq_of_eqOn (s := univ) (x := x)
    (uniqueDiffOn_univ _ (mem_univ x)) (mem_univ x)
    ((AngularPullback.smooth_normalize hx).differentiableAt (by simp)) differentiableAt_id hu hx
    (fun y _ ↦ normalize_normalize y)
  exact h.trans (congrFun (pull_identity alpha) x)

theorem reflection_powered {d : ℕ} (hd : Even d) {x : E} (hx : x ≠ 0) :
    Prism.pull reflected (powered d) x = powered d x := by
  rw [powered,Prism.pull_comp _ (smooth_reflected.differentiable (by simp) x)
    ((smooth_power d (neg_ne_zero.mpr hx)).differentiableAt (by simp)),power_neg hd]

theorem normalize_powered (d : ℕ) {x : E} (hx : x ≠ 0) :
    Prism.pull NormedSpace.normalize (powered d) x = powered d x := by
  rw [powered,Prism.pull_comp _ ((AngularPullback.smooth_normalize hx).differentiableAt (by simp))
    ((smooth_power d ((normalize_eq_zero_iff _).not.mpr hx)).differentiableAt (by simp)),power_normalize]

theorem canonical_difference {d : ℕ} (hd : Even d) {x : E} (hx : x ≠ 0) :
    canonical (difference d) x = difference d x := by
  have even_at {u : E} (hu : u ≠ 0) : evenPart (difference d) u = difference d u := by
    have he : Prism.pull reflected (difference d) u = difference d u := by
      rw [difference,pull_sub,pull_scalar,Pi.sub_apply,Pi.smul_apply,reflection_alpha hu,reflection_powered hd hu]
      rfl
    change (1/2:ℝ) • (difference d u + Prism.pull reflected (difference d) u) = difference d u
    rw [he,← two_smul ℝ,smul_smul]
    norm_num
  unfold canonical
  rw [pull_value NormedSpace.normalize (even_at ((normalize_eq_zero_iff _).not.mpr hx)),difference,
    pull_sub,pull_scalar,Pi.sub_apply,Pi.smul_apply,normalize_alpha hx,normalize_powered d hx]
  rfl

/-- A primitive of the difference on punctured four-space. -/
structure Primitive (d : ℕ) where
  form : Prism.Form E 2
  smooth : ∀ x ≠ 0, ContDiffAt ℝ ∞ form x
  derivative : ∀ x ≠ 0, extDeriv form x = difference d x

/-- Integrate a closed angular cylinder with the two prescribed ends. -/
def ofCylinder (d : ℕ) (A : ThreeForm (ℝ × E))
    (hs : ∀ a ∈ Icc (0:ℝ) 1, ∀ x ≠ (0:E), ContDiffAt ℝ ∞ A (a,x))
    (hc : ∀ a ∈ Icc (0:ℝ) 1, ∀ x ≠ (0:E), extDeriv A (a,x) = 0)
    (h₀ : ∀ x ≠ (0:E), Prism.pull (Prod.mk (0:ℝ)) A x = powered d x)
    (h₁ : ∀ x ≠ (0:E), Prism.pull (Prod.mk (1:ℝ)) A x = (d:ℝ) • alpha x) :
    Primitive d where
  form := Prism.primitive id A
  smooth x hx := Prism.smooth_primitive (fun _ _ ↦ contDiffAt_id) (fun t ht ↦ hs t ht x hx)
  derivative x hx := (Prism.extDeriv_primitive (H := id) (x := x) (fun _ _ ↦ contDiffAt_id)
    (fun t ht ↦ hs t ht x hx) (fun t ht ↦ hc t ht x hx)).trans (congrArg₂ (· - ·) (h₁ x hx) (h₀ x hx))

theorem canonical_derivative {d : ℕ} (b : Primitive d) (hd : Even d) {x : E} (hx : x ≠ 0) :
    canonical (extDeriv b.form) x = difference d x := by
  have he {u : E} (hu : u ≠ 0) : evenPart (extDeriv b.form) u = evenPart (difference d) u := by
    change (1/2:ℝ) • (extDeriv b.form u + Prism.pull reflected (extDeriv b.form) u) = _
    rw [b.derivative u hu,pull_value reflected (b.derivative (-u) (neg_ne_zero.mpr hu))]
    rfl
  exact (pull_value NormedSpace.normalize (he ((normalize_eq_zero_iff _).not.mpr hx))).trans (canonical_difference hd hx)

theorem on_ray {d : ℕ} (b : Primitive d) (hd : Even d) {v : X → E} {x : X} (hv : ContDiffAt ℝ ∞ v x)
    (hn : v x ≠ 0) : extDeriv (ray b.form v) x =
      (d:ℝ) • (Prism.pull v alpha x) - Prism.pull (poweredDirection d ∘ v) alpha x := by
  rw [d_ray b.smooth hv hn,ray,pull_value v (canonical_derivative b hd hn),difference,
    pull_sub,pull_scalar,Pi.sub_apply,Pi.smul_apply,powered,Prism.pull_comp _ (hv.differentiableAt (by simp))
      ((smooth_power d hn).differentiableAt (by simp))]

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PoweredPrimitive
