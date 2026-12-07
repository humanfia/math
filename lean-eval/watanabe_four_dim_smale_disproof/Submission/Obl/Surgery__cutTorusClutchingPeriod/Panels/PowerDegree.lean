import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.QuaternionCaps

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, PowerDegree.lean. -/

/-!
# A smooth primitive for the quaternion power map

Deform the two factors in the product for the successor power to opposite
caps. Near each point one factor is then the constant quaternion 1 or −1.
The angular pullback of the product is the sum of the two final pullbacks.
Integrating the three homotopies gives the increment for a primitive.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PowerDegree

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Set Topology Filter NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Lib.TetrahedronDegree (poweredDirection)
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
open QuaternionCaps
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PoweredPrimitive (Primitive alpha)
open scoped ContDiff

noncomputable section

def firstPower (d : ℕ) (z : ℝ × E) := rawPower d (positive z)
def product (d : ℕ) (z : ℝ × E) := multiply (firstPower d z) (negative z)

theorem smooth_firstPower (d : ℕ) {z : ℝ × E} (hx : z.2 ≠ 0) : ContDiffAt ℝ ∞ (firstPower d) z :=
  (smooth_rawPower d).contDiffAt.comp z (smooth_positive hx)
theorem firstPower_ne (d : ℕ) {z : ℝ × E} (hx : z.2 ≠ 0) : firstPower d z ≠ 0 :=
  rawPower_ne _ (positive_ne hx)
theorem smooth_product (d : ℕ) {z : ℝ × E} (hx : z.2 ≠ 0) : ContDiffAt ℝ ∞ (product d) z :=
  smooth_multiply.contDiffAt.comp (f := fun w : ℝ × E ↦ (firstPower d w,negative w)) z
    ((smooth_firstPower d hx).prodMk (smooth_negative hx))
theorem product_ne (d : ℕ) {z : ℝ × E} (hx : z.2 ≠ 0) : product d z ≠ 0 :=
  multiply_ne (firstPower_ne d hx) (negative_ne hx)

def atTime (h : ℝ × E → E) (t : ℝ) (x : E) := h (t,x)
def atForm (h : ℝ × E → E) (t : ℝ) := Prism.pull (atTime h t) alpha

theorem first_start (d : ℕ) : atTime (firstPower d) 0 = poweredDirection d := by
  funext y
  change rawPower d (motion (0,normalize y)) = _
  rw [start]
  rfl

theorem negative_start : atTime negative 0 = NormedSpace.normalize := by
  funext y
  change -motion (0,-normalize y) = _
  rw [start,neg_neg]

theorem product_start (d : ℕ) : atTime (product d) 0 = poweredDirection (d+1) := by
  funext y
  change multiply (atTime (firstPower d) 0 y) (atTime negative 0 y) = _
  rw [first_start,negative_start,power_succ]

theorem angular_const (q x : E) : Prism.pull (fun _ : E ↦ q) alpha x = 0 := by
  ext v
  change alpha q (fun i ↦ fderiv ℝ (fun _ : E ↦ q) x (v i)) = 0
  rw [fderiv_fun_const]
  exact (alpha q).map_coord_zero (i := 0) rfl

theorem angular_congr {f g : E → E} {x : E} (h : f =ᶠ[𝓝 x] g) :
    Prism.pull f alpha x = Prism.pull g alpha x := CanonicalPolar.pull_congr_eventually h alpha

theorem angular_neg {f : E → E} {x : E} (hn : f x ≠ 0) :
    Prism.pull (fun y ↦ -f y) alpha x = Prism.pull f alpha x := AngularPullback.pull_angular_neg hn

theorem product_finish (d : ℕ) {x : E} (hx : x ≠ 0) :
    atForm (product d) 1 x = atForm (firstPower d) 1 x + atForm negative 1 x := by
  rcases finish_local hx with hp | hn
  · have ha : atTime (firstPower d) 1 =ᶠ[𝓝 x] (fun _ ↦ pole) := hp.mono fun y hy ↦
      (congrArg (rawPower d) hy).trans (rawPower_pole d)
    have hc : atTime (product d) 1 =ᶠ[𝓝 x] atTime negative 1 := ha.mono fun y hy ↦ by
      change multiply (atTime (firstPower d) 1 y) (negative (1,y)) = _
      rw [hy,multiply_pole]
      rfl
    unfold atForm
    rw [angular_congr ha,angular_const,zero_add,angular_congr hc]
  · have hc : atTime (product d) 1 =ᶠ[𝓝 x] (fun y ↦ -atTime (firstPower d) 1 y) := hn.mono fun y hy ↦ by
      change multiply (firstPower d (1,y)) (negative (1,y)) = _
      change negative (1,y) = -pole at hy
      rw [hy,multiply_neg_pole]
      rfl
    have hn' : atTime negative 1 =ᶠ[𝓝 x] (fun _ ↦ -pole) := hn
    unfold atForm
    rw [angular_congr hn',angular_const,add_zero,
      angular_congr hc,angular_neg (f := atTime (firstPower d) 1) (firstPower_ne d (z := (1,x)) hx)]

def homotopyForm (h : ℝ × E → E) : Prism.Form E 2 := Prism.primitive h alpha

theorem smooth_homotopyForm {h : ℝ × E → E} {x : E} (hs : ∀ t : ℝ, ContDiffAt ℝ ∞ h (t,x))
    (hn : ∀ t : ℝ, h (t,x) ≠ 0) : ContDiffAt ℝ ∞ (homotopyForm h) x :=
  Prism.smooth_primitive (fun t _ ↦ hs t) (fun t _ ↦ AngularPullback.smoothAt_normalizedAngular (hn t))

theorem derivative_homotopyForm {h : ℝ × E → E} {x : E} (hs : ∀ t : ℝ, ContDiffAt ℝ ∞ h (t,x))
    (hn : ∀ t : ℝ, h (t,x) ≠ 0) : extDeriv (homotopyForm h) x = atForm h 1 x - atForm h 0 x :=
  Prism.extDeriv_primitive (fun t _ ↦ hs t) (fun t _ ↦ AngularPullback.smoothAt_normalizedAngular (hn t))
    (fun t _ ↦ DiskAngular.extDeriv_normalizedAngular (hn t))

def increment (d : ℕ) : Prism.Form E 2 := homotopyForm (product d) - homotopyForm (firstPower d) - homotopyForm negative

theorem smooth_increment (d : ℕ) {x : E} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (increment d) x :=
  ((smooth_homotopyForm (fun t ↦ smooth_product d (z := (t,x)) hx) (fun _ ↦ product_ne d hx)).sub
    (smooth_homotopyForm (fun t ↦ smooth_firstPower d (z := (t,x)) hx) (fun _ ↦ firstPower_ne d hx))).sub
    (smooth_homotopyForm (fun t ↦ smooth_negative (z := (t,x)) hx) (fun _ ↦ negative_ne hx))

theorem derivative_increment (d : ℕ) {x : E} (hx : x ≠ 0) : extDeriv (increment d) x =
    PoweredPrimitive.powered d x + alpha x - PoweredPrimitive.powered (d+1) x := by
  have hA := fun t ↦ smooth_firstPower d (z := (t,x)) hx
  have hAn := fun t ↦ firstPower_ne d (z := (t,x)) hx
  have hB := fun t ↦ smooth_negative (z := (t,x)) hx
  have hBn := fun t ↦ negative_ne (z := (t,x)) hx
  have hC := fun t ↦ smooth_product d (z := (t,x)) hx
  have hCn := fun t ↦ product_ne d (z := (t,x)) hx
  have hA' := smooth_homotopyForm hA hAn
  have hB' := smooth_homotopyForm hB hBn
  have hC' := smooth_homotopyForm hC hCn
  rw [increment,IntervalPrimitive.extDeriv_sub (a := homotopyForm (product d) - homotopyForm (firstPower d)) ((hC'.sub hA').differentiableAt (by simp)) (hB'.differentiableAt (by simp)),
    IntervalPrimitive.extDeriv_sub (hC'.differentiableAt (by simp)) (hA'.differentiableAt (by simp)),
    derivative_homotopyForm hC hCn,derivative_homotopyForm hA hAn,derivative_homotopyForm hB hBn,product_finish d hx]
  rw [show atForm (product d) 0 = PoweredPrimitive.powered (d+1) by rw [atForm,product_start]; rfl,
    show atForm (firstPower d) 0 = PoweredPrimitive.powered d by rw [atForm,first_start]; rfl,
    show atForm negative 0 x = alpha x by rw [atForm,negative_start,PoweredPrimitive.normalize_alpha hx]]
  abel

/-- On punctured four-space the power map pulls the unit angular form back
to its degree times that form modulo an explicit smooth exact form. -/
def primitive : (d : ℕ) → Primitive d
  | 0 => {
    form := 0
    smooth := fun _ _ ↦ contDiffAt_const
    derivative := by
      intro x _
      have h : poweredDirection 0 = fun _ ↦ pole := funext fun y ↦ by rw [PoweredPrimitive.power_eq,pow_zero]; rfl
      change extDeriv (fun _ : E ↦ (0 : E [⋀^Fin 2]→L[ℝ] ℝ)) x = (0:ℝ) • alpha x - Prism.pull (poweredDirection 0) alpha x
      rw [h,angular_const,zero_smul,sub_zero]
      simp [extDeriv,← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply] }
  | d+1 => {
    form := (primitive d).form + increment d
    smooth := fun x hx ↦ ((primitive d).smooth x hx).add (smooth_increment d hx)
    derivative := by
      intro x hx
      rw [extDeriv_add (((primitive d).smooth x hx).differentiableAt (by simp)) ((smooth_increment d hx).differentiableAt (by simp)),
        (primitive d).derivative x hx,derivative_increment d hx]
      simp only [PoweredPrimitive.difference,Pi.sub_apply,Pi.smul_apply,Nat.cast_add,Nat.cast_one,add_smul,one_smul,Pi.add_apply]
      abel }

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PowerDegree
