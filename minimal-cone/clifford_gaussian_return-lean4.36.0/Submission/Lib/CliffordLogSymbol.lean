import Submission.Lib.CliffordLogStrip

/-! # The Euler operator and its linearization in logarithmic radius

In the variables (u,z) let r = exp u and b = √r U. The raw strip equation
is polynomial in r, z and the jet of b. The first variation of the
Euler operator is a scalar derivative on the affine line of jets, even
for variations defined smoothly only near the evaluation point.
-/

open scoped ContDiff
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle.Cylinder
open Submission.Lib.CliffordTriangle.Triangle (op)
noncomputable section
set_option autoImplicit false
namespace Submission.Lib.CliffordLogSymbol

/-- Changing the radial variable with speed v and acceleration w. -/
theorem strip_change (B D H v w x y : ℝ) (T Q : Jet) :
    strip B D H (rAxis x) (composeR v w T) (composeR v w Q) =
      strip (B*v^2) (D*v+B*w) (H*v+B*w) (rAxis y) T Q := by
  simp only [strip,composeR,rAxis,lower,pair,lengthSq]
  ring

theorem latitude_change (v w z : ℝ) (J : Jet) :
    latitude z (composeR v w J) = composeR v w (latitude z J) := by
  simp only [latitude,prod,tAxis,composeR,Jet.mk.injEq]
  refine ⟨trivial,?_,trivial,?_,?_,trivial⟩ <;> ring

theorem block_change (v w z : ℝ) (J : Jet) :
    block z (composeR v w J) = composeR v w (block z J) := by
  simp only [block,prod,tAxis,composeR,Jet.mk.injEq]
  refine ⟨trivial,?_,trivial,?_,?_,trivial⟩ <;> ring

def symbol (r z : ℝ) (J : Jet) : ℝ :=
  strip (4*(1-r)^2) (8*(1-r)^2+4*r*(1-r)-2*r) (-4*r*(1-r)) (rAxis r)
    (latitude z J) (block z J)

theorem symbol_change (r z : ℝ) (J : Jet) :
    symbol r z (composeR r r J) = op 0 r z J := by
  rw [symbol,latitude_change,block_change,strip_change (y := r),op]
  delta radial driftR halfDeriv
  congr 1 <;> ring

def radius (x : ℝ × ℝ) := Real.exp x.1

theorem radius_jet (x : ℝ × ℝ) :
    jet radius x = ⟨radius x,radius x,0,radius x,0,0⟩ := by
  have hd (y : ℝ × ℝ) : HasFDerivAt radius (radius y • ContinuousLinearMap.fst ℝ ℝ ℝ) y :=
    (Real.hasDerivAt_exp y.1).comp_hasFDerivAt y (hasFDerivAt_fst (𝕜 := ℝ) (p := y))
  have hr : dr radius = radius := by
    funext y
    delta dr
    rw [(hd y).fderiv]
    simp
  have ht : dt radius = fun _ => 0 := by
    funext y
    delta dt
    rw [(hd y).fderiv]
    simp
  simp only [jet,hr,ht,Jet.mk.injEq]
  simp [dr,dt]

theorem jet_log {G : Function2} {x : ℝ × ℝ} (h : ContDiffAt ℝ ∞ G (radius x,x.2)) :
    jet (fun y => G (radius y,y.2)) x =
      composeR (radius x) (radius x) (jet G (radius x,x.2)) := by
  rw [jet_comp (g := radius) (h := Prod.snd) h contDiffAt_fst.exp contDiffAt_snd,
    jet_snd,radius_jet]
  simp only [composite,lin,quad,composeR,Jet.mk.injEq]
  refine ⟨trivial,?_,?_,?_,?_,?_⟩ <;> ring

open Submission.Lib.CliffordLogStrip (shape raw jac)

def height (U : Function2) (x : ℝ × ℝ) := √(radius x) * U x

variable {U W : Function2} {x : ℝ × ℝ}

theorem height_jet (h : ContDiffAt ℝ ∞ U x) :
    jet (height U) x =
      composeR (radius x) (radius x) (jet (shape U) (radius x,x.2)) := by
  have hh : ContDiffAt ℝ ∞ U (Real.log (radius x), x.2) := by
    simpa only [radius,Real.log_exp] using h
  have hp : radius x ≠ 0 := (Real.exp_pos _).ne'
  have hs : ContDiffAt ℝ ∞ (shape U) (radius x,x.2) :=
    (contDiffAt_fst.sqrt hp).mul
      (hh.comp (f := fun y : ℝ × ℝ => (Real.log y.1,y.2)) (radius x,x.2)
        ((contDiffAt_fst.log hp).prodMk contDiffAt_snd))
  have he : height U = fun y => shape U (radius y,y.2) := by
    funext y
    simp only [height,shape,radius,Real.log_exp]
  rw [he,jet_log hs]

theorem raw_eq (h : ContDiffAt ℝ ∞ U x) :
    raw U x = symbol (radius x) x.2 (jet (height U) x) := by
  rw [height_jet h,symbol_change]
  rfl

def densitySq (r z : ℝ) (J : Jet) := area (4*(1-r)^2) z J.y J.a J.b

def response (r z : ℝ) (J : Jet) :=
  -(1+J.y^2) * symbol r z J / (√(densitySq r z J))^3

theorem euler_eq (h : ContDiffAt ℝ ∞ U x) :
    Submission.Lib.CliffordLogStrip.euler U x =
      response (radius x) x.2 (jet (height U) x) := by
  rw [Submission.Lib.CliffordLogStrip.euler,raw_eq h,response,height_jet h]
  dsimp only [densitySq,composeR,jet,radius]
  have he (r z b a c : ℝ) :
      area 1 z b (2*r*(1-r)*a) c = area (4*(1-r)^2) z b (r*a) c := by
    delta area
    ring
  rw [he]

theorem jac_eq (h : ContDiffAt ℝ ∞ U x) (hw : ContDiffAt ℝ ∞ W x) :
    jac U W x = deriv (fun t : ℝ =>
      response (radius x) x.2 (jet (height (U + t • W)) x)) 0 := by
  have he (t : ℝ) := euler_eq (h.add (hw.const_smul t))
  exact congrArg (fun g : ℝ → ℝ => deriv g 0) (funext he)

def tilt (A V : Jet) (t : ℝ) : Jet :=
  ⟨A.y+t*V.y, A.a+t*V.a, A.b+t*V.b, A.c+t*V.c, A.d+t*V.d, A.e+t*V.e⟩

theorem D_tilt (hu : DifferentiableAt ℝ U x) (hw : DifferentiableAt ℝ W x)
    (t : ℝ) (v : ℝ × ℝ) : D (U + t • W) v x = D U v x + t * D W v x := by
  delta D
  rw [fderiv_add hu (hw.const_smul t), fderiv_const_smul hw]
  rfl

theorem jet_tilt (hu : ContDiffAt ℝ ∞ U x) (hw : ContDiffAt ℝ ∞ W x) (t : ℝ) :
    jet (U + t • W) x = tilt (jet U x) (jet W x) t := by
  refine jet_ext rfl (fun v => ?_) (fun v => ?_)
  · rw [← D_lin,D_tilt (hu.differentiableAt (by simp)) (hw.differentiableAt (by simp)),
      D_lin,D_lin]
    simp only [lin,tilt]
    ring
  · have he : D (U + t • W) v =ᶠ[nhds x] D U v + t • D W v := by
      filter_upwards [nearby hu,nearby hw] with y hy hz using D_tilt hy hz t v
    have hq : D (D (U + t • W) v) v x = D (D U v + t • D W v) v x :=
      congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) he.fderiv_eq
    have hs : ContDiffAt ℝ ∞ (U + t • W) x := hu.add (hw.const_smul t)
    rw [← D_quad hs,hq,D_tilt (diff_D hu v) (diff_D hw v),
      D_quad hu,D_quad hw]
    simp only [quad,tilt]
    ring

theorem height_smooth (h : ContDiffAt ℝ ∞ U x) : ContDiffAt ℝ ∞ (height U) x :=
  (contDiffAt_fst.exp.sqrt (Real.exp_pos _).ne').mul h

/-- Vary the six entries directly, keeping r and z fixed. -/
theorem jac_tilt (h : ContDiffAt ℝ ∞ U x) (hw : ContDiffAt ℝ ∞ W x) :
    jac U W x = deriv (fun t : ℝ =>
      response (radius x) x.2 (tilt (jet (height U) x) (jet (height W) x) t)) 0 := by
  have he (t : ℝ) : height (U + t • W) = height U + t • height W := by
    funext y
    simp only [height,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [jac_eq h hw]
  simp_rw [he,jet_tilt (height_smooth h) (height_smooth hw)]

/-- The divergence numerator after multiplying the Euler operator by z. -/
theorem z_response (r z : ℝ) (J : Jet) :
    z * response r z J =
      euler (4*(1-r)^2) (8*(1-r)^2+4*r*(1-r)-2*r) (-4*r*(1-r)) z J /
        (√(densitySq r z J))^3 := by
  rw [response,symbol,Submission.Lib.CliffordTriangle.Cylinder.euler_eq (u := r)]
  ring

def reflectJet (J : Jet) : Jet := ⟨J.y,J.a,-J.b,J.c,-J.d,J.e⟩

def reverseJet (J : Jet) : Jet := ⟨-J.y,-J.a,J.b,-J.c,J.d,-J.e⟩

theorem symbol_reflect (r z : ℝ) (J : Jet) :
    symbol r (-z) (reflectJet J) = -symbol r z J := by
  have hT : latitude (-z) (reflectJet J) = reverseJet (latitude z J) := by
    simp only [latitude,tAxis,prod,reflectJet,reverseJet,Jet.mk.injEq]
    and_intros <;> ring
  have hQ : block (-z) (reflectJet J) = reverseJet (block z J) := by
    simp only [block,tAxis,prod,reflectJet,reverseJet,Jet.mk.injEq]
    and_intros <;> ring
  have he (B D H : ℝ) (T Q : Jet) :
      strip B D H (rAxis r) (reverseJet T) (reverseJet Q) =
        -strip B D H (rAxis r) T Q := by
    simp only [strip,rAxis,reverseJet,pair,lower,lengthSq]
    ring
  rw [symbol,hT,hQ,he,symbol]

theorem response_reflect (r z : ℝ) (J : Jet) :
    response r (-z) (reflectJet J) = -response r z J := by
  have hm : densitySq r (-z) (reflectJet J) = densitySq r z J := by
    simp only [densitySq,area,reflectJet]
    ring
  rw [response,response,symbol_reflect,hm]
  simp only [reflectJet]
  ring

theorem response_zero (r z : ℝ) :
    response r z ⟨0,0,0,0,0,0⟩ = 0 := by
  simp [response,symbol,strip,rAxis,block,latitude,prod,tAxis,pair,lower,lengthSq]

end Submission.Lib.CliffordLogSymbol
