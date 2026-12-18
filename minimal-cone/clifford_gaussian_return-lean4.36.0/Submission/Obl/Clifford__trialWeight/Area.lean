-- Adapted from o074 x0200 f902264, Area.lean
import Submission.Obl.Clifford__trialWeight.Weight
import Submission.Obl.Clifford__trialGrowth.Repair.Properties

/-! # An area polynomial in the regular coordinates

Express the two first derivatives of the time in the band, and clear
the speed normalization. The polynomial expression avoids y/s and
therefore also applies across s = 0.
-/
open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordEllipse.Ellipse (Plane)
open Submission.Lib.CliffordTrialChart (Model K w X range_band K_pos w_pos X_smooth)
open Submission.Lib.CliffordJetTransport (band)
open Submission.Lib.CliffordStripDrive (speedSq)
open Submission.Lib.CliffordFixed (U G)
open Submission.Obl.Clifford__trialGrowth.Repair (fixed_smooth)
open Submission.Lib.CliffordAngular.Angular (Function2 dr dt)
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordJetWindow (derivR derivZ)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialWeight.Root
open Lift (J k' v Y A B Y_right Y_apply J_pos J_eq K_deriv narrow)

def box (r q b u d : ℝ) :=
  let h := 1+r*b^2
  let t := 2*d-b
  h*(1-q^2*b^4 + r*t^2 + q^2*((r-2)+(1-r)^2*b^2)*t^2) +
    4*h^2*(1-r)^2*u*(r*u+q*t)

set_option maxHeartbeats 2000000 in
theorem box_eq (r q b u d : ℝ) (hh : 0 < 1+r*b^2) :
    let h := 1+r*b^2
    let n : Coeff := ⟨-u-d*(q*b^2/h),1-d*(2*r*b/h),-d*(1/h)⟩
    let x : Triple := (r,q*b,q*(1-r*b^2))
    h^2 * (n.pair n x + (r-2)*(n.ax x)^2) = box r q b u d := by
  dsimp only [Coeff.pair,Coeff.ax,box]
  field_simp
  ring

variable {p : Plane} {a : Function2}

theorem box_speed (a : Function2) (x : Plane) (hh : 0 < 1+x.1*a x^2) :
    (1+x.1*a x^2)^2 * speedSq 0 a x = box x.1 x.2 (a x) (dr (T a) x) (dt (T a) x) := by
  delta speedSq
  simp only [bias,zero_mul,add_zero]
  exact box_eq x.1 x.2 (a x) (dr (T a) x) (dt (T a) x) hh

theorem time_rep (ha : Model U a) (hp : p ∈ interior band) :
    T a ∘ X =ᶠ[𝓝 p] fun t => t.2 * G t / √(K t.1) := by
  filter_upwards [isOpen_interior.mem_nhds hp] with z hz
  have hb := interior_subset hz
  have hk := K_pos hb
  change z.2 / K z.1 * a (X z) = _
  rw [ha.value _ hb]
  change z.2 / K z.1 * (√(K z.1) * G z) = _
  field_simp
  rw [Real.sq_sqrt hk.le]

theorem time_partials (ha : Model U a) (hp : p ∈ interior band) :
    let b := √(K p.1)
    dr (T a ∘ X) p = (p.2 * dr G p * b - p.2 * G p * (k' p.1/(2*b))) / b^2 ∧
    dt (T a ∘ X) p = (G p + p.2 * dt G p) / b := by
  have hb := interior_subset hp
  have h₁ := K_pos hb
  have hk := (Real.sqrt_pos.mpr h₁).ne'
  have hs : DifferentiableAt ℝ (T a ∘ X) p :=
    ((contDiff_snd.mul ha.amplitude.1).differentiable (by simp) _).comp p
      ((X_smooth hb).differentiableAt (by simp))
  have he := (time_rep ha hp).fderiv_eq (𝕜 := ℝ)
  have hf : DifferentiableAt ℝ (fun t : Plane => t.2 * G t / √(K t.1)) p :=
    hs.congr_of_eventuallyEq (time_rep ha hp).symm
  have hd := fixed_smooth.2.1.differentiable (by simp) p
  dsimp only
  delta dr dt
  rw [he]
  refine ⟨?_,?_⟩
  · have hx := ((derivR hd).const_mul p.2).div
      ((K_deriv (narrow (range_band hb))).sqrt h₁.ne') hk
    exact (derivR hf).unique hx
  · have hy := ((hasDerivAt_id' p.2).fun_mul (derivZ hd)).div_const (√(K p.1))
    rw [one_mul] at hy
    exact (derivZ hf).unique hy

theorem time_chain (ha : Model U a) (hp : p ∈ band) :
    dr (T a) (X p) = dr (T a ∘ X) p * A p + dt (T a ∘ X) p * B p ∧
    dt (T a) (X p) = dt (T a ∘ X) p * K p.1 := by
  have hT : ContDiff ℝ ∞ (T a) := contDiff_snd.mul ha.amplitude.1
  have hc := fderiv_comp p (hT.differentiable (by simp) (X p))
    ((X_smooth hp).differentiableAt (by simp))
  have hv (u : Plane) : fderiv ℝ (T a) (X p) u =
      dr (T a ∘ X) p * (A p * u.1) + dt (T a ∘ X) p * (B p * u.1 + K p.1 * u.2) := by
    have he : fderiv ℝ (T a ∘ X) p (Y p u) = fderiv ℝ (T a) (X p) u := by
      rw [hc,ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply
        (fderiv ℝ X p) (Y p),Y_right hp,ContinuousLinearMap.id_apply]
    rw [← he,Y_apply]
    have hs (r y : ℝ) : (r,y) = r • ((1,0):Plane) + y • ((0,1):Plane) := by ext <;> simp
    rw [hs,map_add,map_smul,map_smul]
    dsimp only [Lift.D,dr,dt,smul_eq_mul]
    ring
  exact ⟨by simpa using! hv (1,0),by simpa using! hv (0,1)⟩

def yterm (s y g gx gy : ℝ) :=
  y/(2*J s) * (2*K s*gx + k' s*(g+2*y*gy))

theorem time_jet (ha : Model U a) (hp : p ∈ interior band) :
    dr (T a) (X p) = √(K p.1) * yterm p.1 p.2 (G p) (dr G p) (dt G p) ∧
    dt (T a) (X p) = √(K p.1) * (G p + p.2 * dt G p) := by
  have hb := interior_subset hp
  have hj := J_pos (narrow (range_band hb))
  have hk := K_pos hb
  have hs := Real.sqrt_pos.mpr hk
  obtain ⟨hr,ht⟩ := time_chain ha hb
  obtain ⟨h₁,h₂⟩ := time_partials ha hp
  rw [hr,ht,h₁,h₂]
  delta yterm A B
  constructor
  · field_simp
    simp only [show √(K p.1)^4 = K p.1 ^ 2 by rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt hk.le],Real.sq_sqrt hk.le]
    ring
  · field_simp
    rw [Real.sq_sqrt hk.le]

/-- Logarithmic derivative coefficients before cancelling the tip. -/
def beta (s : ℝ) := v s * (1-s)
def ell (s : ℝ) := v s + 3*(1-s)

theorem beta_eq (s : ℝ) : beta s = w s - s*ell s := by
  delta beta v w ell
  ring

theorem beta_diff {s : ℝ} (h : s ∈ Lift.wide) :
    beta s * k' s = w s - K s * ell s := by
  have hv := Lift.v_pos h
  change v s * (1-s) * (1-32*(4-3*s/2)/(5*v s^3)) =
    w s - (s + 32*(1-s)/(5*v s^2)) * (v s + 3*(1-s))
  field_simp
  delta v w
  ring

theorem yterm_eq {s : ℝ} (h : s ∈ Lift.wide) (y g gx gy : ℝ) :
    2*(w s - s*(w s / K s)) * yterm s y g gx gy =
      y * (2*beta s*gx + (w s / K s - ell s)*(g+2*y*gy)) := by
  have hk := Lift.K_wide h
  have hj := J_pos h
  have he : w s - s*(w s/K s) = beta s * J s / K s := by
    rw [eq_div_iff hk.ne',J,mul_sub (beta s),mul_left_comm (beta s) s, beta_diff h,
      beta_eq s]
    field_simp
    ring
  rw [he,yterm]
  field_simp
  linear_combination y * (g+2*y*gy) * beta_diff h

/-- Polynomial scaled area. Only the value and first derivatives in the
regular (s,y) variables are needed. -/
def Qpoly {𝕜 : Type} [Field 𝕜] (s y g gx gy : 𝕜) : 𝕜 :=
  let a := 1 + 3*s/2
  let w := 1 + 9*s/2 - 3*s^2
  let l := a + 3*(1-s)
  let b := a*(1-s)
  let h := 1 + s*g^2
  let t := g + 2*y*gy
  h * (w^2*(1-y^2*g^4+s*t^2) +
    y^2 * ((b^2*g^2-(b+w)*l)*t^2 + 4*b^2*h*gx*(t+s*gx)))

def middle (s y g t m u : ℝ) : ℝ :=
  let h := 1+s*g^2
  h * (w s ^ 2 * (1-y^2*g^4+s*t^2) + y^2 * (s*m^2 - 2*w s*m + (w s-s*m)^2*g^2)*t^2
    + h*(s*u^2+2*(w s-s*m)*u*y*t))

theorem cancel_aux (s y g t m l r d : ℝ) :
    let b := r - s*l
    let h := 1+s*g^2
    let u := y*(2*b*d+(m-l)*t)
    y^2 * (s*m^2 - 2*r*m + (r-s*m)^2*g^2)*t^2 + h*(s*u^2+2*(r-s*m)*u*y*t) =
    y^2 * ((b^2*g^2-(b+r)*l)*t^2 + 4*b^2*h*d*(t+s*d)) := by
  dsimp
  ring

theorem middle_poly {s : ℝ} (hs : s ∈ Lift.wide) (y g gx gy : ℝ) :
    middle s y g (g+2*y*gy) (w s/K s)
      (2*(w s-s*(w s/K s))*yterm s y g gx gy) =
      Qpoly s y g gx gy := by
  rw [yterm_eq hs,beta_eq]
  delta middle
  dsimp only
  rw [add_assoc,cancel_aux,← beta_eq]
  rfl

theorem scale_box (s y g t u r : ℝ) (hr : 0 < r) :
    w s^2 * box (s/r) (y/r) (√r*g) (√r*u) (√r*t) =
      middle s y g (2*t-g) (w s/r) (2*(w s-s*(w s/r))*u) := by
  have h : 2*(√r*t)-√r*g = √r*(2*t-g) := by ring
  dsimp only [box,middle]
  rw [h,mul_pow (√r),Real.sq_sqrt hr.le,mul_pow (√r) _ 4,
    show √r^4 = r^2 by rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt hr.le],
    mul_pow (√r),Real.sq_sqrt hr.le]
  rw [show s/r*(√r*u)+y/r*(√r*(2*t-g)) = √r*(s/r*u+y/r*(2*t-g)) by ring,
    mul_assoc _ (√r*u) (√r*_),mul_mul_mul_comm (√r) u (√r),← sq,Real.sq_sqrt hr.le]
  field_simp
  ring

theorem area_eq (ha : Model U a) (hp : p ∈ interior band)
    (hh : 0 < 1 + (X p).1 * a (X p)^2) :
    area a p = Qpoly p.1 p.2 (G p) (dr G p) (dt G p) := by
  obtain ⟨hr,ht⟩ := time_jet ha hp
  have h := interior_subset hp
  rw [area,mul_pow,mul_assoc,box_speed a (X p) hh,hr,ht,ha.value _ h]
  change w p.1^2 * box (p.1 / K p.1) (p.2/K p.1) (√(K p.1) * G p) _ _ = _
  rw [scale_box _ _ _ _ _ _ (K_pos h)]
  rw [show 2*(G p+p.2*dt G p)-G p = G p+2*p.2*dt G p by ring]
  exact middle_poly (narrow (range_band h)) _ _ _ _

end Submission.Obl.Clifford__trialWeight.Root
