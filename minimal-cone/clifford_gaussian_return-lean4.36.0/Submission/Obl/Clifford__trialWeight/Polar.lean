-- Adapted from o074 x0200 f902264, Polar.lean
import Submission.Obl.Clifford__trialWeight.Polynomial

/-! # The area polynomial in terms of jets on the square -/
open Submission.Lib.CliffordEllipse.Ellipse (Space Plane emb)
open Submission.Lib.CliffordFixed (U F G)
open Submission.Obl.Clifford__trialGrowth.Repair (fixed_smooth)
open Submission.Lib.CliffordAngular.Angular (dr dt)
open Submission.Lib.CliffordJetWindow (derivR derivZ)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialWeight.Root

def polar {𝕜 : Type} [Field 𝕜] (s x g d e : 𝕜) : 𝕜 :=
  let w := 1 + 9*s/2 - 3*s^2
  let a := 1 + 3*s/2
  let h := 1+s*g^2
  w^2*h*(s*(1-x)*(g+4*x*e)^2+1-s^2*x*g^4) +
    s*x*h^2*a^2*(1-s)^2*(g+2*s*d)^2

theorem polar_algebra {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] (s t g gx gy : 𝕜) :
    Qpoly s (s*t) g gx gy =
    let w := 1 + 9*s/2 - 3*s^2
    let a := 1 + 3*s/2
    let h := 1+s*g^2
    w^2*h*(s*(1-t^2)*(g+2*(s*t)*gy)^2+1-s^2*t^2*g^4) +
      s*t^2*h^2*a^2*(1-s)^2*(g+2*s*(gx+t*gy))^2 := by
  let l := 1+3*s/2+3*(1-s)
  let w := 1+9*s/2-3*s^2
  let b := (1+3*s/2)*(1-s)
  have hb : b = w-s*l := by unfold w l b; ring
  have h : ∀ r v : 𝕜,
      let u := 1+s*g^2
      u * (w^2*(1-(s*t)^2*g^4+s*r^2) +
        (s*t)^2*((b^2*g^2-(b+w)*l)*r^2+4*b^2*u*v*(r+s*v))) =
      w^2*u*(s*(1-t^2)*r^2+1-s^2*t^2*g^4) + s*t^2*u^2*b^2*(r+2*s*v)^2 := by
    intros r v
    rw [hb]
    dsimp only
    ring
  dsimp only [Qpoly]
  rw [h]
  rw [show g+2*(s*t)*gy+2*s*gx = g+2*s*(gx+t*gy) by ring]
  unfold b w
  rw [mul_pow]
  ring

theorem G_square (s t : ℝ) : G (s,s*t) = F (s,t^2) := by
  change U (s,(s*t)^2) = U (s,s^2*t^2)
  rw [mul_pow]

theorem G_first (s t : ℝ) :
    dr F (s,t^2) = dr G (s,s*t)+t*dt G (s,s*t) ∧
    2*t*dt F (s,t^2) = s*dt G (s,s*t) := by
  have hg := (fixed_smooth.2.1.differentiable (by simp) (s,s*t)).hasFDerivAt
  have hf : DifferentiableAt ℝ F (s,t^2) := fixed_smooth.2.2.differentiable (by simp) _
  constructor
  · have hr : HasDerivAt (fun u => G (u,u*t)) (fderiv ℝ G (s,s*t) (1,1*t)) s :=
      hg.comp_hasDerivAt (l := G) (f := fun u => (u,u*t)) s ((hasDerivAt_id' s).prodMk ((hasDerivAt_id' s).mul_const t))
    rw [show (fun u => G (u,u*t)) = fun u => F (u,t^2) by funext u; exact G_square _ _,
      show ((1,1*t):Plane) = (1,0) + t • ((0,1):Plane) by ext <;> simp,
      map_add,map_smul,smul_eq_mul] at hr
    exact (derivR hf).unique hr
  · have hr : HasDerivAt (fun u => G (s,s*u)) (fderiv ℝ G (s,s*t) (0,s*1)) t :=
      hg.comp_hasDerivAt (l := G) (f := fun u => (s,s*u)) t ((hasDerivAt_const t s).prodMk ((hasDerivAt_id' t).const_mul s))
    rw [show (fun u => G (s,s*u)) = fun u => F (s,u^2) by funext u; exact G_square _ _,
      show ((0,s*1):Plane) = s • ((0,1):Plane) by ext <;> simp,map_smul,smul_eq_mul] at hr
    have ht := (derivZ hf).comp t ((hasDerivAt_id' t).pow 2)
    simpa only [Nat.cast_ofNat, Nat.reduceSub,pow_one,mul_one,mul_comm (dt F _)] using!
      ht.unique hr

theorem polar_real (s t : ℝ) :
    Qpoly s (s*t) (G (s,s*t)) (dr G (s,s*t)) (dt G (s,s*t)) =
    polar s (t^2) (F (s,t^2)) (dr F (s,t^2)) (dt F (s,t^2)) := by
  obtain ⟨hs,ht⟩ := G_first s t
  have h : 4*t^2*dt F (s,t^2) = 2*(s*t)*dt G (s,s*t) := by linear_combination 2*t*ht
  rw [polar_algebra,polar,G_square,hs,h]

theorem Extension.polar_real {P : Space → ℂ} (he : Extension P) (s t : ℝ) :
    areaC P (s,↑(s*t)) = ↑(polar s (t^2) (F (s,t^2)) (dr F (s,t^2)) (dt F (s,t^2))) := by
  have e₁ : ((1,0):Space) = emb (1,0) := by
    change ((1,0):Space) = ((↑(1:ℝ):ℂ),(↑(0:ℝ):ℂ))
    norm_num
  have e₂ : ((0,1):Space) = emb (0,1) := by
    change ((0,1):Space) = ((↑(0:ℝ):ℂ),(↑(1:ℝ):ℂ))
    norm_num
  rw [← Root.polar_real,cast_Qpoly]
  change areaC P (emb (s,s*t)) = _
  rw [areaC,he.match_real,e₁,e₂,he.match_deriv,he.match_deriv]
  rfl

end Submission.Obl.Clifford__trialWeight.Root
