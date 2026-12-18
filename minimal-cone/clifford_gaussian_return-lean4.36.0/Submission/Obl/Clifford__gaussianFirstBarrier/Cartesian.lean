import Submission.Lib.CliffordSignedSystem
import Submission.Lib.CliffordBlockSymbol

/-! ## Extract the angular drift of the equation on the triangle

The signed equation has a factor q except for the angular drift term.
Extracting it before differentiating keeps a polynomial expression all
the way to the vertex.
-/
open Submission.Lib.CliffordAngular.Angular (Function2 Jet jet dr dt)
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordStripDrive (Solves Amplitude)
open Submission.Lib.CliffordProfile (scale)
open Submission.Lib.CliffordStripModel (zeroth graph)
open Submission.Lib.CliffordDrivenTriangle
open Submission.Lib.CliffordSignedSystem
open Submission.Lib.CliffordNewton (tt dd jet_T jet_D)
open Submission.Lib.CliffordTriangle.Cylinder (prod tAxis)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian

variable {r q a b c t : ℝ} {A f : Function2}

def n₀ (r a b v : ℝ) := -(K r a * b + a^2 * v)
def axial (r a n v : ℝ) := 2*r*n + (K r a - 2*r*a*v)*a - 2*v*(1-r*a^2)

def zeroPart (r q a v n d l : ℝ) :=
  let m := 1-r*a^2
  let w := 2*n+(r-2)*d
  let g := l + (r-2)*(1-r)^2*q^2*d^2
  let e := (q^2*w^2+4*v^2)*m - 4*w*v*(r-q^2*a^2)
  l * (10*n+(r-2)*(2*r*n-2*v*m)-(5-r)*d) -
    2*n*g + 2*v*e - (1-r)^2*q^2*d^3

theorem scaled (r q a n v : ℝ) (u : Coeff) (hu : u.r = q*n)
    (ht : u.t = K r a - 2*r*a*v) (hv : u.Q = -v) :
    let x := X r q a
    let d := axial r a n v
    let l := u.pair u x + bias 0 r * (u.ax x)^2
    zeroth 0 x u = q * zeroPart r q a v n d l := by
  intro x d l
  have he : u.ax x = q*d := by
    simp only [x,d,X,axial,Coeff.ax,hu,ht,hv]
    ring
  let h := u.shift (bias 0 r*u.ax x)
  have hp : h.pair h x = l + (r-2)*(1-r)^2*q^2*d^2 := by
    have hs : h.pair h x = l + bias 0 r*(1+bias 0 r*r)*(u.ax x)^2 := by
      simp only [h,l,Coeff.shift,Coeff.pair,Coeff.ax,x,X]
      ring
    rw [hs,he,bias]
    ring
  have hd : h.diff x =
      q*((q^2*(2*n+(r-2)*d)^2+4*v^2)*(1-r*a^2) -
          4*(2*n+(r-2)*d)*v*(r-q^2*a^2)) := by
    simp only [h,Coeff.shift,Coeff.diff,he,hu,hv,bias]
    dsimp only [x,X]
    ring
  unfold zeroth
  change action 0 r _ _ _ _ (u.r*(2*h.pair h x)+u.Q*(2*h.diff x)) = _
  rw [hp,hd]
  unfold action
  change l * _ - _ + _ = _
  rw [he,hu,hv]
  dsimp only [x,X,zeroPart,bias,drift,extra]
  ring

theorem zero_eq (r q a b v : ℝ) :
    let n := n₀ r a b v
    Z 0 r q a (q*b) v =
      q * zeroPart r q a v n (axial r a n v) (L 0 r q a (q*b) v) := by
  let u := N r q a (q*b) v
  have hr : u.r = q*n₀ r a b v := by dsimp only [u,N,n₀]; ring
  have h := scaled r q a (n₀ r a b v) v u hr rfl rfl
  dsimp only at h
  rw [show u.pair u (X r q a) + bias 0 r * (u.ax (X r q a))^2 = _
    from length_eq 0 r q a (q*b) v] at h
  exact h

def m₁ (r q a b v : ℝ) :=
  4 * K r a * weight 0 r * (gap q a - (r^2-q^2)*(2*v-a)*(2*b))

def m₂ (r q a b : ℝ) :=
  4 * q * (gap q a * (bias 0 r + a^2*weight 0 r) +
    K r a * weight 0 r * (r^2-q^2)*(2*b)^2)

def low (r q a b c v : ℝ) :=
  let n := n₀ r a b v
  K r a * (2*m₁ r q a b v*b + 2*m₂ r q a b*c) +
    P 0 r q a v * (v*(4*a*b+2*r*b*b)) +
    m₁ r q a b v * (2*v*(a*(2*v-a)+2*r*q*b*c)) +
    Q 0 r q a (q*b) * (v*(2*r*c*c)) -
    zeroPart r q a v n (axial r a n v) (L 0 r q a (q*b) v)

def length (r q : ℝ) (p : Jet) :=
  L 0 r q p.y (q*p.a) (p.y+q*p.b)

def main (r q : ℝ) (p : Jet) :=
  principal 0 r q p.y p.a p.b p.c p.d p.e +
    low r q p.y p.a p.b (p.y+q*p.b)

theorem high_eq (r q a b c C M' E : ℝ) :
    K r a * (P 0 r q a (a+q*c)*C + M 0 r q a (q*b) (a+q*c)*M' +
      Q 0 r q a (q*b)*E) = principal 0 r q a b c C M' E := by
  simp only [P,M,Q,principal,ang,rad,weight,bias,K]
  ring

theorem split (r q : ℝ) (p : Jet) :
    -graph 0 r (tt q p) (dd r q p) =
      q * main r q p + 8 * K r p.y * gap q p.y * r * p.b ∧
    square 0 r (tt q p) (dd r q p) = length r q p := by
  obtain ⟨h,h'⟩ := signed 0 r q p
  simp only [tt_eq,prod,tAxis,zero_mul,one_mul,zero_add] at h h' ⊢
  refine ⟨?_,h'⟩
  rw [h,main,← high_eq]
  simp only [form,rem,low,C,zero_eq]
  have hm (v : ℝ) : M 0 r q p.y (q*p.a) v = q*m₁ r q p.y p.a v := by
    unfold M m₁; ring
  have hn : Q 0 r q p.y (q*p.a) = 4*r*gap q p.y + q*m₂ r q p.y p.a := by
    unfold Q m₂; ring
  simp only [hm,hn]
  ring

theorem law (ha : Amplitude A) (he : Solves 1 f t A) (hp : (r,q) ∈ domain) :
    let p := jet A (r,q)
    q * main r q p + 8 * K r p.y * gap q p.y * r * p.b +
      t * (f (r,q*p.y) * Real.sqrt (length r q p)^3) = 0 := by
  have h := opJ_eq ha.1 hp 1 f t
  rw [he _ hp,mul_zero] at h
  have hs : scale 1 = 0 := by norm_num [scale]
  rw [hs] at h
  change -graph 0 r (jet (T A) (r,q)) (jet (D A) (r,q)) +
    t*source 0 f r (jet (T A) (r,q)) (jet (D A) (r,q)) = 0 at h
  rw [jet_T ha.1,jet_D ha.1] at h
  dsimp only at h
  rw [source,(split ..).1,(split ..).2] at h
  exact h

theorem vertex (p : Jet) : main 0 0 p = 16*p.a + 8*p.y^3 - 9*p.y ∧ length 0 0 p = 1 := by
  simp [main,principal,low,m₁,m₂,K,P,Q,gap,weight,length,L,n₀,axial,zeroPart,bias]
  ring

end Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
