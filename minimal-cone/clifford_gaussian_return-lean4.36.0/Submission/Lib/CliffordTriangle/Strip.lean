import Submission.Lib.CliffordTriangle.Jet

/-! # A polynomial equation for coordinates on a fixed strip

The three components R,T,Q represent the radial coordinate (with given
speed B and drift D), the fifth coordinate on the unit sphere and the
normalized block difference on that sphere. A strip parametrization
satisfies Q = ±(1−T²) at its two edges. Both coordinates are allowed to
vary in both parameters. The coefficients below involve no divisions by
a parametrization derivative or a distance to an edge.
-/
open Filter Set CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordTriangle.Cylinder

/-- Quadratic form on the normal covector (-u,-k,h). -/
def lengthSq (B t q h u k : ℝ) :=
  B*u^2 + 4*(1-t^2)*h^2 + k^2 - (t*k-2*q*h)^2

/-- Terms without second derivatives. -/
def lower (B D H t q h u k : ℝ) :=
  let c := t*k-2*q*h
  let w := 2*t*q*h+(1-t^2)*k
  lengthSq B t q h u k * (D*u+6*q*h-2*t*k) -
    B*u^2*(2*c+H*u) - w*(-4*t*h^2+c*k)

/-- The cofactor of the quadratic form, restricted to tangent vectors. -/
def pair (B t q r₁ t₁ q₁ r₂ t₂ q₂ : ℝ) :=
  4*((1-t^2)^2-q^2)*r₁*r₂ +
    B*(4*(1-t^2-q^2)*t₁*t₂ + 2*t*q*(t₁*q₂+q₁*t₂) + (1-t^2)*q₁*q₂)

def density (B : ℝ) (R T Q : Jet) :=
  lengthSq B T.y Q.y (R.a*T.b - R.b*T.a) (Q.a*T.b-Q.b*T.a) (R.a*Q.b-R.b*Q.a)

def strip (B D H : ℝ) (R T Q : Jet) :=
  let h := R.a*T.b - R.b*T.a
  let u := Q.a*T.b - Q.b*T.a
  let k := R.a*Q.b - R.b*Q.a
  let g := pair B T.y Q.y
  g R.b T.b Q.b R.b T.b Q.b * (h*Q.c-u*R.c-k*T.c) -
    g R.a T.a Q.a R.b T.b Q.b * (h*Q.d-u*R.d-k*T.d) +
    g R.a T.a Q.a R.a T.a Q.a * (h*Q.e-u*R.e-k*T.e) +
    lower B D H T.y Q.y h u k

theorem strip_det (B : ℝ) (R T Q : Jet) :
    let g := pair B T.y Q.y
    g R.a T.a Q.a R.a T.a Q.a * g R.b T.b Q.b R.b T.b Q.b -
      g R.a T.a Q.a R.b T.b Q.b ^ 2 =
        4 * B * ((1-T.y^2)^2-Q.y^2) * density B R T Q := by
  simp only [pair,density,lengthSq]
  ring

theorem density_comp (B : ℝ) (R T p : Jet) :
    density B R T (composite p R T) =
      (R.a*T.b - R.b*T.a)^2 * (K T.y p.y p.b+B*p.a^2) := by
  simp only [density,lengthSq,K,composite,lin]
  ring

theorem lower_comp (B D H t h : ℝ) (p : Jet) :
    lower B D H t p.y h (p.a*h) (p.b*h) =
      h^3 * lower B D H t p.y 1 p.a p.b := by
  simp only [lower,lengthSq]
  ring

set_option maxHeartbeats 2000000 in
theorem strip_comp (B D H : ℝ) (R T p : Jet) :
    strip B D H R T (composite p R T) =
      (R.a*T.b - R.b*T.a)^3 * eqn B D H T.y p := by
  simp only [strip,composite,lin,quad,eqn,pair,lower,lengthSq,K,V]
  ring

theorem strip_for_graph {R T p : Function2} {z : ℝ × ℝ}
    (hp : ContDiffAt ℝ ∞ p (R z,T z)) (hr : ContDiffAt ℝ ∞ R z)
    (ht : ContDiffAt ℝ ∞ T z) (B D H : ℝ) :
    strip B D H (jet R z) (jet T z) (jet (fun x => p (R x,T x)) z) =
      (dr R z*dt T z - dt R z*dr T z)^3 * eqn B D H (T z) (jet p (R z,T z)) := by
  rw [jet_comp hp hr ht, strip_comp]
  rfl


theorem edge_tangent (B t σ r₁ t₁ r₂ t₂ q₂ : ℝ) (hσ : σ^2 = 1) :
    pair B t (σ*(1-t^2)) r₁ t₁ (-2*σ*t*t₁) r₂ t₂ q₂ = 0 := by
  unfold pair
  linear_combination (-4*(1-t^2)^2*r₁*r₂-4*B*(1-t^2)*t₁*t₂)*hσ

theorem edge_normal (B t σ r v w : ℝ) (hσ : σ^2 = 1) :
    pair B t (σ*(1-t^2)) r v w r v w =
      B*(1-t^2)*(w+2*σ*t*v)^2 := by
  unfold pair
  linear_combination (-4*(1-t^2)^2*r^2-4*B*(1-t^2)*v^2)*hσ

theorem edge_slope (t σ b : ℝ) (hσ : σ^2 = 1) :
    K t (σ*(1-t^2)) b = (1-t^2)*(b+2*σ*t)^2 := by
  unfold K
  linear_combination (-4*(1-t^2))*hσ

def rAxis (u : ℝ) : Jet := ⟨u,1,0,0,0,0⟩
def tAxis (z : ℝ) : Jet := ⟨z,0,1,0,0,0⟩

/-- The equation of a latitude T as a function of block difference z.
Useful at the center where the projection to (u,T) is singular. -/
def nearPlane (B D H z : ℝ) (F : Jet) :=
  -strip B D H (rAxis 0) F (tAxis z)

def linear (B D z : ℝ) (F : Jet) :=
  B * F.c + D * F.a + 3 * F.y + 4 * ((1-z^2)*F.e - z*F.b*2)

def weighted (ε : ℝ) (p : Jet) : Jet :=
  ⟨ε*p.y,ε*p.a,ε*p.b,ε*p.c,ε*p.d,ε*p.e⟩

theorem zero_plane (B D H z : ℝ) :
    nearPlane B D H z ⟨0,0,0,0,0,0⟩ = 0 := by
  simp [nearPlane,strip,pair,lower,rAxis,tAxis]


theorem plane_expansion (B D H z : ℝ) (p : Jet) :
    ∃ c d : ℝ, ∀ ε, nearPlane B D H z (weighted ε p) =
      ε * linear B D z p + ε^3*c + ε^5*d := by
  let L := linear B D z p
  let A := nearPlane B D H z p - L
  let C := nearPlane B D H z (weighted 2 p) - 2*L
  refine ⟨(32*A-C)/24,(C-8*A)/24,fun ε => ?_⟩
  simp only [C,A,L,nearPlane,strip,pair,lower,lengthSq,weighted,linear,rAxis,tAxis]
  ring

theorem linear_plane (B D H z : ℝ) (p : Jet) :
    HasDerivAt (fun ε => nearPlane B D H z (weighted ε p)) (linear B D z p) 0 := by
  obtain ⟨c,d,h⟩ := plane_expansion B D H z p
  rw [funext h]
  have he := hasDerivAt_id' (0 : ℝ)
  simpa [Pi.add_def] using ((he.mul_const (linear B D z p)).add
    ((he.pow 3).mul_const c)).add ((he.pow 5).mul_const d)

end Submission.Lib.CliffordTriangle.Cylinder
