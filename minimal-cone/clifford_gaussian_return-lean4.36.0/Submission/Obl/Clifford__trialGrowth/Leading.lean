import Submission.Lib.CliffordTriangle

/-! # The leading coefficients on the triangular strip

Use f = z b as the unknown for the energy estimate and divide the Euler
equation by z and the cubed area density. The mixed coefficient test can
be checked with only b and b_u, independently of b_z.
-/

open Real
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle.Cylinder
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialGrowth.Leading

def m (B z : ℝ) (p : Jet) := area B z p.y p.a p.b
def h (p : Jet) := 1 + p.y^2
def v (z : ℝ) (p : Jet) := p.y + 2*z*p.b
def gap (z : ℝ) (p : Jet) := 1 - z^2*p.y^4
def speed (B z : ℝ) (p : Jet) := B*z^2*h p*p.a^2
def mix (z : ℝ) (p : Jet) := (1-z^2)*(v z p)^2
def mult (B z : ℝ) (p : Jet) := h p ^ 2 / (√(m B z p))^3
def A (B z : ℝ) (p : Jet) := mult B z p * m 0 z p
def F (B z : ℝ) (p : Jet) := 4 * mult B z p * (gap z p + speed B z p)
def G (B z : ℝ) (p : Jet) := -2*mult B z p * B*z*h p*p.a*v z p

def eq (B D H z : ℝ) (p : Jet) :=
  -(h p) * strip B D H (rAxis 0) (latitude z p) (block z p) / (√(m B z p))^3

def shift (p : Jet) (x y w : ℝ) : Jet := ⟨p.y,p.a,p.b,p.c+x,p.d+y,p.e+w⟩

theorem m_eq (B z : ℝ) (p : Jet) :
    m B z p = h p*(mix z p + gap z p + speed B z p) := by
  simp only [m,h,mix,v,gap,speed,area]
  ring

theorem m_zero (z : ℝ) (p : Jet) : m 0 z p = h p*(mix z p + gap z p) := by
  simp only [m_eq,speed,zero_mul,add_zero]

theorem m_shift (B z : ℝ) (p : Jet) (x y w : ℝ) : m B z (shift p x y w) = m B z p := rfl

set_option maxHeartbeats 2000000 in
theorem strip_shift (B D H z : ℝ) (p : Jet) (x y w : ℝ) :
    strip B D H (rAxis 0) (latitude z (shift p x y w)) (block z (shift p x y w)) -
    strip B D H (rAxis 0) (latitude z p) (block z p) =
      -z*h p*(B*m 0 z p*x - 2*B*z*h p*p.a*v z p*(1-z^2)*y +
        4*(gap z p+speed B z p)*(1-z^2)*w) := by
  simp only [strip,rAxis,latitude,block,prod,tAxis,pair,shift,h,v,m,area,gap,speed]
  ring

theorem eq_shift (B D H z : ℝ) (p : Jet) (x y w : ℝ) :
    eq B D H z (shift p x y w) - eq B D H z p =
      z*(B*A B z p*x + G B z p*(1-z^2)*y + F B z p*(1-z^2)*w) := by
  unfold eq
  rw [m_shift,show h (shift p x y w) = h p from rfl,← sub_div,← mul_sub,strip_shift]
  unfold A F G mult
  ring

theorem ratio (B z : ℝ) (p : Jet) :
    (1-z^2)*G B z p^2 = 4*(mult B z p)^2*B*h p*mix z p*speed B z p := by
  unfold G mix speed
  ring

theorem det (B z : ℝ) (p : Jet) :
    A B z p*B*F B z p - (1-z^2)*G B z p^2 =
      4*(mult B z p)^2*B*m B z p*gap z p := by
  rw [ratio]
  unfold A F
  rw [m_zero,m_eq]
  ring

theorem small (B z : ℝ) (p : Jet) (hB : 0 ≤ B) (hz : |z| ≤ 1)
    (ha : 3 * speed B z p ≤ gap z p) :
    4*(1-z^2)*G B z p^2 ≤ A B z p*B*F B z p := by
  have hh : 0 < h p := by unfold h; positivity
  have hm : 0 ≤ mix z p := mul_nonneg (by nlinarith [abs_le.mp hz]) (sq_nonneg _)
  have hs : 0 ≤ speed B z p := by unfold speed; positivity
  have hg : 0 ≤ gap z p := by linarith
  have hx : 4*mix z p * speed B z p ≤ (mix z p+gap z p)*(gap z p+speed B z p) :=
    by nlinarith [mul_le_mul_of_nonneg_left ha hm]
  rw [mul_assoc,ratio]
  unfold A F
  rw [m_zero]
  linarith only [mul_le_mul_of_nonneg_left hx
    (show 0 ≤ (mult B z p)^2*B*h p by positivity)]


/-- The polynomial remainder vanishes to first order in z even for
arbitrary (not necessarily even) input jets. Dependence on the angular
derivative has a factor of 1-z². -/
def residual (B D H z : ℝ) (p : Jet) :=
  let b := p.y
  let a := p.a
  let c := p.b
  let j := h p
  let η := 1-z^2
  B*(D-H)*j^3*z^2*a^3 +
    2*B*a^2*j^2*(b*(1+z^2*(1+2*b^2)) + η*z*c) +
    b*j*(5*b^4+3+z^2*b^2*(-3*b^4-8*b^2+3)) +
    η*c*(2*z*b^2*j*(11*b^2-9) +
      4*c*b*(2+z^2*(5*b^4-2*b^2-9)) +
      8*z*c^2*(1-z^2*(2*b^2+3)))

/-- The principal part on latitude f=z b including radial drift and the
full Legendre operator. The mixed entry of a Jet is twice f_uz. -/
def main (B D z : ℝ) (p : Jet) :=
  let f := latitude z p
  m 0 z p * (B*f.c + D*f.a) +
    4*(gap z p + speed B z p)*((1-z^2)*f.e-2*z*f.b) -
    2*B*z*h p*p.a*v z p*(1-z^2)*f.d

set_option maxHeartbeats 2000000 in
theorem strip_eq (B D H z : ℝ) (p : Jet) :
    -strip B D H (rAxis 0) (latitude z p) (block z p) =
      h p * main B D z p + z * residual B D H z p := by
  simp only [main,residual,h,m,v,area,gap,speed,strip,rAxis,latitude,block,prod,
    tAxis,pair,lower,lengthSq]
  ring

def lowerPart (B D H z : ℝ) (p : Jet) :=
  z * h p * residual B D H z p / (√(m B z p))^3

theorem eq_main (B D H z : ℝ) (p : Jet) :
    let f := latitude z p
    eq B D H z p = A B z p * (B*f.c + D*f.a) +
        F B z p*((1-z^2)*f.e-2*z*f.b) +
        G B z p*(1-z^2)*f.d + lowerPart B D H z p := by
  unfold eq
  rw [neg_mul,← mul_neg,strip_eq]
  simp only [main,lowerPart,A,F,G,mult]
  ring

theorem positive (B z : ℝ) (p : Jet) (hB : 0 ≤ B) (hz : |z| ≤ 1) (hs : |z*p.y^2| < 1) :
    0 < A B z p ∧ 0 < F B z p := by
  have hm := area_pos hB hz hs p.a p.b
  have hm' : 0 < m 0 z p := area_pos le_rfl hz hs _ _
  have hp : 0 < gap z p := by unfold gap; nlinarith [abs_lt.mp hs]
  have ht : 0 < mult B z p := by unfold mult m h; positivity
  have hq : 0 ≤ speed B z p := by unfold speed h; positivity
  unfold A F
  constructor <;> positivity

theorem margin {c B z : ℝ} {p : Jet} (hB : 0 ≤ B) (hz : |z| ≤ 1) (hs : |z*p.y^2| < 1)
    (ha : c^2*m B z p^3 ≤ h p^4*m 0 z p^2)
    (hf : c^2*m B z p^3 ≤ 16*h p^4*(gap z p+speed B z p)^2) :
    c ≤ A B z p ∧ c ≤ F B z p := by
  have hm : 0 < m B z p := area_pos hB hz hs _ _
  obtain ⟨hp,hq⟩ := positive B z p hB hz hs
  have hs' : (√(m B z p)^3)^2 = m B z p^3 := by
    rw [← pow_mul,mul_comm (3:ℕ),pow_mul,Real.sq_sqrt hm.le]
  have he : (A B z p)^2*m B z p^3 = h p^4*m 0 z p^2 := by
    unfold A mult
    rw [← hs',mul_pow,div_pow]
    field_simp
  have he' : (F B z p)^2*m B z p^3 = 16*h p^4*(gap z p+speed B z p)^2 := by
    unfold F mult
    rw [← hs',mul_pow,mul_pow,div_pow]
    field_simp
    ring
  have hh : 0 < m B z p^3 := by positivity
  constructor
  · nlinarith only [hp,le_of_mul_le_mul_right (ha.trans_eq he.symm) hh]
  · nlinarith only [hq,le_of_mul_le_mul_right (hf.trans_eq he'.symm) hh]


end Submission.Obl.Clifford__trialGrowth.Leading
