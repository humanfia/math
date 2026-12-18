import Submission.Obl.Clifford__trialGrowth.Certificate
import Submission.Obl.Clifford__trialGrowth.Leading

/-! # Clearing the denominators of the radial change of variables

The log radius u is related to s by exp(2u) = c s (1+d s)²/(1-s).
Use x = z², and let p be the (s,x) jet of U in the amplitude b = √s U.
-/
open Real Set
open Submission.Lib.CliffordAngular.Angular Submission.Lib.CliffordTriangle.Cylinder
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialGrowth.Chart
open Leading

def q (d s : ℝ) := 1+d*s
def K (d s : ℝ) := q d s + 2*d*s*(1-s)
def I (d s : ℝ) := d*(K d s-(3-4*s)*q d s)
def Y (c d s : ℝ) := c*s*(q d s)^2/(1-s)

def lift (a s z w Q k i : ℝ) (p : Jet) : Jet :=
  let j := Q/k
  let v := p.y+2*s*p.a
  let u := p.b+s*p.d
  ⟨a*p.y,
    a*w*j*v,
    a*2*z*p.b,
    a*w*j*((1-3*s)*j*v+2*s*w*(i/k^2*v+j*(3*p.a+2*s*p.c))),
    4*a*z*w*j*u,
    a*(2*p.b+4*z^2*p.e)⟩

def parts (s x w q K I B : ℝ) (p : Jet) :=
  let o : ℝ := 1
  let U := p.y
  let r := p.a
  let t := p.b
  let rr := p.c
  let xx := p.e
  let rx := p.d/2
  let e := o-x
  let b := s*U*U
  let h := o+b
  let sq := b*b
  let V := U+2*s*r
  let H := U+4*x*t
  let T := V+2*x*(t+2*s*rx)
  let g := o-x*sq
  let m := h*(e*s*H*H+g)
  let L := s*w*w
  let A := L*q*q*V*V
  let f := 2*e*x*t
  let K2 := K*K
  let K3 := K*K2
  let P := m*q*((B*K2+w*q*K*(o-3*s)+2*L*I)*V+2*L*q*K*(3*r+2*s*rr))
  let Q := 4*(g*K2+x*h*A)*K*(e*(6*t+4*x*xx)-2*(U+2*x*t))
  let R := 4*q*q*K*h*L*V*H*e*T
  let D := B*q*h*h*x*A*V+2*A*h*K*(U*(o+x*(o+2*b))+f)+U*K3*(5*sq+3*o+x*b*(3*o-3*sq-8*b))
  let E := f*K3*(2*b*(11*b-9*o)*h+8*s*t*U*(2*o+x*(5*sq-2*b-9*o))+32*x*s*t*t*(o-x*(2*b+3*o)))
  let res := h*(P+Q-R+D)+E
  res

theorem parts_eq (c d s x : ℝ) (p : Jet) :
    Compute.scaled 1 c d s x p.y p.a p.b p.c p.e (p.d/2) =
      parts s x (1-s) (q d s) (K d s) (I d s) (4*(1-s)-c*q d s*q d s*s) p := by
  delta Compute.scaled Submission.Lib.CliffordLaurent.Compute.scaled
  norm_num only [parts,q,K,I,zsmul_eq_mul,Int.cast_ofNat]

def raw (D z : ℝ) (v : Jet) :=
  strip 1 D 0 (rAxis 0) (latitude z v) (block z v)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem clear (a z w Q k i D : ℝ) (hk : k ≠ 0) (p : Jet) :
    - k^3 * raw D z (lift a (a^2) z w Q k i p) =
      z*a*parts (a^2) (z^2) w Q k i (D*w) p := by
  rw [raw,neg_mul,←mul_neg,strip_eq,main,m_zero]
  simp only [parts,lift,h,mix,Leading.v,gap,Leading.speed,Leading.residual,latitude,Submission.Lib.CliffordTriangle.Cylinder.prod,tAxis]
  field_simp
  ring


def logJet (d s z : ℝ) (p : Jet) :=
  lift (√s) s z (1-s) (q d s) (K d s) (I d s) p

theorem K_one {d s : ℝ} (hd : 0 ≤ d) (hs : s ∈ Icc (0:ℝ) 1) :
    1 ≤ K d s := by
  have h0 := hs.1
  have h1 := sub_nonneg.mpr hs.2
  unfold K q
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem identity (c d s z : ℝ) (p : Jet) (hd : 0 ≤ d) (hs : s ∈ Ico (0:ℝ) 1) :
    - (K d s)^3 * raw (4-Y c d s) z (logJet d s z p) =
      z*√s*Compute.scaled 1 c d s (z^2) p.y p.a p.b p.c p.e (p.d/2) := by
  have hk := lt_of_lt_of_le zero_lt_one (K_one hd ⟨hs.1,hs.2.le⟩)
  have ht := clear (√s) z (1-s) (q d s) (K d s) (I d s) (4-Y c d s) hk.ne' p
  have hw : (4-Y c d s)*(1-s) = 4*(1-s)-c*q d s*q d s*s := by
    rw [Y,sub_mul,div_mul_cancel₀ _ (sub_ne_zero.mpr hs.2.ne')]
    ring
  rw [sq_sqrt hs.1,hw] at ht
  rw [parts_eq]
  exact ht

theorem small {s z : ℝ} {p : Jet}
    (hs : s ∈ Ico (0:ℝ) 1) {ε : ℝ} (h : |Candidate.polynomial s (z^2) p| ≤ ε) :
    |raw (4-Y (5/32) (3/2) s) z (logJet (3/2) s z p)| ≤ |z| * √s * ε := by
  have hk := K_one (by norm_num : (0:ℝ) ≤ 3/2) (s := s) ⟨hs.1,hs.2.le⟩
  have h1 := identity (5/32) (3/2) s z p (by norm_num) hs
  apply le_trans (le_mul_of_one_le_left (abs_nonneg _) (show 1 ≤ |-(K (3/2) s)^3| by
    rw [abs_neg,abs_pow]
    exact one_le_pow₀ (hk.trans (le_abs_self _))))
  rw [←abs_mul,h1,abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end Submission.Obl.Clifford__trialGrowth.Chart
