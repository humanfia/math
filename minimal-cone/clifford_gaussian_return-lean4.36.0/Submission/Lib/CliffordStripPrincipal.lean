import Submission.Lib.CliffordTriangle

/-! # Principal part and edge drifts of the prescribed strip equation

For the amplitude b in strip coordinates, the signed latitude is z b.
The symmetric matrix (rr, rz, zz) acts on its variations after factoring
out the nonzero scalar −(1+b²). The two squares give lower and upper
comparisons with a diagonal operator, without dividing by B, z or 1−z².
The prescribed right hand side involves only the first jet and the area.
The area is independent of the radial slope at B = 0 and independent of
the angular slope at the two sides.
-/

open Submission.Lib.CliffordAngular.Angular (Jet)
open Submission.Lib.CliffordTriangle.Cylinder
open Submission.Lib.CliffordTriangle.Triangle (op)
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordStripPrincipal

def h (p : Jet) : ℝ := 1 + p.y^2
def P (z : ℝ) (p : Jet) : ℝ := 1 - z^2 * p.y^4
def J (z : ℝ) (p : Jet) : ℝ := p.y + 2*z*p.b
def M (B z : ℝ) (p : Jet) : ℝ := area B z p.y p.a p.b
def rr (B z : ℝ) (p : Jet) : ℝ := B*h p*(P z p + (1-z^2)*(J z p)^2)
def rz (B z : ℝ) (p : Jet) : ℝ := -2*B*z*h p*(1-z^2)*p.a*J z p
def zz (B z : ℝ) (p : Jet) : ℝ := 4*(1-z^2)*(P z p + B*h p*z^2*p.a^2)

def form (B z : ℝ) (p : Jet) (u v : ℝ) : ℝ :=
  rr B z p * u^2 + 2 * rz B z p * u*v + zz B z p * v^2

theorem area_split (B z : ℝ) (p : Jet) :
    M B z p = h p * (P z p + (1-z^2)*(J z p)^2 + B*z^2*h p*p.a^2) := by
  delta M h J P area
  ring

theorem det (B z : ℝ) (p : Jet) :
    rr B z p * zz B z p - (rz B z p)^2 = 4*B*(1-z^2)*P z p*M B z p := by
  rw [area_split]
  delta rr rz zz
  ring

theorem lower_square (B z : ℝ) (p : Jet) (u v : ℝ) :
    form B z p u v = P z p * (B*h p*u^2 + 4*(1-z^2)*v^2) +
      B*h p*(1-z^2)*(J z p*u - 2*z*p.a*v)^2 := by
  delta form rr rz zz
  ring

theorem upper_square (B z : ℝ) (p : Jet) (u v : ℝ) :
    h p * form B z p u v = M B z p * (B*h p*u^2 + 4*(1-z^2)*v^2) -
      h p * (B*z*h p*p.a*u + 2*(1-z^2)*J z p*v)^2 := by
  rw [area_split]
  delta form rr rz zz
  ring

theorem bounds {B z : ℝ} (hB : 0 ≤ B) (hz : |z| ≤ 1) (p : Jet) (u v : ℝ) :
    let N := B*h p*u^2 + 4*(1-z^2)*v^2
    P z p * N ≤ form B z p u v ∧ h p * form B z p u v ≤ M B z p * N := by
  have hw : 0 ≤ 1-z^2 := by nlinarith [abs_le.mp hz]
  have hh : 0 < h p := by delta h; positivity
  constructor
  · rw [lower_square]
    apply le_add_of_nonneg_right
    positivity
  · rw [upper_square]
    apply sub_le_self
    positivity

theorem margin {z : ℝ} {p : Jet} (hm : |z| * p.y^2 ≤ 1 - 1/100) :
    199/10000 ≤ P z p := by
  have he : (|z| * p.y^2)^2 ≤ (1-1/100:ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) hm 2
  rw [mul_pow, sq_abs, ← pow_mul] at he
  delta P
  norm_num at he
  linarith

theorem area_ge {B z : ℝ} (hB : 0 ≤ B) (hz : |z| ≤ 1) (p : Jet) :
    h p * P z p ≤ M B z p := by
  have hw : 0 ≤ 1-z^2 := by nlinarith [abs_le.mp hz]
  have hh : 0 < h p := by delta h; positivity
  rw [area_split]
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_right (by positivity))) hh.le

/-- The entries are signed cofactors of the pulled back form. -/
theorem cofactors (B z : ℝ) (p : Jet) :
    let t := latitude z p
    let q := block z p
    let g := pair B t.y q.y
    g 0 t.b q.b 0 t.b q.b = rr B z p ∧
    -g 1 t.a q.a 0 t.b q.b = rz B z p ∧
    g 1 t.a q.a 1 t.a q.a = zz B z p := by
  dsimp only [latitude, block, prod, tAxis, pair, rr, rz, zz, P, J, h]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Add prescribed second derivatives to the signed latitude and the
corresponding normal variation to the other coordinate. The mixed jet
slot is the sum over the two orders of differentiation. -/
theorem principal (B D H r z : ℝ) (p : Jet) (u v w : ℝ) :
    let t := latitude z p
    let q := block z p
    strip B D H (rAxis r)
        { t with c := t.c+u, d := t.d+v, e := t.e+w }
        { q with c := q.c-2*p.y*u, d := q.d-2*p.y*v, e := q.e-2*p.y*w } =
      strip B D H (rAxis r) t q -
        h p * (rr B z p*u + rz B z p*v + zz B z p*w) := by
  obtain ⟨hr, hm, hz⟩ := cofactors B z p
  have hx : 2*p.y*(latitude z p).b + (block z p).b = h p := by
    dsimp only [latitude, block, prod, tAxis, h]
    ring
  dsimp only [strip, rAxis]
  rw [← hr, ← hm, ← hz, ← hx]
  ring

/-- Dependence of the original equation on the high slots of the b jet. -/
theorem split (l r z : ℝ) (p : Jet) :
    let B := radial l r
    op l r z p = op l r z ⟨p.y,p.a,p.b,0,0,0⟩ -
      z*h p * (rr B z p*p.c + rz B z p*p.d + zz B z p*p.e) := by
  obtain ⟨hr, hm, hz⟩ := cofactors (radial l r) z p
  dsimp only [op, strip, rAxis]
  rw [← hr, ← hm, ← hz]
  dsimp only [latitude, block, prod, tAxis, h]
  ring

theorem area_rim (z : ℝ) (p : Jet) :
    M 0 z p = M 0 z ⟨p.y,0,p.b,0,0,p.e⟩ := by
  simp only [area_split, zero_mul, J, h, P]

theorem rim (l z : ℝ) (p : Jet) :
    op l 1 z p = op l 1 z ⟨p.y,0,p.b,0,0,p.e⟩ +
      2*(1+l)*z*h p*M 0 z p*p.a := by
  have hb : radial l 1 = 0 := by delta radial; ring
  have hd : driftR l 1 = -2*(1+l) := by delta driftR; ring
  rw [op,op,hb,hd]
  dsimp only [strip, lower, rAxis, latitude, block, prod, tAxis, pair, lengthSq, h, M, area]
  ring

theorem area_side {z : ℝ} (hz : z^2 = 1) (B : ℝ) (p : Jet) :
    M B z p = M B z ⟨p.y,p.a,0,p.c,0,0⟩ := by
  simp only [area_split, hz, sub_self, zero_mul, h, P]

theorem side {z : ℝ} (hz : z^2 = 1) (l r : ℝ) (p : Jet) :
    op l r z p = op l r z ⟨p.y,p.a,0,p.c,0,0⟩ + 8*M (radial l r) z p*p.b := by
  have h0 : z ≠ 0 := by intro e; rw [e] at hz; norm_num at hz
  apply mul_left_cancel₀ (show -(z*(1+p.y^2)) ≠ 0 by
    exact neg_ne_zero.mpr (mul_ne_zero h0 (by positivity)))
  rw [mul_add _ (op _ _ _ _) _, op, op, ← euler_eq]
  have e := euler_eq (radial l r) (driftR l r) (halfDeriv l r) z r
    ⟨p.y,p.a,0,p.c,0,0⟩
  rw [e.symm]
  simp only [euler, source, M, area, hz, sub_self, zero_mul, mul_zero]
  ring

theorem drift_neg {l r : ℝ} (hl : 0 ≤ l) (hr : 7/8 ≤ r) (hu : r ≤ 1) :
    driftR l r ≤ -63/64 := by
  have hr0 : 0 ≤ r := by linarith
  have hv : 8*(1-r)*(1-r+l*r)+4*(1-r)-2*r*(1+l) ≤ -9/8 := by
    have hh : 0 ≤ l*r := mul_nonneg hl hr0
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hh (show 8*(1-r)-2 ≤ 0 by linarith)]
  delta driftR
  nlinarith [mul_le_mul_of_nonneg_left hv hr0]

end Submission.Lib.CliffordStripPrincipal
