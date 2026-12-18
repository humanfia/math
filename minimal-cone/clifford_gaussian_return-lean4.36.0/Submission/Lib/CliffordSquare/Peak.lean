import Submission.Lib.CliffordSquare.Closed

/-! # Sign of the equation at radial and angular extrema -/
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle.Cylinder
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordSquare

def reaction (x y : ℝ) :=
  y*(1-y^2)*(1+y^2)^2*(5-3*x*y^2)

/-- Coefficient of the angular slope after a barrier proportional to 1/(1−x). -/
def gain (x y b : ℝ) :=
  (1+y^2)*(24*(1-x)+4*x*(1-y^2)*(4-5*y^2+9*x*y^2)) +
    16*y*(1-x)*(x*b)*(2-9*x-2*x*y^2+5*x*y^4) +
    64*(1-x)*(x*b)^2*(1-3*x-2*x*y^2)

def angular (x y b e : ℝ) :=
  16*(1+y^2)*(1-x*y^4)*(x*((1-x)*e-2*b)) + b*gain x y b

theorem closed_peak (l r x : ℝ) (p : Jet) (hp : p.a = 0 ∨ radial l r = 0) :
    closed l r x p =
      (1+p.y^2)^2*N 1 x p.y (p.y+4*x*p.b)*(radial l r*p.c+driftR l r*p.a) +
        angular x p.y p.b p.e - reaction x p.y := by
  simp only [closed,expand,base,mass,P,N,h,gap,angular,gain,reaction]
  rcases hp with hp|hp <;> rw [hp] <;> ring

variable {x y b e : ℝ}

theorem gain_pos (hx : x ∈ I) (hx' : x < 1) (hy : y ∈ I)
    (hb : -1/8 ≤ x*b) (hb' : x*b ≤ 0) : 0 < gain x y b := by
  have x0 := hx.1
  have x1 := hx.2
  have y0 := hy.1
  have y1 := hy.2
  have h0 := sub_pos.mpr hx'
  have hy2 : y^2 ≤ 1 := by nlinarith
  have hx2 := mul_le_of_le_one_left (sq_nonneg y) x1
  have hp : -(1-x) ≤ 4-5*y^2+9*x*y^2 := by
    linarith only [sub_nonneg.mpr hy2,mul_nonneg h0.le (sub_nonneg.mpr hy2),
      mul_nonneg x0 (sq_nonneg y)]
  have hq : 0 ≤ 4*x*(1-y^2) := by have := sub_nonneg.mpr hy2; positivity
  have hv : 4*x*(1-y^2) ≤ 4 := by nlinarith [mul_nonneg x0 (sq_nonneg y)]
  have h1 : 20*(1-x) ≤ 24*(1-x)+4*x*(1-y^2)*(4-5*y^2+9*x*y^2) := by
    linarith only [mul_le_mul_of_nonneg_left hp hq,mul_le_mul_of_nonneg_right hv h0.le]
  have h2 : 2-9*x-2*x*y^2+5*x*y^4 ≤ 2 := by
    have h4 : y^4 ≤ 1 := by nlinarith [sq_nonneg y]
    linarith [mul_le_of_le_one_right x0 h4,mul_nonneg x0 (sq_nonneg y)]
  have h3 : -4 ≤ 1-3*x-2*x*y^2 := by linarith
  have h4 : -1/8 ≤ y*(x*b) := le_trans hb (by nlinarith)
  have h5 : (x*b)^2 ≤ 1/64 := by nlinarith
  have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1+y^2)
  have hq2 := mul_le_mul_of_nonpos_left h2
    (mul_nonpos_of_nonneg_of_nonpos y0 hb')
  have hq3 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (x*b))
  unfold gain
  linarith only [h0,hm,mul_nonneg (sq_nonneg y) h0.le,
    mul_le_mul_of_nonneg_right hq2 h0.le,mul_le_mul_of_nonneg_right hq3 h0.le,
    mul_le_mul_of_nonneg_right h4 h0.le,mul_le_mul_of_nonneg_right h5 h0.le]

theorem edge (y b e : ℝ) :
    angular 1 y b e = -16*(1+y^2)*(1-y^4)*b := by
  unfold angular gain
  ring

def radialPeak (l r : ℝ) (p : Jet) :=
  (p.a = 0 ∨ radial l r = 0) ∧ radial l r*p.c+driftR l r*p.a ≤ 0

def angularPeak (x : ℝ) (p : Jet) :=
  (x < 1 ∧ p.b ≤ 0 ∧ -1/8 ≤ x*p.b ∧ x*((1-x)*p.e-2*p.b) ≤ 0 ∧ (p.y < 1 ∨ p.b < 0)) ∨
  (x = 1 ∧ 0 ≤ p.b ∧ p.y < 1)

theorem excludes_peak {l r : ℝ} {p : Jet} (hx : x ∈ I) (hy : 0 < p.y) (hy' : p.y ≤ 1)
    (hr : radialPeak l r p) (ha : angularPeak x p) :
    closed l r x p < 0 := by
  have h0 := hx.1
  have h1 := sub_nonneg.mpr hx.2
  have hy2 : p.y^2 ≤ 1 := by nlinarith
  have hy4 : p.y^4 ≤ 1 := by nlinarith [sq_nonneg p.y]
  have hm : 0 ≤ 1-x*p.y^4 := sub_nonneg.mpr ((mul_le_of_le_one_right h0 hy4).trans hx.2)
  have hn : 0 ≤ N 1 x p.y (p.y+4*x*p.b) := by
    simp only [N,gap,one_pow,mul_one]
    positivity
  have hh : 0 < 5-3*x*p.y^2 := by linarith [hx.2,mul_le_of_le_one_right h0 hy2]
  have he : p.y < 1 → 0 < reaction x p.y := by
    intro hp
    have h2 : 0 < 1-p.y^2 := by nlinarith
    unfold reaction
    positivity
  rw [closed_peak l r x p hr.1]
  have hr0 := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (sq_nonneg (1+p.y^2)) hn) hr.2
  rcases ha with ⟨hx',hb,hb',hs,h⟩|⟨rfl,hb,hy''⟩
  · have hp := gain_pos hx hx' ⟨hy.le,hy'⟩ hb' (mul_nonpos_of_nonneg_of_nonpos h0 hb)
    have hq := mul_nonpos_of_nonneg_of_nonpos
      (by positivity : 0 ≤ 16*(1+p.y^2)*(1-x*p.y^4)) hs
    unfold angular
    rcases h with h|h
    · linarith only [he h,hq,hr0,mul_nonpos_of_nonpos_of_nonneg hb hp.le]
    · have hh' : 0 ≤ reaction x p.y := by
        have := sub_nonneg.mpr hy2
        unfold reaction
        positivity
      linarith only [hh',hq,hr0,mul_neg_of_neg_of_pos h hp]
  · rw [edge]
    have : 0 ≤ 1-p.y^4 := sub_nonneg.mpr hy4
    linarith only [hr0,he hy'',show 0 ≤ 16*(1+p.y^2)*(1-p.y^4)*p.b by positivity]

end Submission.Lib.CliffordSquare
