import Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
import Submission.Lib.CliffordStripContact

/-! ## Physical derivatives expressed in the two squared radii -/
open Set
open Submission.Lib.CliffordAngular.Angular (Function2 Jet jet dr dt)
open Submission.Lib.CliffordDrivenTriangle (K gap principal)
open Submission.Lib.CliffordStripTrials (domain Margins)
open Submission.Lib.CliffordBlockSymbol (principal_eq)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian

structure Grid where
  a : ℝ
  u : ℝ
  v : ℝ
  i : ℝ
  j : ℝ
  h : ℝ

def grid (p : Jet) : Grid :=
  ⟨p.y,p.a+p.b,p.a-p.b,p.c+p.d+p.e,p.c-p.e,p.c-p.d+p.e⟩

def read (A : Function2) (p : ℝ × ℝ) := grid (jet A p)

def x (r q : ℝ) := (r+q)/2
def y (r q : ℝ) := (r-q)/2

def D (r q : ℝ) (p : Grid) := K r p.a * gap q p.a
def o (r : ℝ) (p : Grid) := r-2+p.a^2*(1-r)^2
def up (q : ℝ) (p : Grid) := p.a+2*q*p.u
def down (q : ℝ) (p : Grid) := p.a-2*q*p.v
def X (r q : ℝ) (p : Grid) :=
  D r q p * (1+o r p*x r q) + K r p.a^2*(1-r)^2*y r q*down q p^2
def B (r q : ℝ) (p : Grid) :=
  D r q p * o r p + K r p.a^2*(1-r)^2*down q p*up q p
def Y (r q : ℝ) (p : Grid) :=
  D r q p * (K r p.a*(1-r)^2-o r p*x r q) + K r p.a^2*(1-r)^2*x r q*up q p^2

def form (r q : ℝ) (p : Grid) (i j h : ℝ) :=
  4*x r q*X r q p*i + 8*x r q*y r q*B r q p*j + 4*y r q*Y r q p*h

theorem Y_eq (r q : ℝ) (p : Grid) :
    Y r q p = D r q p * (1+o r p*y r q) + K r p.a^2*(1-r)^2*x r q*up q p^2 := by
  have he : K r p.a*(1-r)^2-o r p*x r q = 1+o r p*y r q := by
    unfold K o x y; ring
  rw [Y,he]

open Submission.Lib.CliffordBlockSymbol (offset)
open Submission.Lib.CliffordBlockJets (half)
open Submission.Lib.CliffordDrivenTriangle (weight ang rad)
open Submission.Lib.CliffordSupport.Quadratic (bias)

theorem transform (r q : ℝ) (p z : Jet) :
    principal 0 r q p.y p.a p.b z.c z.d z.e =
      form r q (grid p) (grid z).i (grid z).j (grid z).h := by
  have h := principal_eq (s := 1) (Or.inl rfl) 0 (r,q) p z.c z.d z.e
  rw [h,form,Y_eq]
  simp only [Submission.Lib.CliffordBlockSymbol.P,Submission.Lib.CliffordBlockSymbol.B,
    Submission.Lib.CliffordBlockSymbol.slope,offset,half,weight,ang,rad,bias,X,B,D,o,x,y,up,down,grid]
  ring

variable {r q : ℝ} {p : Grid} {A : Function2}

theorem halves (hp : (r,q) ∈ domain) :
    0 ≤ x r q ∧ 0 ≤ y r q ∧ x r q + y r q = r := by
  have hh := abs_le.mp (show |q| ≤ r from hp.1)
  unfold x y
  exact ⟨by linarith,by linarith,by ring⟩

theorem gap_lower (hp : (r,q) ∈ domain) (ha : Margins (1/100) A) :
    0.0199 ≤ D r q (read A (r,q)) := by
  have h := ha.upper _ hp
  change |q| * A (r,q) ^2 ≤ _ at h
  have he : 0.0199 ≤ gap q (A (r,q)) := by
    have hj := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow,sq_abs] at hj
    unfold gap
    linarith
  have hr : 0 ≤ r := (abs_nonneg _).trans hp.1
  exact he.trans (le_mul_of_one_le_left (by linarith) (by unfold K; exact le_add_of_nonneg_right (by positivity)))

theorem offset_lower (r : ℝ) (p : Grid) : r-2 ≤ o r p :=
  le_add_of_nonneg_right (by positivity)

theorem lower (hp : (r,q) ∈ domain) (hD : 0.0199 ≤ D r q p) :
    0.0199*(1-r)^2 ≤ X r q p ∧ 0.0199*(1-2*x r q) ≤ X r q p ∧
    D r q p*(1-r)^2 ≤ Y r q p ∧ D r q p*x r q ≤ r*Y r q p := by
  obtain ⟨hx,hy,he⟩ := halves hp
  have hr : r ≤ 1 := hp.2
  have hr₀ : 0 ≤ r := by linarith
  have hd : 0 ≤ D r q p := by linarith
  have ho := offset_lower r p
  have hu (t : ℝ) (ht : 0 ≤ t) (hl : t ≤ r) : (1-r)^2 ≤ 1+o r p*t := by
    have h := mul_le_mul_of_nonneg_right ho ht
    nlinarith only [h,mul_nonpos_of_nonpos_of_nonneg (by linarith : r-2 ≤ 0) (sub_nonneg.mpr hl)]
  have h₁ := hu _ hx (by linarith)
  have h₂ := hu _ hy (by linarith)
  have h₃ : 1-2*x r q ≤ 1+o r p*x r q := by
    nlinarith only [hx,show -2 ≤ o r p by linarith]
  have h₄ : x r q ≤ r*(1+o r p*y r q) := by
    have hh := mul_le_mul_of_nonneg_right ho (mul_nonneg hr₀ hy)
    linarith only [hh,he,mul_nonneg (sq_nonneg (1-r)) hy]
  unfold X
  rw [Y_eq]
  refine ⟨?_,?_,?_,?_⟩
  · exact (mul_le_mul hD h₁ (sq_nonneg _) hd).trans (le_add_of_nonneg_right (by positivity))
  · apply le_trans _ (le_add_of_nonneg_right (by positivity))
    exact (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 0.0199)).trans
      (mul_le_mul_of_nonneg_right hD ((sq_nonneg _).trans h₁))
  · exact (mul_le_mul_of_nonneg_left h₂ hd).trans (le_add_of_nonneg_right (by positivity))
  · apply le_trans (mul_le_mul_of_nonneg_left h₄ hd)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hr₀

theorem coercive (hp : (r,q) ∈ domain) (hD : 0.0199 ≤ D r q p) (u v : ℝ) :
    4*0.0199*(1-r)^2*(x r q*u^2 + y r q*v^2) ≤ form r q p (u^2) (u*v) (v^2) := by
  obtain ⟨hx,hy,he⟩ := halves hp
  have hr : r ≤ 1 := hp.2
  have hd : 0 ≤ D r q p := by linarith
  have hm : (x r q*u+y r q*v)^2 ≤ r*(x r q*u^2+y r q*v^2) := by
    apply le_trans _ (le_of_eq (congrArg (fun t => t*(x r q*u^2+y r q*v^2)) he))
    linarith only [mul_nonneg (mul_nonneg hx hy) (sq_nonneg (u-v))]
  have hn := mul_le_mul_of_nonpos_left hm (by linarith : r-2 ≤ 0)
  have ht := mul_le_mul_of_nonneg_right (offset_lower r p) (sq_nonneg (x r q*u+y r q*v))
  have hl : (1-r)^2*(x r q*u^2+y r q*v^2) ≤ x r q*u^2+y r q*v^2+o r p*(x r q*u+y r q*v)^2 :=
    by linarith only [hn,ht]
  rw [form,Y_eq]
  unfold X B
  have h := mul_le_mul hD hl (by positivity) hd
  linarith only [h,mul_nonneg (show 0 ≤ K r p.a^2*(1-r)^2*x r q*y r q by positivity)
    (sq_nonneg (down q p*u+up q p*v))]

end Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
