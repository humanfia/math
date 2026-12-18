import Submission.Lib.CliffordBlockJets

/-! # The Jacobi equation in two squared radii

For σ=(r+s q)/2 and τ=(r−s q)/2 write the second order terms as
4σP E² + 8στB EF + 4τQ F² where E and F are the two coordinate
derivatives, Q being P with the sign reversed. The E-drift equals 4P
at σ=0. This is the drift contributed by a planar Laplacian when
lifting σ to the squared length in a plane. The radial two by two
matrix of the lifted symbol has an explicit lower bound.
-/

open scoped ContDiff
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordStripTrials (domain Margins)
open Submission.Lib.CliffordAngular.Angular (jet dr dt Jet)
open Submission.Lib.CliffordSupport.Quadratic (T bias)
open Submission.Lib.CliffordJacobi (dir dir_dir commute)
open Submission.Lib.CliffordSideJets
open Submission.Lib.CliffordBlockJets (half half_nonneg)
open Submission.Lib.CliffordDrivenTriangle

noncomputable section
set_option autoImplicit false
namespace Submission.Lib.CliffordBlockSymbol

def offset (l : ℝ) (p : Point) (a : Jet) :=
  bias l p.1 + a.y^2 * weight l p.1

def slope (s : ℝ) (p : Point) (a : Jet) :=
  ang p.2 a.y a.b - s * rad p.2 a.a

def P (l s : ℝ) (p : Point) (a : Jet) :=
  K p.1 a.y * gap p.2 a.y * (1 + offset l p a * half s p) +
    K p.1 a.y ^ 2 * weight l p.1 * half (-s) p * slope s p a ^ 2

def B (l s : ℝ) (p : Point) (a : Jet) :=
  K p.1 a.y * gap p.2 a.y * offset l p a +
    K p.1 a.y ^ 2 * weight l p.1 * slope s p a * slope (-s) p a

def drift (l s : ℝ) (f : Fn) (t : ℝ) (A : Fn) (p : Point) :=
  (driftR l f t A p + s * driftQ l f t A p) / 2

variable {s l r q t d : ℝ} {k : ℕ} {p : Point} {f A V Y : Fn}

set_option maxHeartbeats 1600000 in
theorem principal_eq (hs : s = 1 ∨ s = -1) (l : ℝ) (p : Point) (a : Jet) (C M Z : ℝ) :
    principal l p.1 p.2 a.y a.a a.b C M Z =
      4 * half s p * P l s p a * (C + s*M + Z) +
      8 * half s p * half (-s) p * B l s p a * (C - Z) +
      4 * half (-s) p * P l (-s) p a * (C - s*M + Z) := by
  delta principal P B slope offset half
  rcases hs with rfl|rfl <;> ring

theorem dir_eq (s : ℝ) (Y : Fn) (p : Point) :
    dir (diag s) Y p = dr Y p + s * dt Y p := by
  delta dir dr dt
  rw [show diag s = ((1,0) : Point) + s • ((0,1) : Point) by ext <;> simp [diag],
    map_add,map_smul,smul_eq_mul]

theorem second_eq (hY : ContDiff ℝ ∞ Y) (p : Point) (s z : ℝ) :
    dir (diag s) (dir (diag z) Y) p =
      dr (dr Y) p + s * dt (dr Y) p + z * (dr (dt Y) p + s * dt (dt Y) p) := by
  rw [show dir (diag z) Y = (fun x => dr Y x + z * dt Y x) from funext (dir_eq z Y)]
  have h₁ := ((smooth_dir hY (1,0)).differentiable (by simp) p).hasFDerivAt
  have h₂ := ((smooth_dir hY (0,1)).differentiable (by simp) p).hasFDerivAt
  rw [← dir_eq s (dr Y),← dir_eq s (dt Y)]
  change fderiv ℝ (fun x => dir (1,0) Y x + z * dir (0,1) Y x) p (diag s) = _
  rw [(h₁.fun_add (h₂.const_mul z)).fderiv]
  rfl

theorem matrix_eq (hs : s = 1 ∨ s = -1) (hY : ContDiff ℝ ∞ Y)
    (l : ℝ) (A : Fn) (p : Point) :
    matrix l A p (jet Y p).c (jet Y p).d (jet Y p).e =
      4 * half s p * P l s p (jet A p) * mixed s 2 0 Y p +
      8 * half s p * half (-s) p * B l s p (jet A p) * mixed s 1 1 Y p +
      4 * half (-s) p * P l (-s) p (jet A p) * mixed s 0 2 Y p := by
  refine (principal_eq hs l p (jet A p) (jet Y p).c (jet Y p).d (jet Y p).e).trans ?_
  have h : dt (dr Y) p = dr (dt Y) p := commute hY.contDiffAt (0,1) (1,0)
  have ee : (jet Y p).c + s * (jet Y p).d + (jet Y p).e = mixed s 2 0 Y p := by
    change dr (dr Y) p + s * (dt (dr Y) p + dr (dt Y) p) + dt (dt Y) p =
      dir (diag s) (dir (diag s) Y) p
    rw [second_eq hY]
    rcases hs with rfl|rfl <;> ring
  have ef : (jet Y p).c - (jet Y p).e = mixed s 1 1 Y p := by
    change dr (dr Y) p - dt (dt Y) p = dir (diag s) (dir (diag (-s)) Y) p
    rw [second_eq hY,h]
    rcases hs with rfl|rfl <;> ring
  have ff : (jet Y p).c - s * (jet Y p).d + (jet Y p).e = mixed s 0 2 Y p := by
    change dr (dr Y) p - s * (dt (dr Y) p + dr (dt Y) p) + dt (dt Y) p =
      dir (diag (-s)) (dir (diag (-s)) Y) p
    rw [second_eq hY]
    rcases hs with rfl|rfl <;> ring
  rw [ee,ef,ff]

open Submission.Lib.CliffordProfile (scale)

theorem equation (hk : 1 ≤ k) (hs : s = 1 ∨ s = -1)
    (hf : ContDiff ℝ ∞ f) (ha : ContDiff ℝ ∞ A) (hw : Margins (1/100) A)
    (he : Solves k f t A) (hv : Linearized k f t A V d) (hp : p ∈ domain) :
    let l := scale k
    let W := T V
    potential l f t A p * W p +
      drift l s f t A p * mixed s 1 0 W p +
      drift l (-s) f t A p * mixed s 0 1 W p +
      4 * half s p * P l s p (jet A p) * mixed s 2 0 W p +
      8 * half s p * half (-s) p * B l s p (jet A p) * mixed s 1 1 W p +
      4 * half (-s) p * P l (-s) p (jet A p) * mixed s 0 2 W p = d * rhs l f A p := by
  have H := Submission.Lib.CliffordDrivenTriangle.equation hk (by norm_num) hf ha hw he hv hp
  dsimp only at H ⊢
  have hy : ContDiff ℝ ∞ (T V) := contDiff_snd.mul hv.1.1
  rw [← H, matrix_eq hs hy]
  rw [show mixed s 1 0 (T V) p = _ from dir_eq s (T V) p,
    show mixed s 0 1 (T V) p = _ from dir_eq (-s) (T V) p]
  delta drift
  simp only [jet]
  rcases hs with rfl|rfl <;> ring

open Submission.Lib.CliffordStripModel (detN)
open Submission.Lib.CliffordSupport.Quadratic (Coeff)
open Submission.Lib.CliffordDrivenTriangle (length)

theorem face_coeff (hs : s = 1 ∨ s = -1) (l : ℝ) (r : ℝ) (a : Jet) :
    P l s (r,-s*r) a = length l r (-s*r) a := by
  rcases eq_or_ne r 0 with h|h
  · subst r
    simp only [P,half,slope,offset, K, gap, length, square, tt_eq,dd_eq,detN,
      Submission.Lib.CliffordTriangle.Cylinder.tAxis,Submission.Lib.CliffordTriangle.Cylinder.rAxis,
      Submission.Lib.CliffordTriangle.Cylinder.prod, Coeff.pair,Coeff.ax,rad,ang]
    ring
  apply mul_left_cancel₀ h
  rw [length_split]
  delta P offset slope half
  rcases hs with rfl|rfl <;> ring

theorem face_drift (hl : 0 ≤ l) (hs : s = 1 ∨ s = -1)
    (hf : ContDiff ℝ ∞ f) (ha : ContDiff ℝ ∞ A) (hw : Margins (1/100) A)
    (t : ℝ) (hp : (r,-s*r) ∈ domain) :
    drift l s f t A (r,-s*r) = 4 * P l s (r,-s*r) (jet A (r,-s*r)) := by
  delta drift
  rw [face_coeff hs]
  have h := (side_drift hl hf ha hw t (opp hs) hp).1
  linarith only [h]

theorem radius_sum (p : Point) (s : ℝ) : half s p + half (-s) p = p.1 := by
  delta half
  ring

/-- The symbol of the two radial directions after lifting σ and τ to squared lengths. -/
def radial (l s : ℝ) (p : Point) (a : Jet) (X Z : ℝ) :=
  P l s p a * X^2 + 2 * Real.sqrt (half s p) * Real.sqrt (half (-s) p) * B l s p a * X * Z +
    P l (-s) p a * Z^2

theorem radial_eq (hs : s = 1 ∨ s = -1) (hp : p ∈ domain)
    (l : ℝ) (a : Jet) (X Z : ℝ) :
    radial l s p a X Z =
      K p.1 a.y * gap p.2 a.y *
        (X^2 + Z^2 + offset l p a * (√(half s p) * X + √(half (-s) p) * Z)^2) +
      K p.1 a.y ^ 2 * weight l p.1 *
        (√(half (-s) p) * slope s p a * X + √(half s p) * slope (-s) p a * Z)^2 := by
  have h₁ := Real.sq_sqrt (half_nonneg hs hp)
  have h₂ := Real.sq_sqrt (half_nonneg (opp hs) hp)
  delta radial P B
  rw [neg_neg,add_sq,add_sq (√(half (-s) p) * slope s p a * X)]
  simp only [mul_pow,h₁,h₂]
  ring

theorem radial_min (hl : 0 ≤ l) (hs : s = 1 ∨ s = -1) (hp : p ∈ domain)
    (a : Jet) (hP : |p.2| * a.y^2 ≤ 1-1/100) (X Z : ℝ) :
    K p.1 a.y * gap p.2 a.y * (1-2*p.1) * (X^2 + Z^2) ≤ radial l s p a X Z := by
  obtain ⟨hr,_,hw⟩ := geometric_bounds hl (show (p.1,p.2) ∈ domain from hp)
  have hk := (length_bound hl (show (p.1,p.2) ∈ domain from hp) a hP).1
  have ho : -2 ≤ offset l p a := by
    delta offset bias
    linarith [mul_nonneg hl (sub_nonneg.mpr hp.2), mul_nonneg (sq_nonneg a.y) hw]
  have h : (√(half s p) * X + √(half (-s) p) * Z)^2 ≤ p.1 * (X^2 + Z^2) := by
    rw [← radius_sum p s]
    have h₁ := Real.sq_sqrt (half_nonneg hs hp)
    have h₂ := Real.sq_sqrt (half_nonneg (opp hs) hp)
    have e := sq_nonneg (√(half s p)*Z - √(half (-s) p)*X)
    rw [sub_sq,mul_pow,mul_pow,h₁,h₂] at e
    rw [add_sq,mul_pow,mul_pow,h₁,h₂]
    linarith only [e]
  rw [radial_eq hs hp, mul_assoc (K _ _ * _)]
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  apply mul_le_mul_of_nonneg_left _ ((by norm_num : (0:ℝ) ≤ 0.0199).trans hk)
  linarith only [h, mul_le_mul_of_nonneg_right ho (sq_nonneg (√(half s p)*X + √(half (-s) p)*Z))]

theorem tip_min (hl : 0 ≤ l) (hs : s = 1 ∨ s = -1) (hp : p ∈ domain)
    (hr : p.1 ≤ 1/32) (a : Jet) (hP : |p.2| * a.y^2 ≤ 1-1/100) (X Z : ℝ) :
    0.018 * (X^2 + Z^2) ≤ radial l s p a X Z := by
  have hk := (length_bound hl (show (p.1,p.2) ∈ domain from hp) a hP).1
  refine le_trans ?_ (radial_min hl hs hp a hP X Z)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith

theorem cs2 (u v X Z : ℝ) :
    (u*X+v*Z)^2 ≤ (u^2+v^2)*(X^2+Z^2) := by
  linarith only [sq_nonneg (v*X-u*Z)]

theorem radial_max (hl : l ∈ Set.Icc (0:ℝ) 1) (hs : s = 1 ∨ s = -1) (hp : p ∈ domain)
    (a : Jet) (hP : |p.2| * a.y^2 ≤ 1-1/100) (X Z : ℝ) :
    radial l s p a X Z ≤ K p.1 a.y ^ 2 *
      (1 + half (-s) p * slope s p a ^ 2 + half s p * slope (-s) p a ^ 2) *
      (X^2+Z^2) := by
  have hr := (abs_nonneg _).trans hp.1
  have ht := sub_nonneg.mpr hp.2
  have hw : weight l p.1 ∈ Set.Icc (0:ℝ) 1 := by
    delta weight
    exact ⟨mul_nonneg ht (add_nonneg ht (mul_nonneg hl.1 hr)),
      (mul_le_of_le_one_right ht (by linarith [mul_le_of_le_one_left hr hl.2])).trans (by linarith)⟩
  have h₀ := half_nonneg hs hp
  have h₁ := half_nonneg (opp hs) hp
  have hk := (length_bound hl.1 (show (p.1,p.2) ∈ domain from hp) a hP).1
  have hk0 : 0 ≤ K p.1 a.y := by delta K; positivity
  have ha : offset l p a ≤ a.y^2 := by
    have hb : bias l p.1 ≤ 0 := by
      delta bias
      linarith [mul_le_of_le_one_left ht hl.2]
    delta offset
    linarith [mul_le_of_le_one_right (sq_nonneg a.y) hw.2]
  have h1 := cs2 (√(half s p)) (√(half (-s) p)) X Z
  rw [Real.sq_sqrt h₀, Real.sq_sqrt h₁, radius_sum] at h1
  have h2 := cs2 (√(half (-s) p) * slope s p a) (√(half s p) * slope (-s) p a) X Z
  rw [mul_pow,mul_pow, Real.sq_sqrt h₁, Real.sq_sqrt h₀] at h2
  have h3 : X^2 + Z^2 + offset l p a * (√(half s p)*X + √(half (-s) p)*Z)^2 ≤
      K p.1 a.y * (X^2+Z^2) := by
    have h := (mul_le_mul_of_nonneg_right ha
      (sq_nonneg (√(half s p)*X + √(half (-s) p)*Z))).trans
      (mul_le_mul_of_nonneg_left h1 (sq_nonneg a.y))
    delta K
    linarith only [h]
  have hg : gap p.2 a.y ≤ 1 := sub_le_self _ (by positivity)
  rw [radial_eq hs hp]
  have h₃ := (mul_le_mul_of_nonneg_left h3 ((by norm_num : (0:ℝ) ≤ 0.0199).trans hk)).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hk0 hg) (by positivity))
  have h₄ := mul_le_mul (mul_le_of_le_one_right (sq_nonneg (K p.1 a.y)) hw.2)
    h2 (sq_nonneg _) (sq_nonneg _)
  linarith only [h₃,h₄]

end Submission.Lib.CliffordBlockSymbol
