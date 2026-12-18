import Submission.Lib.CliffordStripDrive
import Submission.Lib.CliffordStripModel
open Submission.Lib.CliffordAngular.Angular
/-! # Relating the conormal length and strip area
The area identity allows the prescribed curvature and its linearization
to be used in the energy equation on the strip.
-/
open Submission.Lib.CliffordStripTrials (Margins domain)
open Submission.Lib.CliffordProfile (scale)
open Submission.Lib.CliffordTriangle
open Submission.Lib.CliffordTriangle.Cylinder hiding normal D
open Submission.Lib.CliffordSupport.Quadratic hiding Triangle
open Submission.Lib.CliffordStripDrive
open scoped ContDiff
set_option autoImplicit false
namespace Submission.Lib.CliffordStripSpeed
noncomputable section
set_option maxHeartbeats 4000000 in
private theorem speedPoly (l s z b x y : ℝ) (hs : 0 < s) :
    let r := s^2
    let q := r*z
    let w := b+q*y
    let h := 1+r*b^2
    let n : Coeff := ⟨-q*x - w*(q*b^2/h),1-w*(2*r*b/h),-w*(1/h)⟩
    let a : Triple := (r,q*b,q*(1-r*b^2))
    h^2 * (n.pair n a + bias l r * (n.ax a)^2) =
      area (radial l r) z (s*b) (1/(2*s)*b+s*(x+z*y)) (s*r*y) := by
  dsimp [Coeff.pair,Coeff.ax,bias,area,radial]
  have hh : 0 < 1+s^2*b^2 := by positivity
  field_simp
  ring

theorem area_normal (l z r : ℝ) {A : Function2} (hs : 0 < r) (h : ContDiff ℝ ∞ A) :
    let p := (r,z)
    let b := Triangle.shape A
    (1 + (b p)^2)^2 * speedSq l A (r,r*z) =
      area (radial l r) z (b p) (dr b p) (dt b p) := by
  let q := r*z
  have hA := (h.differentiable (by simp) (r,q)).hasFDerivAt
  have ht := (hasFDerivAt_snd (𝕜 := ℝ) (p := (r,q))).fun_mul hA
  have hq := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (r,z))).fun_mul
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (r,z))))
  have hj := hA.comp (r,z) ((hasFDerivAt_fst (𝕜 := ℝ) (p := (r,z))).prodMk hq)
  have hb := ((Real.hasDerivAt_sqrt hs.ne').comp_hasFDerivAt (r,z) hasFDerivAt_fst).mul hj
  have e := speedPoly l (Real.sqrt r) z (A (r,q)) (dr A (r,q)) (dt A (r,q)) (Real.sqrt_pos.mpr hs)
  rw [Real.sq_sqrt hs.le] at e
  have hb' : HasFDerivAt (Triangle.shape A) _ (r,z) := hb
  have ht' : HasFDerivAt (T A) _ (r,r*z) := ht
  have h₁ : (1,z) = ((1,0) : ℝ × ℝ) + z • ((0,1) : ℝ × ℝ) := by ext <;> simp
  have h₂ : (0,r) = r • ((0,1) : ℝ × ℝ) := by ext <;> simp
  simp only [speedSq, normal, dr, dt, ht'.fderiv, hb'.fderiv, project, data]
  simp only [T, D, Triangle.shape, add_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    smul_apply, smul_eq_mul, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', mul_one, mul_zero, zero_add, add_zero, h₁, h₂, map_add, map_smul]
  dsimp only [dr,dt,q] at e ⊢
  rw [mul_pow (Real.sqrt r), Real.sq_sqrt hs.le]
  convert! e using 1
  · rw [add_comm (r*z*fderiv ℝ A (r,r*z) (0,1)) (A (r,r*z))]
    simp only [neg_mul]
  · congr 1 <;> ring

theorem speedSq_pos {l c : ℝ} {A : Function2} (hl : 0 ≤ l) (hc : 0 < c)
    (hA : ContDiff ℝ ∞ A) (hm : Margins c A) {p : Pair} (hp : p ∈ domain) :
    0 < speedSq l A p := by
  obtain ⟨r,q⟩ := p
  obtain ⟨hq,hr⟩ : |q| ≤ r ∧ r ≤ 1 := hp
  rcases (abs_nonneg q).trans hq |>.eq_or_lt with he | hs
  · subst r
    have : q = 0 := by simpa using hq
    subst q
    simp [speedSq,normal,project,data,T,D,Coeff.ax,Coeff.pair]
  let z := q/r
  have hz : |z| ≤ 1 := by rw [abs_div,abs_of_pos hs,div_le_iff₀ hs,one_mul]; exact hq
  have he : r*z = q := mul_div_cancel₀ _ hs.ne'
  have hu := hm.upper (r,q) ⟨hq,hr⟩
  have hb : |z * (Triangle.shape A (r,z))^2| < 1 := by
    rw [Triangle.shape,he, mul_pow, Real.sq_sqrt hs.le,← mul_assoc,mul_comm z,he,abs_mul,
      abs_of_nonneg (sq_nonneg (A (r,q)))]
    exact lt_of_le_of_lt hu (by linarith)
  have hB : 0 ≤ radial l r := by
    have : 0 ≤ 1-r := sub_nonneg.mpr hr
    unfold radial
    positivity
  have hey := area_normal l z r hs hA
  dsimp only at hey
  rw [he] at hey
  exact pos_of_mul_pos_right (hey.symm ▸ area_pos hB hz hb _ _) (sq_nonneg _)

theorem residual_formula (k : ℕ) (f : Function2) (t : ℝ)
    {A : Function2} (hA : ContDiff ℝ ∞ A) {r : ℝ} (hr : 0 < r) (z : ℝ) :
    let p := (r,z)
    let b := Triangle.shape A
    let m := area (radial (scale k) r) z (b p) (dr b p) (dt b p)
    Triangle.op (scale k) r z (jet b p) - t * Real.sqrt r * f (r,T A (r,r*z)) *
      (Real.sqrt m)^3 =
    Real.sqrt r * (1+(b p)^2)^3 * defect k f t A (r,r*z) := by
  dsimp only
  rw [← area_normal (scale k) z r hr hA,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity), Submission.Lib.CliffordStripModel.Scalar.formula _ hr hA z]
  simp only [Triangle.shape, mul_pow,Real.sq_sqrt hr.le,defect]
  ring

end
end Submission.Lib.CliffordStripSpeed
