/- Adapted from: here:o267
   Session x1028, commit 44cb49b0, Submission/Obl/k4_original_potential_reference_completion/BinaryQuadraticRotation.lean.
   General conic-factor library export; the proofs are our own. -/
import Mathlib

namespace Submission.Lib.K4ConicFactorNets.ConicFactors

noncomputable section

def binaryQuad (s : Fin 3 → ℝ) (x y : ℝ) : ℝ :=
  s 0*x^2+s 1*x*y+s 2*y^2

def binaryDisc (s : Fin 3 → ℝ) : ℝ := s 1^2-4*s 0*s 2

def rotateBinary (s : Fin 3 → ℝ) (r v : ℝ) : Fin 3 → ℝ :=
  ![s 0*r^2-s 1*r*v+s 2*v^2,
    2*s 0*r*v+s 1*(r^2-v^2)-2*s 2*r*v,
    s 0*v^2+s 1*r*v+s 2*r^2]

lemma binaryQuad_rotate (s : Fin 3 → ℝ) (r v x y : ℝ) :
    binaryQuad (rotateBinary s r v) x y = binaryQuad s (r*x+v*y) (-v*x+r*y) := by
  simp [binaryQuad, rotateBinary]
  ring

lemma binaryDisc_rotate (s : Fin 3 → ℝ) (r v : ℝ) :
    binaryDisc (rotateBinary s r v) = (r^2+v^2)^2 * binaryDisc s := by
  simp [binaryDisc, rotateBinary]
  ring

lemma binaryDisc_smul (s : Fin 3 → ℝ) (k : ℝ) :
    binaryDisc (k • s) = k^2 * binaryDisc s := by
  simp only [binaryDisc, Pi.smul_apply, smul_eq_mul]
  ring

lemma abs_triple_le {A u v w : ℝ} (hA : 0 ≤ A)
    (hu : |u| ≤ A) (hv : |v| ≤ A) (hw : |w| ≤ A) : |u*v*w| ≤ A^3 := by
  rw [abs_mul, abs_mul]
  have hh := mul_le_mul hu hv (abs_nonneg _) hA
  have hh' := mul_le_mul hh hw (abs_nonneg _) (mul_nonneg hA hA)
  nlinarith only [hh']

lemma binaryQuad_abs_le (s : Fin 3 → ℝ) {A R : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hs : ∀ i, |s i| ≤ A) {x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |binaryQuad s x y| ≤ 3*A*R^2 := by
  have hterm (i : Fin 3) (z w : ℝ) (hz : |z| ≤ R) (hw : |w| ≤ R) :
      |s i*z*w| ≤ A*R^2 := by
    rw [abs_mul, abs_mul]
    have hh := mul_le_mul (hs i) hz (abs_nonneg _) hA
    have hh' := mul_le_mul hh hw (abs_nonneg _) (mul_nonneg hA hR)
    nlinarith only [hh']
  have h0 : |s 0*x^2| ≤ A*R^2 := by simpa only [pow_two, mul_assoc] using hterm 0 x x hx hx
  have h1 := hterm 1 x y hx hy
  have h2 : |s 2*y^2| ≤ A*R^2 := by simpa only [pow_two, mul_assoc] using hterm 2 y y hy hy
  exact (abs_add_three _ _ _).trans (by linarith only [h0,h1,h2])

lemma rotateBinary_bound (s : Fin 3 → ℝ) {A r v : ℝ} (hA : 0 ≤ A)
    (hs : ∀ i, |s i| ≤ A) (hr : |r| ≤ A) (hv : |v| ≤ A) :
    ∀ i, |rotateBinary s r v i| ≤ 6*A^3 := by
  have h0 := binaryQuad_abs_le s (x := r) (y := -v) hA hA hs hr (by simpa only [abs_neg] using hv)
  have h2 := binaryQuad_abs_le s hA hA hs hv hr
  have hcross0 := abs_triple_le hA (hs 0) hr hv
  have hcross2 := abs_triple_le hA (hs 2) hr hv
  have hr2 := abs_triple_le hA (hs 1) hr hr
  have hv2 := abs_triple_le hA (hs 1) hv hv
  intro i
  fin_cases i
  · change |rotateBinary s r v 0| ≤ 6*A^3
    have he : rotateBinary s r v 0 = binaryQuad s r (-v) := by simp [rotateBinary,binaryQuad]; ring
    rw [he]
    nlinarith only [h0, pow_nonneg hA 3]
  · change |2*s 0*r*v+s 1*(r^2-v^2)-2*s 2*r*v| ≤ _
    have he : 2*s 0*r*v+s 1*(r^2-v^2)-2*s 2*r*v =
        2*(s 0*r*v)+(s 1*r*r-s 1*v*v)-2*(s 2*r*v) := by ring
    rw [he]
    have hh := abs_sub (2*(s 0*r*v)+(s 1*r*r-s 1*v*v)) (2*(s 2*r*v))
    have hh' := abs_add_le (2*(s 0*r*v)) (s 1*r*r-s 1*v*v)
    have hh'' := abs_sub (s 1*r*r) (s 1*v*v)
    have hcross0' : |2*(s 0*r*v)| ≤ 2*A^3 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left hcross0 (by norm_num)
    have hcross2' : |2*(s 2*r*v)| ≤ 2*A^3 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left hcross2 (by norm_num)
    nlinarith only [hh,hh',hh'',hcross0',hcross2',hr2,hv2]
  · change |rotateBinary s r v 2| ≤ 6*A^3
    have he : rotateBinary s r v 2 = binaryQuad s v r := by simp [rotateBinary,binaryQuad]; ring
    rw [he]
    nlinarith only [h2, pow_nonneg hA 3]

end

end Submission.Lib.K4ConicFactorNets.ConicFactors
