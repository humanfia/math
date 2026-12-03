import Submission.Obl.Forrelation__gaussian_chain_differential.Latent
import Submission.Obl.Forrelation__gaussian_chain_differential.Pullback
import Submission.Lib.GaussianStein.CoordinateCalculus

set_option autoImplicit false

namespace Submission.Obl.Forrelation__gaussian_chain_differential

noncomputable section

abbrev GaussianSpace (k t : ℕ) := Fin (k + 1) × Fin (4 ^ t) → ℝ
abbrev BlockSpace (k t : ℕ) := Fin (k + 2) × Fin (4 ^ t) → ℝ

def directFactor (k t : ℕ) (G : GaussianSpace k t)
    (hj : Fin (k + 2) × Fin (4 ^ t)) : ℝ :=
  if hj.1.val = k + 1 then 1 else squash (G (Fin.ofNat (k + 1) hj.1.val, hj.2))

def transformedFactor (k t : ℕ) (G : GaussianSpace k t)
    (hj : Fin (k + 2) × Fin (4 ^ t)) : ℝ :=
  if hj.1.val = 0 then 1 else squash
    (∑ i, walsh t i hj.2 * G (Fin.ofNat (k + 1) (hj.1.val - 1), i))

theorem blockInput_eq_mul (k t : ℕ) (G : GaussianSpace k t)
    (hj : Fin (k + 2) × Fin (4 ^ t)) :
    blockInput k t G hj = directFactor k t G hj * transformedFactor k t G hj := rfl

def walshCoordinate (k t : ℕ) (h : Fin (k + 1)) (j : Fin (4 ^ t)) :
    GaussianSpace k t →L[ℝ] ℝ :=
  ∑ i, walsh t i j • ContinuousLinearMap.proj (h, i)

@[simp] theorem walshCoordinate_apply (k t : ℕ) (h : Fin (k + 1))
    (j : Fin (4 ^ t)) (G : GaussianSpace k t) :
    walshCoordinate k t h j G = ∑ i, walsh t i j * G (h, i) := by
  simp [walshCoordinate]

def directDifferential (k t : ℕ) (G : GaussianSpace k t)
    (hj : Fin (k + 2) × Fin (4 ^ t)) : GaussianSpace k t →L[ℝ] ℝ :=
  if hj.1.val = k + 1 then 0 else
    ProbabilityTheory.gaussianPDFReal 0 1 (G (Fin.ofNat (k + 1) hj.1.val, hj.2)) •
      ContinuousLinearMap.proj (Fin.ofNat (k + 1) hj.1.val, hj.2)

def transformedDifferential (k t : ℕ) (G : GaussianSpace k t)
    (hj : Fin (k + 2) × Fin (4 ^ t)) : GaussianSpace k t →L[ℝ] ℝ :=
  if hj.1.val = 0 then 0 else
    ProbabilityTheory.gaussianPDFReal 0 1
      (∑ i, walsh t i hj.2 * G (Fin.ofNat (k + 1) (hj.1.val - 1), i)) •
      walshCoordinate k t (Fin.ofNat (k + 1) (hj.1.val - 1)) hj.2

theorem directFactor_hasFDerivAt (k t : ℕ) (G : GaussianSpace k t)
    (hj : Fin (k + 2) × Fin (4 ^ t)) :
    HasFDerivAt (fun X => directFactor k t X hj) (directDifferential k t G hj) G := by
  unfold directFactor directDifferential
  split_ifs
  · exact hasFDerivAt_const 1 G
  · exact (squash_hasDerivAt _).comp_hasFDerivAt G (hasFDerivAt_apply _ G)

theorem transformedFactor_hasFDerivAt (k t : ℕ) (G : GaussianSpace k t)
    (hj : Fin (k + 2) × Fin (4 ^ t)) :
    HasFDerivAt (fun X => transformedFactor k t X hj)
      (transformedDifferential k t G hj) G := by
  unfold transformedFactor transformedDifferential
  split_ifs
  · exact hasFDerivAt_const 1 G
  · simpa only [Function.comp_def, walshCoordinate_apply] using
      (squash_hasDerivAt (walshCoordinate k t
        (Fin.ofNat (k + 1) (hj.1.val - 1)) hj.2 G)).comp_hasFDerivAt G
        (walshCoordinate k t (Fin.ofNat (k + 1) (hj.1.val - 1)) hj.2).hasFDerivAt

def blockDifferential (k t : ℕ) (G : GaussianSpace k t) :
    GaussianSpace k t →L[ℝ] BlockSpace k t :=
  ContinuousLinearMap.pi fun hj =>
    directFactor k t G hj • transformedDifferential k t G hj +
      transformedFactor k t G hj • directDifferential k t G hj

theorem blockInput_hasFDerivAt (k t : ℕ) (G : GaussianSpace k t) :
    HasFDerivAt (blockInput k t) (blockDifferential k t G) G := by
  apply hasFDerivAt_pi.mpr
  intro hj
  exact (directFactor_hasFDerivAt k t G hj).mul (transformedFactor_hasFDerivAt k t G hj)

def directWeight (k t : ℕ) (G : GaussianSpace k t) (hi : Fin (k + 1) × Fin (4 ^ t)) : ℝ :=
  transformedFactor k t G (hi.1.castSucc, hi.2) *
    ProbabilityTheory.gaussianPDFReal 0 1 (G hi)

def transformedWeight (k t : ℕ) (G : GaussianSpace k t)
    (hj : Fin (k + 1) × Fin (4 ^ t)) : ℝ :=
  directFactor k t G (hj.1.succ, hj.2) *
    ProbabilityTheory.gaussianPDFReal 0 1 (∑ i, walsh t i hj.2 * G (hj.1, i))

/-- Pairing the block Jacobian with any linear functional separates the two
adjacent contributions of each Gaussian row. -/
theorem blockDifferential_linear_apply (k t : ℕ) (G V : GaussianSpace k t)
    (L : BlockSpace k t →L[ℝ] ℝ) :
    L (blockDifferential k t G V) =
      (∑ h : Fin (k + 1), ∑ i, V (h, i) *
        (directWeight k t G (h, i) * L (Pi.single (h.castSucc, i) 1))) +
      ∑ h : Fin (k + 1), ∑ j, (∑ i, walsh t i j * V (h, i)) *
        (transformedWeight k t G (h, j) * L (Pi.single (h.succ, j) 1)) := by
  have hof (h : Fin (k + 1)) : Fin.ofNat (k + 1) h.val = h := by
    apply Fin.ext
    simp
  have hlast (h : Fin (k + 1)) : h.val ≠ k + 1 := Nat.ne_of_lt h.isLt
  have hzero (h : Fin (k + 1)) : h.val + 1 ≠ 0 := by omega
  rw [Submission.Lib.GaussianStein.linear_apply_eq_sum_coordinates, Fintype.sum_prod_type]
  simp only [blockDifferential, ContinuousLinearMap.pi_apply, add_apply,
    smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
  rw [add_comm]
  apply congrArg₂ (fun a b : ℝ => a + b)
  · rw [Fin.sum_univ_castSucc]
    simp only [directDifferential, Fin.val_castSucc, Fin.val_last, hlast, ↓reduceIte,
      zero_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, hof, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, directWeight]
    apply Finset.sum_congr rfl
    intro h _
    apply Finset.sum_congr rfl
    intro i _
    ring
  · rw [Fin.sum_univ_succ]
    simp only [transformedDifferential, Fin.val_zero, Fin.val_succ, hzero, ↓reduceIte,
      zero_apply, smul_apply,
      smul_eq_mul, Nat.add_sub_cancel, hof, mul_zero, zero_mul,
      Finset.sum_const_zero, zero_add, walshCoordinate_apply, transformedWeight]
    apply Finset.sum_congr rfl
    intro h _
    apply Finset.sum_congr rfl
    intro j _
    ring

end

end Submission.Obl.Forrelation__gaussian_chain_differential
