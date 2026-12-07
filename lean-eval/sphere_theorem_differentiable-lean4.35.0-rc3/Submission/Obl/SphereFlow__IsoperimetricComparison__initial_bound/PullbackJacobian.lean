import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.Stokes

open Set MeasureTheory

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

lemma linear_apply_pair (L : (ℝ × ℝ) →L[ℝ] ℝ) (p : ℝ × ℝ) :
    L p = p.1 * L (1, 0) + p.2 * L (0, 1) := by
  have he : p = p.1 • ((1 : ℝ), 0) + p.2 • ((0 : ℝ), 1) := by ext <;> simp
  have h := congrArg L he
  simpa only [map_add, map_smul, smul_eq_mul] using h

lemma fderiv_comp_pair_apply {P a b : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hP : DifferentiableAt ℝ P (a p, b p))
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) (w : ℝ × ℝ) :
    fderiv ℝ (fun q => P (a q, b q)) p w =
      fderiv ℝ P (a p, b p) (fderiv ℝ a p w, fderiv ℝ b p w) := by
  exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L w)
    (hP.hasFDerivAt.comp p (ha.hasFDerivAt.prodMk hb.hasFDerivAt)).fderiv

theorem planarJacobian_comp_pair {P Q a b : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hP : DifferentiableAt ℝ P (a p, b p))
    (hQ : DifferentiableAt ℝ Q (a p, b p))
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) :
    planarJacobian (fun q => P (a q, b q)) (fun q => Q (a q, b q)) p =
      planarJacobian P Q (a p, b p) * planarJacobian a b p := by
  unfold planarJacobian
  rw [fderiv_comp_pair_apply hP ha hb, fderiv_comp_pair_apply hP ha hb,
    fderiv_comp_pair_apply hQ ha hb, fderiv_comp_pair_apply hQ ha hb]
  rw [linear_apply_pair (fderiv ℝ P (a p, b p)) (fderiv ℝ a p (1, 0), fderiv ℝ b p (1, 0)),
    linear_apply_pair (fderiv ℝ P (a p, b p)) (fderiv ℝ a p (0, 1), fderiv ℝ b p (0, 1)),
    linear_apply_pair (fderiv ℝ Q (a p, b p)) (fderiv ℝ a p (1, 0), fderiv ℝ b p (1, 0)),
    linear_apply_pair (fderiv ℝ Q (a p, b p)) (fderiv ℝ a p (0, 1), fderiv ℝ b p (0, 1))]
  ring

lemma planarJacobian_fst (P : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    planarJacobian P Prod.fst p = -fderiv ℝ P p (0, 1) := by
  simp [planarJacobian, fderiv_fst, ContinuousLinearMap.coe_fst']

lemma planarJacobian_snd (P : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    planarJacobian P Prod.snd p = fderiv ℝ P p (1, 0) := by
  simp [planarJacobian, fderiv_snd, ContinuousLinearMap.coe_snd']

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
