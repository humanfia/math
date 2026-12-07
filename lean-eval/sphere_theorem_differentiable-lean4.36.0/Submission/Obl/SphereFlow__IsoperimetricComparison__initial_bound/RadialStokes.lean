import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.PullbackJacobian

open Set MeasureTheory

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

lemma radial_component_fderiv {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (p : ℝ × ℝ) (w : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => q.1 * f q.2) p w =
      w.1 * f p.2 + p.1 * (deriv f p.2 * w.2) := by
  have h := (hasFDerivAt_fst (p := p)).mul
    ((hf p.2).hasDerivAt.hasFDerivAt.comp p (hasFDerivAt_snd (p := p)))
  change fderiv ℝ (Prod.fst * (f ∘ Prod.snd)) p w = _
  rw [h.fderiv]
  simp [mul_comm, add_comm]

/-- Stokes on a radial rectangle for the pullback of a single coordinate
one-form. The radial end at zero and the two periodic seams cancel. -/
theorem integral_radial_coordinate {P : ℝ × ℝ → ℝ} {a b f : ℝ → ℝ}
    (hP : ContDiff ℝ 2 P) (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (hf : ContDiff ℝ 2 f) {T : ℝ}
    (hpa : a T = a 0) (hpb : b T = b 0) (hpf : f T = f 0) :
    (∫ r in (0 : ℝ)..1, ∫ t in (0 : ℝ)..T,
      planarJacobian (fun q => P (q.1 * a q.2, q.1 * b q.2))
        (fun q => q.1 * f q.2) (r, t)) =
      ∫ t in (0 : ℝ)..T, P (a t, b t) * deriv f t := by
  have hA : ContDiff ℝ 2 (fun q : ℝ × ℝ => q.1 * a q.2) :=
    contDiff_fst.mul (ha.comp contDiff_snd)
  have hB : ContDiff ℝ 2 (fun q : ℝ × ℝ => q.1 * b q.2) :=
    contDiff_fst.mul (hb.comp contDiff_snd)
  have hF : ContDiff ℝ 2 (fun q : ℝ × ℝ => q.1 * f q.2) :=
    contDiff_fst.mul (hf.comp contDiff_snd)
  have h := integral_planarJacobian_rectangle (hP.comp (hA.prodMk hB)) hF 0 1 0 T
  simp only [Function.comp_apply, radial_component_fderiv (hf.differentiable (by norm_num)),
    hpa, hpb, hpf, zero_mul, one_mul, mul_zero, mul_one, add_zero, zero_add,
    sub_self, intervalIntegral.integral_zero, sub_zero] at h
  exact h

/-- A one-form period equals the integral of its curl over the radial filling
of a closed curve. No injectivity of that filling is required. -/
theorem integral_radial_curl {P Q : ℝ × ℝ → ℝ} {a b : ℝ → ℝ}
    (hP : ContDiff ℝ 2 P) (hQ : ContDiff ℝ 2 Q)
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) {T : ℝ}
    (hpa : a T = a 0) (hpb : b T = b 0) :
    (∫ r in (0 : ℝ)..1, ∫ t in (0 : ℝ)..T,
      (fderiv ℝ Q (r * a t, r * b t) (1, 0) -
        fderiv ℝ P (r * a t, r * b t) (0, 1)) *
        (r * (a t * deriv b t - b t * deriv a t))) =
      ∫ t in (0 : ℝ)..T, P (a t, b t) * deriv a t + Q (a t, b t) * deriv b t := by
  let A : ℝ × ℝ → ℝ := fun q => q.1 * a q.2
  let B : ℝ × ℝ → ℝ := fun q => q.1 * b q.2
  have hA : ContDiff ℝ 2 A := contDiff_fst.mul (ha.comp contDiff_snd)
  have hB : ContDiff ℝ 2 B := contDiff_fst.mul (hb.comp contDiff_snd)
  have hpullP (p : ℝ × ℝ) :
      planarJacobian (fun q => P (A q, B q)) A p =
        -fderiv ℝ P (A p, B p) (0, 1) * planarJacobian A B p := by
    have h := planarJacobian_comp_pair (hP.differentiable (by norm_num) _)
      (differentiableAt_fst : DifferentiableAt ℝ (Prod.fst : ℝ × ℝ → ℝ) _)
      (hA.differentiable (by norm_num) p) (hB.differentiable (by norm_num) p)
    simpa only [planarJacobian_fst] using h
  have hpullQ (p : ℝ × ℝ) :
      planarJacobian (fun q => Q (A q, B q)) B p =
        fderiv ℝ Q (A p, B p) (1, 0) * planarJacobian A B p := by
    have h := planarJacobian_comp_pair (hQ.differentiable (by norm_num) _)
      (differentiableAt_snd : DifferentiableAt ℝ (Prod.snd : ℝ × ℝ → ℝ) _)
      (hA.differentiable (by norm_num) p) (hB.differentiable (by norm_num) p)
    simpa only [planarJacobian_snd] using h
  have hj (p : ℝ × ℝ) : planarJacobian A B p =
      p.1 * (a p.2 * deriv b p.2 - b p.2 * deriv a p.2) := by
    simp only [planarJacobian, A, B,
      radial_component_fderiv (ha.differentiable (by norm_num)),
      radial_component_fderiv (hb.differentiable (by norm_num))]
    ring
  have hiP := integral_radial_coordinate hP ha hb ha hpa hpb hpa
  have hiQ := integral_radial_coordinate hQ ha hb hb hpa hpb hpb
  change (∫ r in (0 : ℝ)..1, ∫ t in (0 : ℝ)..T,
    planarJacobian (fun q => P (A q, B q)) A (r, t)) = _ at hiP
  change (∫ r in (0 : ℝ)..1, ∫ t in (0 : ℝ)..T,
    planarJacobian (fun q => Q (A q, B q)) B (r, t)) = _ at hiQ
  have hcont (R : ℝ × ℝ → ℝ) (hR : ContDiff ℝ 2 R)
      (S : ℝ × ℝ → ℝ) (hS : ContDiff ℝ 2 S) : Continuous (planarJacobian R S) := by
    unfold planarJacobian
    fun_prop (disch := norm_num)
  have hcP := hcont _ (hP.comp (hA.prodMk hB)) _ hA
  have hcQ := hcont _ (hQ.comp (hA.prodMk hB)) _ hB
  have he (p : ℝ × ℝ) :
      (fderiv ℝ Q (A p, B p) (1, 0) - fderiv ℝ P (A p, B p) (0, 1)) *
        (p.1 * (a p.2 * deriv b p.2 - b p.2 * deriv a p.2)) =
      planarJacobian (fun q => P (A q, B q)) A p +
        planarJacobian (fun q => Q (A q, B q)) B p := by
    rw [hpullP, hpullQ, hj]
    ring
  simp_rw [show ∀ r t, (r * a t, r * b t) = (A (r,t), B (r,t)) from fun _ _ => rfl,
    he]
  rw [intervalIntegral.integral_add]
  · rw [← hiP, ← hiQ]
    rw [← intervalIntegral.integral_add
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun r t => planarJacobian (fun q => P (A q, B q)) A (r,t)) hcP 0 T).intervalIntegrable 0 1)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun r t => planarJacobian (fun q => Q (A q, B q)) B (r,t)) hcQ 0 T).intervalIntegrable 0 1)]
    apply intervalIntegral.integral_congr
    intro r _
    exact intervalIntegral.integral_add
      ((hcP.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((hcQ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  · exact ((hP.continuous.comp (ha.continuous.prodMk hb.continuous)).mul
      (ha.continuous_deriv (by norm_num))).intervalIntegrable _ _
  · exact ((hQ.continuous.comp (ha.continuous.prodMk hb.continuous)).mul
      (hb.continuous_deriv (by norm_num))).intervalIntegrable _ _

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
