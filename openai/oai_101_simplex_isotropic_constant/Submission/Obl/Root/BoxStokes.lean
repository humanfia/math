import Mathlib

/-! Stokes' formula for closed differential forms on a rectangular box. -/

open Set MeasureTheory
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.BoxStokes

variable {n : ℕ}

/-- A coordinate basis vector. -/
def coordinateVector {k : ℕ} (i : Fin k) : Fin k → ℝ := Pi.single i 1

/-- A differential form of codimension one, written as an oriented flux. -/
noncomputable def formFlux
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (x : Fin (n+1) → ℝ) (i : Fin (n+1)) : ℝ :=
  (-1 : ℝ)^i.val * ω x (i.removeNth coordinateVector)

private noncomputable def fluxDerivative
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (x : Fin (n+1) → ℝ) :
    (Fin (n+1) → ℝ) →L[ℝ] (Fin (n+1) → ℝ) :=
  ContinuousLinearMap.pi fun i => (-1 : ℝ)^i.val •
    fderiv ℝ (fun x => ω x (i.removeNth coordinateVector)) x

private theorem hasFDerivAt_formFlux
    {ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ}
    (hω : Differentiable ℝ ω) (x : Fin (n+1) → ℝ) :
    HasFDerivAt (formFlux ω) (fluxDerivative ω x) x := by
  unfold formFlux fluxDerivative
  apply hasFDerivAt_pi.mpr
  intro i
  exact ((hω.continuousAlternatingMap_apply_const _ x).hasFDerivAt.const_mul _)

/-- The divergence of the oriented flux is the exterior derivative on the coordinate basis. -/
private theorem divergence_formFlux
    {ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ}
    (hω : Differentiable ℝ ω) (x : Fin (n+1) → ℝ) :
    (∑ i, fluxDerivative ω x (coordinateVector i) i) =
      extDeriv ω x coordinateVector := by
  rw [extDeriv_apply (hω x)]
  simp [fluxDerivative]

/-- A closed form has zero total oriented flux through the faces of a box. -/
theorem integral_boundary_eq_zero
    {ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ}
    (hω : Differentiable ℝ ω) (a b : Fin (n+1) → ℝ) (hab : a ≤ b)
    (hclosed : ∀ x ∈ Icc a b, extDeriv ω x = 0) :
    (∑ i : Fin (n+1),
      ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        formFlux ω (i.insertNth (b i) x) i) -
       ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        formFlux ω (i.insertNth (a i) x) i)) = 0 := by
  have hzero : EqOn (fun x => ∑ i, fluxDerivative ω x (coordinateVector i) i) 0 (Icc a b) := by
    intro x hx
    change (∑ i, fluxDerivative ω x (coordinateVector i) i) = 0
    rw [divergence_formFlux hω, hclosed x hx]
    rfl
  have hi : IntegrableOn (fun x => ∑ i, fluxDerivative ω x (coordinateVector i) i) (Icc a b) :=
    (integrableOn_zero : IntegrableOn (fun _ : Fin (n+1) → ℝ => (0 : ℝ)) (Icc a b)).congr_fun
      (fun x hx => (hzero hx).symm) measurableSet_Icc
  have hc : Continuous (formFlux ω) :=
    continuous_iff_continuousAt.mpr fun x => (hasFDerivAt_formFlux hω x).continuousAt
  have h := integral_divergence_of_hasFDerivAt_off_countable a b hab
    (formFlux ω) (fluxDerivative ω) ∅ countable_empty hc.continuousOn
    (fun x _ => hasFDerivAt_formFlux hω x) hi
  simp only [coordinateVector] at hzero
  rw [setIntegral_congr_fun measurableSet_Icc hzero] at h
  simp only [Pi.zero_apply, integral_zero] at h
  exact h.symm

/-- An alternating form of degree greater than the dimension is zero. -/
theorem alternating_eq_zero_of_degree_gt_dim
    (ω : (Fin n → ℝ) [⋀^Fin (n+1)]→L[ℝ] ℝ) : ω = 0 := by
  ext v
  apply ω.toAlternatingMap.map_linearDependent
  intro hi
  have h := hi.fintype_card_le_finrank
  simp only [Fintype.card_fin, Module.finrank_pi] at h
  omega

/-- Pulling back a top-dimensional form gives a closed form. -/
theorem extDeriv_pullback_top_eq_zero
    {ω : (Fin n → ℝ) → (Fin n → ℝ) [⋀^Fin n]→L[ℝ] ℝ}
    (hω : Differentiable ℝ ω)
    {H : (Fin (n+1) → ℝ) → (Fin n → ℝ)} (hH : ContDiff ℝ 2 H)
    (x : Fin (n+1) → ℝ) :
    extDeriv (fun y => (ω (H y)).compContinuousLinearMap (fderiv ℝ H y)) x = 0 := by
  rw [extDeriv_pullback (hω (H x)) (hH.contDiffAt) (by simp),
    alternating_eq_zero_of_degree_gt_dim (extDeriv ω (H x))]
  ext v
  rfl

/-- Pullback of a differentiable form along a twice differentiable map is differentiable. -/
theorem differentiable_pullback
    {ω : (Fin n → ℝ) → (Fin n → ℝ) [⋀^Fin n]→L[ℝ] ℝ}
    (hω : Differentiable ℝ ω)
    {H : (Fin (n+1) → ℝ) → (Fin n → ℝ)} (hH : ContDiff ℝ 2 H) :
    Differentiable ℝ (fun y => (ω (H y)).compContinuousLinearMap (fderiv ℝ H y)) := by
  intro y
  apply ((hω (H y)).comp y (hH.differentiable (by norm_num) y)).continuousAlternatingMapCompContinuousLinearMap
  exact (hH.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) y

/-- The integral of a pullback agrees on the two time faces if it vanishes on all other faces. -/
theorem integral_time_faces_eq
    {ω : (Fin n → ℝ) → (Fin n → ℝ) [⋀^Fin n]→L[ℝ] ℝ}
    (hω : Differentiable ℝ ω)
    {H : (Fin (n+1) → ℝ) → (Fin n → ℝ)} (hH : ContDiff ℝ 2 H)
    (a b : Fin (n+1) → ℝ) (hab : a ≤ b)
    (hside : ∀ i : Fin (n+1), i ≠ 0 →
      ∀ x ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        ω (H (i.insertNth (a i) x)) = 0 ∧ ω (H (i.insertNth (b i) x)) = 0) :
    (∫ x in Icc (a ∘ Fin.succ) (b ∘ Fin.succ),
      (ω (H (Fin.cons (b 0) x))).compContinuousLinearMap
        (fderiv ℝ H (Fin.cons (b 0) x)) (fun i => coordinateVector i.succ)) =
    (∫ x in Icc (a ∘ Fin.succ) (b ∘ Fin.succ),
      (ω (H (Fin.cons (a 0) x))).compContinuousLinearMap
        (fderiv ℝ H (Fin.cons (a 0) x)) (fun i => coordinateVector i.succ)) := by
  let η := fun y => (ω (H y)).compContinuousLinearMap (fderiv ℝ H y)
  have h := integral_boundary_eq_zero (differentiable_pullback hω hH) a b hab
    (fun x _ => extDeriv_pullback_top_eq_zero hω hH x)
  change (∑ i, ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
    formFlux η (i.insertNth (b i) x) i) -
    ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
    formFlux η (i.insertNth (a i) x) i)) = 0 at h
  have hz (i : Fin (n+1)) (hi : i ≠ 0) :
      ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        formFlux η (i.insertNth (b i) x) i) -
       ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        formFlux η (i.insertNth (a i) x) i) = 0 := by
    have hbzero : EqOn (fun x => formFlux η (i.insertNth (b i) x) i)
        (fun _ => 0) (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) := by
      intro x hx
      simp [formFlux, η, (hside i hi x hx).2]
    have hazero : EqOn (fun x => formFlux η (i.insertNth (a i) x) i)
        (fun _ => 0) (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) := by
      intro x hx
      simp [formFlux, η, (hside i hi x hx).1]
    rw [setIntegral_congr_fun measurableSet_Icc hbzero,
      setIntegral_congr_fun measurableSet_Icc hazero]
    simp
  rw [Finset.sum_eq_single 0 (fun i _ hi => hz i hi) (by simp)] at h
  apply sub_eq_zero.mp
  simpa only [formFlux, η, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero,
    Fin.insertNth_zero, Fin.removeNth_zero, Fin.tail_def, cast_eq] using h

end Submission.Obl.Root.BoxStokes
