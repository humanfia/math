import Mathlib

namespace Submission.Obl.Forrelation__gaussian_chain_signal

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- The coordinate law under a finite product of standard Gaussians. -/
theorem gaussian_pi_coordinate_law (i : I) :
    HasLaw (fun x : I → ℝ => x i) (gaussianReal 0 1)
      (Measure.pi (fun _ : I => gaussianReal 0 1)) :=
  (measurePreserving_eval (fun _ : I => gaussianReal 0 1) i).hasLaw

/-- Every finite linear form in independent standard normals has the expected Gaussian law. -/
theorem gaussian_pi_finset_linear_law (s : Finset I) (a : I → ℝ) :
    HasLaw (fun x : I → ℝ => ∑ j ∈ s, a j * x j)
      (gaussianReal 0 (∑ j ∈ s, (a j ^ 2).toNNReal))
      (Measure.pi (fun _ : I => gaussianReal 0 1)) := by
  classical
  have hcoord (j : I) := gaussianReal_const_mul (gaussian_pi_coordinate_law j) (a j)
  have hind : iIndepFun (fun j (x : I → ℝ) => a j * x j)
      (Measure.pi (fun _ : I => gaussianReal 0 1)) :=
    iIndepFun_pi (fun j => (measurable_const.mul measurable_id).aemeasurable)
  induction s using Finset.induction_on with
  | empty =>
    simpa [gaussianReal_zero_var] using
      (hasLaw_dirac_of_ae_eq (X := fun _ : I → ℝ => (0 : ℝ)) Filter.EventuallyEq.rfl)
  | @insert i s hi hs =>
    have hiind := (hind.indepFun_finsetSum_of_notMem
      (fun j => (measurable_const.mul (measurable_pi_apply j))) hi).symm
    have hiind' : IndepFun (fun x : I → ℝ => a i * x i)
        (fun x => ∑ j ∈ s, a j * x j)
        (Measure.pi (fun _ : I => gaussianReal 0 1)) := by
      have heq : (∑ j ∈ s, fun x : I → ℝ => a j * x j) =
          (fun x => ∑ j ∈ s, a j * x j) := by
        ext x
        simp only [Finset.sum_apply]
      rw [heq] at hiind
      exact hiind
    have hsum := hiind'.hasLaw_fun_add (hcoord i) hs
    rw [gaussianReal_conv_gaussianReal] at hsum
    simpa [Finset.sum_insert, hi, Real.toNNReal_of_nonneg, sq_nonneg] using hsum

omit [DecidableEq I] in
/-- A coordinate is independent of any linear form using only the other coordinates. -/
theorem gaussian_pi_coordinate_indep_linear (i : I) (s : Finset I) (hi : i ∉ s)
    (a : I → ℝ) :
    IndepFun (fun x : I → ℝ => x i) (fun x => ∑ j ∈ s, a j * x j)
      (Measure.pi (fun _ : I => gaussianReal 0 1)) := by
  classical
  have hind : iIndepFun (fun j (x : I → ℝ) => x j)
      (Measure.pi (fun _ : I => gaussianReal 0 1)) :=
    iIndepFun_pi (fun _ => aemeasurable_id)
  have hdis : Disjoint ({i} : Finset I) s := Finset.disjoint_singleton_left.mpr hi
  have h := (hind.indepFun_finset {i} s hdis (fun j => measurable_pi_apply j)).comp
    (show Measurable (fun y : ({i} : Finset I) → ℝ => y ⟨i, by simp⟩) from
      measurable_pi_apply _)
    (show Measurable (fun y : s → ℝ => ∑ j : s, a j * y j) from by fun_prop)
  have heq (x : I → ℝ) : (∑ j : s, a j * x j) = ∑ j ∈ s, a j * x j :=
    Finset.sum_coe_sort s (fun j => a j * x j)
  simpa only [Function.comp_def, heq] using h

/-- The joint law of a coordinate and a linear form, with the coordinate separated out. -/
theorem gaussian_pi_coordinate_residual_law (i : I) (a : I → ℝ) :
    HasLaw (fun x : I → ℝ => (x i, ∑ j : I, a j * x j))
      (((gaussianReal 0 1).prod
        (gaussianReal 0 (∑ j ∈ Finset.univ.erase i, (a j ^ 2).toNNReal))).map
        (fun y : ℝ × ℝ => (y.1, a i * y.1 + y.2)))
      (Measure.pi (fun _ : I => gaussianReal 0 1)) := by
  classical
  have hind := gaussian_pi_coordinate_indep_linear i (Finset.univ.erase i)
    (Finset.notMem_erase i Finset.univ) a
  have hp := hind.hasLaw_prod (gaussian_pi_coordinate_law i)
    (gaussian_pi_finset_linear_law (Finset.univ.erase i) a)
  have hmap : HasLaw (fun y : ℝ × ℝ => (y.1, a i * y.1 + y.2))
      (((gaussianReal 0 1).prod
        (gaussianReal 0 (∑ j ∈ Finset.univ.erase i, (a j ^ 2).toNNReal))).map
        (fun y : ℝ × ℝ => (y.1, a i * y.1 + y.2)))
      ((gaussianReal 0 1).prod
        (gaussianReal 0 (∑ j ∈ Finset.univ.erase i, (a j ^ 2).toNNReal))) :=
    ⟨by fun_prop, rfl⟩
  have heq (x : I → ℝ) : a i * x i + ∑ j ∈ Finset.univ.erase i, a j * x j =
      ∑ j : I, a j * x j :=
    Finset.add_sum_erase _ (fun j => a j * x j) (Finset.mem_univ i)
  simpa only [heq] using hmap.fun_comp hp

/-- The variance of the residual of a unit linear form. -/
theorem gaussian_unit_residual_variance (i : I) (a : I → ℝ)
    (ha : ∑ j : I, a j ^ 2 = 1) :
    (∑ j ∈ Finset.univ.erase i, (a j ^ 2).toNNReal : ℝ≥0) =
      (1 - a i ^ 2).toNNReal := by
  apply NNReal.coe_injective
  have hs : a i ^ 2 + ∑ j ∈ Finset.univ.erase i, a j ^ 2 = 1 := by
    rw [Finset.add_sum_erase _ (fun j => a j ^ 2) (Finset.mem_univ i), ha]
  have hn : 0 ≤ 1 - a i ^ 2 := by
    have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ.erase i) => sq_nonneg (a j))
    linarith
  simp only [NNReal.coe_sum, Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _ hn]
  linarith

/-- A unit Gaussian linear form and a coordinate have the usual two-scalar representation.
The statement includes correlations `+1` and `-1`. -/
theorem gaussian_pi_coordinate_linear_law (i : I) (a : I → ℝ)
    (ha : ∑ j : I, a j ^ 2 = 1) :
    HasLaw (fun x : I → ℝ => (x i, ∑ j : I, a j * x j))
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun y : ℝ × ℝ => (y.1, a i * y.1 + Real.sqrt (1 - a i ^ 2) * y.2)))
      (Measure.pi (fun _ : I => gaussianReal 0 1)) := by
  have hle : a i ^ 2 ≤ 1 := by
    calc
      a i ^ 2 ≤ ∑ j : I, a j ^ 2 := Finset.single_le_sum (fun j _ => sq_nonneg (a j))
        (Finset.mem_univ i)
      _ = 1 := ha
  have hn : 0 ≤ 1 - a i ^ 2 := sub_nonneg.mpr hle
  have hscale : (gaussianReal 0 1).map (fun z : ℝ => Real.sqrt (1 - a i ^ 2) * z) =
      gaussianReal 0 (1 - a i ^ 2).toNNReal := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · apply NNReal.coe_injective
      simp [Real.sq_sqrt hn, Real.coe_toNNReal _ hn]
  have hp : (gaussianReal 0 1).prod (gaussianReal 0 (1 - a i ^ 2).toNNReal) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (Prod.map id (fun z : ℝ => Real.sqrt (1 - a i ^ 2) * z)) := by
    rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id, hscale]
  have h := gaussian_pi_coordinate_residual_law i a
  rw [gaussian_unit_residual_variance i a ha, hp, Measure.map_map (by fun_prop) (by fun_prop)] at h
  exact h

omit [DecidableEq I] in
/-- Bounded measurable correlations of a coordinate and a unit Gaussian linear form
reduce to two independent scalar standard normals. -/
theorem gaussian_pi_coordinate_correlation_integral (i : I) (a : I → ℝ)
    (ha : ∑ j : I, a j ^ 2 = 1) (g : ℝ → ℝ) (hg : Measurable g)
    (B : ℝ) (hB : ∀ x : ℝ, |g x| ≤ B) :
    (∫ x : I → ℝ, g (x i) * g (∑ j : I, a j * x j)
      ∂Measure.pi (fun _ : I => gaussianReal 0 1)) =
      ∫ u : ℝ, ∫ z : ℝ, g u * g (a i * u + Real.sqrt (1 - a i ^ 2) * z)
        ∂gaussianReal 0 1 ∂gaussianReal 0 1 := by
  classical
  have hm : Measurable (fun y : ℝ × ℝ => g y.1 * g y.2) :=
    (hg.comp measurable_fst).mul (hg.comp measurable_snd)
  have hint : Integrable
      (fun y : ℝ × ℝ => g y.1 * g (a i * y.1 + Real.sqrt (1 - a i ^ 2) * y.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    apply Integrable.of_bound (by fun_prop) (B * B)
    apply Filter.Eventually.of_forall
    intro y
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hB _) (hB _) (abs_nonneg _) ((abs_nonneg (g 0)).trans (hB 0))
  calc
    _ = ∫ y : ℝ × ℝ, g y.1 * g y.2
        ∂(((gaussianReal 0 1).prod (gaussianReal 0 1)).map
          (fun y : ℝ × ℝ => (y.1, a i * y.1 + Real.sqrt (1 - a i ^ 2) * y.2))) :=
      (gaussian_pi_coordinate_linear_law i a ha).integral_comp hm.aestronglyMeasurable
    _ = ∫ y : ℝ × ℝ, g y.1 * g (a i * y.1 + Real.sqrt (1 - a i ^ 2) * y.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
      integral_map (by fun_prop) hm.aestronglyMeasurable
    _ = _ := integral_prod _ hint

end Submission.Obl.Forrelation__gaussian_chain_signal
