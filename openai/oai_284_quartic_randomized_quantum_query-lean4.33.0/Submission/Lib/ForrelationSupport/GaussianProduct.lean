/-
Adapted from: here:o001
Checked workspace proofs by sessions x0011, x0018 and x0021.
-/

import Submission.Lib.ForrelationSupport.GaussianCDF
import Submission.Lib.ForrelationSupport.GaussianWalsh
import Mathlib.MeasureTheory.Integral.Pi

namespace Submission.Lib.ForrelationSupport

/-- Group the coordinates of a finite product measure into rows. -/
theorem measurePreserving_curry_pi {H J X : Type*} [Fintype H] [Fintype J]
    [MeasurableSpace X] (μ : H → J → MeasureTheory.Measure X)
    [∀ h j, MeasureTheory.SigmaFinite (μ h j)] :
    MeasureTheory.MeasurePreserving (MeasurableEquiv.curry H J X)
      (MeasureTheory.Measure.pi (fun p : H × J => μ p.1 p.2))
      (MeasureTheory.Measure.pi (fun h => MeasureTheory.Measure.pi (μ h))) := by
  classical
  have hu : MeasureTheory.MeasurePreserving (MeasurableEquiv.curry H J X).symm
      (MeasureTheory.Measure.pi (fun h => MeasureTheory.Measure.pi (μ h)))
      (MeasureTheory.Measure.pi (fun p : H × J => μ p.1 p.2)) := by
    refine ⟨(MeasurableEquiv.curry H J X).symm.measurable, ?_⟩
    apply (MeasureTheory.Measure.pi_eq ?_).symm
    intro s hs
    rw [MeasurableEquiv.map_apply]
    have heq : (MeasurableEquiv.curry H J X).symm ⁻¹' Set.pi Set.univ s =
        Set.pi Set.univ (fun h => Set.pi Set.univ (fun j => s (h, j))) := by
      ext g
      simp [Set.mem_pi, MeasurableEquiv.curry, Function.uncurry, Prod.forall]
    rw [heq]
    simp_rw [MeasureTheory.Measure.pi_pi]
    rw [Fintype.prod_prod_type]
  exact hu.symm

/-- Fubini factorization for functions of the independent Gaussian rows. -/
theorem integral_prod_rows {H J : Type*} [Fintype H] [Fintype J]
    (F : H → (J → ℝ) → ℝ) :
    (∫ G : H × J → ℝ, ∏ h, F h (fun j => G (h, j))
      ∂MeasureTheory.Measure.pi (fun _ : H × J => ProbabilityTheory.gaussianReal 0 1)) =
      ∏ h, ∫ x : J → ℝ, F h x
        ∂MeasureTheory.Measure.pi (fun _ : J => ProbabilityTheory.gaussianReal 0 1) := by
  have hp := measurePreserving_curry_pi (fun (_ : H) (_ : J) => ProbabilityTheory.gaussianReal 0 1)
  calc
    _ = ∫ G : H → J → ℝ, ∏ h, F h (G h)
        ∂MeasureTheory.Measure.pi (fun _ : H => MeasureTheory.Measure.pi
          (fun _ : J => ProbabilityTheory.gaussianReal 0 1)) :=
      hp.integral_comp (MeasurableEquiv.curry H J ℝ).measurableEmbedding _
    _ = _ := MeasureTheory.integral_fintype_prod_eq_prod F

/-- Distinct centered Gaussian CDF coordinates have zero product mean. -/
theorem integral_prod_gaussianCDF {I : Type*} [Fintype I] [DecidableEq I]
    (S : Finset I) :
    (∫ x : I → ℝ, ∏ i ∈ S, gaussianCDF (x i)
      ∂MeasureTheory.Measure.pi (fun _ : I => ProbabilityTheory.gaussianReal 0 1)) =
      if S = ∅ then 1 else 0 := by
  classical
  have hfun : (fun x : I → ℝ => ∏ i ∈ S, gaussianCDF (x i)) =
      (fun x : I → ℝ => ∏ i : I, if i ∈ S then gaussianCDF (x i) else 1) := by
    funext x
    simp
  rw [hfun, MeasureTheory.integral_fintype_prod_eq_prod
    (fun i z => if i ∈ S then gaussianCDF z else 1)]
  have heq : (∏ i : I, ∫ z, (if i ∈ S then gaussianCDF z else 1)
        ∂ProbabilityTheory.gaussianReal 0 1) = ∏ i : I, if i ∈ S then (0 : ℝ) else 1 := by
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> simp [hi, integral_gaussianCDF]
  rw [heq]
  by_cases hS : S = ∅
  · simp [hS]
  · rw [if_neg hS]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

/-- The same centered product identity holds after the normalized Walsh transform. -/
theorem integral_prod_gaussianCDF_walsh (t : ℕ) (S : Finset (Fin (4 ^ t))) :
    (∫ x : Fin (4 ^ t) → ℝ,
      ∏ i ∈ S, gaussianCDF ((walshMatrix t).mulVec x i)
      ∂MeasureTheory.Measure.pi (fun _ : Fin (4 ^ t) => ProbabilityTheory.gaussianReal 0 1)) =
      if S = ∅ then 1 else 0 := by
  have hM : Measurable (fun x : Fin (4 ^ t) → ℝ => (walshMatrix t).mulVec x) := by
    fun_prop
  have hF : Measurable (fun x : Fin (4 ^ t) → ℝ => ∏ i ∈ S, gaussianCDF (x i)) :=
    S.measurable_prod (fun i _ => measurable_gaussianCDF.comp (measurable_pi_apply i))
  calc
    _ = ∫ x : Fin (4 ^ t) → ℝ, (∏ i ∈ S, gaussianCDF (x i))
        ∂(MeasureTheory.Measure.pi (fun _ : Fin (4 ^ t) =>
          ProbabilityTheory.gaussianReal 0 1)).map (fun x => (walshMatrix t).mulVec x) :=
      (MeasureTheory.integral_map hM.aemeasurable hF.aestronglyMeasurable).symm
    _ = _ := by rw [walsh_standardGaussian_invariant, integral_prod_gaussianCDF]

end Submission.Lib.ForrelationSupport
