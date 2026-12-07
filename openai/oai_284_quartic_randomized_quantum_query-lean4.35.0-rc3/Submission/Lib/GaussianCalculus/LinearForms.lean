/-
Gaussian linear forms and their signed CDF covariance.
Adapted from: here:o011 (original proofs written by session x0040).
-/
import Submission.Lib.GaussianCalculus.Correlation

namespace Submission.Lib.GaussianCalculus

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- A unit linear form in independent standard Gaussians is standard Gaussian. -/
theorem hasLaw_standard_gaussian_linearform {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (ha : ∑ i, a i ^ 2 = 1) :
    HasLaw (fun G : ι → ℝ => ∑ i, a i * G i) (gaussianReal 0 1)
      (Measure.pi (fun _ : ι => gaussianReal 0 1)) := by
  classical
  let μ := Measure.pi (fun _ : ι => gaussianReal 0 1)
  have hi : ∀ i, MemLp (fun G : ι → ℝ => a i * G i) 2 μ := by
    intro i
    exact ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).const_mul (a i)).comp_measurePreserving
      (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i)
  have hlaw : ∀ i, HasGaussianLaw (fun G : ι → ℝ => a i * G i) μ := by
    intro i
    exact (gaussianReal_const_mul
      (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).hasLaw (a i)).hasGaussianLaw
  have hind : iIndepFun (fun i (G : ι → ℝ) => a i * G i) μ :=
    iIndepFun_pi (fun _ => (measurable_const.mul measurable_id).aemeasurable)
  have hsum : HasGaussianLaw (fun G : ι → ℝ => ∑ i, a i * G i) μ :=
    hind.hasGaussianLaw_fun_sum hlaw
  have hm : (∫ G : ι → ℝ, (∑ i, a i * G i) ∂μ) = 0 := by
    rw [integral_finsetSum _ (fun i _ => (hi i).integrable (by norm_num))]
    apply Finset.sum_eq_zero
    intro i _
    have h := (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).hasLaw.integral_comp
      (f := fun x : ℝ => a i * x) (by fun_prop)
    change (∫ G : ι → ℝ, a i * G i ∂μ) = (∫ x : ℝ, a i * x ∂gaussianReal 0 1) at h
    rw [integral_const_mul (a i) (fun x : ℝ => x), integral_id_gaussianReal, mul_zero] at h
    exact h
  have hv : variance (fun G : ι → ℝ => ∑ i, a i * G i) μ = 1 := by
    have h := variance_sum_pi
      (μ := fun _ : ι => gaussianReal 0 1)
      (X := fun i (x : ℝ) => a i * x)
      (fun i => (memLp_id_gaussianReal (μ := 0) (v := 1) 2).const_mul (a i))
    have hv : ∀ i, variance (fun x : ℝ => a i * x) (gaussianReal 0 1) = a i ^ 2 := by
      intro i
      simpa using variance_const_mul (a i) (fun x : ℝ => x) (gaussianReal 0 1)
    have heq : (∑ i, fun G : ι → ℝ => a i * G i) = fun G : ι → ℝ => ∑ i, a i * G i := by
      funext G
      exact Finset.sum_apply _ _ _
    rw [heq] at h
    simpa only [hv, ha] using h
  exact ⟨hsum.aemeasurable, by
    rw [hsum.map_eq_gaussianReal, hm, hv]
    simp⟩

/-- A linear form omitting one coordinate is independent of that coordinate. -/
theorem indepFun_gaussian_coordinate_linearform {ι : Type*} [Fintype ι]
    (i : ι) (b : ι → ℝ) (hb : b i = 0) :
    IndepFun (fun G : ι → ℝ => G i) (fun G : ι → ℝ => ∑ j, b j * G j)
      (Measure.pi (fun _ : ι => gaussianReal 0 1)) := by
  classical
  let f : ι → ℝ → ℝ := fun j x => if j = i then x else b j * x
  have hfm : ∀ j, Measurable (f j) := by
    intro j
    dsimp [f]
    split_ifs <;> fun_prop
  have hind : iIndepFun (fun j (G : ι → ℝ) => f j (G j))
      (Measure.pi (fun _ : ι => gaussianReal 0 1)) :=
    iIndepFun_pi (fun j => (hfm j).aemeasurable)
  have h := hind.indepFun_finsetSum_of_notMem
    (fun j => (hfm j).comp (measurable_pi_apply j))
    (s := Finset.univ.erase i) (i := i) (by simp)
  have heq : (∑ j ∈ Finset.univ.erase i, fun G : ι → ℝ => f j (G j)) =
      fun G : ι → ℝ => ∑ j, b j * G j := by
    funext G
    calc
      _ = ∑ j ∈ Finset.univ.erase i, f j (G j) := Finset.sum_apply _ _ _
      _ = ∑ j ∈ Finset.univ.erase i, b j * G j := by
        apply Finset.sum_congr rfl
        intro j hj
        simp only [f, if_neg (Finset.ne_of_mem_erase hj)]
      _ = _ := by
        simpa only [hb, zero_mul, add_zero] using
          Finset.sum_erase_add Finset.univ (fun j => b j * G j) (Finset.mem_univ i)
  rw [heq] at h
  simpa only [f, if_pos rfl] using h.symm

/-- The signed CDF covariance bound for a coordinate and any unit Gaussian
linear form, with a nonzero residual variance. -/
theorem gaussian_coordinate_linearform_cdf_signal {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (ha : ∑ j, a j ^ 2 = 1) (i : ι) (hi : |a i| < 1) :
    a i ^ 2 / 32 ≤ a i * (∫ G : ι → ℝ,
      (cdf (gaussianReal 0 1) (G i) - 1 / 2) *
        (cdf (gaussianReal 0 1) (∑ j, a j * G j) - 1 / 2)
          ∂Measure.pi (fun _ : ι => gaussianReal 0 1)) := by
  classical
  let ρ := a i
  let σ := Real.sqrt (1 - ρ ^ 2)
  let b : ι → ℝ := fun j => if j = i then 0 else a j / σ
  let μ := Measure.pi (fun _ : ι => gaussianReal 0 1)
  let g : ℝ → ℝ := fun x => cdf (gaussianReal 0 1) x - 1 / 2
  have hres : 0 < 1 - ρ ^ 2 := by
    have h := abs_lt.mp hi
    dsimp [ρ]
    nlinarith
  have hσ : 0 < σ := Real.sqrt_pos.mpr hres
  have hσsq : σ ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt hres.le
  have hb : b i = 0 := by simp [b]
  have hrest : (∑ j ∈ Finset.univ.erase i, a j ^ 2) = 1 - ρ ^ 2 := by
    have h := Finset.sum_erase_add Finset.univ (fun j => a j ^ 2) (Finset.mem_univ i)
    rw [ha] at h
    dsimp [ρ]
    linarith
  have hbnorm : ∑ j, b j ^ 2 = 1 := by
    have hs := Finset.sum_erase_add Finset.univ (fun j => b j ^ 2) (Finset.mem_univ i)
    simp only [hb, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hs
    rw [← hs]
    calc
      _ = ∑ j ∈ Finset.univ.erase i, (a j / σ) ^ 2 := by
        apply Finset.sum_congr rfl
        intro j hj
        simp only [b, if_neg (Finset.ne_of_mem_erase hj)]
      _ = (∑ j ∈ Finset.univ.erase i, a j ^ 2) / σ ^ 2 := by
        simp only [div_pow, Finset.sum_div]
      _ = 1 := by rw [hrest, hσsq, div_self (ne_of_gt hres)]
  have hcoeff : ∀ j, a j = (if j = i then ρ else 0) + σ * b j := by
    intro j
    by_cases hj : j = i
    · subst j
      simp [b, ρ]
    · simp only [b, if_neg hj, zero_add]
      field_simp
  have hlin : ∀ G : ι → ℝ, ∑ j, a j * G j = ρ * G i + σ * (∑ j, b j * G j) := by
    intro G
    calc
      _ = ∑ j, ((if j = i then ρ else 0) + σ * b j) * G j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← hcoeff]
      _ = _ := by simp [add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]
  have hp : HasLaw (fun G : ι → ℝ => (G i, ∑ j, b j * G j))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) μ :=
    (indepFun_gaussian_coordinate_linearform i b hb).hasLaw_prod
      (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).hasLaw
      (hasLaw_standard_gaussian_linearform b hbnorm)
  have hgm : Measurable g := (monotone_cdf _).measurable.sub measurable_const
  have hfm : Measurable (fun p : ℝ × ℝ => g p.1 * g (ρ * p.1 + σ * p.2)) :=
    (hgm.comp measurable_fst).mul (hgm.comp
      ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)))
  have heq := hp.integral_comp hfm.aestronglyMeasurable
  change (∫ G : ι → ℝ, g (G i) * g (ρ * G i + σ * (∑ j, b j * G j)) ∂μ) =
    (∫ p : ℝ × ℝ, g p.1 * g (ρ * p.1 + σ * p.2)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) at heq
  simp only [← hlin] at heq
  have hρ : ρ ∈ Set.Icc (-1) 1 := by
    have h := abs_lt.mp hi
    exact ⟨h.1.le, h.2.le⟩
  have h := centered_cdf_correlation_signed_lower_bound ρ hρ
  change ρ ^ 2 / 32 ≤ ρ * (∫ G : ι → ℝ, g (G i) * g (∑ j, a j * G j) ∂μ)
  rw [heq]
  exact h

end Submission.Lib.GaussianCalculus
