import Submission.Obl.Forrelation__gaussian_path_assembly.Basic

set_option maxHeartbeats 1000000

namespace Submission.Obl.Forrelation__gaussian_path_assembly

open MeasureTheory ProbabilityTheory Set Filter
open Submission.Lib.GaussianStein
open Submission.Lib.ForrelationSupport

noncomputable def slope (k t : ℕ) (f : (Coord k t → Bool) → ℝ) (s : ℝ)
    (G : Noise k t) : ℝ :=
  ∑ j : Fin (4 ^ t), gaussianCDF (G (0,j)) *
    extensionDerivative f (point k t s G) {finProdFinEquiv (0,j)}

 theorem continuous_slope (k t : ℕ) (f : (Coord k t → Bool) → ℝ) (s : ℝ) :
    Continuous (slope k t f s) := by
  apply continuous_finsetSum
  intro j _
  exact (continuous_g.comp (continuous_apply _)).mul
    ((continuous_extensionDerivative f _).comp (continuous_point k t s))

 theorem point_deriv (k t : ℕ) (G : Noise k t) (s : ℝ) :
    HasDerivAt (fun u => point k t u G)
      (fun i => if (finProdFinEquiv.symm i).1 = 0 then
        gaussianCDF (G (0, (finProdFinEquiv.symm i).2)) else 0) s := by
  apply hasDerivAt_pi.mpr
  intro i
  obtain ⟨⟨h,j⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp only [Equiv.symm_apply_apply, point_eq]
  by_cases hh : h = 0
  · subst h
    have hl : (0 : Fin (k + 2)).val ≠ k + 1 := by simp
    simpa [gaussianBias, gaussianCDF, hl] using
      (hasDerivAt_id s).mul_const (gaussianCDF (G (0,j)))
  · have hz : h.val ≠ 0 := fun he => hh (Fin.ext he)
    simp only [if_neg hh, if_neg hz]
    exact hasDerivAt_const _ _

 theorem point_extension_deriv (k t : ℕ) (f : (Coord k t → Bool) → ℝ)
    (G : Noise k t) (s : ℝ) :
    HasDerivAt (fun u => extensionDerivative f (point k t u G) ∅) (slope k t f s G) s := by
  classical
  have hF : DifferentiableAt ℝ (fun y : Coord k t → ℝ => extensionDerivative f y ∅)
      (point k t s G) :=
    ((contDiff_extension f ∅).differentiable (by norm_num)).differentiableAt
  have hp (i : Coord k t) : HasDerivAt
      (fun u => extensionDerivative f (Function.update (point k t s G) i u) ∅)
      (extensionDerivative f (point k t s G) {i}) (point k t s G i) := by
    simpa using
      hasDerivAt_extensionDerivative_update f (point k t s G) ∅ i
  have hd := hasDerivAt_finite_coordinate_chain hF hp (point_deriv k t G s)
  convert hd using 1
  unfold slope
  symm
  calc
    _ = ∑ hj : Fin (k + 2) × Fin (4 ^ t),
        (if hj.1 = 0 then gaussianCDF (G (0,hj.2)) else 0) *
          extensionDerivative f (point k t s G) {finProdFinEquiv hj} := by
      exact (Fintype.sum_equiv finProdFinEquiv _ _ (fun hj => by simp)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_succ]
      simp

 theorem point_le_one (k t : ℕ) {s : ℝ} (hs : |s| ≤ 2) (G : Noise k t)
    (i : Coord k t) : |point k t s G i| ≤ 1 := by
  obtain ⟨⟨h,j⟩, rfl⟩ := finProdFinEquiv.surjective i
  rw [point_eq, abs_mul]
  have hm : |if h.val = 0 then s else 1| ≤ 2 := by split_ifs <;> simpa using hs
  calc
    _ ≤ 2 * (1 / 2 : ℝ) :=
      mul_le_mul hm (abs_gaussianBias_le_half k t G h j) (abs_nonneg _) (by norm_num)
    _ = _ := by norm_num

 theorem integrable_slope (k t : ℕ) (f : (Coord k t → Bool) → ℝ)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) : Integrable (slope k t f s) (γ k t) := by
  apply integrable_finsetSum
  intro j _
  exact integrable_weighted_extension k t f hs hs' _
    (fun G => gaussianCDF (G (0,j))) (continuous_g.comp (continuous_apply _))
    ⟨1 / 2, fun G => abs_gaussianCDF_le_half _⟩

 theorem expectation_deriv (k t : ℕ) (f : (Coord k t → Bool) → ℝ)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    HasDerivAt (fun u => ∫ G, extensionDerivative f (point k t u G) ∅ ∂γ k t)
      (∫ G, slope k t f s G ∂γ k t) s := by
  let C : ℝ := ∑ a, |f a|
  have hf (a : Coord k t → Bool) : |f a| ≤ C :=
    Finset.single_le_sum (fun b _ => abs_nonneg (f b)) (Finset.mem_univ a)
  have hF : Integrable (fun G => extensionDerivative f (point k t s G) ∅) (γ k t) := by
    simpa only [one_mul] using integrable_weighted_extension k t f hs hs' ∅
      (fun _ => 1) continuous_const ⟨1, fun _ => by norm_num⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Ioo (-1 : ℝ) 2) (bound := fun _ => (4 ^ t : ℕ) * C)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall (fun u => ((continuous_extensionDerivative f ∅).comp
      (continuous_point k t u)).aestronglyMeasurable)) hF
    (continuous_slope k t f s).aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · filter_upwards [] with G u hu
    rw [Real.norm_eq_abs]
    unfold slope
    calc
      _ ≤ ∑ j : Fin (4 ^ t), |gaussianCDF (G (0,j)) *
        extensionDerivative f (point k t u G) {finProdFinEquiv (0,j)}| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (4 ^ t), C := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        have he := extensionDerivative_abs_le f C hf (point k t u G)
          (point_le_one k t (by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]) G)
          {finProdFinEquiv (0,j)}
        exact (mul_le_mul_of_nonneg_right
          ((abs_gaussianCDF_le_half _).trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
          (abs_nonneg _)).trans (by simpa using he)
      _ = _ := by simp
  · filter_upwards [] with G u hu
    exact point_extension_deriv k t f G u

end Submission.Obl.Forrelation__gaussian_path_assembly
