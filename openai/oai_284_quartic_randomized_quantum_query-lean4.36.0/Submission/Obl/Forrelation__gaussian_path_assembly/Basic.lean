import Mathlib
import Submission.Lib.GaussianStein.CoordinateCalculus
import Submission.Lib.GaussianStein.Paths
import Submission.Lib.ForrelationSupport.GaussianExtension
import Submission.Lib.ForrelationSupport.PathDerivatives
import Submission.Lib.ForrelationSupport.GaussianLowDegree

namespace Submission.Obl.Forrelation__gaussian_path_assembly

open MeasureTheory ProbabilityTheory
open Submission.Lib.GaussianStein
open Submission.Lib.ForrelationSupport

abbrev Noise (k t : ℕ) := Fin (k + 1) × Fin (4 ^ t) → ℝ
abbrev Coord (k t : ℕ) := Fin ((k + 2) * 4 ^ t)
noncomputable abbrev γ (k t : ℕ) : Measure (Noise k t) :=
  Measure.pi (fun _ => gaussianReal 0 1)

noncomputable def point (k t : ℕ) (s : ℝ) (G : Noise k t) : Coord k t → ℝ :=
  chainPoint k (4 ^ t) (walsh t) s G

noncomputable def coeffBound (t : ℕ) : ℝ := 1 / (2 : ℝ) ^ (t + 1)

@[simp] theorem ofNat_val {n : ℕ} [NeZero n] (i : Fin n) : Fin.ofNat n i.val = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

theorem abs_walsh (t : ℕ) (a b : Fin (4 ^ t)) :
    |walsh t a b| = 1 / (2 : ℝ) ^ t := by
  unfold walsh
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ t), Finset.abs_prod]
  have : (∏ i : Fin (2 * t), |if a.val.testBit i.val && b.val.testBit i.val then
      (-1 : ℝ) else 1|) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    split_ifs <;> norm_num
  rw [this]

 theorem continuous_g : Continuous gaussianCDF :=
  continuous_iff_continuousAt.mpr (fun x =>
    ((hasDerivAt_standardGaussian_cdf x).sub_const (1 / 2 : ℝ)).continuousAt)

 theorem continuous_q : Continuous cdfSteinKernel :=
  continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_cdfSteinKernel x).continuousAt)

 theorem continuous_pdf : Continuous (gaussianPDFReal 0 1) :=
  continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_standardGaussianPDF x).continuousAt)

 theorem continuous_point (k t : ℕ) (s : ℝ) : Continuous (point k t s) := by
  apply continuous_pi
  intro i
  let hj := finProdFinEquiv.symm i
  have hu : Continuous (fun G : Noise k t => if hj.1.val = k + 1 then (1 : ℝ) else
      gaussianCDF (G (Fin.ofNat (k + 1) hj.1.val, hj.2))) := by
    split_ifs
    · exact continuous_const
    · exact continuous_g.comp (continuous_apply _)
  have hv : Continuous (fun G : Noise k t => if hj.1.val = 0 then (1 : ℝ) else
      gaussianCDF (∑ j, walsh t j hj.2 * G (Fin.ofNat (k + 1) (hj.1.val - 1), j))) := by
    split_ifs
    · exact continuous_const
    · exact continuous_g.comp (continuous_finsetSum _ (fun j _ =>
        continuous_const.mul (continuous_apply _)))
  exact continuous_const.mul (hu.mul hv)

 theorem point_eq (k t : ℕ) (s : ℝ) (G : Noise k t) (h : Fin (k + 2))
    (j : Fin (4 ^ t)) :
    point k t s G (finProdFinEquiv (h,j)) =
      (if h.val = 0 then s else 1) * gaussianBias k t G h j := by
  simp only [point, chainPoint, Equiv.symm_apply_apply, chainBias, gaussianBias,
    gaussianCDF, chainRow]

 theorem point_half (k t : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (G : Noise k t) (i : Coord k t) : |point k t s G i| ≤ 1 / 2 := by
  obtain ⟨⟨h,j⟩, rfl⟩ := finProdFinEquiv.surjective i
  rw [point_eq, abs_mul]
  have hm : |if h.val = 0 then s else 1| ≤ 1 := by
    split_ifs <;> simp_all only [abs_of_nonneg, zero_le_one, le_refl]
  calc
    _ ≤ 1 * (1 / 2 : ℝ) := mul_le_mul hm (abs_gaussianBias_le_half k t G h j)
      (abs_nonneg _) (by norm_num)
    _ = _ := one_mul _

 theorem contDiff_extension {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → Bool) → ℝ) (S : Finset I) :
    ContDiff ℝ 1 (fun y => extensionDerivative f y S) := by
  unfold extensionDerivative
  apply ContDiff.sum
  intro a _
  apply ContDiff.mul ?_ contDiff_const
  apply contDiff_prod
  intro i _
  split_ifs
  · exact contDiff_const
  · exact (contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ (fun _ : I => ℝ) i))).div_const 2

 theorem extension_eq {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → Bool) → ℝ) (y : I → ℝ) (S : Finset I) :
    extensionDerivative f y S =
      (∑ a, f a * (∏ i ∈ S, if a i then (-1 : ℝ) else 1) *
        ∏ i ∈ Finset.univ \ S, (1 + (if a i then (-1 : ℝ) else 1) * y i)) /
        (2 : ℝ) ^ Fintype.card I := by
  classical
  unfold extensionDerivative
  have hterm (a : I → Bool) :
      (∏ i : I, if i ∈ S then bitSign (a i) / 2 else (1 + bitSign (a i) * y i) / 2) =
      ((∏ i ∈ S, bitSign (a i)) *
        (∏ i ∈ Finset.univ \ S, (1 + bitSign (a i) * y i))) / 2 ^ Fintype.card I := by
    simp_rw [← ite_div]
    rw [Finset.prod_div_distrib]
    simp only [Finset.prod_const, Finset.card_univ]
    congr 1
    rw [Finset.prod_ite]
    have hfilter : (Finset.univ : Finset I).filter (fun i => i ∉ S) = Finset.univ \ S := by
      ext i
      simp
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, hfilter]
  simp_rw [hterm, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  simp only [bitSign]
  ring

 theorem bounded_extension (k t : ℕ) (f : (Coord k t → Bool) → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, 0 ≤ s → s ≤ 1 → ∀ G S,
      |extensionDerivative f (point k t s G) S| ≤ C := by
  refine ⟨∑ a, |f a|, Finset.sum_nonneg (fun a _ => abs_nonneg _), ?_⟩
  intro s hs hs' G S
  apply extensionDerivative_abs_le
  · intro a
    exact Finset.single_le_sum (fun b _ => abs_nonneg (f b)) (Finset.mem_univ a)
  · intro i
    exact (point_half k t hs hs' G i).trans (by norm_num)

 theorem integrable_weighted_extension (k t : ℕ) (f : (Coord k t → Bool) → ℝ)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (S : Finset (Coord k t))
    (A : Noise k t → ℝ) (hA : Continuous A) (hAb : ∃ M, ∀ G, |A G| ≤ M) :
    Integrable (fun G => A G * extensionDerivative f (point k t s G) S) (γ k t) := by
  obtain ⟨C, hC, hbound⟩ := bounded_extension k t f
  obtain ⟨M, hM⟩ := hAb
  apply Integrable.of_bound ((hA.mul ((continuous_extensionDerivative f S).comp
    (continuous_point k t s))).aestronglyMeasurable) (M * C)
  filter_upwards [] with G
  change |A G * extensionDerivative f (point k t s G) S| ≤ M * C
  rw [abs_mul]
  exact mul_le_mul (hM G) (hbound s hs hs' G S) (abs_nonneg _) (le_trans (abs_nonneg (A G)) (hM G))

end Submission.Obl.Forrelation__gaussian_path_assembly
