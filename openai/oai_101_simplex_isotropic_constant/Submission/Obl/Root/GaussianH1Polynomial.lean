import Submission.Obl.Root.GaussianWeakGradient

/-! Smooth Hermite approximations with uniform Gaussian weak-gradient energy. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators ContDiff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.GaussianH1Duality

open Submission.Obl.Entropy__gaussian_chaos_resolvent
open Submission.Obl.Entropy__gaussian_covariance_variational

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E
local notation "Idx" => Fin m → ℕ

noncomputable def hermitePartial (f : GaussianL2 m) (s : Finset Idx) (x : E) : ℝ :=
  ∑ a ∈ s, gaussianCoeff f a * hermiteEuclidean a x

lemma contDiff_hermitePartial (f : GaussianL2 m) (s : Finset Idx) :
    ContDiff ℝ ∞ (hermitePartial f s) := by
  apply ContDiff.sum
  intro a _
  exact contDiff_const.mul (contDiff_hermiteEuclidean a)

lemma memLp_hermitePartial (f : GaussianL2 m) (s : Finset Idx) : MemLp (hermitePartial f s) 2 γ := by
  apply memLp_finsetSum
  intro a _
  exact (memLp_hermiteEuclidean a).const_mul _

lemma toLp_hermitePartial (f : GaussianL2 m) (s : Finset Idx) :
    (memLp_hermitePartial f s).toLp (hermitePartial f s) = ∑ a ∈ s, gaussianCoeff f a • hermiteL2 a := by
  apply Lp.ext
  filter_upwards [(memLp_hermitePartial f s).coeFn_toLp,
    Lp.coeFn_fun_finsetSum s (fun a => gaussianCoeff f a • hermiteL2 a),
    ae_all_iff.mpr (fun a : Idx => Lp.coeFn_smul (gaussianCoeff f a) (hermiteL2 a)),
    ae_all_iff.mpr (fun a : Idx => (memLp_hermiteEuclidean a).coeFn_toLp)] with x hx hs hc hh
  rw [hx,hs]
  unfold hermitePartial
  apply Finset.sum_congr rfl
  intro a _
  rw [hc a]
  change gaussianCoeff f a * hermiteEuclidean a x = gaussianCoeff f a * hermiteL2 a x
  rw [show hermiteL2 a x = hermiteEuclidean a x from hh a]

lemma gaussianCoeff_hermitePartial (f : GaussianL2 m) (s : Finset Idx) (a : Idx) :
    gaussianCoeff ((memLp_hermitePartial f s).toLp _) a = if a ∈ s then gaussianCoeff f a else 0 := by
  classical
  rw [toLp_hermitePartial]
  simp [gaussianCoeff,← gaussianHermiteBasis_apply, HilbertBasis.repr_self,Pi.single_apply]

lemma memLp_hermitePartial_deriv (f : GaussianL2 m) (s : Finset Idx) (r : Fin m) :
    MemLp (fun x => fderiv ℝ (hermitePartial f s) x (PiLp.single 2 r (1 : ℝ))) 2 γ := by
  have he (x : E) : fderiv ℝ (hermitePartial f s) x (PiLp.single 2 r (1 : ℝ)) =
      ∑ a ∈ s, gaussianCoeff f a * fderiv ℝ (hermiteEuclidean a) x (PiLp.single 2 r (1 : ℝ)) := by
    unfold hermitePartial
    rw [fderiv_fun_sum (fun a _ => ((contDiff_hermiteEuclidean a).differentiable (by simp) x).const_mul _)]
    simp only [sum_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [fderiv_const_mul ((contDiff_hermiteEuclidean a).differentiable (by simp) x)]
    rfl
  simp_rw [he]
  apply memLp_finsetSum
  intro a _
  exact (memLp_hermiteEuclidean_deriv a r).const_mul _

lemma integral_hermitePartial_deriv_sq_le {f : E → ℝ} {D : Fin m → E → ℝ}
    (hf : MemLp f 2 γ) (hD : ∀ r, MemLp (D r) 2 γ)
    (hxf : ∀ r, MemLp (fun x => x r*f x) 2 γ) (hw : HasWeakGradient f D)
    (s : Finset Idx) (r : Fin m) :
    (∫ x, (fderiv ℝ (hermitePartial (hf.toLp f) s) x (PiLp.single 2 r (1 : ℝ)))^2 ∂γ) ≤
      ∫ x, (D r x)^2 ∂γ := by
  classical
  let p := hermitePartial (hf.toLp f) s
  let dp := fun x => fderiv ℝ p x (PiLp.single 2 r (1 : ℝ))
  have hp : MemLp p 2 γ := memLp_hermitePartial _ _
  have hdp : MemLp dp 2 γ := memLp_hermitePartial_deriv _ _ _
  have he (a : Idx) : gaussianCoeff (hdp.toLp dp) a =
      if raiseIndex a r ∈ s then gaussianCoeff ((hD r).toLp (D r)) a else 0 := by
    rw [gaussianCoeff_deriv r ((contDiff_hermitePartial _ _).differentiable (by simp)) hp hdp]
    rw [gaussianCoeff_hermitePartial]
    split_ifs with h
    · exact (gradient_coefficients hf hD hxf hw r a).symm
    · simp
  rw [← norm_toLp_sq hdp,← norm_toLp_sq (hD r),← tsum_gaussianCoeff_sq,← tsum_gaussianCoeff_sq]
  apply Summable.tsum_le_tsum _ (summable_gaussianCoeff_sq _) (summable_gaussianCoeff_sq _)
  intro a
  rw [he]
  split_ifs <;> simp [sq_nonneg]

lemma tendsto_hermitePartial_Lp (f : GaussianL2 m) :
    Tendsto (fun s : Finset Idx => (memLp_hermitePartial f s).toLp _) atTop (𝓝 f) := by
  simp only [toLp_hermitePartial]
  simpa only [HasSum,gaussianCoeff,gaussianHermiteBasis_apply,
    SummationFilter.unconditional_filter] using (gaussianHermiteBasis m).hasSum_repr f

end Submission.Obl.Root.GaussianH1Duality
