import Submission.Lib.CliffordStripContact

/-! # Central differences over rectangles

The central probe is inspired by x0202's post of 2026-12-14 at 23:19 on
o076. Integrating the pointwise Taylor error will allow a larger rectangle.
-/
open MeasureTheory Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordSupport.Quadratic (Shape Pair)
open Submission.Lib.CliffordEnergy (weight weight_eq weight_cont)
open Submission.Lib.CliffordStripMass (density Peak)
open Submission.Lib.CliffordStripContact
open Submission.Lib.CliffordJacobi (dir)
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordGradientMass

variable {U : Shape} {p v : Pair} {a B : ℝ}

theorem along (hu : ContDiff ℝ ∞ U) (p v : Pair) :
    deriv (fun t : ℝ => U (p + t • v)) = fun t => dir v U (p + t • v) := by
  ext t
  have h : HasDerivAt (fun s : ℝ => p + s • v) v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add p
  exact ((hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h).deriv

theorem along_iter (hu : ContDiff ℝ ∞ U) (p v : Pair) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun s : ℝ => U (p+s • v)) t =
      iteratedFDeriv ℝ n U (p + t • v) (fun _ => v) := by
  induction n generalizing U with
  | zero => rw [iteratedFDeriv_zero_apply,iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ',along hu,Division.directional hu]
    exact ih ((hu.fderiv_right (by simp)).clm_apply contDiff_const)

theorem lagrange {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {u : ℝ} (hu : 0 ≠ u) :
    ∃ t ∈ uIoo 0 u, f u = f 0 + u * deriv f 0 + u^2/2 * iteratedDeriv 2 f 0 +
      u^3/6 * iteratedDeriv 3 f t := by
  obtain ⟨t,ht,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hu
    (hf.of_le (by simp)).contDiffOn
  refine ⟨t,ht,?_⟩
  have h (n : ℕ) := iteratedDerivWithin_eq_iteratedDeriv (n := n) (uniqueDiffOn_uIcc hu)
    (hf.contDiffAt.of_le (by simp)) left_mem_uIcc
  rw [taylorWithinEval_succ,taylorWithinEval_succ,taylor_within_zero_eval,h,h] at he
  norm_num [Nat.factorial, smul_eq_mul] at he
  linarith

theorem central (hu : ContDiff ℝ ∞ U) (hs : Slow U)
    (hp : ∀ t : ℝ, |t| ≤ 1 → p+t • v ∈ domain) :
    |U (p+v)-U (p-v)-2*fderiv ℝ U p v| ≤ 50/3*‖v‖^3 := by
  let f := fun t : ℝ => U (p+t • v)
  have hf : ContDiff ℝ ∞ f := hu.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have H (t : ℝ) (ht : |t| ≤ 1) : |iteratedDeriv 3 f t| ≤ 50 * ‖v‖^3 := by
    dsimp only [f]
    rw [along_iter hu,← Real.norm_eq_abs]
    have h := (iteratedFDeriv ℝ 3 U (p+t • v)).le_opNorm (fun _ => v)
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (hs 3 le_rfl _ (hp t ht)).trans (by delta allowance; norm_num)
  obtain ⟨t,ht,et⟩ := lagrange hf zero_ne_one
  obtain ⟨u,hu',eu⟩ := lagrange hf (u := -1) (by norm_num)
  rw [uIoo_of_lt zero_lt_one] at ht
  rw [uIoo_of_gt (by norm_num : (-1:ℝ) < 0)] at hu'
  have h1 := abs_le.mp (H t (abs_le.mpr ⟨by linarith [ht.1],ht.2.le⟩))
  have h2 := abs_le.mp (H u (abs_le.mpr ⟨hu'.1.le,by linarith [hu'.2]⟩))
  have ed : deriv f 0 = fderiv ℝ U p v := by simp [f,along hu,dir]
  have e₁ : f 1 = U (p+v) := by simp [f]
  have e₂ : f (-1) = U (p-v) := by simp [f,sub_eq_add_neg]
  rw [← e₁,← e₂,← ed,abs_le]
  constructor <;> linarith only [h1,h2,et,eu]

/-- Pointwise quadratic minorant for the two reflected samples. -/
theorem probe (hu : ContDiff ℝ ∞ U) (hs : Slow U)
    (hp : ∀ t : ℝ, |t| ≤ 1 → p+t • v ∈ domain) (m : ℝ) :
    4*m*fderiv ℝ U p v - 100/3*|m| *‖v‖^3 - 2*m^2 ≤ U (p+v)^2 + U (p-v)^2 := by
  have H := central hu hs hp
  have ha := neg_le_abs (m * (U (p+v)-U (p-v)-2*fderiv ℝ U p v))
  rw [abs_mul] at ha
  linarith only [ha.trans (mul_le_mul_of_nonneg_left H (abs_nonneg _)),
    sq_nonneg (U (p+v)-m),sq_nonneg (U (p-v)+m)]

end Submission.Lib.CliffordGradientMass
