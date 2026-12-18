import Submission.Lib.CliffordCollocation
import Submission.Lib.CliffordJets

/-!
# Detecting off-level nodes with a six-point stencil

At an interior center, differentiate the normalization once and use these
five directions for finite differences.  A small value on the entire
stencil would contradict the first margin at its center.
-/

open Set Filter Metric
open CliffordGaussianReturn hiding disk
open Submission.Lib.CliffordProfile Submission.Lib.CliffordPolynomial
open Submission.Lib.CliffordJets
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

namespace Submission.Lib.CliffordStencil

def stepDir (x : X) (j : Fin 5) : X :=
  fderiv ℝ Submission.Lib.CliffordJets.normalize (embed x) (axis j, 0)

def coeff (x : X) (j : Fin 5) : ℝ :=
  fderiv ℝ radius (embed x) (axis j, 0)

theorem lift_component {P : X → ℝ} (hp : ContDiff ℝ ∞ P) (x : X) (j : Fin 5) :
    gx (lift P) (embed x) j = fderiv ℝ P x (stepDir x j) + P x * coeff x j := by
  have hr := (radius_smooth (pos_embed x)).differentiableAt (by simp)
  have hn := (normalize_smooth (pos_embed x)).differentiableAt (by simp)
  have h := hr.hasFDerivAt.fun_mul (((hp.differentiable (by simp)) _).hasFDerivAt.comp
    (embed x) hn.hasFDerivAt)
  change fderiv ℝ (fun q => radius q * (P ∘ Submission.Lib.CliffordJets.normalize) q)
      (embed x) (axis j, 0) = _
  rw [h.fderiv]
  delta stepDir coeff
  generalize (axis j, (0 : ℝ)) = w
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, Function.comp_apply, normalize_embed, radius_embed,
    smul_eq_mul, one_mul]

/-- A one-sided difference gives an upper bound for the directional derivative. -/
theorem small_direction {P : X → ℝ} {x v : X} {t M c : ℝ} (hp : ContDiff ℝ ∞ P)
    (ht : 0 < t)
    (hb : ∀ y ∈ closedBall x (t * ‖v‖), ‖iteratedFDeriv ℝ 2 P y‖ ≤ M)
    (h₀ : |P x| ≤ c*t) (h₁ : |P (x + t • v)| ≤ c*t) :
    |fderiv ℝ P x v| ≤ 2*c + |M| * t * ‖v‖^2 := by
  let s := closedBall x (t * ‖v‖)
  have hs : Convex ℝ s := convex_closedBall _ _
  have hx : x ∈ s := mem_closedBall_self (by positivity)
  have hd : ‖(x + t • v) - x‖ = t * ‖v‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have hv : x + t • v ∈ s := mem_closedBall.mpr (by rw [dist_eq_norm, hd])
  have h₂ (y : X) (hy : y ∈ s) : ‖fderiv ℝ (fderiv ℝ P) y‖ ≤ |M| := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (hb y hy).trans (le_abs_self M)
  have h₃ (y : X) (hy : y ∈ s) :
      ‖fderiv ℝ P y - fderiv ℝ P x‖ ≤ |M| * (t * ‖v‖) := by
    refine (hs.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hp.fderiv_right (m := ∞) (by simp)).contDiffAt.differentiableAt (by simp))
      h₂ hx hy).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    rw [← dist_eq_norm]
    exact mem_closedBall.mp hy
  have he := hs.norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hp.differentiable (by simp) z) h₃ hx hv
  rw [hd, add_sub_cancel_left, map_smul, smul_eq_mul, Real.norm_eq_abs] at he
  apply le_of_mul_le_mul_left _ ht
  rw [← abs_of_pos ht, ← abs_mul, abs_of_pos ht]
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp h₀, abs_le.mp h₁, abs_le.mp he])

open scoped Classical in
def stencil (x : X) (t : ℝ) : Finset X :=
  insert x (Finset.univ.image fun i => x + t • stepDir x i)

theorem mem_stencil (x : X) (t : ℝ) : x ∈ stencil x t := by
  classical
  exact Finset.mem_insert_self _ _

theorem compact_disk : IsCompact disk := by
  have hc : Continuous (fun y : X => dot y y) := by delta dot; fun_prop
  refine (isCompact_closedBall (0 : X) 1).of_isClosed_subset (isClosed_le hc continuous_const) ?_
  intro y hy
  rw [mem_closedBall, dist_zero_right]
  exact le_of_sq_le_sq (by rw [one_pow]; exact (CliffordJacobi.norm_sq_le y).trans hy)
    zero_le_one

theorem direction_bound :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ disk, ∀ i, ‖stepDir x i‖ ≤ R ∧ |coeff x i| ≤ R := by
  let A (x : X) := ∑ i, (‖stepDir x i‖ + |coeff x i|)
  have ha : Continuous A := by
    apply continuous_finsetSum
    intro i _
    apply continuous_iff_continuousAt.mpr
    intro x
    have hn := ((normalize_smooth (pos_embed x)).continuousAt_fderiv
      (by simp)).comp cont_embed.continuousAt
    have hr := ((radius_smooth (pos_embed x)).continuousAt_fderiv
      (by simp)).comp cont_embed.continuousAt
    exact ((hn.clm_apply continuousAt_const).norm).add ((hr.clm_apply continuousAt_const).abs)
  obtain ⟨R,hR⟩ := compact_disk.bddAbove_image ha.continuousOn
  refine ⟨max 0 R, le_max_left _ _, fun x hx i => ?_⟩
  have hi : ‖stepDir x i‖ + |coeff x i| ≤ max 0 R :=
    (Finset.single_le_sum (f := fun j => ‖stepDir x j‖ + |coeff x j|)
      (fun j _ => by positivity) (Finset.mem_univ i)).trans
      ((hR (mem_image_of_mem A hx)).trans (le_max_right _ _))
  constructor <;> linarith [norm_nonneg (stepDir x i), abs_nonneg (coeff x i)]

def shrink (r : ℝ) (x : X) : X := (1 - r / 4) • x

theorem shrink_dist {r : ℝ} (hr : 0 < r) {x : X} (hx : x ∈ disk) :
    dist x (shrink r x) ≤ r / 4 := by
  have hh : ‖x‖ ≤ 1 := le_of_sq_le_sq (by rw [one_pow]; exact (CliffordJacobi.norm_sq_le x).trans hx) zero_le_one
  rw [dist_eq_norm, shrink, sub_smul, one_smul, sub_sub_cancel, norm_smul,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r / 4)]
  exact mul_le_of_le_one_right (by positivity) hh

/-- The shrunken neighborhood stays strictly inside the ball even
when x is on the rim. -/
theorem shrink_inside {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) {x : X} (hx : x ∈ disk)
    {u : X} (hu : dist u (shrink r x) ≤ r / 100) : dot u u < 1 := by
  let z := shrink r x
  have hz : dot z z ≤ (1 - r/4)^2 := by
    dsimp only [z, shrink]
    rw [dot_left, dot_right, ← mul_assoc, ← sq]
    exact mul_le_of_le_one_right (sq_nonneg _) hx
  have hzn : ‖z‖ ≤ 1 := le_of_sq_le_sq
    ((CliffordJacobi.norm_sq_le z).trans (hz.trans (by nlinarith))) zero_le_one
  have hdiff (i : Fin 5) : u i * u i - z i * z i ≤ 3 * (r/100) := by
    have h₁ : |u i - z i| ≤ r / 100 := by
      rw [dist_eq_norm] at hu
      exact (show |(u-z) i| ≤ ‖u-z‖ by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ _).trans hu
    have h₂ : |z i| ≤ 1 := by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm z i).trans hzn
    have h₃ : |u i + z i| ≤ 3 := abs_le.mpr (by
      constructor <;> linarith [abs_le.mp h₁, abs_le.mp h₂])
    rw [show u i * u i - z i * z i = (u i + z i) * (u i - z i) by ring]
    exact (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  have hSum : dot u u - dot z z ≤ 5 * (3 * (r/100)) := by
    rw [dot_def, dot_def, ← Finset.sum_sub_distrib]
    simpa using Finset.sum_le_card_nsmul Finset.univ _
      (3 * (r/100)) (fun i _ => hdiff i)
  nlinarith

end Submission.Lib.CliffordStencil
