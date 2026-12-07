import Submission.Obl.Entropy__moreau_envelope_sequence.Regularity
import Submission.Obl.Root.MonotoneGradient

/-! The Moreau resolvent parametrizes a finite convex subgradient graph by
two globally Lipschitz convex gradients. -/

open Set Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.MoreauResolvent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A continuous function with an affine lower support has a quadratic proximal
minimizer. No lower bound on the function itself is needed. -/
theorem exists_proximal_minimizer [ProperSpace E] {φ : E → ℝ} (hφ : Continuous φ)
    {x₀ p₀ : E} (hs : ∀ y, φ x₀ + inner ℝ p₀ (y-x₀) ≤ φ y) (z : E) :
    ∃ x, ∀ y, φ x + (1/2:ℝ)*‖z-x‖^2 ≤ φ y + (1/2:ℝ)*‖z-y‖^2 := by
  have hcont : Continuous (fun y => φ y + (1/2:ℝ)*‖z-y‖^2) := by fun_prop
  apply hcont.exists_forall_le_of_isBounded x₀
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨‖z‖ + ‖z-x₀‖ + 2*‖p₀‖, ?_⟩
  intro y hy
  change φ y + (1/2:ℝ)*‖z-y‖^2 ≤ φ x₀ + (1/2:ℝ)*‖z-x₀‖^2 at hy
  have hi := norm_inner_le_norm (𝕜 := ℝ) p₀ (y-x₀)
  rw [Real.norm_eq_abs] at hi
  have hl := (abs_le.mp hi).1
  have ht : ‖y-x₀‖ ≤ ‖y-z‖+‖z-x₀‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (y-z) (z-x₀)
  rw [norm_sub_rev y z] at ht
  have hbase : ‖z-y‖^2 ≤ ‖z-x₀‖^2 + 2*‖p₀‖*(‖z-y‖+‖z-x₀‖) := by
    have hb := mul_le_mul_of_nonneg_left ht (norm_nonneg p₀)
    linarith [hs y]
  have hr : ‖z-y‖ ≤ ‖z-x₀‖+2*‖p₀‖ := by
    by_contra h
    have hpos : 0 < ‖z-y‖-‖z-x₀‖-2*‖p₀‖ := by linarith
    have hsum : 0 < ‖z-y‖+‖z-x₀‖ := by
      nlinarith [norm_nonneg (z-x₀), norm_nonneg p₀]
    nlinarith [mul_pos hpos hsum]
  have hn := norm_le_insert z y
  linarith

open Submission.Obl.Entropy__moreau_envelope_sequence

/-- The proximal point and residual are both firmly nonexpansive. -/
theorem proximal_firm {φ : E → ℝ} (hc : ConvexOn ℝ univ φ) {R : E → E}
    (hmin : ∀ z y, φ (R z)+(1/2:ℝ)*‖z-R z‖^2 ≤ φ y+(1/2:ℝ)*‖z-y‖^2)
    (x y : E) : ‖R x-R y‖^2 ≤ inner ℝ (R x-R y) (x-y) := by
  have h1 := minimizer_variational hc (t := 1) zero_lt_one (mem_univ (R x))
    (fun z _ => hmin x z) (mem_univ (R y))
  have h2 := minimizer_variational hc (t := 1) zero_lt_one (mem_univ (R y))
    (fun z _ => hmin y z) (mem_univ (R x))
  have hm : 0 ≤ inner ℝ ((x-R x)-(y-R y)) (R x-R y) := by
    have he : R y-R x = -(R x-R y) := by abel
    rw [he, inner_neg_right] at h1
    simp only [one_mul] at h1 h2
    rw [inner_sub_left]
    linarith
  have he : x-y = (R x-R y) + ((x-R x)-(y-R y)) := by abel
  rw [he, inner_add_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm] at hm
  linarith

theorem proximal_lipschitz {φ : E → ℝ} (hc : ConvexOn ℝ univ φ) {R : E → E}
    (hmin : ∀ z y, φ (R z)+(1/2:ℝ)*‖z-R z‖^2 ≤ φ y+(1/2:ℝ)*‖z-y‖^2) :
    LipschitzWith 1 R := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hh := (proximal_firm hc hmin x y).trans (real_inner_le_norm (R x-R y) (x-y))
  nlinarith [norm_nonneg (R x-R y), norm_nonneg (x-y)]

/-- A supporting pair is recovered exactly from its sum coordinate. -/
theorem proximal_support_identity {φ : E → ℝ} (hc : ConvexOn ℝ univ φ) {R : E → E}
    (hmin : ∀ z y, φ (R z)+(1/2:ℝ)*‖z-R z‖^2 ≤ φ y+(1/2:ℝ)*‖z-y‖^2)
    {x p : E} (hs : ∀ y, φ x + inner ℝ p (y-x) ≤ φ y) : R (x+p) = x := by
  have hv := minimizer_variational hc (t := 1) zero_lt_one (mem_univ (R (x+p)))
    (fun z _ => hmin (x+p) z) (mem_univ x)
  have hh := hs (R (x+p))
  have he : (x+p)-R (x+p) = (x-R (x+p))+p := by abel
  have he' : R (x+p)-x = -(x-R (x+p)) := by abel
  rw [he, inner_add_left, real_inner_self_eq_norm_sq] at hv
  rw [he', inner_neg_right] at hh
  have hn : ‖x-R (x+p)‖^2 = 0 := by nlinarith [sq_nonneg ‖x-R (x+p)‖]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))).symm

/-- Every finite continuous convex potential with a supporting point has a
global resolvent whose two coordinate projections are Lipschitz. -/
theorem exists_resolvent [ProperSpace E] {φ : E → ℝ} (hc : ConvexOn ℝ univ φ)
    (hφ : Continuous φ) {x₀ p₀ : E}
    (hs : ∀ y, φ x₀ + inner ℝ p₀ (y-x₀) ≤ φ y) :
    ∃ R : E → E, LipschitzWith 1 R ∧ LipschitzWith 1 (fun z => z-R z) ∧
      (∀ z y, φ (R z)+inner ℝ (z-R z) (y-R z) ≤ φ y) ∧
      (∀ x p, (∀ y, φ x+inner ℝ p (y-x) ≤ φ y) → R (x+p) = x) ∧
      ∀ z y, φ (R z)+(1/2:ℝ)*‖z-R z‖^2 ≤ φ y+(1/2:ℝ)*‖z-y‖^2 := by
  choose R hR using exists_proximal_minimizer hφ hs
  refine ⟨R,proximal_lipschitz hc hR,?_,?_,?_,hR⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
      residual_lipschitz hc zero_lt_one (fun x => mem_univ (R x))
        (fun x y _ => hR x y) x y
  · intro z y
    have hh := minimizer_variational hc (t := 1) zero_lt_one (mem_univ (R z))
      (fun y _ => hR z y) (mem_univ y)
    linarith
  · intro x p hp
    exact proximal_support_identity hc hR hp

/-- Both resolvent coordinates are gradients of C1 convex potentials. -/
theorem resolvent_potentials [CompleteSpace E] {φ : E → ℝ}
    (hc : ConvexOn ℝ univ φ) {R : E → E}
    (hmin : ∀ z y, φ (R z)+(1/2:ℝ)*‖z-R z‖^2 ≤ φ y+(1/2:ℝ)*‖z-y‖^2) :
    ∃ Q W : E → ℝ, ContDiff ℝ 1 Q ∧ ConvexOn ℝ univ Q ∧
      ContDiff ℝ 1 W ∧ ConvexOn ℝ univ W ∧
      (∀ z, gradient Q z = R z) ∧ ∀ z, gradient W z = z-R z := by
  let W := envelope φ 1 R
  have hp : ∀ z, R z ∈ univ := fun _ => trivial
  have hm : ∀ z y, y ∈ univ → envelope φ 1 R z ≤ φ y+(1/2:ℝ)*‖z-y‖^2 :=
    fun z y _ => hmin z y
  have hreg := envelope_regular hc zero_lt_one hp hm
  have hdW (z) : HasFDerivAt W (innerSL ℝ (z-R z)) z := by
    simpa only [one_smul] using envelope_hasFDerivAt hc zero_lt_one hp hm z
  have hgradW (z) : gradient W z = z-R z := by
    rw [gradient, (hdW z).fderiv]
    exact (InnerProductSpace.toDual ℝ E).symm_apply_apply (z-R z)
  let Q : E → ℝ := fun z => (1/2:ℝ)*‖z‖^2-W z
  have hdQ (z) : HasFDerivAt Q (innerSL ℝ (R z)) z := by
    convert! ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (1/2:ℝ)).sub (hdW z) using 1
    ext v
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, innerSL_apply_apply, inner_sub_left]
    ring
  have hgradQ (z) : gradient Q z = R z := by
    rw [gradient, (hdQ z).fderiv]
    exact (InnerProductSpace.toDual ℝ E).symm_apply_apply (R z)
  have hCQ : ContDiff ℝ 1 Q := contDiff_one_iff_hasFDerivAt.mpr
    ⟨fun z => innerSL ℝ (R z),
      (innerSL ℝ).continuous.comp (proximal_lipschitz hc hmin).continuous,hdQ⟩
  have hconvQ : ConvexOn ℝ univ Q := by
    apply LipschitzSupport.convexOn_of_monotone_fderiv (fun z => (hdQ z).differentiableAt)
    intro x y
    rw [(hdQ x).fderiv, (hdQ y).fderiv, ← map_sub]
    exact (sq_nonneg ‖R x-R y‖).trans (proximal_firm hc hmin x y)
  exact ⟨Q,W,hCQ,hconvQ,hreg.1,hreg.2.1,hgradQ,hgradW⟩

end Submission.Obl.Root.MoreauResolvent
