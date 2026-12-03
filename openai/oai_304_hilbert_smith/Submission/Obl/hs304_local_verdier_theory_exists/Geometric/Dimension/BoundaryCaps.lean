-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/BoundaryCaps.lean.
-- Original source attributions are retained below.
-- Reused from this LOT tree, obligation o208, session x0748, commit
-- 756d80e3e334d3e12d20f69e81e851a8efc2f1a6,
-- Submission/Obl/hs304_local_verdier_theory_exists/BoundaryCaps.lean.
-- Offered in the o164 issue message of 2026-10-26 12:17 UTC; namespace adapted.
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
open TopologicalSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A thin spherical cap in the closed unit ball. -/
def boundaryCap (z : E) (ε : ℝ) : Opens (Metric.closedBall (0 : E) 1) where
  carrier := {x | 1 - ε < inner ℝ x.val z}
  is_open' := isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)

/-- Its literal ambient closed complement is the intersection with a halfspace. -/
def boundaryCapComplement (z : E) (ε : ℝ) : Set E :=
  Metric.closedBall (0 : E) 1 ∩ {x | inner ℝ x z ≤ 1 - ε}

theorem boundaryCapComplement_convex (z : E) (ε : ℝ) :
    Convex ℝ (boundaryCapComplement z ε) := by
  apply (convex_closedBall (0 : E) 1).inter
  intro x hx y hy a b ha hb hab
  change inner ℝ (a • x + b • y) z ≤ 1 - ε
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  calc
    a * inner ℝ x z + b * inner ℝ y z ≤ a * (1 - ε) + b * (1 - ε) :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = 1 - ε := by rw [← add_mul, hab, one_mul]

theorem boundaryCapComplement_isCompact [ProperSpace E] (z : E) (ε : ℝ) :
    IsCompact (boundaryCapComplement z ε) :=
  (isCompact_closedBall (0 : E) 1).inter_right
    (isClosed_le (continuous_id.inner continuous_const) continuous_const)

theorem boundaryCapComplement_zero (z : E) (ε : ℝ) (hε : ε ≤ 1) :
    (0 : E) ∈ boundaryCapComplement z ε := by
  constructor
  · simp
  · simp only [Set.mem_ofPred_eq, inner_zero_left]
    linarith

theorem boundaryCap_mem (z : E) (hz : ‖z‖ = 1) (ε : ℝ) (hε : 0 < ε) :
    (⟨z, by simp [Metric.mem_closedBall, dist_zero_right, hz]⟩ : Metric.closedBall (0 : E) 1)
      ∈ boundaryCap z ε := by
  change 1 - ε < inner ℝ z z
  rw [real_inner_self_eq_norm_sq, hz]
  linarith

lemma boundaryCap_dist_lt (z x : E) (hz : ‖z‖ = 1) (hx : ‖x‖ ≤ 1)
    (r ε : ℝ) (hr : 0 < r) (hε : ε ≤ r ^ 2 / 4) (hcap : 1 - ε < inner ℝ x z) :
    dist x z < r := by
  rw [dist_eq_norm]
  have hx0 := norm_nonneg x
  have hsq := norm_sub_sq_real x z
  rw [hz] at hsq
  have hr2 := sq_pos_of_pos hr
  have hxsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith
  have hlt : ‖x - z‖ ^ 2 < r ^ 2 := by nlinarith
  exact (sq_lt_sq₀ (norm_nonneg _) hr.le).mp hlt

/-- These caps form a neighbourhood basis at every boundary point. Their
nonempty compact convex complements can be fed to relative constant acyclicity. -/
theorem boundaryCap_basis (z : Metric.closedBall (0 : E) 1) (hz : ‖z.val‖ = 1)
    (W : Opens (Metric.closedBall (0 : E) 1)) (hzW : z ∈ W) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ z ∈ boundaryCap z.val ε ∧ boundaryCap z.val ε ≤ W := by
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp W.isOpen z hzW
  let ε := min (r ^ 2 / 4) (1 / 2)
  have hε : 0 < ε := lt_min (div_pos (sq_pos_of_pos hr) (by norm_num)) (by norm_num)
  have hεr : ε ≤ r ^ 2 / 4 := min_le_left _ _
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (by norm_num)
  refine ⟨ε, hε, hε1, ?_, ?_⟩
  · exact boundaryCap_mem z.val hz ε hε
  · intro x hx
    apply hrW
    change dist x.val z.val < r
    exact boundaryCap_dist_lt z.val x.val hz
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using x.property)
      r ε hr hεr hx


/-- Identify the literal relative closed complement with the ambient convex set. -/
def boundaryCapComplementHomeomorph (z : E) (ε : ℝ) :
    ↥((boundaryCap z ε : Set (Metric.closedBall (0 : E) 1))ᶜ) ≃ₜ
      ↥(boundaryCapComplement z ε) where
  toFun x := ⟨x.val.val, x.val.property, by
    have h := x.property
    change ¬1 - ε < inner ℝ x.val.val z at h
    exact le_of_not_gt h⟩
  invFun x := ⟨⟨x.val, x.property.1⟩, by
    change ¬1 - ε < inner ℝ x.val z
    exact not_lt_of_ge x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val

end
end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
