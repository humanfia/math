import Mathlib
import LeanPool.Brouwer.Brouwer

namespace Submission.Obl.Piccirillo__fillModelSolidTorusBoundary

open Set Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_euclidean_invariance_of_domain.ballToSimplex, obligation o189, Submission/Obl/hs_euclidean_invariance_of_domain/BallBrouwer.lean:22-25, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_euclidean_invariance_of_domain | open Set Metric | open hs_finite_disk_isotopy (ballRetract continuous_ballRetract ballRetract_of_norm_le) | variable {n : ℕ}
/-- Affine coordinates placing the closed unit ball inside the standard simplex. -/
noncomputable def ballToSimplex (v : EuclideanSpace ℝ (Fin n)) : Fin (n + 1) → ℝ :=
  Fin.cons (1 - ∑ i, (v i + 1) / (2 * ((n : ℝ) + 1)))
    (fun i => (v i + 1) / (2 * ((n : ℝ) + 1)))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_euclidean_invariance_of_domain.ballToSimplex_mem, obligation o189, Submission/Obl/hs_euclidean_invariance_of_domain/BallBrouwer.lean:39-63, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_euclidean_invariance_of_domain | open Set Metric | open hs_finite_disk_isotopy (ballRetract continuous_ballRetract ballRetract_of_norm_le) | variable {n : ℕ}
theorem ballToSimplex_mem {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ ≤ 1) :
    ballToSimplex v ∈ Brouwer.standardSimplex ℝ (Fin (n + 1)) := by
  have hd : 0 < 2 * ((n : ℝ) + 1) := by positivity
  have hcoord (i : Fin n) : |v i| ≤ 1 := by
    have hnorm : |v i| ≤ ‖v‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
    exact hnorm.trans hv
  have hsum : ∑ i, (v i + 1) / (2 * ((n : ℝ) + 1)) ≤ 1 := by
    rw [← Finset.sum_div, div_le_one hd]
    calc
      ∑ i, (v i + 1) ≤ ∑ _i : Fin n, (2 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have := (abs_le.mp (hcoord i)).2
        linarith
      _ ≤ 2 * ((n : ℝ) + 1) := by simp; linarith
  refine ⟨?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [ballToSimplex, Fin.cons_zero] using sub_nonneg.mpr hsum
    · simp only [ballToSimplex, Fin.cons_succ]
      apply div_nonneg _ hd.le
      have := (abs_le.mp (hcoord j)).1
      linarith
  · simp [ballToSimplex, Fin.sum_univ_succ]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_euclidean_invariance_of_domain.continuous_ballToSimplex, obligation o189, Submission/Obl/hs_euclidean_invariance_of_domain/BallBrouwer.lean:31-37, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_euclidean_invariance_of_domain | open Set Metric | open hs_finite_disk_isotopy (ballRetract continuous_ballRetract ballRetract_of_norm_le) | variable {n : ℕ}
theorem continuous_ballToSimplex : Continuous (ballToSimplex (n := n)) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [ballToSimplex, Fin.cons_zero]
    fun_prop
  · simp only [ballToSimplex, Fin.cons_succ]
    fun_prop

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_euclidean_invariance_of_domain.simplexCoords, obligation o189, Submission/Obl/hs_euclidean_invariance_of_domain/BallBrouwer.lean:27-29, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_euclidean_invariance_of_domain | open Set Metric | open hs_finite_disk_isotopy (ballRetract continuous_ballRetract ballRetract_of_norm_le) | variable {n : ℕ}
/-- Recover the Euclidean coordinates from the last `n` simplex coordinates. -/
noncomputable def simplexCoords (y : Fin (n + 1) → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => 2 * ((n : ℝ) + 1) * y i.succ - 1)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_euclidean_invariance_of_domain.continuous_simplexCoords, obligation o189, Submission/Obl/hs_euclidean_invariance_of_domain/BallBrouwer.lean:65-67, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_euclidean_invariance_of_domain | open Set Metric | open hs_finite_disk_isotopy (ballRetract continuous_ballRetract ballRetract_of_norm_le) | variable {n : ℕ}
theorem continuous_simplexCoords : Continuous (simplexCoords (n := n)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
  exact continuous_pi fun i => by fun_prop

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_finite_disk_isotopy.ballRetract, obligation o040, Submission/Obl/hs_finite_disk_isotopy/AlexanderTrick.lean:143-149, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from the tree's own code: session x0049's files
--     `Submission/Obl/hs_surface_homotopy_to_isotopy/AlexanderTrick.lean` and
--     `.../DiskPasting.lean` on branch `x0049` of o024 (commits 3c046a2 and 54d6d14).
--   where it stands there: namespace Submission.Obl.hs_finite_disk_isotopy | open ContinuousMap unitInterval Filter Topology | section Extension | variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Radial retraction of `E` onto its closed unit ball. -/
noncomputable def ballRetract (x : E) : Metric.closedBall (0 : E) 1 :=
  ⟨(max 1 ‖x‖)⁻¹ • x, by
    have hpos : (0 : ℝ) < max 1 ‖x‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv,
      Real.norm_of_nonneg hpos.le, inv_mul_le_iff₀ hpos, mul_one]
    exact le_max_right _ _⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_euclidean_invariance_of_domain.simplexToBall, obligation o189, Submission/Obl/hs_euclidean_invariance_of_domain/BallBrouwer.lean:75-78, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_euclidean_invariance_of_domain | open Set Metric | open hs_finite_disk_isotopy (ballRetract continuous_ballRetract ballRetract_of_norm_le) | variable {n : ℕ}
/-- Retraction from the affine simplex coordinates to the closed unit ball. -/
noncomputable def simplexToBall (y : Fin (n + 1) → ℝ) :
    closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ballRetract (simplexCoords y)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_finite_disk_isotopy.continuous_ballRetract, obligation o040, Submission/Obl/hs_finite_disk_isotopy/AlexanderTrick.lean:151-154, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from the tree's own code: session x0049's files
--     `Submission/Obl/hs_surface_homotopy_to_isotopy/AlexanderTrick.lean` and
--     `.../DiskPasting.lean` on branch `x0049` of o024 (commits 3c046a2 and 54d6d14).
--   where it stands there: namespace Submission.Obl.hs_finite_disk_isotopy | open ContinuousMap unitInterval Filter Topology | section Extension | variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem continuous_ballRetract : Continuous (ballRetract (E := E)) := by
  apply Continuous.subtype_mk
  exact ((continuous_const.max continuous_norm).inv₀
    (fun x => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne')).smul continuous_id

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_euclidean_invariance_of_domain.continuous_simplexToBall, obligation o189, Submission/Obl/hs_euclidean_invariance_of_domain/BallBrouwer.lean:80-81, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_euclidean_invariance_of_domain | open Set Metric | open hs_finite_disk_isotopy (ballRetract continuous_ballRetract ballRetract_of_norm_le) | variable {n : ℕ}
theorem continuous_simplexToBall : Continuous (simplexToBall (n := n)) :=
  continuous_ballRetract.comp continuous_simplexCoords

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_euclidean_invariance_of_domain.simplexCoords_ballToSimplex, obligation o189, Submission/Obl/hs_euclidean_invariance_of_domain/BallBrouwer.lean:69-73, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_euclidean_invariance_of_domain | open Set Metric | open hs_finite_disk_isotopy (ballRetract continuous_ballRetract ballRetract_of_norm_le) | variable {n : ℕ}
theorem simplexCoords_ballToSimplex (v : EuclideanSpace ℝ (Fin n)) :
    simplexCoords (ballToSimplex v) = v := by
  have hd : 2 * ((n : ℝ) + 1) ≠ 0 := by positivity
  ext i
  simp [simplexCoords, ballToSimplex, mul_div_cancel₀ _ hd]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_finite_disk_isotopy.ballRetract_of_norm_le, obligation o040, Submission/Obl/hs_finite_disk_isotopy/AlexanderTrick.lean:156-157, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from the tree's own code: session x0049's files
--     `Submission/Obl/hs_surface_homotopy_to_isotopy/AlexanderTrick.lean` and
--     `.../DiskPasting.lean` on branch `x0049` of o024 (commits 3c046a2 and 54d6d14).
--   where it stands there: namespace Submission.Obl.hs_finite_disk_isotopy | open ContinuousMap unitInterval Filter Topology | section Extension | variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem ballRetract_of_norm_le {x : E} (hx : ‖x‖ ≤ 1) : (ballRetract x : E) = x := by
  simp [ballRetract, max_eq_left hx]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_euclidean_invariance_of_domain.simplexToBall_ballToSimplex, obligation o189, Submission/Obl/hs_euclidean_invariance_of_domain/BallBrouwer.lean:83-88, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_euclidean_invariance_of_domain | open Set Metric | open hs_finite_disk_isotopy (ballRetract continuous_ballRetract ballRetract_of_norm_le) | variable {n : ℕ}
theorem simplexToBall_ballToSimplex (v : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    simplexToBall (ballToSimplex (v : EuclideanSpace ℝ (Fin n))) = v := by
  apply Subtype.ext
  change (ballRetract (simplexCoords (ballToSimplex (v : EuclideanSpace ℝ (Fin n)) )) :
    EuclideanSpace ℝ (Fin n)) = v
  rw [simplexCoords_ballToSimplex, ballRetract_of_norm_le (mem_closedBall_zero_iff.mp v.2)]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_euclidean_invariance_of_domain.exists_fixed_point_closedBall, obligation o189, Submission/Obl/hs_euclidean_invariance_of_domain/BallBrouwer.lean:90-108, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_euclidean_invariance_of_domain | open Set Metric | open hs_finite_disk_isotopy (ballRetract continuous_ballRetract ballRetract_of_norm_le) | variable {n : ℕ}
/-- Every continuous self-map of a finite-dimensional closed Euclidean ball has a fixed point. -/
theorem exists_fixed_point_closedBall (n : ℕ)
    (f : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) (hf : Continuous f) :
    ∃ x, f x = x := by
  let j : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
      Brouwer.standardSimplex ℝ (Fin (n + 1)) :=
    fun x => ⟨ballToSimplex x.1, ballToSimplex_mem (mem_closedBall_zero_iff.mp x.2)⟩
  have hj : Continuous j := (continuous_ballToSimplex.comp continuous_subtype_val).subtype_mk _
  let r : Brouwer.standardSimplex ℝ (Fin (n + 1)) →
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    fun y => simplexToBall y.1
  have hr : Continuous r := continuous_simplexToBall.comp continuous_subtype_val
  have hrj (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) : r (j x) = x :=
    simplexToBall_ballToSimplex x
  obtain ⟨y, hy⟩ := Brouwer (n := n.succPNat) (fun y => j (f (r y)))
    (hj.comp (hf.comp hr))
  refine ⟨r y, ?_⟩
  simpa only [hrj] using congrArg r hy

end Submission.Obl.Piccirillo__fillModelSolidTorusBoundary
