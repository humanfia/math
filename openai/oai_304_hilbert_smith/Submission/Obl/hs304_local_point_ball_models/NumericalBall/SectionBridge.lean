-- Adapted from this LOT tree, obligation o202, session x0838, commit 30efcdd305b0, Submission/Obl/hs304_closed_ball_costalk_vanishing/SectionBridge.lean.
import Submission.Obl.hs304_local_point_ball_models.NumericalBall.PositiveReduction
import Submission.Obl.hs304_local_point_ball_models.NumericalBall.SupportedExt

set_option autoImplicit false

namespace Submission.Obl.hs304_local_point_ball_models.NumericalBall

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt

local instance sectionBridgeBallT2 (n : ℕ) : T2Space (TestSpace.closedBall n).top := by
  change T2Space ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  infer_instance

/-- The positive-dimensional supported-section calculation implies the entire frozen theorem,
including zero dimension and every nonpositive cohomological degree. -/
theorem closed_ball_costalk_of_resolution_primitives
    (H : ∀ (n : ℕ) (z : (TestSpace.closedBall n).top) (t : ℤ),
      0 < n → 0 < t →
      (t ≠ (n : ℤ) ∨ z.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) →
      ∀ (I : InjectiveResolution (realConstant (TestSpace.closedBall n).top))
        (s : (I.cochainComplex.X t).obj.obj (op ⊤)),
        (I.cochainComplex.d t (t + 1)).hom.app (op ⊤) s = 0 →
        (I.cochainComplex.X t).obj.map
          (homOfLE (le_top : puncturedOpen (TestSpace.closedBall n).top z ≤ ⊤)).op s = 0 →
        ∃ u : (I.cochainComplex.X (t - 1)).obj.obj (op ⊤),
          (I.cochainComplex.d (t - 1) t).hom.app (op ⊤) u = s ∧
          (I.cochainComplex.X (t - 1)).obj.map
            (homOfLE (le_top : puncturedOpen (TestSpace.closedBall n).top z ≤ ⊤)).op u = 0) :
    ∀ (n : ℕ) (z : (TestSpace.closedBall n).top) (t : ℤ),
      (t ≠ (n : ℤ) ∨ z.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) →
      Subsingleton ((derivedPush
        (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
          (realConstantComplex TestSpace.point.top) ⟶
        (realConstantComplex (TestSpace.closedBall n).top)⟦t⟧) := by
  apply closed_ball_costalk_of_positive
  intro n z t hn ht h
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (le_of_lt ht)
  subst t
  exact point_costalk_of_supported_exact (TestSpace.closedBall n).top z
    (injectiveResolution (realConstant (TestSpace.closedBall n).top)) k
    (H n z k hn ht h _)

end Submission.Obl.hs304_local_point_ball_models.NumericalBall
