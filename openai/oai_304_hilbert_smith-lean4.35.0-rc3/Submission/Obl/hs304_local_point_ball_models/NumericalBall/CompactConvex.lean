-- Adapted from this LOT tree, obligation o202, session x0838, commit 30efcdd305b0, Submission/Obl/hs304_closed_ball_costalk_vanishing/CompactConvex.lean.
import Submission.Obl.hs304_local_point_ball_models.NumericalBall.ResolutionFacts
import Submission.Obl.hs304_local_point_ball_models.NumericalBall.ConvexSlicing
import Submission.Obl.hs304_closed_ball_constant_positive_acyclic

set_option autoImplicit false

namespace Submission.Obl.hs304_local_point_ball_models.NumericalBall

open CategoryTheory TopologicalSpace Opposite Topology
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_compact_source_bounded

noncomputable section

/-- On a compact convex space the near-compact calculation is already global. -/
theorem compactConvex_openAcyclic {X : TopCat.{0}} [CompactSpace X]
    (I : InjectiveResolution (realConstant X)) {N : ℕ} (φ : X → (Fin N → ℝ))
    (hφ : IsEmbedding φ) (hconv : Convex ℝ (Set.range φ))
    (p q : ℤ) (hpq : p + 1 = q) (hq : 1 ≤ q) :
    OpenAcyclic I.cochainComplex ⊤ p q := by
  intro s hs
  obtain ⟨W, hW, hZW, a, ha⟩ :=
    nearAcyclic_of_convex (constantResolution_flasque I) (constantResolution_unit I)
      φ hφ (Z := Set.univ) isCompact_univ (by simpa only [Set.image_univ] using hconv)
      p q hpq hq ⊤ (Set.subset_univ _) s hs
  have htop : W = ⊤ := le_antisymm le_top (fun x _ => hZW (Set.mem_univ x))
  subst W
  exact ⟨a, by simpa only [res_self] using ha⟩

/-- The usual coordinates on the literal closed ball. -/
def ballCoordinates (n : ℕ) (x : (TestSpace.closedBall n).top) : Fin n → ℝ :=
  EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n) x.val

theorem ballCoordinates_isEmbedding (n : ℕ) : IsEmbedding (ballCoordinates n) :=
  Submission.Obl.hs304_closed_ball_constant_positive_acyclic.ballCoordinates_isEmbedding n

theorem ballCoordinates_convex (n : ℕ) : Convex ℝ (Set.range (ballCoordinates n)) := by
  change Convex ℝ (Set.range
    (Submission.Obl.hs304_closed_ball_constant_positive_acyclic.ballCoordinates n))
  simpa only [Set.image_univ] using
    Submission.Obl.hs304_closed_ball_constant_positive_acyclic.ballCoordinates_image_univ_convex n

local instance compactConvexBallCompact (n : ℕ) : CompactSpace (TestSpace.closedBall n).top := by
  change CompactSpace ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  infer_instance

/-- Every positive-degree global cocycle of the constant ball resolution has a primitive. -/
theorem ballResolution_global_primitive (n : ℕ)
    (I : InjectiveResolution (realConstant (TestSpace.closedBall n).top))
    (q : ℤ) (hq : 0 < q) :
    ∀ s : (I.cochainComplex.X q).obj.obj (op ⊤),
      (I.cochainComplex.d q (q + 1)).hom.app (op ⊤) s = 0 →
      ∃ u : (I.cochainComplex.X (q - 1)).obj.obj (op ⊤),
        (I.cochainComplex.d (q - 1) q).hom.app (op ⊤) u = s := by
  exact Submission.Obl.hs304_closed_ball_constant_positive_acyclic.closed_ball_global_primitives
    n I (Submission.Obl.hs304_closed_ball_constant_positive_acyclic.resolution_zeroCocyclesNearConnected
      (TestSpace.closedBall n).top I) q hq

end

end Submission.Obl.hs304_local_point_ball_models.NumericalBall
