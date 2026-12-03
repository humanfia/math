-- Adapted from this LOT tree, obligation o202, session x0838, commit 30efcdd305b0, Submission/Obl/hs304_closed_ball_costalk_vanishing/BoundaryAcyclic.lean.
import Submission.Obl.hs304_local_point_ball_models.NumericalBall.PolyhedralOpen
import Submission.Obl.hs304_local_point_ball_models.NumericalBall.BoundaryGeometry
import Submission.Obl.hs304_local_point_ball_models.NumericalBall.SectionLocalization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_point_ball_models.NumericalBall

open CategoryTheory TopologicalSpace Opposite Topology
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_compact_source_bounded
open scoped RealInnerProductSpace

noncomputable section

local instance boundaryAcyclicBallCompact (n : ℕ) : CompactSpace (TestSpace.closedBall n).top := by
  change CompactSpace ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  infer_instance

local instance boundaryAcyclicBallT2 (n : ℕ) : T2Space (TestSpace.closedBall n).top := by
  change T2Space ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  infer_instance

/-- A boundary puncture is the strict side of its supporting hyperplane. -/
theorem boundary_puncture_inner_lt (n : ℕ) (z : (TestSpace.closedBall n).top)
    (hz : z.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (x : (TestSpace.closedBall n).top) :
    x ∈ puncturedOpen (TestSpace.closedBall n).top z ↔ ⟪z.val, x.val⟫ < 1 := by
  have hzn : ‖z.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
  have hxn : ‖x.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using x.property
  change x ≠ z ↔ _
  constructor
  · intro hx
    have hdiff : z.val - x.val ≠ 0 := by
      intro h
      exact hx (Subtype.ext (sub_eq_zero.mp h).symm)
    have hpos := sq_pos_of_pos (norm_pos_iff.mpr hdiff)
    have hsq := norm_sub_sq_real z.val x.val
    have hxsq : ‖x.val‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x.val]
    rw [hzn] at hsq
    nlinarith
  · intro h hx
    subst x
    rw [real_inner_self_eq_norm_sq, hzn] at h
    norm_num at h

/-- Positive-degree punctured-ball cocycles at a boundary point have primitives. -/
theorem boundary_puncture_openAcyclic (n : ℕ) (z : (TestSpace.closedBall n).top)
    (hz : z.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (I : InjectiveResolution (realConstant (TestSpace.closedBall n).top))
    (p q : ℤ) (hpq : p + 1 = q) (hq : 1 ≤ q) :
    OpenAcyclic I.cochainComplex (puncturedOpen (TestSpace.closedBall n).top z) p q := by
  let a : Unit → (Fin n → ℝ) →L[ℝ] ℝ := fun _ =>
    (innerSL ℝ z.val).comp
      (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)).symm.toContinuousLinearMap
  apply finiteHalfspace_openAcyclic I (ballCoordinates n) (ballCoordinates_isEmbedding n)
    (ballCoordinates_convex n) a (fun _ => 1)
    (puncturedOpen (TestSpace.closedBall n).top z) _ p q hpq hq
  intro x
  rw [boundary_puncture_inner_lt n z hz x]
  simp [a, ballCoordinates]

/-- Supported primitives exist in every positive degree at a boundary point. -/
theorem boundaryResolution_supported_primitive (n : ℕ) (z : (TestSpace.closedBall n).top)
    (hz : z.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (I : InjectiveResolution (realConstant (TestSpace.closedBall n).top))
    (t : ℤ) (ht : 0 < t) :
    ∀ s : (I.cochainComplex.X t).obj.obj (op ⊤),
      (I.cochainComplex.d t (t + 1)).hom.app (op ⊤) s = 0 →
      (I.cochainComplex.X t).obj.map
        (homOfLE (le_top : puncturedOpen (TestSpace.closedBall n).top z ≤ ⊤)).op s = 0 →
      ∃ u : (I.cochainComplex.X (t - 1)).obj.obj (op ⊤),
        (I.cochainComplex.d (t - 1) t).hom.app (op ⊤) u = s ∧
        (I.cochainComplex.X (t - 1)).obj.map
          (homOfLE (le_top : puncturedOpen (TestSpace.closedBall n).top z ≤ ⊤)).op u = 0 := by
  apply supported_sections_exact_of_global_and_puncture (TestSpace.closedBall n).top z
    I.cochainComplex t ((constantResolution_flasque I).flasque (t - 2))
    (ballResolution_global_primitive n I t ht)
  intro a ha
  by_cases ht1 : t = 1
  · subst t
    change (I.cochainComplex.X 0).obj.obj
      (op (puncturedOpen (TestSpace.closedBall n).top z)) at a
    change (I.cochainComplex.d 0 1).hom.app
      (op (puncturedOpen (TestSpace.closedBall n).top z)) a = 0 at ha
    change ∃ b : (I.cochainComplex.X 0).obj.obj (op ⊤),
      (I.cochainComplex.d 0 1).hom.app (op ⊤) b = 0 ∧
      ∃ v : (I.cochainComplex.X (-1)).obj.obj
          (op (puncturedOpen (TestSpace.closedBall n).top z)),
        (I.cochainComplex.d (-1) 0).hom.app
            (op (puncturedOpen (TestSpace.closedBall n).top z)) v =
          a - (I.cochainComplex.X 0).obj.map
            (homOfLE (le_top : puncturedOpen (TestSpace.closedBall n).top z ≤ ⊤)).op b
    have hconn : IsPreconnected (puncturedOpen (TestSpace.closedBall n).top z :
        Set (TestSpace.closedBall n).top) := by
      letI := boundary_puncture_contractible n z hz
      exact isPreconnected_iff_preconnectedSpace.mpr inferInstance
    obtain ⟨r, hr⟩ := constant_of_isPreconnected (constantResolution_unit I) hconn a
      (isCocycle_of_d_succ ha)
    refine ⟨r • resolutionUnit I, ?_, 0, ?_⟩
    · exact (isCocycle_smul r (constantResolution_unit I).cocycle) 1
    · rw [map_zero, res_smul, hr, sub_self]
  · have hq : 1 ≤ t - 1 := by omega
    have hac : IsCocycle I.cochainComplex a := by
      apply isCocycle_of_d_succ
      rw [show t - 1 + 1 = t by omega]
      exact ha
    obtain ⟨v, hv⟩ := boundary_puncture_openAcyclic n z hz I (t - 2) (t - 1)
      (by ring) hq a hac
    refine ⟨0, map_zero _, v, ?_⟩
    simpa only [map_zero, sub_zero] using hv

end

end Submission.Obl.hs304_local_point_ball_models.NumericalBall
