-- Adapted from this LOT tree, obligation o202, session x0838, commit 30efcdd305b0, Submission/Obl/hs304_closed_ball_costalk_vanishing/BallOrthants.lean.
import Submission.Obl.hs304_local_point_ball_models.NumericalBall.PolyhedralOpen

set_option autoImplicit false

namespace Submission.Obl.hs304_local_point_ball_models.NumericalBall

open CategoryTheory TopologicalSpace Opposite Topology Filter
open Submission.Lib.HS304SheafWitt

noncomputable section

/-- Every coordinate direction can be moved a positive amount at an interior point. -/
theorem exists_ball_coordinate_perturbation (n : ℕ) (z : (TestSpace.closedBall n).top)
    (hz : z.val ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (v : Fin n → ℝ) :
    ∃ (x : (TestSpace.closedBall n).top) (r : ℝ), 0 < r ∧
      ballCoordinates n x = ballCoordinates n z + r • v := by
  let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)
  let f : ℝ → EuclideanSpace ℝ (Fin n) := fun r => z.val + r • e.symm v
  have hf : Continuous f := by fun_prop
  have hmem : f ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∈ 𝓝 (0 : ℝ) := by
    apply (Metric.isOpen_ball.preimage hf).mem_nhds
    simpa [f] using hz
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  have hr : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  let x : (TestSpace.closedBall n).top := ⟨f (ε / 2), Metric.ball_subset_closedBall (hball hr)⟩
  refine ⟨x, ε / 2, half_pos hε, ?_⟩
  change e (z.val + (ε / 2) • e.symm v) = e z.val + (ε / 2) • v
  rw [map_add, map_smul, e.apply_symm_apply]

/-- An orthant with any finite set of prescribed positive and negative coordinates. -/
def ballOrthant (n : ℕ) (z : (TestSpace.closedBall n).top)
    (sPos sNeg : Finset (Fin n)) : Opens (TestSpace.closedBall n).top :=
  ⟨{x | (∀ i ∈ sPos, ballCoordinates n z i < ballCoordinates n x i) ∧
      (∀ i ∈ sNeg, ballCoordinates n x i < ballCoordinates n z i)}, by
    apply IsOpen.inter
    · have heq : (fun x : (TestSpace.closedBall n).top =>
          ∀ i ∈ sPos, ballCoordinates n z i < ballCoordinates n x i) =
        ⋂ i ∈ sPos, {x | ballCoordinates n z i < ballCoordinates n x i} := by
        ext x
        constructor
        · intro hx
          exact Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => hx i hi
        · intro hx i hi
          exact Set.mem_iInter.mp (Set.mem_iInter.mp hx i) hi
      rw [heq]
      exact isOpen_biInter_finset (s := sPos) fun i hi =>
          isOpen_lt (continuous_const (y := ballCoordinates n z i))
            ((continuous_apply i).comp (ballCoordinates_isEmbedding n).continuous)
    · have heq : (fun x : (TestSpace.closedBall n).top =>
          ∀ i ∈ sNeg, ballCoordinates n x i < ballCoordinates n z i) =
        ⋂ i ∈ sNeg, {x | ballCoordinates n x i < ballCoordinates n z i} := by
        ext x
        constructor
        · intro hx
          exact Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => hx i hi
        · intro hx i hi
          exact Set.mem_iInter.mp (Set.mem_iInter.mp hx i) hi
      rw [heq]
      exact isOpen_biInter_finset (s := sNeg) fun i hi =>
          isOpen_lt ((continuous_apply i).comp (ballCoordinates_isEmbedding n).continuous)
            (continuous_const (y := ballCoordinates n z i))⟩

/-- Orthants at an interior point are nonempty when the sign prescriptions are consistent. -/
theorem ballOrthant_nonempty (n : ℕ) (z : (TestSpace.closedBall n).top)
    (hz : z.val ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (sPos sNeg : Finset (Fin n)) (hdisj : Disjoint sPos sNeg) :
    (ballOrthant n z sPos sNeg : Set (TestSpace.closedBall n).top).Nonempty := by
  classical
  let v : Fin n → ℝ := fun i => if i ∈ sPos then 1 else if i ∈ sNeg then -1 else 0
  obtain ⟨x, r, hr, hx⟩ := exists_ball_coordinate_perturbation n z hz v
  refine ⟨x, ?_, ?_⟩
  · intro i hi
    have hxi := congrFun hx i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v, if_pos hi, mul_one] at hxi
    linarith
  · intro i hi
    have hnot : i ∉ sPos := fun hi' => Finset.disjoint_left.mp hdisj hi' hi
    have hxi := congrFun hx i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v, if_neg hnot, if_pos hi,
      mul_neg, mul_one] at hxi
    linarith

local instance orthantBallCompact (n : ℕ) : CompactSpace (TestSpace.closedBall n).top := by
  change CompactSpace ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  infer_instance

/-- Orthants of the closed ball have no positive constant-resolution cohomology. -/
theorem ballOrthant_openAcyclic (n : ℕ) (z : (TestSpace.closedBall n).top)
    (sPos sNeg : Finset (Fin n))
    (I : InjectiveResolution (realConstant (TestSpace.closedBall n).top))
    (p q : ℤ) (hpq : p + 1 = q) (hq : 1 ≤ q) :
    OpenAcyclic I.cochainComplex (ballOrthant n z sPos sNeg) p q := by
  let a : sPos ⊕ sNeg → (Fin n → ℝ) →L[ℝ] ℝ :=
    Sum.elim (fun i => -(ContinuousLinearMap.proj i.val))
      (fun i => ContinuousLinearMap.proj i.val)
  let b : sPos ⊕ sNeg → ℝ :=
    Sum.elim (fun i => -(ballCoordinates n z i.val)) (fun i => ballCoordinates n z i.val)
  apply finiteHalfspace_openAcyclic I (ballCoordinates n) (ballCoordinates_isEmbedding n)
    (ballCoordinates_convex n) a b (ballOrthant n z sPos sNeg) _ p q hpq hq
  intro x
  change ((∀ i ∈ sPos, ballCoordinates n z i < ballCoordinates n x i) ∧
    (∀ i ∈ sNeg, ballCoordinates n x i < ballCoordinates n z i)) ↔ _
  simp [a, b, Sum.forall, Subtype.forall, neg_lt_neg_iff]

/-- The same coordinate regions are preconnected. -/
theorem ballOrthant_isPreconnected (n : ℕ) (z : (TestSpace.closedBall n).top)
    (sPos sNeg : Finset (Fin n)) :
    IsPreconnected (ballOrthant n z sPos sNeg : Set (TestSpace.closedBall n).top) := by
  let a : sPos ⊕ sNeg → (Fin n → ℝ) →L[ℝ] ℝ :=
    Sum.elim (fun i => -(ContinuousLinearMap.proj i.val))
      (fun i => ContinuousLinearMap.proj i.val)
  let b : sPos ⊕ sNeg → ℝ :=
    Sum.elim (fun i => -(ballCoordinates n z i.val)) (fun i => ballCoordinates n z i.val)
  apply finiteHalfspace_isPreconnected (ballCoordinates n) (ballCoordinates_isEmbedding n)
    (ballCoordinates_convex n) a b
  intro x
  change ((∀ i ∈ sPos, ballCoordinates n z i < ballCoordinates n x i) ∧
    (∀ i ∈ sNeg, ballCoordinates n x i < ballCoordinates n z i)) ↔ _
  simp [a, b, Sum.forall, Subtype.forall, neg_lt_neg_iff]

theorem ballOrthant_empty (n : ℕ) (z : (TestSpace.closedBall n).top) :
    ballOrthant n z ∅ ∅ = ⊤ := by
  ext x
  change ((∀ i ∈ (∅ : Finset (Fin n)), ballCoordinates n z i < ballCoordinates n x i) ∧
    (∀ i ∈ (∅ : Finset (Fin n)), ballCoordinates n x i < ballCoordinates n z i)) ↔ True
  simp

theorem ballOrthant_inf (n : ℕ) (z : (TestSpace.closedBall n).top)
    (sPos sNeg tPos tNeg : Finset (Fin n)) :
    ballOrthant n z sPos sNeg ⊓ ballOrthant n z tPos tNeg =
      ballOrthant n z (sPos ∪ tPos) (sNeg ∪ tNeg) := by
  ext x
  change (((∀ i ∈ sPos, ballCoordinates n z i < ballCoordinates n x i) ∧
      (∀ i ∈ sNeg, ballCoordinates n x i < ballCoordinates n z i)) ∧
    ((∀ i ∈ tPos, ballCoordinates n z i < ballCoordinates n x i) ∧
      (∀ i ∈ tNeg, ballCoordinates n x i < ballCoordinates n z i))) ↔
    ((∀ i ∈ sPos ∪ tPos, ballCoordinates n z i < ballCoordinates n x i) ∧
      (∀ i ∈ sNeg ∪ tNeg, ballCoordinates n x i < ballCoordinates n z i))
  simp only [Finset.mem_union, or_imp, forall_and]
  tauto

end

end Submission.Obl.hs304_local_point_ball_models.NumericalBall
