-- Adapted from this LOT tree, obligation o202, session x0838, commit 30efcdd305b0, Submission/Obl/hs304_closed_ball_costalk_vanishing/BallSupportGeometry.lean.
import Submission.Obl.hs304_local_point_ball_models.NumericalBall.BallOrthants
import Submission.Obl.hs304_local_point_ball_models.NumericalBall.SupportInduction
import Submission.Obl.hs304_local_point_ball_models.NumericalBall.PointSections

set_option autoImplicit false

namespace Submission.Obl.hs304_local_point_ball_models.NumericalBall

open CategoryTheory TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open SupportCalc

noncomputable section

def ballPositive (n : ℕ) (z : (TestSpace.closedBall n).top) (j : ℕ) :
    Opens (TestSpace.closedBall n).top :=
  if hj : j < n then ballOrthant n z {⟨j, hj⟩} ∅ else ⊥

def ballNegative (n : ℕ) (z : (TestSpace.closedBall n).top) (j : ℕ) :
    Opens (TestSpace.closedBall n).top :=
  if hj : j < n then ballOrthant n z ∅ {⟨j, hj⟩} else ⊥

theorem mem_ballPositive (n : ℕ) (z : (TestSpace.closedBall n).top) (j : ℕ)
    (hj : j < n) (x : (TestSpace.closedBall n).top) :
    x ∈ ballPositive n z j ↔ ballCoordinates n z ⟨j, hj⟩ < ballCoordinates n x ⟨j, hj⟩ := by
  rw [ballPositive, dif_pos hj]
  change ((∀ i ∈ ({⟨j, hj⟩} : Finset (Fin n)), ballCoordinates n z i < ballCoordinates n x i) ∧
    (∀ i ∈ (∅ : Finset (Fin n)), ballCoordinates n x i < ballCoordinates n z i)) ↔ _
  simp

theorem mem_ballNegative (n : ℕ) (z : (TestSpace.closedBall n).top) (j : ℕ)
    (hj : j < n) (x : (TestSpace.closedBall n).top) :
    x ∈ ballNegative n z j ↔ ballCoordinates n x ⟨j, hj⟩ < ballCoordinates n z ⟨j, hj⟩ := by
  rw [ballNegative, dif_pos hj]
  change ((∀ i ∈ (∅ : Finset (Fin n)), ballCoordinates n z i < ballCoordinates n x i) ∧
    (∀ i ∈ ({⟨j, hj⟩} : Finset (Fin n)), ballCoordinates n x i < ballCoordinates n z i)) ↔ _
  simp

theorem ball_halves_disjoint (n : ℕ) (z : (TestSpace.closedBall n).top) (j : ℕ) :
    ballPositive n z j ⊓ ballNegative n z j = ⊥ := by
  by_cases hj : j < n
  · apply le_antisymm _ bot_le
    intro x hx
    have hp := (mem_ballPositive n z j hj x).mp hx.1
    have hn := (mem_ballNegative n z j hj x).mp hx.2
    exact (lt_asymm hp hn).elim
  · simp [ballPositive, ballNegative, hj]

/-- At stage `j`, only the coordinates from `j` onward may have sign constraints. -/
def BallAdmissible (n : ℕ) (z : (TestSpace.closedBall n).top) (j : ℕ)
    (V : Opens (TestSpace.closedBall n).top) : Prop :=
  j ≤ n ∧ ∃ sPos sNeg : Finset (Fin n), Disjoint sPos sNeg ∧
    (∀ i ∈ sPos, j ≤ i.val) ∧ (∀ i ∈ sNeg, j ≤ i.val) ∧ V = ballOrthant n z sPos sNeg

theorem ballAdmissible_mono (n : ℕ) (z : (TestSpace.closedBall n).top) (j : ℕ)
    (V : Opens (TestSpace.closedBall n).top) (hV : BallAdmissible n z (j + 1) V) :
    BallAdmissible n z j V := by
  obtain ⟨hj, sPos, sNeg, hd, hp, hn, hV⟩ := hV
  exact ⟨by omega, sPos, sNeg, hd, fun i hi => by have := hp i hi; omega,
    fun i hi => by have := hn i hi; omega, hV⟩

theorem ballAdmissible_halves (n : ℕ) (z : (TestSpace.closedBall n).top) (j : ℕ)
    (V : Opens (TestSpace.closedBall n).top) (hV : BallAdmissible n z (j + 1) V) :
    BallAdmissible n z j (V ⊓ ballNegative n z j) ∧
      BallAdmissible n z j (V ⊓ ballPositive n z j) := by
  classical
  obtain ⟨hj, sPos, sNeg, hd, hp, hn, rfl⟩ := hV
  have hjn : j < n := by omega
  let i : Fin n := ⟨j, hjn⟩
  have hiP : i ∉ sPos := by
    intro hi
    have := hp i hi
    dsimp [i] at this
    omega
  have hiN : i ∉ sNeg := by
    intro hi
    have := hn i hi
    dsimp [i] at this
    omega
  constructor
  · refine ⟨by omega, sPos, insert i sNeg, Finset.disjoint_insert_right.mpr ⟨hiP, hd⟩,
      (fun k hk => by have := hp k hk; omega), ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact le_rfl
      · have := hn k hk
        omega
    · simp only [ballNegative, dif_pos hjn, ballOrthant_inf, Finset.union_empty,
        Finset.union_singleton]
      rfl
  · refine ⟨by omega, insert i sPos, sNeg, Finset.disjoint_insert_left.mpr ⟨hiN, hd⟩,
      ?_, (fun k hk => by have := hn k hk; omega), ?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact le_rfl
      · have := hp k hk
        omega
    · simp only [ballPositive, dif_pos hjn, ballOrthant_inf, Finset.union_empty,
        Finset.union_singleton]
      rfl

theorem ballAdmissible_top (n : ℕ) (z : (TestSpace.closedBall n).top) :
    BallAdmissible n z n ⊤ := by
  refine ⟨le_rfl, ∅, ∅, Finset.disjoint_empty_left ∅, by simp, by simp, ?_⟩
  exact (ballOrthant_empty n z).symm

theorem ballAdmissible_isPreconnected (n : ℕ) (z : (TestSpace.closedBall n).top)
    (j : ℕ) (V : Opens (TestSpace.closedBall n).top) (hV : BallAdmissible n z j V) :
    IsPreconnected (V : Set (TestSpace.closedBall n).top) := by
  obtain ⟨hj, sPos, sNeg, hd, hp, hn, rfl⟩ := hV
  exact ballOrthant_isPreconnected n z sPos sNeg

theorem ballAdmissible_nonempty (n : ℕ) (z : (TestSpace.closedBall n).top)
    (hz : z.val ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (j : ℕ) (V : Opens (TestSpace.closedBall n).top) (hV : BallAdmissible n z j V) :
    (V : Set (TestSpace.closedBall n).top).Nonempty := by
  obtain ⟨hj, sPos, sNeg, hd, hp, hn, rfl⟩ := hV
  exact ballOrthant_nonempty n z hz sPos sNeg hd

theorem mem_ball_coordOpens (n : ℕ) (z : (TestSpace.closedBall n).top)
    (j : ℕ) (hj : j ≤ n) (x : (TestSpace.closedBall n).top) :
    x ∈ coordOpens (ballPositive n z) (ballNegative n z) j ↔
      ∃ i : Fin n, i.val < j ∧ ballCoordinates n x i ≠ ballCoordinates n z i := by
  induction j with
  | zero =>
    change False ↔ _
    simp
  | succ j ih =>
    have hjn : j < n := by omega
    change (x ∈ coordOpens (ballPositive n z) (ballNegative n z) j ∨
      x ∈ ballPositive n z j ∨ x ∈ ballNegative n z j) ↔ _
    rw [ih (by omega), mem_ballPositive n z j hjn x, mem_ballNegative n z j hjn x]
    constructor
    · rintro (⟨i, hi, hn⟩ | hp | hn)
      · exact ⟨i, by omega, hn⟩
      · exact ⟨⟨j, hjn⟩, by simp, ne_of_gt hp⟩
      · exact ⟨⟨j, hjn⟩, by simp, ne_of_lt hn⟩
    · rintro ⟨i, hi, hn⟩
      by_cases hij : i.val < j
      · exact Or.inl ⟨i, hij, hn⟩
      · have hieq : i = ⟨j, hjn⟩ := Fin.ext (show i.val = j from by omega)
        subst i
        exact Or.inr (lt_or_gt_of_ne hn).symm

local instance ballSupportGeometryT2 (n : ℕ) : T2Space (TestSpace.closedBall n).top := by
  change T2Space ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  infer_instance

theorem ball_coordOpens_top (n : ℕ) (z : (TestSpace.closedBall n).top) :
    coordOpens (ballPositive n z) (ballNegative n z) n =
      puncturedOpen (TestSpace.closedBall n).top z := by
  classical
  ext x
  change (x ∈ coordOpens (ballPositive n z) (ballNegative n z) n) ↔
    x ∈ puncturedOpen (TestSpace.closedBall n).top z
  rw [mem_ball_coordOpens n z n le_rfl x]
  change (∃ i : Fin n, i.val < n ∧ ballCoordinates n x i ≠ ballCoordinates n z i) ↔ x ≠ z
  constructor
  · rintro ⟨i, hi, hne⟩ rfl
    exact hne rfl
  · intro hx
    by_contra h
    apply hx
    apply (ballCoordinates_isEmbedding n).injective
    funext i
    by_contra hi
    exact h ⟨i, i.isLt, hi⟩

end

end Submission.Obl.hs304_local_point_ball_models.NumericalBall
