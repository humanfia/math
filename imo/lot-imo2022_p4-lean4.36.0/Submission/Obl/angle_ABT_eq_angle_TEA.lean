import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.angle_ABT_eq_angle_TEA`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.angle_ABT_eq_angle_TEA`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/angle_ABT_eq_angle_TEA/`
belong to this obligation.
-/

namespace Submission.Obl.angle_ABT_eq_angle_TEA

/-- If `B` and `E` lie strictly on opposite sides of the line `AT`, then the oriented angles
`∡ABT` and `∡TEA` have the same sign.  Indeed, `AffineSubspace.SOppSide.oangle_sign_eq_neg`
with the two points `A`, `T` on the line gives `sign ∡AET = - sign ∡ABT`, and
`∡TEA = -∡AET` reverses the sign again. -/
lemma sign_oangle_eq_of_sOppSide {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)]
    [Module.Oriented ℝ V (Fin 2)] {A B E T : Pt}
    (h : (line[ℝ, A, T]).SOppSide B E) :
    (EuclideanGeometry.oangle A B T).sign = (EuclideanGeometry.oangle T E A).sign := by
  have hA : A ∈ line[ℝ, A, T] := left_mem_affineSpan_pair ℝ A T
  have hT : T ∈ line[ℝ, A, T] := right_mem_affineSpan_pair ℝ A T
  have h1 : (EuclideanGeometry.oangle A E T).sign
      = -(EuclideanGeometry.oangle A B T).sign :=
    AffineSubspace.SOppSide.oangle_sign_eq_neg hA hT h
  have h2 : (EuclideanGeometry.oangle T E A).sign
      = (EuclideanGeometry.oangle A B T).sign := by
    rw [EuclideanGeometry.oangle_rev, Real.Angle.sign_neg, h1, neg_neg]
  exact h2.symm

/-- Under the hypotheses of `sigma_power`, the oriented angles `∡ABT` and `∡TEA` agree: the
strict separation of `B` and `E` by the line `AT` makes the two oriented angles have the same
sign (`sign_oangle_eq_of_sOppSide`), so the undirected hypothesis `∠ABT = ∠TEA` upgrades to an
equality of oriented angles in `Real.Angle`. -/
theorem oangle_eq_of_angle_eq_of_sOppSide {V Pt : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt]
    [Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)] {A B E T : Pt}
    (h : (line[ℝ, A, T]).SOppSide B E)
    (hangle : EuclideanGeometry.angle A B T = EuclideanGeometry.angle T E A) :
    EuclideanGeometry.oangle A B T = EuclideanGeometry.oangle T E A :=
  EuclideanGeometry.oangle_eq_of_angle_eq_of_sign_eq hangle
    (sign_oangle_eq_of_sOppSide h)

end Submission.Obl.angle_ABT_eq_angle_TEA

theorem Submission.angle_ABT_eq_angle_TEA : ∀ {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)] {A B C D E T Q S : Pt}, ((line[ℝ, A, B]).SSameSide C D ∧ (line[ℝ, A, B]).SSameSide D E) → ((line[ℝ, B, C]).SSameSide D E ∧ (line[ℝ, B, C]).SSameSide E A) → ((line[ℝ, C, D]).SSameSide E A ∧ (line[ℝ, C, D]).SSameSide A B) → ((line[ℝ, D, E]).SSameSide A B ∧ (line[ℝ, D, E]).SSameSide B C) → ((line[ℝ, E, A]).SSameSide B C ∧ (line[ℝ, E, A]).SSameSide C D) → dist B C = dist D E → ((line[ℝ, A, B]).SSameSide T C ∧ (line[ℝ, B, C]).SSameSide T D ∧ (line[ℝ, C, D]).SSameSide T E ∧ (line[ℝ, D, E]).SSameSide T A ∧ (line[ℝ, E, A]).SSameSide T B) → dist T B = dist T D → dist T C = dist T E → (EuclideanGeometry.angle B T C = EuclideanGeometry.angle D T E ∧ EuclideanGeometry.angle T B C = EuclideanGeometry.angle T D E ∧ EuclideanGeometry.angle T C B = EuclideanGeometry.angle T E D) → EuclideanGeometry.angle A B T = EuclideanGeometry.angle T E A → Q ∈ line[ℝ, A, B] → Q ∈ line[ℝ, C, T] → S ∈ line[ℝ, A, E] → S ∈ line[ℝ, D, T] → (line[ℝ, A, T]).SOppSide B E → (line[ℝ, C, T]).SOppSide B D → (line[ℝ, D, T]).SOppSide C E → EuclideanGeometry.oangle A B T = EuclideanGeometry.oangle T E A := by
  intro V Pt _ _ _ _ _ _ A B C D E T Q S h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  exact Submission.Obl.angle_ABT_eq_angle_TEA.oangle_eq_of_angle_eq_of_sOppSide h16 h11
