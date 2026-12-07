import Submission.Obl.Mazur__geometric_seven_torsion_card.TorsionSeven
theorem Submission.Mazur.geometric_seven_torsion_card :
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] [DecidableEq (AlgebraicClosure ℚ)],
    Nat.card {T : WeierstrassCurve.Affine.Point (E.baseChange (AlgebraicClosure ℚ)) // (7 : ℕ) • T = 0} = 49 := by
  intro E _ _
  let : (E.baseChange (AlgebraicClosure ℚ)).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    change IsUnit (E.map (algebraMap ℚ (AlgebraicClosure ℚ))).Δ
    rw [WeierstrassCurve.map_Δ]
    exact E.isUnit_Δ.map _
  exact Submission.Obl.Mazur__geometric_seven_torsion_card.Periodic.seven_torsion_card _
