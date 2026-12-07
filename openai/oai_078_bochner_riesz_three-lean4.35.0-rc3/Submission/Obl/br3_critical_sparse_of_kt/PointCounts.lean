import Submission.Lib.BR3Incidence

-- From this LOT tree, o098, session x0392, b4949ba.
-- Scalar closure for x0355's minimal-content-cover route.
namespace Submission.Obl.br3_critical_sparse_of_kt

open Submission.Lib.BR3Incidence

/-- Convert normalized point counts to absolute counts at any coarser scale. -/
theorem normalized_point_counts {ρ r d η : ℝ} {P : Finset Plane}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hρr : ρ ≤ r) (hd : 0 ≤ d) (hη : 0 ≤ η)
    (hP : Nonconcentrated ρ d (ρ ^ (-η)) P) :
    ∀ z R, r ≤ R → ((P.filter (fun x => dist x z ≤ R)).card : ℝ) ≤
      (ρ ^ (-η) * (P.card : ℝ) * r ^ d) * (R / r) ^ d := by
  classical
  have hr : 0 < r := hρ.trans_le hρr
  have hC : 1 ≤ ρ ^ (-η) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (by linarith)
  intro z R hR
  have hR0 : 0 < R := hr.trans_le hR
  have hh := hP.count_le hC hd z R (hρr.trans hR)
  calc
    _ ≤ ρ ^ (-η) * R ^ d * (P.card : ℝ) := hh
    _ = _ := by
      rw [Real.div_rpow hR0.le hr.le]
      field_simp

/-- A nonempty normalized population has absolute constant at least one. -/
theorem normalized_point_constant_one {ρ r d η : ℝ} {P : Finset Plane}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hρr : ρ ≤ r) (hd : 0 ≤ d)
    (hP : Nonconcentrated ρ d (ρ ^ (-η)) P) (hPne : P.Nonempty) :
    1 ≤ ρ ^ (-η) * (P.card : ℝ) * r ^ d := by
  have hone := hP.one_le hρ.le hρ1 hPne
  have hpow : ρ ^ d ≤ r ^ d := Real.rpow_le_rpow hρ.le hρr hd
  calc
    _ ≤ ρ ^ (-η) * ρ ^ d * (P.card : ℝ) := hone
    _ ≤ ρ ^ (-η) * r ^ d * (P.card : ℝ) := by gcongr
    _ = _ := by ring

end Submission.Obl.br3_critical_sparse_of_kt
