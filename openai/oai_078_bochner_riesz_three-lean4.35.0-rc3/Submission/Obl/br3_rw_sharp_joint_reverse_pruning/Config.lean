/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/Config.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Witness

/- The common frozen-input wrapper is shared from the same obligation's
   session x0561, commit20b2382, Config.lean. -/

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

noncomputable def Cfg (ρ η s d : ℝ) (P : Finset Plane) (m : ℕ)
    (T : Plane → Finset Plane) : Prop :=
  P.Nonempty ∧ (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) ∧
  (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) ∧
  (∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
    ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ^(-η)*r^d*P.card) ∧
  0 < m ∧ (∀ x ∈ P, (T x).card=m ∧
    (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
    (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧
    (∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤
        ρ^(-η)*r^s*(T x).card) ∧
    (∀ l ∈ T x, |x 1-l 0*x 0-l 1| ≤ ρ))

/-- The supplied approximate incidence estimate, in the shared frozen-input
wrapper. The output loss is fixed before all input tolerances. -/
noncomputable def RWBound (s d b : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < D →
    ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      Cfg ρ η s d P m T → c * ρ ^ (-b + α) * m ≤ ((P.biUnion T).card : ℝ)

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
