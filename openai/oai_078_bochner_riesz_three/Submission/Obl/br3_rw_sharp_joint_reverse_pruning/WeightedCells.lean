import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Simultaneous

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

open Finset
open scoped BigOperators

namespace Pruning

/-- Multiplying a retained cell mass by its original occupied-pencil count
charges at most one original pencil degree per supporting point. -/
theorem weighted_cell_mass_le_support {X Y B : Type*}
    [DecidableEq X] [DecidableEq Y] [DecidableEq B]
    {P : Finset X} {T G : X → Finset Y} {m : ℕ}
    (label : Y → B) (hP : P.Nonempty) (hm : 0 < m)
    (hcard : ∀ x ∈ P, (T x).card = m)
    (hreg : ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
      ((T x).filter (fun z => label z = label l)).card =
        ((T y).filter (fun z => label z = label l')).card)
    (hGT : ∀ x ∈ P, G x ⊆ T x) {x₀ : X} (hx₀ : x₀ ∈ P) (b : B) :
    (((T x₀).image label).card : ℝ) *
        (∑ x ∈ P, (((G x).filter (fun l => label l = b)).card : ℝ)) ≤
      ((tubeSupport P T label b).card : ℝ) * m := by
  classical
  obtain ⟨p, F, hp, hF, hmF, hcount, hpop, _⟩ :=
    exists_common_cell_data hP hm hcard hreg
  have hmass := retained_cell_mass_le label b hGT (M := (p : ℝ)) (by
    intro x hx
    exact_mod_cast (hpop b x hx).le)
  rw [hcount x₀ hx₀]
  calc
    (F : ℝ) * (∑ x ∈ P, (((G x).filter (fun l => label l = b)).card : ℝ)) ≤
        F * ((tubeSupport P T label b).card * p) :=
      mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg _)
    _ = ((tubeSupport P T label b).card : ℝ) * m := by
      rw [hmF, Nat.cast_mul]
      ring

end Pruning

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
