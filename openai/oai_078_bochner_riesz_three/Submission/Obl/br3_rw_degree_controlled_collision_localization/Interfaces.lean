import Submission.Lib.BR3TwoSided

set_option autoImplicit false

namespace Submission.Obl.br3_rw_degree_controlled_collision_localization

open scoped BigOperators

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev ExactConfiguration := Submission.Lib.BR3TwoSided.Configuration
abbrev LowerPopulation := Submission.Lib.BR3TwoSided.Lower
noncomputable abbrev slopeTag := Submission.Lib.BR3TwoSided.slopeTag
noncomputable abbrev incidenceAtom := @Submission.Lib.BR3TwoSided.incidenceLaw

noncomputable def pointTag (a : ℝ) (x : Plane) : Fin 2 → ℤ := fun j => ⌊x j / a⌋

noncomputable def incidenceCollision {X Y K : Type*} [DecidableEq Y] [DecidableEq K]
    (P : Finset X) (m : ℕ) (T : X → Finset Y) (tag : Y → K) : ℝ :=
  ∑ k ∈ (P.biUnion T).image tag, (incidenceAtom P m T tag k) ^ 2

noncomputable def spatialCollision (h a : ℝ) (P : Finset Plane) (m : ℕ)
    (T : Plane → Finset Plane) : ℝ := by
  classical
  exact ∑ i ∈ P.image (pointTag a),
    (((P.filter (fun x => pointTag a x = i)).card : ℝ) / P.card) *
      incidenceCollision (P.filter (fun x => pointTag a x = i)) m T (slopeTag h)

def SourceFamily (s d t : ℝ) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 2 ∧
    ∀ e η D : ℝ, 0 < e → 0 < η → 0 < D →
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < D ∧ ρ < 1 ∧ ∃ P m T,
      ExactConfiguration ρ η s d P m T ∧ LowerPopulation ρ η d P ∧
      (∀ x ∈ P, LowerPopulation ρ η s (T x)) ∧
      ((P.biUnion T).card : ℝ) < ρ ^ (-(t + e)) * m ∧
      ∃ b : ℝ, β ≤ b ∧ b ≤ 1 / 2 ∧
        ρ ^ (b * (s + ζ)) ≤ spatialCollision (ρ ^ b) (ρ ^ (1 - b)) P m T ∧
        ∀ j : Fin 2 → ℤ,
          (((P.filter (fun x => ∃ l ∈ T x, pointTag (ρ ^ (1-b)) l = j)).image
            (pointTag (ρ ^ (1-b)))).card : ℝ) ≤
              ρ ^ (-e) * (ρ ^ (1-b)) ^ (t-d)

abbrev TargetFamily := Submission.Lib.BR3TwoSided.CollisionFamily

end Submission.Obl.br3_rw_degree_controlled_collision_localization
