import ChallengeDeps

namespace Submission.Helpers

open LeanEval.Combinatorics
open scoped Classical Finset

/-- The ordered incidence count underlying `unitDist`. -/
noncomputable def directedUnitDist
    (P : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  (P.offDiag.filter (fun pq => dist pq.1 pq.2 = 1)).card

/-- Forgetting the final division by two only enlarges the unit-distance count. -/
lemma unitDist_le_directedUnitDist
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    unitDist P ≤ directedUnitDist P := by
  unfold unitDist directedUnitDist
  exact Nat.div_le_self _ _

/-- The ordered count is the sum of the unit-circle incidences over all
centres in `P`. -/
lemma directedUnitDist_eq_sum
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    directedUnitDist P =
      ∑ c ∈ P, #(P.filter fun p => p ≠ c ∧ dist p c = 1) := by
  classical
  unfold directedUnitDist
  rw [← Finset.card_sigma]
  apply Finset.card_bij
      (fun pq _ => Sigma.mk pq.2 pq.1)
  · intro pq hpq
    simp only [Finset.mem_filter, Finset.mem_offDiag] at hpq
    simpa only [Finset.mem_sigma, Finset.mem_filter] using
      ⟨hpq.1.2.1, hpq.1.1, hpq.1.2.2, hpq.2⟩
  · intro a ha b hb hab
    rcases a with ⟨a₁, a₂⟩
    rcases b with ⟨b₁, b₂⟩
    simp only at hab
    obtain ⟨rfl, rfl⟩ := hab
    rfl
  · intro q hq
    rcases q with ⟨c, p⟩
    simp only [Finset.mem_sigma, Finset.mem_filter] at hq
    refine ⟨(p, c), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag]
    exact ⟨⟨hq.2.1, hq.1, hq.2.2.1⟩, hq.2.2.2⟩

/-- The definition of `unitDist` is bounded by the number of ordered pairs. -/
lemma unitDist_le_card_sq (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    unitDist P ≤ P.card * P.card := by
  unfold unitDist
  calc
    (P.offDiag.filter (fun pq => dist pq.1 pq.2 = 1)).card / 2
        ≤ P.offDiag.card / 2 :=
      Nat.div_le_div_right
        (Finset.card_le_card (Finset.filter_subset _ _))
    _ ≤ P.offDiag.card := Nat.div_le_self _ _
    _ ≤ P.card * P.card := by
      rw [Finset.offDiag_card]
      omega

/-- Two distinct planar points have at most two common points at prescribed
distance `1`. This is the circle-intersection input to the incidence argument. -/
lemma commonUnitNeighbors_card_le_two
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} (hc : c₁ ≠ c₂) :
    #(P.filter (fun p => dist p c₁ = 1 ∧ dist p c₂ = 1)) ≤ 2 := by
  by_contra h
  have hthree :
      2 < #(P.filter (fun p => dist p c₁ = 1 ∧ dist p c₂ = 1)) :=
    Nat.lt_of_not_ge h
  obtain ⟨p₁, hp₁, p₂, hp₂, p, hp, hp₁p₂, hp₁p, hp₂p⟩ :=
    Finset.two_lt_card.mp hthree
  simp only [Finset.mem_filter] at hp₁ hp₂ hp
  have hp_eq :=
    EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
      (P := EuclideanSpace ℝ (Fin 2)) (V := EuclideanSpace ℝ (Fin 2))
      (by simp) hc hp₁p₂ hp₁.2.1 hp₂.2.1 hp.2.1
        hp₁.2.2 hp₂.2.2 hp.2.2
  rcases hp_eq with rfl | rfl
  · exact hp₁p rfl
  · exact hp₂p rfl

end Submission.Helpers
