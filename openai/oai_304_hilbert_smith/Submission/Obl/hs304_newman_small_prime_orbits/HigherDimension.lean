import Submission.Obl.hs304_newman_small_prime_orbits.Metric

open Set Function Topology Metric

namespace Submission.Obl.hs304_newman_small_prime_orbits

/-- The quantitative degree argument supplies a fixed open ball in every dimension at least
two. We choose the uniform displacement bound `1 / 16`. -/
theorem small_prime_orbits_ge_two (n : ℕ) (hn : 2 ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (A : Set (EuclideanSpace ℝ (Fin n))), IsOpen A →
        closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ A →
        ∀ (g : A ≃ₜ A) (q : ℕ), Nat.Prime q → (g : A → A)^[q] = id →
          (∀ x : A, (x : EuclideanSpace ℝ (Fin n)) ∈ closedBall 0 1 →
            ∀ i : ℕ, dist (((g : A → A)^[i] x : A) : EuclideanSpace ℝ (Fin n)) x < ε) →
          ∃ U : Set A, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, g x = x := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
  refine ⟨1 / 16, by norm_num, ?_⟩
  intro A hA hball g q hq hperiod hdisp
  have hfix := local_metric_newman (cyclicDvdStatement k) hA g hq hperiod 0
    (R := 1) (ε := 1 / 16) (by norm_num) (by norm_num) hball
    (fun x hx i => hdisp x (le_of_lt hx) i)
  refine ⟨(Subtype.val : A → _) ⁻¹' ball 0 (1 / 4),
    isOpen_ball.preimage continuous_subtype_val, ?_, ?_⟩
  · refine ⟨⟨0, hball (by simp)⟩, ?_⟩
    simp
  · intro x hx
    apply hfix x
    change dist (x : EuclideanSpace ℝ (Fin (k + 2))) 0 < 1 / 4 at hx
    linarith

end Submission.Obl.hs304_newman_small_prime_orbits
