import Submission.Obl.FixedPriceModels.Paths

/-! Union bound over first-repeat paths, including a uniform initial vertex. -/

namespace Submission.Obl.FixedPriceModels

open scoped BigOperators

lemma probability_exists_fintype_le {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (p : ι → Ω → Prop) :
    probability (fun ω => ∃ i, p i ω) ≤ ∑ i, probability (p i) := by
  simpa only [Finset.mem_univ, true_and] using probability_exists_le Finset.univ p

def closedVertices {V : Type*} {m : ℕ} (v : Fin (m + 1) → V) (j : Fin (m + 1)) :
    Fin (m + 2) → V := Fin.lastCases (v j) v

def firstRepeatEvent {ι : Type*} {n m : ℕ} (q : Fin (m + 1) → ι × Bool)
    (v : Fin (m + 1) → Fin n) (j : Fin (m + 1))
    (px : (ι → Equiv.Perm (Fin n)) × Fin n) : Prop :=
  Function.Injective v ∧ px.2 = v 0 ∧
    ∀ k, px.1 (q k).1 (edgeSource q (closedVertices v j) k) =
      edgeTarget q (closedVertices v j) k

lemma firstRepeatEvent_probability_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n m : ℕ} (q : Fin (m + 1) → ι × Bool) (hq : NoBacktrack q)
    (v : Fin (m + 1) → Fin n) (j : Fin (m + 1)) (hmn : m + 1 < n) :
    probability (firstRepeatEvent q v j) ≤
      (1 / (n : ℝ)) * (1 / ((n - (m + 1) : ℕ) : ℝ)) ^ (m + 1) := by
  classical
  by_cases hv : Function.Injective v
  · let P : (ι → Equiv.Perm (Fin n)) → Prop := fun p =>
      ∀ k, p (q k).1 (edgeSource q (closedVertices v j) k) =
        edgeTarget q (closedVertices v j) k
    have he : probability (firstRepeatEvent q v j) =
        probability (fun px : (ι → Equiv.Perm (Fin n)) × Fin n =>
          P px.1 ∧ px.2 = v 0) := by
      apply probability_congr
      intro px
      simp only [firstRepeatEvent, hv, true_and, P]
      exact and_comm
    rw [he, probability_and_prod P (· = v 0), probability_singleton]
    simp only [Fintype.card_fin]
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply probability_simple_path_le q (closedVertices v j) hq _ hmn
    simpa only [closedVertices, Fin.lastCases_castSucc] using hv
  · have hz : probability (firstRepeatEvent q v j) = 0 := by
      unfold probability
      apply Finset.expect_eq_zero
      intro px hpx
      simp only [firstRepeatEvent, hv, false_and, if_false]
    rw [hz]
    positivity

/-- A finite nonbacktracking trajectory has vanishing closure probability as the vertex set grows.
The right side explicitly counts the first repeated vertex and all preceding labels. -/
lemma probability_closed_trajectory_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n L : ℕ} (hL : 0 < L) (hn : L < n)
    (q : (m : Fin L) → Fin (m.val + 1) → ι × Bool)
    (hq : ∀ m, NoBacktrack (q m))
    (f : (ι → Equiv.Perm (Fin n)) → Fin n → ℕ → Fin n)
    (hf₀ : ∀ p x, f p x 0 = x)
    (hf : ∀ p x (m : Fin L) (j : Fin (m.val + 1)),
      p (q m j).1 (edgeSource (q m) (fun k => f p x k) j) =
        edgeTarget (q m) (fun k => f p x k) j) :
    probability (fun px : (ι → Equiv.Perm (Fin n)) × Fin n => f px.1 px.2 L = px.2) ≤
      ∑ m : Fin L, ((m.val + 1 : ℕ) : ℝ) / n *
        ((n : ℝ) / ((n - (m.val + 1) : ℕ) : ℝ)) ^ (m.val + 1) := by
  classical
  have hcontain (px : (ι → Equiv.Perm (Fin n)) × Fin n)
      (hpx : f px.1 px.2 L = px.2) :
      ∃ m : Fin L, ∃ v : Fin (m.val + 1) → Fin n, ∃ j : Fin (m.val + 1),
        firstRepeatEvent (q m) v j px := by
    obtain ⟨m, hm, hv, j, hj⟩ := exists_first_repeat (f px.1 px.2) hL
      (hpx.trans (hf₀ px.1 px.2).symm)
    let v : Fin (m + 1) → Fin n := fun k => f px.1 px.2 k
    have hz : (fun k : Fin (m + 2) => f px.1 px.2 k) = closedVertices v j := by
      funext k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simpa only [closedVertices, Fin.lastCases_last, Fin.val_last] using hj
      · simp only [closedVertices, Fin.lastCases_castSucc, Fin.coe_castSucc, v]
    refine ⟨⟨m, hm⟩, v, j, hv, ?_, ?_⟩
    · exact (hf₀ px.1 px.2).symm
    · intro k
      rw [← hz]
      exact hf px.1 px.2 ⟨m, hm⟩ k
  calc
    _ ≤ probability (fun px : (ι → Equiv.Perm (Fin n)) × Fin n =>
          ∃ m : Fin L, ∃ v : Fin (m.val + 1) → Fin n, ∃ j : Fin (m.val + 1),
            firstRepeatEvent (q m) v j px) := probability_mono hcontain
    _ ≤ ∑ m : Fin L, probability (fun px : (ι → Equiv.Perm (Fin n)) × Fin n =>
          ∃ v : Fin (m.val + 1) → Fin n, ∃ j : Fin (m.val + 1),
            firstRepeatEvent (q m) v j px) := probability_exists_fintype_le _
    _ ≤ ∑ m : Fin L, ∑ v : Fin (m.val + 1) → Fin n,
          ∑ j : Fin (m.val + 1), probability (firstRepeatEvent (q m) v j) := by
      apply Finset.sum_le_sum
      intro m hm
      refine (probability_exists_fintype_le _).trans ?_
      apply Finset.sum_le_sum
      intro v hv
      exact probability_exists_fintype_le _
    _ ≤ ∑ m : Fin L, ∑ v : Fin (m.val + 1) → Fin n,
          ∑ j : Fin (m.val + 1),
            (1 / (n : ℝ)) * (1 / ((n - (m.val + 1) : ℕ) : ℝ)) ^ (m.val + 1) := by
      apply Finset.sum_le_sum
      intro m hm
      apply Finset.sum_le_sum
      intro v hv
      apply Finset.sum_le_sum
      intro j hj
      exact firstRepeatEvent_probability_le (q m) (hq m) v j (by have := m.isLt; omega)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m hm
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
        nsmul_eq_mul, Nat.cast_pow]
      rw [div_pow]
      ring

end Submission.Obl.FixedPriceModels
