import Submission.Obl.br3_abc_uniform_bad_relations.Partition
import Submission.Obl.br3_abc_uniform_bad_relations.DenseProduct

namespace Submission.Obl.br3_abc_uniform_bad_relations

open Finset

variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- A small-power regular extraction principle simultaneously regularizes dense relations. -/
theorem common_regular_selection
    {σ δ u : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hsmall : 4 * δ ^ (σ / 10) ≤ 1) (hu : u ≤ σ / 10)
    (A : Finset α) (B : Finset β) (C : Finset γ)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (P : Finset α → Prop) (Q : Finset β → Prop)
    (hexA : ∀ U ⊆ A, U.Nonempty → ∃ X : Finset α,
      X ⊆ U ∧ X.Nonempty ∧ P X ∧ δ ^ (σ / 20) * U.card ≤ (X.card : ℝ))
    (hexB : ∀ U ⊆ B, U.Nonempty → ∃ Y : Finset β,
      Y ⊆ U ∧ Y.Nonempty ∧ Q Y ∧ δ ^ (σ / 20) * U.card ≤ (Y.card : ℝ))
    (F : γ → Finset (α × β))
    (hF : ∀ c ∈ C, F c ⊆ A.product B ∧ δ ^ u * A.card * B.card ≤ ((F c).card : ℝ)) :
    ∃ X Y Z, X ⊆ A ∧ Y ⊆ B ∧ Z ⊆ C ∧
      X.Nonempty ∧ Y.Nonempty ∧ Z.Nonempty ∧
      δ ^ σ * A.card ≤ (X.card : ℝ) ∧ δ ^ σ * B.card ≤ (Y.card : ℝ) ∧
      δ ^ σ * C.card ≤ (Z.card : ℝ) ∧ P X ∧ Q Y ∧
      ∀ c ∈ Z, δ ^ (u + σ) * X.card * Y.card ≤
        (((F c) ∩ X.product Y).card : ℝ) := by
  classical
  let r : ℝ := δ ^ (σ / 20)
  let ε : ℝ := δ ^ (σ / 5)
  let s : ℝ := r * ε
  have hr : 0 < r := Real.rpow_pos_of_pos hδ _
  have hε : 0 < ε := Real.rpow_pos_of_pos hδ _
  have hε1 : ε < 1 := Real.rpow_lt_one hδ.le hδ1 (by positivity)
  obtain ⟨QA, hQAne, hQA, hQAdisj, hQArem, hQAbound⟩ :=
    exists_extraction_menu A P hA hr hε hε1 hexA
  obtain ⟨QB, hQBne, hQB, hQBdisj, hQBrem, hQBbound⟩ :=
    exists_extraction_menu B Q hB hr hε hε1 hexB
  have hs : δ ^ (σ / 4) = s := by
    dsimp [s, r, ε]
    rw [← Real.rpow_add hδ]
    congr 1
    ring
  have hκs : δ ^ σ ≤ s := by
    rw [← hs]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)
  have hκss : δ ^ σ ≤ s * s := by
    rw [← hs, ← Real.rpow_add hδ]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)
  have hmenu : (QA.card : ℝ) * QB.card * δ ^ σ ≤ 1 := by
    calc
      (QA.card : ℝ) * QB.card * δ ^ σ ≤ (QA.card : ℝ) * QB.card * (s * s) :=
        mul_le_mul_of_nonneg_left hκss (by positivity)
      _ = ((QA.card : ℝ) * s) * ((QB.card : ℝ) * s) := by ring
      _ ≤ 1 * 1 := mul_le_mul hQAbound hQBbound (by positivity) (by norm_num)
      _ = 1 := by norm_num
  have hsplit : δ ^ (σ / 5) = δ ^ (σ / 10) * δ ^ (σ / 10) := by
    rw [← Real.rpow_add hδ]
    congr 1
    ring
  have hdeleted : 4 * ε ≤ δ ^ u := by
    calc
      4 * ε = (4 * δ ^ (σ / 10)) * δ ^ (σ / 10) := by dsimp [ε]; rw [hsplit]; ring
      _ ≤ 1 * δ ^ (σ / 10) :=
        mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hδ.le _)
      _ ≤ δ ^ u := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le hu
  obtain ⟨X, hX, Y, hY, Z, hZC, hZne, hZsize, hZdense⟩ :=
    exists_common_dense_piece_product A B C QA QB hC hQAne hQBne
      (fun X hX => (hQA X hX).1) (fun Y hY => (hQB Y hY).1)
      hQAdisj hQBdisj (Real.rpow_nonneg hδ.le u) hdeleted
      (Real.rpow_pos_of_pos hδ σ) hmenu hQArem hQBrem F hF
  have hκhalf : δ ^ σ ≤ 1 / 2 := by
    have hmon : δ ^ σ ≤ δ ^ (σ / 10) :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)
    linarith
  have hdensity : δ ^ (u + σ) ≤ δ ^ u / 2 := by
    rw [Real.rpow_add hδ]
    nlinarith [Real.rpow_pos_of_pos hδ u]
  refine ⟨X, Y, Z, (hQA X hX).1, (hQB Y hY).1, hZC,
    (hQA X hX).2.1, (hQB Y hY).2.1, hZne, ?_, ?_, hZsize,
    (hQA X hX).2.2.1, (hQB Y hY).2.2.1, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hκs (Nat.cast_nonneg A.card)).trans
      (hQA X hX).2.2.2
  · exact (mul_le_mul_of_nonneg_right hκs (Nat.cast_nonneg B.card)).trans
      (hQB Y hY).2.2.2
  · intro c hc
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hdensity (Nat.cast_nonneg X.card))
      (Nat.cast_nonneg Y.card)).trans (hZdense c hc)

end Submission.Obl.br3_abc_uniform_bad_relations
