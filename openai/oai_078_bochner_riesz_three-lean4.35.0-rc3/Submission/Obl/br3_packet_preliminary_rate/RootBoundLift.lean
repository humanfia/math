import Submission.Obl.br3_packet_preliminary_rate.ScoreOperations

namespace Submission.Obl.br3_packet_preliminary_rate

open scoped BigOperators Classical

/-- The frozen root hypothesis applies to arbitrary finite aperture alphabets
and to depths specified only on the positive support. Unused apertures are
filled with zero depths before the finite alphabet is encoded by `Fin`. -/
theorem root_bound_of_support_depths
    {E D : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype D]
    {n : ℕ} (e H γ ℓ bound : ℝ) (hH : 0 ≤ H)
    (V X : Fin n → E) (co : Fin n → ℂ)
    (Ξ : (E →ₗᵢ[ℝ] E) → E → ℝ → ℝ → E → Prop)
    (hroot : ∀ (k : ℕ) (q : Fin n → Fin k → ℝ)
      (U : Fin k → (E →ₗᵢ[ℝ] E)) (z w : Fin k → E) (b a : Fin k → ℝ),
      (∀ i j, 0 ≤ q i j) → (∑ i, ∑ j, q i j = 1) →
      (∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j ≤ H / 2) →
      (∀ i j, 0 < q i j → co i ≠ 0 ∧
        Ξ (U j) (z j) (e ^ b j) (e ^ a j) (V i) ∧
        Ξ (U j) (w j) (e ^ b j) (e ^ a j) (X i)) →
      frozenScore q (fun i => ‖co i‖ ^ 2)
        (fun j => (1 + γ) * b j + (1 - γ) * a j) ℓ ≤ bound)
    (q : Fin n → D → ℝ) (hq : ∀ i j, 0 ≤ q i j) (hprob : ∑ i, ∑ j, q i j = 1)
    (U : D → (E →ₗᵢ[ℝ] E)) (z w : D → E) (b a : D → ℝ)
    (hdepth : ∀ i j, 0 < q i j → 0 ≤ b j ∧ b j ≤ a j ∧ a j ≤ H / 2)
    (hsupport : ∀ i j, 0 < q i j → co i ≠ 0 ∧
      Ξ (U j) (z j) (e ^ b j) (e ^ a j) (V i) ∧
      Ξ (U j) (w j) (e ^ b j) (e ^ a j) (X i)) :
    frozenScore q (fun i => ‖co i‖ ^ 2)
      (fun j => (1 + γ) * b j + (1 - γ) * a j) ℓ ≤ bound := by
  classical
  let active : D → Prop := fun j => ∃ i, 0 < q i j
  let b₀ : D → ℝ := fun j => if active j then b j else 0
  let a₀ : D → ℝ := fun j => if active j then a j else 0
  have hdepth₀ (j : D) : 0 ≤ b₀ j ∧ b₀ j ≤ a₀ j ∧ a₀ j ≤ H / 2 := by
    by_cases hj : active j
    · obtain ⟨i, hi⟩ := hj
      have hj : active j := ⟨i, hi⟩
      simpa only [b₀, a₀, if_pos hj] using hdepth i j hi
    · simp only [b₀, a₀, if_neg hj]
      exact ⟨le_rfl, le_rfl, by linarith⟩
  have hs₀ (i : Fin n) (j : D) (hij : 0 < q i j) : co i ≠ 0 ∧
      Ξ (U j) (z j) (e ^ b₀ j) (e ^ a₀ j) (V i) ∧
      Ξ (U j) (w j) (e ^ b₀ j) (e ^ a₀ j) (X i) := by
    have hj : active j := ⟨i, hij⟩
    simpa only [b₀, a₀, if_pos hj] using hsupport i j hij
  let enc : Fin (Fintype.card D) ≃ D := (Fintype.equivFin D).symm
  have hprob' : (∑ i, ∑ j, q i (enc j)) = 1 := by
    simp_rw [enc.sum_comp]
    exact hprob
  have hr := hroot (Fintype.card D) (fun i j => q i (enc j))
    (fun j => U (enc j)) (fun j => z (enc j)) (fun j => w (enc j))
    (fun j => b₀ (enc j)) (fun j => a₀ (enc j))
    (fun i j => hq i (enc j)) hprob' (fun j => hdepth₀ (enc j))
    (fun i j hij => hs₀ i (enc j) hij)
  have hreindex := frozenScore_reindex_right enc q (fun i => ‖co i‖ ^ 2)
    (fun j => (1 + γ) * b₀ j + (1 - γ) * a₀ j) ℓ
  rw [hreindex] at hr
  have hcongr := frozenScore_congr_on_support q hq (fun i => ‖co i‖ ^ 2)
    (fun i => ‖co i‖ ^ 2)
    (fun j => (1 + γ) * b j + (1 - γ) * a j)
    (fun j => (1 + γ) * b₀ j + (1 - γ) * a₀ j) ℓ
    (fun _ _ _ => rfl) (fun i j hij => by
      have hj : active j := ⟨i, hij⟩
      simp only [b₀, a₀, if_pos hj])
  exact hcongr.trans_le hr

end Submission.Obl.br3_packet_preliminary_rate
