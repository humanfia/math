import Submission.Obl.br3_cartesian_projection_chart.Budgets

namespace Submission.Obl.br3_cartesian_projection_chart

open Finset

/-- Assemble the geometric estimates at a fixed scale. -/
theorem cartesian_of_chart {δ t k η σ b₀ b₁ ε : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hσ : 0 ≤ σ) (hση : 7 * σ ≤ η)
    (hk : 0 ≤ k) (hconst : 1024 ≤ δ ^ (-σ))
    (P R : Finset Plane)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ dist x y)
    (hsize : δ ^ (-t) ≤ (P.card : ℝ)) (hRP : R ⊆ P)
    (hb₀ : b₀ ∈ Set.Icc (0 : ℝ) 1) (htrans : δ ^ σ ≤ |b₁ - b₀|)
    (hε : |ε| = 1)
    (hR : ∀ b ∈ ({b₀, b₁} : Finset ℝ),
      ((R.image (bin δ b)).card : ℝ) ≤ δ ^ (-t / 2 - σ) ∧
      ∀ y r : ℝ, δ ≤ r → r ≤ 1 →
        (((R.image (bin δ b)).filter (fun x => |x - y| ≤ r)).card : ℝ) ≤
          δ ^ (-t / 2 - σ) * r ^ (k / 16))
    (T C : Finset ℝ) (τ : ℝ → ℝ) (F : ℝ → Finset Plane)
    (hC : C.Nonempty) (hCI : ∀ c ∈ C, c ∈ Set.Icc (0 : ℝ) 1)
    (hCnc : ∀ y r : ℝ, δ ≤ r → r ≤ 1 →
      ((C.filter (fun c => |c - y| ≤ r)).card : ℝ) ≤
        1024 * δ ^ (-σ) / δ ^ σ * r ^ k * C.card)
    (hτ : ∀ c ∈ C, τ c ∈ T)
    (hF : ∀ a ∈ T, F a ⊆ R ∧ δ ^ σ * P.card ≤ ((F a).card : ℝ) ∧
      (((F a).image (fun x => ⌊proj a x / δ⌋)).card : ℝ) < δ ^ (-t / 2 - σ))
    (hbins : ∀ c ∈ C,
      ((((F (τ c)).image (fun x => (bin δ b₀ x, ε * bin δ b₁ x))).image
        (fun z => ⌊(z.1 + c * z.2) / δ⌋)).card : ℝ) ≤
        1024 * ((F (τ c)).image (fun x => ⌊proj (τ c) x / δ⌋)).card) :
    ∃ A B : Finset ℝ,
      (∀ U ∈ ({A, B} : Finset (Finset ℝ)), U.Nonempty ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → δ ≤ |x - y|) ∧
        δ ^ (η - t / 2) ≤ (U.card : ℝ) ∧ (U.card : ℝ) ≤ δ ^ (-t / 2 - η)) ∧
      (∀ U ∈ ({A, B, C} : Finset (Finset ℝ)), ∀ y r : ℝ, δ ≤ r → r ≤ 1 →
        ((U.filter (fun x => |x - y| ≤ r)).card : ℝ) ≤
          δ ^ (-η) * r ^ (k / 64) * U.card) ∧
      ∃ G : ℝ → Finset (ℝ × ℝ), ∀ c ∈ C,
        G c ⊆ A.product B ∧ δ ^ η * A.card * B.card ≤ ((G c).card : ℝ) ∧
        (((G c).image (fun z => ⌊(z.1 + c * z.2) / δ⌋)).card : ℝ) < δ ^ (-η) * A.card := by
  classical
  let A := R.image (bin δ b₀)
  let B₀ := R.image (bin δ b₁)
  let B := B₀.image (fun x => ε * x)
  let H : ℝ → Finset (ℝ × ℝ) := fun c => (F (τ c)).image (gridMap δ b₀ b₁)
  let G : ℝ → Finset (ℝ × ℝ) := fun c => (H c).image (fun z => (z.1, ε * z.2))
  have hBcard : B.card = B₀.card := unit_mul_card hε B₀
  have hGcard (c : ℝ) : (G c).card = (H c).card :=
    card_image_of_injective _ (unit_mul_snd_injective hε)
  have hGdef (c : ℝ) : G c = (F (τ c)).image (fun x => (bin δ b₀ x, ε * bin δ b₁ x)) := by
    simp only [G, H, image_image, gridMap, Function.comp_def]
  have hR₀ := hR b₀ (by simp)
  have hR₁ := hR b₁ (by simp)
  have hAup : (A.card : ℝ) ≤ δ ^ (-t / 2 - σ) := hR₀.1
  have hBup : (B₀.card : ℝ) ≤ δ ^ (-t / 2 - σ) := hR₁.1
  have hHlower (c : ℝ) (hc : c ∈ C) : δ ^ (4 * σ - t) ≤ ((H c).card : ℝ) :=
    grid_image_card_lower hδ hδ1 hσ hconst P (F (τ c)) hsep
      (Subset.trans (hF _ (hτ c hc)).1 hRP) hsize (hF _ (hτ c hc)).2.1 hb₀ htrans
  have hHsub (c : ℝ) (hc : c ∈ C) : H c ⊆ A.product B₀ :=
    grid_image_subset (hF _ (hτ c hc)).1
  obtain ⟨c₀, hc₀⟩ := hC
  have hprod : δ ^ (4 * σ - t) ≤ (A.card : ℝ) * B₀.card := by
    have hh : (H c₀).card ≤ A.card * B₀.card := by
      exact (card_le_card (hHsub c₀ hc₀)).trans_eq (Finset.card_product A B₀)
    exact (hHlower c₀ hc₀).trans (by exact_mod_cast hh)
  have hAlow : δ ^ (5 * σ - t / 2) ≤ (A.card : ℝ) := balanced_card_lower hδ hprod hBup
  have hBlow : δ ^ (5 * σ - t / 2) ≤ (B₀.card : ℝ) :=
    balanced_card_lower hδ (by simpa only [mul_comm] using hprod) hAup
  have hAnorm := factor_interval_normalize hδ hAlow hR₀.2
  have hBnorm := unit_mul_interval hε B₀ (factor_interval_normalize hδ hBlow hR₁.2)
  have hAfinal : ∀ y r : ℝ, δ ≤ r → r ≤ 1 →
      ((A.filter (fun x => |x - y| ≤ r)).card : ℝ) ≤ δ ^ (-η) * r ^ (k / 64) * A.card := by
    intro y r hr hr1
    have hb := interval_budget (p := k / 64) (q := k / 16) hδ hδ1
      (show 6 * σ ≤ η by linarith) hr hr1 (by linarith)
    simp only [neg_mul] at hAnorm
    exact (hAnorm y r hr hr1).trans (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
  have hBfinal : ∀ y r : ℝ, δ ≤ r → r ≤ 1 →
      ((B.filter (fun x => |x - y| ≤ r)).card : ℝ) ≤ δ ^ (-η) * r ^ (k / 64) * B.card := by
    intro y r hr hr1
    have hb := interval_budget (p := k / 64) (q := k / 16) hδ hδ1
      (show 6 * σ ≤ η by linarith) hr hr1 (by linarith)
    simp only [neg_mul] at hBnorm
    exact (hBnorm y r hr hr1).trans (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
  have hCfinal : ∀ y r : ℝ, δ ≤ r → r ≤ 1 →
      ((C.filter (fun x => |x - y| ≤ r)).card : ℝ) ≤ δ ^ (-η) * r ^ (k / 64) * C.card := by
    intro y r hr hr1
    exact (hCnc y r hr hr1).trans (mul_le_mul_of_nonneg_right
      (chart_interval_budget hδ hδ1 hconst (by linarith) hk hr hr1) (Nat.cast_nonneg _))
  have hAproperties : A.Nonempty ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ |x - y|) ∧
      δ ^ (η - t / 2) ≤ (A.card : ℝ) ∧ (A.card : ℝ) ≤ δ ^ (-t / 2 - η) := by
    refine ⟨factor_nonempty hδ hAlow, bin_image_separated hδ R, ?_, ?_⟩
    · exact (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)).trans hAlow
    · exact hAup.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
  have hBproperties : B.Nonempty ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → δ ≤ |x - y|) ∧
      δ ^ (η - t / 2) ≤ (B.card : ℝ) ∧ (B.card : ℝ) ≤ δ ^ (-t / 2 - η) := by
    refine ⟨?_, unit_mul_separated hε B₀ (bin_image_separated hδ R), ?_, ?_⟩
    · apply factor_nonempty hδ (x := 5 * σ - t / 2)
      simpa only [hBcard] using hBlow
    · rw [hBcard]
      exact (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)).trans hBlow
    · rw [hBcard]
      exact hBup.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
  refine ⟨A, B, ?_, ?_, G, ?_⟩
  · intro U hU
    simp only [mem_insert, mem_singleton] at hU
    rcases hU with rfl | rfl
    · exact hAproperties
    · exact hBproperties
  · intro U hU
    simp only [mem_insert, mem_singleton] at hU
    rcases hU with rfl | rfl | rfl
    · exact hAfinal
    · exact hBfinal
    · exact hCfinal
  · intro c hc
    refine ⟨unit_mul_graph_subset (hHsub c hc), ?_, ?_⟩
    · rw [hGcard, hBcard]
      have hh := grid_graph_density hδ (hHlower c hc) hAup hBup
      apply le_trans _ hh
      have hp : δ ^ η ≤ δ ^ (6 * σ) :=
        Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    · calc
        (((G c).image (fun z => ⌊(z.1 + c * z.2) / δ⌋)).card : ℝ) ≤
            1024 * ((F (τ c)).image (fun x => ⌊proj (τ c) x / δ⌋)).card := by
          rw [hGdef]
          exact hbins c hc
        _ < 1024 * δ ^ (-t / 2 - σ) := mul_lt_mul_of_pos_left (hF _ (hτ c hc)).2.2 (by norm_num)
        _ ≤ δ ^ (-η) * A.card := projection_budget hδ hδ1 hconst hση hAlow

end Submission.Obl.br3_cartesian_projection_chart
