import Submission.Obl.br3_asymmetric_energy_small_sum.Paths

namespace Submission.Obl.br3_asymmetric_energy_small_sum

open Finset
open scoped Pointwise BigOperators
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

/-- A subset of a popular self-sum level lifts to a large subset of the original set,
without increasing any full sumset bound for the first factor. -/
theorem lift_popular_sum_subset (B T : Finset ℤ) (hB : B.Nonempty) (hT : T.Nonempty)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hrep : ∀ z ∈ T, ρ ≤ (B.addConvolution B z : ℝ)) :
    ∃ t ∈ B, ∃ C ⊆ B, C.Nonempty ∧ ρ * T.card ≤ (B.card : ℝ) * C.card ∧
      (∀ c ∈ C, t + c ∈ T) ∧
      ∀ A : Finset ℤ, ((A + C).card : ℝ) ≤ (A + T).card := by
  classical
  let d : ℤ → ℕ := fun t => (B.filter (fun c => t + c ∈ T)).card
  obtain ⟨t, ht, hmax⟩ := B.exists_max_image d hB
  let C := B.filter (fun c => t + c ∈ T)
  have he : (∑ z ∈ T, (B.addConvolution B z : ℝ)) =
      (((B ×ˢ B).filter (fun p => p.1 + p.2 ∈ T)).card : ℝ) := by
    exact_mod_cast sum_card_fiberwise_eq_card_filter (B ×ˢ B) T
      (fun p : ℤ × ℤ => p.1 + p.2)
  have hsum : (∑ z ∈ T, (B.addConvolution B z : ℝ)) = ∑ b ∈ B, (d b : ℝ) := by
    rw [he]
    exact_mod_cast card_filter_product_eq_sum B B (fun p => p.1 + p.2 ∈ T)
  have hmass : ρ * T.card ≤ (B.card : ℝ) * C.card := by
    calc
      _ = ∑ _z ∈ T, ρ := by simp [mul_comm]
      _ ≤ ∑ z ∈ T, (B.addConvolution B z : ℝ) := sum_le_sum hrep
      _ = ∑ b ∈ B, (d b : ℝ) := hsum
      _ ≤ ∑ _b ∈ B, (C.card : ℝ) := by
        apply sum_le_sum
        intro b hb
        exact_mod_cast hmax b hb
      _ = _ := by simp
  have hc : (0 : ℝ) < C.card := by
    have hp : (0 : ℝ) < ρ * T.card := by
      have : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
      positivity
    have hh := hp.trans_le hmass
    have hb : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
    nlinarith
  refine ⟨t, ht, C, filter_subset _ _, card_pos.mp (by exact_mod_cast hc), hmass,
    fun c hc => (mem_filter.mp hc).2, ?_⟩
  intro A
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun z : ℤ => z + t)
  · intro z hz
    obtain ⟨a, ha, c, hc, rfl⟩ := mem_add.mp hz
    exact mem_add.mpr ⟨a, ha, t + c, (mem_filter.mp hc).2, by dsimp; omega⟩
  · intro z _ w _ he
    dsimp at he
    omega

/-- Lift a retained cardinality fraction of a popular sum level, with explicit loss. -/
theorem lift_popular_sum_fraction (B S T : Finset ℤ) (hB : B.Nonempty) (hT : T.Nonempty)
    {ρ F b : ℝ} (hρ : 0 < ρ) (hF : 0 < F) (hb : 0 < b)
    (hrep : ∀ z ∈ S, ρ ≤ (B.addConvolution B z : ℝ))
    (hlevel : (B.card : ℝ) ^ 2 ≤ F * ρ * S.card)
    (hTS : T ⊆ S) (hsize : (S.card : ℝ) ≤ b * T.card) :
    ∃ C ⊆ B, C.Nonempty ∧ (B.card : ℝ) ≤ F * b * C.card ∧
      ∀ A : Finset ℤ, ((A + C).card : ℝ) ≤ (A + T).card := by
  obtain ⟨t, ht, C, hCB, hC, hmass, _, hsums⟩ :=
    lift_popular_sum_subset B T hB hT hρ (fun z hz => hrep z (hTS hz))
  refine ⟨C, hCB, hC, ?_, hsums⟩
  have hBpos : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  apply (mul_le_mul_iff_left₀ hBpos).mp
  have he : (B.card : ℝ) ^ 2 ≤ (F * b) * (B.card * C.card) := by
    calc
      _ ≤ F * ρ * S.card := hlevel
      _ ≤ F * ρ * (b * T.card) := by gcongr
      _ = (F * b) * (ρ * T.card) := by ring
      _ ≤ (F * b) * (B.card * C.card) := mul_le_mul_of_nonneg_left hmass (by positivity)
  nlinarith [he]

end Submission.Obl.br3_asymmetric_energy_small_sum
