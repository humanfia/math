import Submission.Obl.br3_asymmetric_energy_small_sum.Covering

namespace Submission.Obl.br3_asymmetric_energy_small_sum

open Finset
open scoped Pointwise BigOperators
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

/-- Popular columns of a dense restricted-sum relation retain a fixed power fraction. -/
theorem popular_columns (X B P : Finset ℤ) (hX : X.Nonempty) (hB : B.Nonempty)
    {K : ℝ} (hK : 0 < K)
    (hmass : (X.card : ℝ) * B.card ≤
      2 * K * (((X ×ˢ B).filter (fun p => p.1 + p.2 ∈ P)).card : ℝ)) :
    ∃ C ⊆ B, C.Nonempty ∧ (B.card : ℝ) ≤ 4 * K * C.card ∧
      ∀ c ∈ C, (X.card : ℝ) ≤ 4 * K * ((X.filter (fun x => x + c ∈ P)).card : ℝ) := by
  classical
  let d : ℤ → ℕ := fun c => (X.filter (fun x => x + c ∈ P)).card
  let C := B.filter (fun c => (X.card : ℝ) ≤ 4 * K * d c)
  let R := B.filter (fun c => ¬ (X.card : ℝ) ≤ 4 * K * d c)
  have hd (c : ℤ) : (d c : ℝ) ≤ X.card := by exact_mod_cast card_filter_le X _
  have hsum : (∑ c ∈ B, (d c : ℝ)) =
      (((X ×ˢ B).filter (fun p => p.1 + p.2 ∈ P)).card : ℝ) := by
    have hs := sum_card_filter_swap X B (fun x b => x + b ∈ P)
    have he := card_filter_product_eq_sum X B (fun p => p.1 + p.2 ∈ P)
    exact_mod_cast hs.trans he.symm
  have hsplit : (∑ c ∈ C, (d c : ℝ)) + (∑ c ∈ R, (d c : ℝ)) =
      ∑ c ∈ B, (d c : ℝ) := sum_filter_add_sum_filter_not _ _ _
  have hlarge : (∑ c ∈ C, (d c : ℝ)) ≤ (C.card : ℝ) * X.card := by
    calc
      _ ≤ ∑ _c ∈ C, (X.card : ℝ) := sum_le_sum (fun c _ => hd c)
      _ = _ := by simp
  have hsmall : 4 * K * (∑ c ∈ R, (d c : ℝ)) ≤ (B.card : ℝ) * X.card := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _c ∈ R, (X.card : ℝ) := by
        apply sum_le_sum
        intro c hc
        exact (not_le.mp (mem_filter.mp hc).2).le
      _ = (R.card : ℝ) * X.card := by simp
      _ ≤ _ := by gcongr; exact filter_subset _ _
  have hx : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hb : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hCc : (B.card : ℝ) ≤ 4 * K * C.card := by
    apply (mul_le_mul_iff_left₀ hx).mp
    rw [← hsum] at hmass
    nlinarith [mul_le_mul_of_nonneg_left hlarge hK.le]
  have hCp : (0 : ℝ) < C.card := by nlinarith
  exact ⟨C, filter_subset _ _, card_pos.mp (by exact_mod_cast hCp), hCc,
    fun c hc => (mem_filter.mp hc).2⟩

/-- Hereditary density over a small restricted sumset preserves additive energy. -/
theorem energy_of_hereditary_relation (X C P : Finset ℤ) (hX : X.Nonempty)
    {M N : ℝ} (hM : 0 < M) (hN : 0 < N)
    (hP : (P.card : ℝ) ≤ M * X.card)
    (hrel : ∀ c ∈ C, (X.card : ℝ) ≤ N * ((X.filter (fun x => x + c ∈ P)).card : ℝ)) :
    (X.card : ℝ) * (C.card : ℝ) ^ 2 ≤ M * N ^ 2 * (X.addEnergy C : ℝ) := by
  classical
  let H := (X ×ˢ C).filter (fun p => p.1 + p.2 ∈ P)
  have hsum : (∑ c ∈ C, ((X.filter (fun x => x + c ∈ P)).card : ℝ)) = (H.card : ℝ) := by
    have hs := sum_card_filter_swap X C (fun x c => x + c ∈ P)
    have he := card_filter_product_eq_sum X C (fun p => p.1 + p.2 ∈ P)
    exact_mod_cast hs.trans he.symm
  have hmass : (X.card : ℝ) * C.card ≤ N * H.card := by
    rw [← hsum, mul_sum]
    calc
      _ = ∑ _c ∈ C, (X.card : ℝ) := by simp [mul_comm]
      _ ≤ _ := sum_le_sum hrel
  have hCS : (H.card : ℝ) ^ 2 ≤ (P.card : ℝ) * (X.addEnergy C : ℝ) := by
    exact_mod_cast card_sq_le_card_mul_addEnergy X C P
  have hx : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  apply (mul_le_mul_iff_left₀ hx).mp
  calc
    _ = ((X.card : ℝ) * C.card) ^ 2 := by ring
    _ ≤ (N * H.card) ^ 2 := pow_le_pow_left₀ (by positivity) hmass 2
    _ = N ^ 2 * (H.card : ℝ) ^ 2 := by ring
    _ ≤ N ^ 2 * ((P.card : ℝ) * (X.addEnergy C : ℝ)) := by gcongr
    _ ≤ N ^ 2 * (M * X.card * (X.addEnergy C : ℝ)) := by gcongr
    _ = _ := by ring

/-- Select a large second set with hereditary popular edges and retained energy. -/
theorem hereditary_popular_selection (X B : Finset ℤ) (hX : X.Nonempty) (hB : B.Nonempty)
    {K : ℝ} (hK : 0 < K)
    (hE : K⁻¹ * X.card * (B.card : ℝ) ^ 2 ≤ (X.addEnergy B : ℝ)) :
    ∃ C P : Finset ℤ, C ⊆ B ∧ C.Nonempty ∧ (B.card : ℝ) ≤ 4 * K * C.card ∧
      P ⊆ X + B ∧ (P.card : ℝ) ≤ 2 * K * X.card ∧
      (∀ c ∈ C, (X.card : ℝ) ≤ 4 * K * ((X.filter (fun x => x + c ∈ P)).card : ℝ)) ∧
      (32 * K ^ 3)⁻¹ * X.card * (C.card : ℝ) ^ 2 ≤ (X.addEnergy C : ℝ) := by
  obtain ⟨P, hPsub, hmass, hPcard⟩ :=
    Submission.Lib.BR3IntegerEnergy.popular_sumset_graph X B hB K⁻¹ (by positivity) hE
  have hx : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hb : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hmass' : (X.card : ℝ) * B.card ≤
      2 * K * (((X ×ˢ B).filter (fun p => p.1 + p.2 ∈ P)).card : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hmass (show 0 ≤ 2 * K by positivity)
    field_simp at hh
    exact hh
  have hPbound : (P.card : ℝ) ≤ 2 * K * X.card := by
    have hh := mul_le_mul_of_nonneg_left hPcard (show 0 ≤ 2 * K by positivity)
    field_simp at hh
    apply (mul_le_mul_iff_left₀ hb).mp
    nlinarith [hh]
  obtain ⟨C, hCB, hC, hCc, hrel⟩ := popular_columns X B P hX hB hK hmass'
  refine ⟨C, P, hCB, hC, hCc, hPsub, hPbound, hrel, ?_⟩
  have he := energy_of_hereditary_relation X C P hX (by positivity : 0 < 2 * K)
    (by positivity : 0 < 4 * K) hPbound hrel
  have he' : (X.card : ℝ) * (C.card : ℝ) ^ 2 ≤ (32 * K ^ 3) * (X.addEnergy C : ℝ) := by
    nlinarith [he]
  apply (mul_le_mul_iff_right₀ (show 0 < 32 * K ^ 3 by positivity)).mp
  field_simp
  nlinarith [he']

end Submission.Obl.br3_asymmetric_energy_small_sum
