import Submission.Obl.br3_asymmetric_energy_small_sum.Covering

namespace Submission.Obl.br3_asymmetric_energy_small_sum

open Finset
open scoped Pointwise BigOperators

/-- A small restricted self-sum yields a large subset with controlled triple sum. -/
theorem self_graph_small_tripling (B S : Finset ℤ) (hB : B.Nonempty)
    {α G : ℝ} (hα : 0 < α) (hG : 0 < G)
    (hgraph : α * (B.card : ℝ) ^ 2 ≤
      (((B ×ˢ B).filter (fun p => p.1 + p.2 ∈ S)).card : ℝ))
    (hS : (S.card : ℝ) ≤ G * B.card) :
    ∃ C ⊆ B, C.Nonempty ∧ α * (B.card : ℝ) ≤ 4 * C.card ∧
      ((2 • C - C).card : ℝ) ≤ 144 * (3072 : ℝ) ^ 3 * G ^ 9 / α ^ 18 * C.card := by
  classical
  let H := (B ×ˢ B).filter (fun p => p.1 + p.2 ∈ S)
  have hdense : α * (B.card : ℝ) * B.card ≤ (H.card : ℝ) := by
    simpa only [pow_two, mul_assoc] using hgraph
  obtain ⟨U, C, hUB, hCB, hU, hC, hUc, hCc, hp⟩ :=
    graph_small_sum B B H (filter_subset _ _) hB hB hα hdense
  have hb : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hu : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  have hsH : (H.image (fun p => p.1 + p.2)).card ≤ S.card := by
    apply card_le_card
    intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hp).2
  have hsum : α ^ 5 * ((U + C).card : ℝ) ≤ 3072 * G ^ 3 * B.card := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hb)).mp
    calc
      _ = 3072 * (((U + C).card : ℝ) * (α ^ 5 * B.card * B.card / 3072)) := by ring
      _ ≤ 3072 * ((H.image (fun p => p.1 + p.2)).card : ℝ) ^ 3 := by gcongr
      _ ≤ 3072 * (G * B.card) ^ 3 := by
        gcongr
        exact (show ((H.image (fun p => p.1 + p.2)).card : ℝ) ≤ S.card by exact_mod_cast hsH).trans hS
      _ = _ := by ring
  have hsum' : ((U + C).card : ℝ) ≤ (3072 * G ^ 3 * B.card) / α ^ 5 := by
    apply (le_div_iff₀ (pow_pos hα 5)).mpr
    nlinarith [hsum]
  have hpl : ((2 • C - C).card : ℝ) ≤
      (((U + C).card : ℝ) / U.card) ^ 3 * U.card := by
    have hh := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hU C 2 1
    norm_num at hh
    have hhR := (NNRat.cast_le (K := ℝ)).mpr hh
    push_cast at hhR
    exact hhR
  have htriple : ((2 • C - C).card : ℝ) ≤
      36 * (3072 : ℝ) ^ 3 * G ^ 9 / α ^ 17 * B.card := by
    calc
      _ ≤ (((U + C).card : ℝ) / U.card) ^ 3 * U.card := hpl
      _ = ((U + C).card : ℝ) ^ 3 / (U.card : ℝ) ^ 2 := by field_simp <;> ring
      _ ≤ ((3072 * G ^ 3 * B.card) / α ^ 5) ^ 3 / (α * B.card / 6) ^ 2 := by
        apply div_le_div₀ (by positivity)
        · exact pow_le_pow_left₀ (by positivity) hsum' 3
        · positivity
        · exact pow_le_pow_left₀ (by positivity) hUc 2
      _ = _ := by field_simp <;> ring
  refine ⟨C, hCB, hC, by linarith, ?_⟩
  calc
    _ ≤ 36 * (3072 : ℝ) ^ 3 * G ^ 9 / α ^ 17 * B.card := htriple
    _ = (36 * (3072 : ℝ) ^ 3 * G ^ 9 / α ^ 18) * (α * B.card) := by field_simp <;> ring
    _ ≤ (36 * (3072 : ℝ) ^ 3 * G ^ 9 / α ^ 18) * (4 * C.card) := by
      exact mul_le_mul_of_nonneg_left (by linarith : α * (B.card : ℝ) ≤ 4 * C.card)
        (by positivity)
    _ = _ := by ring

/-- The endgame of asymmetric energy extraction: no growth in a popular self-sum. -/
theorem extraction (X B S P : Finset ℤ) (hX : X.Nonempty) (hB : B.Nonempty)
    {K α G : ℝ} (hK : 0 < K) (hα : 0 < α) (hG : 0 < G)
    (hP : (P.card : ℝ) ≤ K * X.card)
    (hrel : ∀ b ∈ B, (X.card : ℝ) ≤ K * ((X.filter (fun x => x + b ∈ P)).card : ℝ))
    (hgraph : α * (B.card : ℝ) ^ 2 ≤ (((B ×ˢ B).filter (fun p => p.1 + p.2 ∈ S)).card : ℝ))
    (hS : (S.card : ℝ) ≤ G * B.card) :
    ∃ A ⊆ X, ∃ C ⊆ B, A.Nonempty ∧ C.Nonempty ∧
      (X.card : ℝ) ≤ 2 * K * A.card ∧ α * (B.card : ℝ) ≤ 4 * C.card ∧
      ((A + C).card : ℝ) ≤ 2 ^ 44 * K ^ 3 * G ^ 9 / α ^ 18 * A.card := by
  obtain ⟨C, hCB, hC, hCc, htrip⟩ := self_graph_small_tripling B S hB hα hG hgraph hS
  obtain ⟨A, hAX, hA, hAc, hpopular⟩ :=
    popular_translate_rows X C P hX hC hK (fun b hb => hrel b (hCB hb))
  have hc : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  obtain ⟨T, hTA, hTc, hcover⟩ := restricted_translate_cover A C P hC
    (by positivity : 0 < (C.card : ℝ) / (2 * K)) (fun a ha => by
      exact (div_le_iff₀ (by positivity : 0 < 2 * K)).mpr (by nlinarith [hpopular a ha]))
  have hTbound : (T.card : ℝ) * C.card ≤ 2 * K ^ 2 * X.card := by
    have hh := hTc.trans hP
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 2 * K)] at hh
    nlinarith [hh]
  have hsub : A + C ⊆ T + (2 • C - C) := by
    intro z hz
    obtain ⟨a, ha, c, hc, rfl⟩ := mem_add.mp hz
    obtain ⟨t, ht, d, hd, rfl⟩ := mem_add.mp (hcover ha)
    obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := mem_sub.mp hd
    refine mem_add.mpr ⟨t, ht, (c₁ + c) - c₂, ?_, by omega⟩
    exact sub_mem_sub (by simpa [two_nsmul] using add_mem_add hc₁ hc) hc₂
  have hsum : ((A + C).card : ℝ) ≤
      (T.card : ℝ) * ((2 • C - C).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_add_le
  refine ⟨A, hAX, C, hCB, hA, hC, hAc, hCc, ?_⟩
  calc
    _ ≤ (T.card : ℝ) * ((2 • C - C).card : ℝ) := hsum
    _ ≤ T.card * (144 * (3072 : ℝ) ^ 3 * G ^ 9 / α ^ 18 * C.card) := by gcongr
    _ = (144 * (3072 : ℝ) ^ 3 * G ^ 9 / α ^ 18) * (T.card * C.card) := by ring
    _ ≤ (144 * (3072 : ℝ) ^ 3 * G ^ 9 / α ^ 18) * (2 * K ^ 2 * X.card) := by gcongr
    _ ≤ (144 * (3072 : ℝ) ^ 3 * G ^ 9 / α ^ 18) * (2 * K ^ 2 * (2 * K * A.card)) := by gcongr
    _ = (576 * (3072 : ℝ) ^ 3) * (K ^ 3 * G ^ 9 / α ^ 18 * A.card) := by ring
    _ ≤ (2 : ℝ) ^ 44 * (K ^ 3 * G ^ 9 / α ^ 18 * A.card) := by gcongr; norm_num
    _ = _ := by ring

end Submission.Obl.br3_asymmetric_energy_small_sum
