import Mathlib
import Submission.Obl.br3_asymmetric_energy_small_sum.Paths

namespace Submission.Obl.br3_asymmetric_energy_small_sum

open Finset
open scoped Pointwise BigOperators

/-- Ruzsa covering using only the portions of translates lying in a prescribed set. -/
theorem restricted_translate_cover (A C P : Finset ℤ) (hC : C.Nonempty)
    {c : ℝ} (hc : 0 < c)
    (hpopular : ∀ a ∈ A, c ≤ (((C.image (fun b => a + b)) ∩ P).card : ℝ)) :
    ∃ T ⊆ A, (T.card : ℝ) * c ≤ P.card ∧ A ⊆ T + (C - C) := by
  classical
  let F : ℤ → Finset ℤ := fun a => (C.image (fun b => a + b)) ∩ P
  let U : Finset (Finset ℤ) := A.powerset.filter (fun T : Finset ℤ => (T : Set ℤ).PairwiseDisjoint F)
  obtain ⟨T, hTmax⟩ := U.exists_maximal (filter_nonempty_iff.mpr
    ⟨∅, empty_mem_powerset _, by simp⟩)
  simp only [U, mem_filter, mem_powerset] at hTmax
  obtain ⟨hTA, hTd⟩ := hTmax.1
  refine ⟨T, hTA, ?_, ?_⟩
  · calc
      (T.card : ℝ) * c = ∑ a ∈ T, c := by simp
      _ ≤ ∑ a ∈ T, ((F a).card : ℝ) :=
        sum_le_sum (fun a ha => hpopular a (hTA ha))
      _ = ((T.biUnion F).card : ℝ) := by rw [card_biUnion hTd]; push_cast; rfl
      _ ≤ (P.card : ℝ) := by
        exact_mod_cast card_le_card (biUnion_subset.mpr (fun a _ => inter_subset_right))
  · intro a ha
    by_cases hat : a ∈ T
    · obtain ⟨b, hb⟩ := hC
      exact mem_add.mpr ⟨a, hat, 0, mem_sub.mpr ⟨b, hb, b, hb, by simp⟩, by simp⟩
    by_cases H : ∀ t ∈ T, Disjoint (F a) (F t)
    · have hi : (↑(insert a T : Finset ℤ) : Set ℤ).PairwiseDisjoint F := by
        rw [coe_insert]
        exact hTd.insert (fun t ht _ => H t ht)
      exact (hTmax.not_gt ⟨insert_subset_iff.mpr ⟨ha, hTA⟩, hi⟩ (ssubset_insert hat)).elim
    push Not at H
    obtain ⟨t, ht, hd⟩ := H
    obtain ⟨z, hza, hzt⟩ := not_disjoint_iff.mp hd
    obtain ⟨b, hb, hzb⟩ := mem_image.mp (mem_inter.mp hza).1
    obtain ⟨d, hd, hzd⟩ := mem_image.mp (mem_inter.mp hzt).1
    exact mem_add.mpr ⟨t, ht, d - b, sub_mem_sub hd hb, by omega⟩

/-- A hereditary dense relation supplies many rows with a substantial translate in `P`. -/
theorem popular_translate_rows (X C P : Finset ℤ) (hX : X.Nonempty) (hC : C.Nonempty)
    {K : ℝ} (hK : 0 < K)
    (hrel : ∀ b ∈ C, (X.card : ℝ) ≤ K * ((X.filter (fun x => x + b ∈ P)).card : ℝ)) :
    ∃ A ⊆ X, A.Nonempty ∧ (X.card : ℝ) ≤ 2 * K * A.card ∧
      ∀ a ∈ A, (C.card : ℝ) ≤ 2 * K * (((C.image (fun b => a + b)) ∩ P).card : ℝ) := by
  classical
  let d : ℤ → ℕ := fun x => (C.filter (fun b => x + b ∈ P)).card
  let A := X.filter (fun x => (C.card : ℝ) ≤ 2 * K * d x)
  let R := X.filter (fun x => ¬ (C.card : ℝ) ≤ 2 * K * d x)
  have hAX : A ⊆ X := filter_subset _ _
  have hdc (x : ℤ) : (d x : ℝ) ≤ C.card := by
    exact_mod_cast card_filter_le C _
  have hswap : ∑ x ∈ X, (d x : ℝ) =
      ∑ b ∈ C, ((X.filter (fun x => x + b ∈ P)).card : ℝ) := by
    exact_mod_cast
      (Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP.sum_card_filter_swap
        X C (fun x b => x + b ∈ P)).symm
  have hmass : (C.card : ℝ) * X.card ≤ K * ∑ x ∈ X, (d x : ℝ) := by
    rw [hswap, mul_sum]
    calc
      (C.card : ℝ) * X.card = ∑ b ∈ C, (X.card : ℝ) := by simp
      _ ≤ _ := sum_le_sum hrel
  have hsplit : (∑ x ∈ A, (d x : ℝ)) + (∑ x ∈ R, (d x : ℝ)) =
      ∑ x ∈ X, (d x : ℝ) := sum_filter_add_sum_filter_not _ _ _
  have hlarge : (∑ x ∈ A, (d x : ℝ)) ≤ (A.card : ℝ) * C.card := by
    calc
      _ ≤ ∑ _x ∈ A, (C.card : ℝ) := sum_le_sum (fun x _ => hdc x)
      _ = _ := by simp
  have hsmall : 2 * K * (∑ x ∈ R, (d x : ℝ)) ≤ (X.card : ℝ) * C.card := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _x ∈ R, (C.card : ℝ) := by
        apply sum_le_sum
        intro x hx
        exact (not_le.mp (mem_filter.mp hx).2).le
      _ = (R.card : ℝ) * C.card := by simp
      _ ≤ _ := by gcongr; exact filter_subset _ _
  have hx : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hc : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  have hAc : (X.card : ℝ) ≤ 2 * K * A.card := by
    apply (mul_le_mul_iff_left₀ hc).mp
    nlinarith [mul_le_mul_of_nonneg_left hlarge hK.le]
  have hAp : (0 : ℝ) < A.card := by nlinarith
  refine ⟨A, hAX, card_pos.mp (by exact_mod_cast hAp), hAc, ?_⟩
  intro a ha
  have heq : ((C.image (fun b => a + b)) ∩ P).card = d a := by
    have hset : (C.image (fun b => a + b)) ∩ P =
        (C.filter (fun b => a + b ∈ P)).image (fun b => a + b) := by
      ext z
      simp only [mem_inter, mem_image, mem_filter]
      constructor
      · rintro ⟨⟨b, hb, rfl⟩, hp⟩
        exact ⟨b, ⟨hb, hp⟩, rfl⟩
      · rintro ⟨b, ⟨hb, hp⟩, rfl⟩
        exact ⟨⟨b, hb, rfl⟩, hp⟩
    rw [hset, card_image_of_injective _ (add_right_injective a)]
  rw [heq]
  exact (mem_filter.mp ha).2

end Submission.Obl.br3_asymmetric_energy_small_sum
