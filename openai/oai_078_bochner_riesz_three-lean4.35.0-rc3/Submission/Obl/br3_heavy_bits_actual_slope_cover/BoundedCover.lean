import Submission.Obl.br3_heavy_bits_actual_slope_cover.Erosion

namespace Submission.Obl.br3_heavy_bits_actual_slope_cover

open scoped Pointwise
open Submission.Lib.BR3ABCEnergy Submission.Lib.BR3ArithmeticRemoval

/-- A bounded set can be put in a fixed length tuple, with repetitions from its ambient set. -/
theorem exists_tuple_cover {X : Type*} [DecidableEq X] (P J : Finset X) (K : ℕ)
    (hP : P.Nonempty) (hJP : J ⊆ P) (hJK : J.card ≤ K) :
    ∃ p : Fin K → X, (∀ i, p i ∈ P) ∧ ∀ x ∈ J, ∃ i, p i = x := by
  classical
  obtain ⟨x₀, hx₀⟩ := hP
  let p : Fin K → X := fun i =>
    if h : i.val < J.card then ((J.equivFin).symm ⟨i.val, h⟩).val else x₀
  refine ⟨p, ?_, ?_⟩
  · intro i
    dsimp only [p]
    split
    · exact hJP ((J.equivFin).symm _).property
    · exact hx₀
  · intro x hx
    let j : Fin J.card := J.equivFin ⟨x, hx⟩
    let i : Fin K := ⟨j.val, lt_of_lt_of_le j.isLt hJK⟩
    refine ⟨i, ?_⟩
    have hi : i.val < J.card := j.isLt
    dsimp only [p]
    rw [dite_eq_left hi]
    change (((J.equivFin).symm j).val) = x
    simp only [j, Equiv.symm_apply_apply]

/-- The half-open sumset is exactly the union of the corresponding clipped translates. -/
theorem add_inter_range_eq_biUnion (W J : Finset ℕ) (n : ℕ) :
    (W + J) ∩ Finset.range n =
      J.biUnion (fun p => (W.image (fun k => k + p)) ∩ Finset.range n) := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_add, Finset.mem_biUnion, Finset.mem_image]
  aesop

/-- Finite selection plus block erosion, with a fixed tuple length and no regularity input. -/
theorem bounded_block_translate_cover {ρ ζ : ℝ} (hρ : 0 < ρ) (hζ : 0 < ζ) :
    ∃ K : ℕ, 0 < K ∧ ∀ r n : ℕ, 0 < n → ∀ H P : Finset ℕ,
      H ⊆ Finset.range (n / r) → P.Nonempty → (∀ p ∈ P, p ≤ n) →
      ∀ M : ℝ,
      (∀ X ⊆ blockBits r H, ∀ Y ⊆ P,
        (X.card : ℝ) ≤ ρ * n → (Y.card : ℝ) ≤ ρ * n →
        M ≤ ((positivePrefix (((blockBits r H \ X) + (P \ Y)) + Finset.Icc 0 2) n).card : ℝ)) →
      ∃ p : Fin K → ℕ, (∀ i, p i ∈ P) ∧
        M - (3 * ρ + ζ) * n - 2 * K * (n / r : ℕ) - 1 ≤
          ((Finset.univ.biUnion (fun i : Fin K =>
            ((blockBits r H).image (fun k => k + p i)) ∩ Finset.range n)).card : ℝ) := by
  classical
  obtain ⟨K₀, hK₀⟩ := bounded_translate_lower_bound hρ hζ
  refine ⟨K₀ + 1, by omega, ?_⟩
  intro r n hn H P hH hP hPn M hstable
  have hWn : ∀ a ∈ blockBits r H, a ≤ n := by
    intro a ha
    obtain ⟨k, hk, ha⟩ := Finset.mem_biUnion.mp ha
    have hkr := Finset.mem_range.mp (hH hk)
    have har := (Finset.mem_Ico.mp ha).2
    have hle : r * (k + 1) ≤ n :=
      (Nat.mul_le_mul_left r (by omega : k + 1 ≤ n / r)).trans (Nat.mul_div_le n r)
    omega
  obtain ⟨J, hJP, hJK, hcover⟩ := hK₀ n hn (blockBits r H) P hP hWn hPn M hstable
  obtain ⟨p, hpP, hpJ⟩ := exists_tuple_cover P J (K₀ + 1) hP hJP (by omega)
  refine ⟨p, hpP, ?_⟩
  have hsub : (blockBits r H + J) ∩ Finset.range n ⊆
      Finset.univ.biUnion (fun i : Fin (K₀ + 1) =>
        ((blockBits r H).image (fun k => k + p i)) ∩ Finset.range n) := by
    intro x hx
    obtain ⟨hx, hxn⟩ := Finset.mem_inter.mp hx
    obtain ⟨a, ha, j, hj, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨i, hi⟩ := hpJ j hj
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨a, ha, by rw [hi]⟩, hxn⟩⟩
  have hc : (((blockBits r H + J) ∩ Finset.range n).card : ℝ) ≤
      ((Finset.univ.biUnion (fun i : Fin (K₀ + 1) =>
        ((blockBits r H).image (fun k => k + p i)) ∩ Finset.range n)).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  have he : ((positivePrefix ((blockBits r H + J) + Finset.Icc 0 2) n).card : ℝ) ≤
      ((blockBits r H + J) ∩ Finset.range n).card + 2 * (H.card : ℝ) * J.card + 1 := by
    exact_mod_cast blockBits_translates_erosion_card r n H J
  have hHc : (H.card : ℝ) ≤ (n / r : ℕ) :=
    Nat.cast_le.mpr ((Finset.card_le_card hH).trans_eq (Finset.card_range _))
  have hJc : (J.card : ℝ) ≤ K₀ + 1 := by exact_mod_cast (by omega : J.card ≤ K₀ + 1)
  have hprod : 2 * (H.card : ℝ) * J.card ≤ 2 * (K₀ + 1 : ℕ) * (n / r : ℕ) := by
    push_cast
    nlinarith [mul_le_mul hHc hJc (Nat.cast_nonneg J.card) (Nat.cast_nonneg (n / r) : (0 : ℝ) ≤ (n / r : ℕ))]
  push_cast
  push_cast at hprod
  linarith

end Submission.Obl.br3_heavy_bits_actual_slope_cover
