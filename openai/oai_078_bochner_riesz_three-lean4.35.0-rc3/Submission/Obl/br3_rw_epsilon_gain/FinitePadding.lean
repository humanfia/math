-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/FinitePadding.lean.
-- Original source attributions are retained below.
-- Reused unchanged from this obligation, session x0093, commit bf92ca6, FinitePadding.lean.
import Mathlib

namespace Submission.Obl.br3_rw_epsilon_gain.FinitePadding

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- One translated copy of a finite population. -/
def translate (t : G) (P : Finset G) : Finset G := P.image (fun x => t + x)

theorem translate_card (t : G) (P : Finset G) : (translate t P).card = P.card := by
  apply Finset.card_image_of_injective
  intro x y h
  exact add_left_cancel h

theorem translate_mono (t : G) {P Q : Finset G} (h : Q ⊆ P) :
    translate t Q ⊆ translate t P := Finset.image_subset_image h

/-- Translation overlaps have an exact finite average. -/
theorem sum_translate_inter_card [Fintype G] (P U : Finset G) :
    (∑ t : G, ((translate t P ∩ U).card : ℝ)) = (P.card : ℝ) * U.card := by
  classical
  have hfilter (t : G) :
      translate t P ∩ U = (P.filter (fun p => t + p ∈ U)).image (fun p => t + p) := by
    ext x
    simp only [translate, Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hu⟩
      exact ⟨p, ⟨hp, hu⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hu⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, hu⟩
  have hterm (t : G) : ((translate t P ∩ U).card : ℝ) =
      ∑ p ∈ P, if t + p ∈ U then (1 : ℝ) else 0 := by
    rw [hfilter, Finset.card_image_of_injective _ (by
      intro x y h; exact add_left_cancel h), Finset.sum_boole]
  calc
    _ = ∑ t : G, ∑ p ∈ P, if t + p ∈ U then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl (fun t _ => hterm t)
    _ = ∑ p ∈ P, ∑ t : G, if t + p ∈ U then (1 : ℝ) else 0 := Finset.sum_comm
    _ = ∑ _p ∈ P, (U.card : ℝ) := by
      apply Finset.sum_congr rfl
      intro p hp
      calc
        _ = ∑ t : G, if t ∈ U then (1 : ℝ) else 0 :=
          Equiv.sum_comp (Equiv.addRight p) (fun t => if t ∈ U then (1 : ℝ) else 0)
        _ = _ := by simp
    _ = _ := by simp

theorem exists_translate_inter_le [Fintype G] (P U : Finset G) :
    ∃ t : G, ((translate t P ∩ U).card : ℝ) ≤
      (P.card : ℝ) * U.card / (Fintype.card G : ℝ) := by
  classical
  have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  by_contra h
  push Not at h
  have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun t _ => h t)
  rw [sum_translate_inter_card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have heq : (Fintype.card G : ℝ) *
      ((P.card : ℝ) * U.card / (Fintype.card G : ℝ)) = (P.card : ℝ) * U.card := by
    field_simp
  linarith

/-- The same translations are used for every subpopulation. -/
def copies {n : ℕ} (f : Fin n → G) (Q : Finset G) : Finset G :=
  Finset.univ.biUnion (fun i => translate (f i) Q)

theorem copies_mono {n : ℕ} (f : Fin n → G) {P Q : Finset G} (h : Q ⊆ P) :
    copies f Q ⊆ copies f P := by
  apply Finset.biUnion_mono
  intro i hi
  exact translate_mono _ h

theorem copies_card_le {n : ℕ} (f : Fin n → G) (P : Finset G) :
    (copies f P).card ≤ n * P.card := by
  calc
    _ ≤ ∑ i : Fin n, (translate (f i) P).card := Finset.card_biUnion_le
    _ = _ := by simp [translate_card]

theorem copies_cons {n : ℕ} (t : G) (f : Fin n → G) (Q : Finset G) :
    copies (Fin.cases t f) Q = translate t Q ∪ copies f Q := by
  ext x
  simp [copies, Fin.exists_fin_succ]

/-- A population can be padded by translations with one common error bound
for every subset. The error is quadratic in the number of copies and inverse
in the size of the ambient finite group. -/
theorem exists_universal_padding [Fintype G] (P : Finset G) (n : ℕ) :
    ∃ f : Fin n → G, ∀ Q : Finset G, Q ⊆ P →
      (n : ℝ) * Q.card - (n : ℝ) ^ 2 *
        ((P.card : ℝ) ^ 2 / (Fintype.card G : ℝ)) ≤ (copies f Q).card := by
  classical
  induction n with
  | zero =>
      refine ⟨Fin.elim0, ?_⟩
      intro Q hQ
      simp [copies]
  | succ n ih =>
      obtain ⟨f, hf⟩ := ih
      obtain ⟨t, ht⟩ := exists_translate_inter_le P (copies f P)
      have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
      let c : ℝ := (P.card : ℝ) ^ 2 / (Fintype.card G : ℝ)
      have hc : 0 ≤ c := by dsimp [c]; positivity
      have hU : ((copies f P).card : ℝ) ≤ (n : ℝ) * P.card := by
        exact_mod_cast copies_card_le f P
      have hbound : ((translate t P ∩ copies f P).card : ℝ) ≤ (n : ℝ) * c := by
        refine ht.trans ?_
        calc
          (P.card : ℝ) * (copies f P).card / (Fintype.card G : ℝ) ≤
              (P.card : ℝ) * ((n : ℝ) * P.card) / (Fintype.card G : ℝ) := by
            gcongr
          _ = (n : ℝ) * c := by dsimp [c]; ring
      refine ⟨Fin.cases t f, ?_⟩
      intro Q hQ
      have hinter : ((translate t Q ∩ copies f Q).card : ℝ) ≤ (n : ℝ) * c := by
        refine le_trans ?_ hbound
        exact_mod_cast Finset.card_le_card
          (Finset.inter_subset_inter (translate_mono t hQ) (copies_mono f hQ))
      have hid : ((copies (Fin.cases t f) Q).card : ℝ) +
          (translate t Q ∩ copies f Q).card = (Q.card : ℝ) + (copies f Q).card := by
        rw [copies_cons]
        exact_mod_cast (Finset.card_union_add_card_inter (translate t Q) (copies f Q)).trans
          (by rw [translate_card])
      have hlow := hf Q hQ
      change (n : ℝ) * Q.card - (n : ℝ) ^ 2 * c ≤ _ at hlow
      change ((n + 1 : ℕ) : ℝ) * Q.card - ((n + 1 : ℕ) : ℝ) ^ 2 * c ≤ _
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hc]

/-- If the padded population occupies a small fraction of its ambient group,
one choice of translations preserves half the mass of every dense subset. -/
theorem exists_dense_padding [Fintype G] (P : Finset G) (n : ℕ) (q : ℝ)
    (hsmall : (n : ℝ) * P.card ≤ (q / 2) * (Fintype.card G : ℝ)) :
    ∃ f : Fin n → G, ∀ Q : Finset G, Q ⊆ P → q * P.card ≤ (Q.card : ℝ) →
      ((n : ℝ) / 2) * Q.card ≤ (copies f Q).card := by
  classical
  obtain ⟨f, hf⟩ := exists_universal_padding P n
  have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hratio : (n : ℝ) * P.card / (Fintype.card G : ℝ) ≤ q / 2 :=
    (div_le_iff₀ hG).mpr hsmall
  refine ⟨f, ?_⟩
  intro Q hQ hmass
  have herr : (n : ℝ) ^ 2 * ((P.card : ℝ) ^ 2 / (Fintype.card G : ℝ)) ≤
      ((n : ℝ) / 2) * Q.card := by
    calc
      _ = ((n : ℝ) * P.card / (Fintype.card G : ℝ)) * ((n : ℝ) * P.card) := by ring
      _ ≤ (q / 2) * ((n : ℝ) * P.card) :=
        mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = ((n : ℝ) / 2) * (q * P.card) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)
  have h := hf Q hQ
  linarith

end Submission.Obl.br3_rw_epsilon_gain.FinitePadding
