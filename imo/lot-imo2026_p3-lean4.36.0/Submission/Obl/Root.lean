import ChallengeDeps
import Submission.Helpers
import Submission.Obl.pairing_core
import Submission.Obl.geom_lower
import Submission.Obl.Root.ListLemmas

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace Submission

open LiuBangXiangYu

/-- The geometric marking of Liu Bang: the cumulative cut points
`(2^k - 1)/(2^(n+1) - 1)` for `k = 1, ..., n`. -/
noncomputable def geomMark (n : ℕ) : Finset ℝ :=
  (Finset.range n).image (fun k => ((2 : ℝ) ^ (k + 1) - 1) / ((2 : ℝ) ^ (n + 1) - 1))

lemma geomMark_subset (n : ℕ) : ↑(geomMark n) ⊆ Set.Ioo (0 : ℝ) 1 := by
  intro x hx
  simp only [geomMark, Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hx
  obtain ⟨k, hk, rfl⟩ := hx
  have h2 : (1 : ℝ) < (2 : ℝ) ^ (n + 1) := by
    have h : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (n + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at h
    linarith
  have hk1 : k + 1 ≤ n := by omega
  have hlt : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ n :=
    pow_le_pow_right₀ (by norm_num) hk1
  constructor
  · apply div_pos
    · have hk1pos : (1 : ℝ) < (2 : ℝ) ^ (k + 1) := by
        have h : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (k + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        norm_num at h
        linarith
      linarith
    · linarith
  · rw [div_lt_one (by linarith)]
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
    have hlt2 : (2 : ℝ) ^ n < (2 : ℝ) ^ (n + 1) := by
      rw [pow_succ]; nlinarith
    linarith

lemma geomMark_card (n : ℕ) : (geomMark n).card ≤ n := by
  have hinj : Set.InjOn (fun k : ℕ => ((2 : ℝ) ^ (k + 1) - 1) / ((2 : ℝ) ^ (n + 1) - 1))
      ↑(Finset.range n) := by
    intro a _ b _ hab
    have hD : ((2 : ℝ) ^ (n + 1) - 1) ≠ 0 := by
      have h1 : (1 : ℝ) < (2 : ℝ) ^ (n + 1) := by
        have h : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        norm_num at h
        linarith
      linarith
    have h : (2 : ℝ) ^ (a + 1) - 1 = (2 : ℝ) ^ (b + 1) - 1 := by
      field_simp at hab
      linarith
    have h' : (2 : ℝ) ^ (a + 1) = (2 : ℝ) ^ (b + 1) := by linarith
    have h2 := pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) h'
    omega
  rw [geomMark, Finset.card_image_of_injOn hinj, Finset.card_range]

/-- The piece lengths of an admissible cut set sum to `1` (the total stick
length). -/
theorem pieceLengths_sum (S : Finset ℝ) (hS : ↑S ⊆ Set.Ioo (0 : ℝ) 1) :
    (pieceLengths S).sum = 1 :=
  Obl.Root.pieceLengths_sum_aux' S

/-- There are `|S| + 1` pieces. -/
theorem pieceLengths_length (S : Finset ℝ) :
    (pieceLengths S).length = S.card + 1 :=
  Obl.Root.pieceLengths_length_eq S

/-- Basic sanity bound: Liu Bang's share lies in `[0, 1]` for admissible cut
sets (it is a subset-sum of the piece lengths, which are nonnegative and sum to
`1`). -/
theorem L_mem_Icc (A B : Finset ℝ)
    (hA : ↑A ⊆ Set.Ioo (0 : ℝ) 1) (hB : ↑B ⊆ Set.Ioo (0 : ℝ) 1) :
    L A B ∈ Set.Icc (0 : ℝ) 1 := by
  have hsub : ↑(A ∪ B) ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact hA (by simpa using hx)
    · exact hB (by simpa using hx)
  have hnonneg : ∀ x ∈ pieceLengths (A ∪ B), 0 ≤ x := Obl.Root.pieceLengths_nonneg _ hsub
  have hsum : (pieceLengths (A ∪ B)).sum = 1 := Obl.Root.pieceLengths_sum_aux' _
  have hperm := List.mergeSort_perm (pieceLengths (A ∪ B)) (· ≥ ·)
  have hnonneg' : ∀ x ∈ (pieceLengths (A ∪ B)).mergeSort (· ≥ ·), 0 ≤ x := by
    intro x hx
    exact hnonneg x (hperm.mem_iff.mp hx)
  constructor
  · show (0 : ℝ) ≤ firstPlayerShare (pieceLengths (A ∪ B))
    rw [Obl.Root.firstPlayerShare_eq_evenSum]
    exact Obl.Root.evenSum_nonneg _ hnonneg'
  · show firstPlayerShare (pieceLengths (A ∪ B)) ≤ 1
    rw [Obl.Root.firstPlayerShare_eq_evenSum]
    have hle := Obl.Root.evenSum_le_sum _ hnonneg'
    rw [List.Perm.sum_eq hperm, hsum] at hle
    exact hle

/-- **Lower bound.** Liu Bang has an admissible marking `A` such that for every
admissible marking `B` disjoint from `A`, his guaranteed share is at least
`2^n / (2^(n+1) - 1)`. -/
theorem lower_bound (n : ℕ) (hn : 0 < n) :
    ∃ A : Finset ℝ, AdmissibleMark n A ∧
      ∀ B : Finset ℝ, AdmissibleMark n B → Disjoint A B →
        (2 : ℝ) ^ n / ((2 : ℝ) ^ (n + 1) - 1) ≤ L A B := by
  refine ⟨geomMark n, ⟨geomMark_subset n, geomMark_card n⟩, ?_⟩
  intro B hB hdisj
  exact geom_lower n hn B hB.1 hdisj hB.2

/-- **Upper bound / optimality.** For every admissible marking `A` of Liu Bang,
Xiang Yu has an admissible marking `B` disjoint from `A` with
`L A B ≤ 2^n / (2^(n+1) - 1)`, so Liu Bang cannot guarantee more. -/
theorem upper_bound (n : ℕ) (hn : 0 < n) :
    ∀ A : Finset ℝ, AdmissibleMark n A →
      ∃ B : Finset ℝ, AdmissibleMark n B ∧ Disjoint A B ∧
        L A B ≤ (2 : ℝ) ^ n / ((2 : ℝ) ^ (n + 1) - 1) := by
  intro A hA
  obtain ⟨B, hBsub, hBdisj, hBcard, l1, l2, r, hlist, hr0, hrle⟩ :=
    pairing_core A n hA.1 hA.2
  refine ⟨B, ⟨hBsub, hBcard⟩, hBdisj, ?_⟩
  have hsum : (pieceLengths (A ∪ B)).sum = 1 := Obl.Root.pieceLengths_sum_aux' (A ∪ B)
  have hDpos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) - 1 := by
    have h : (1 : ℝ) < (2 : ℝ) ^ (n + 1) := by
      have h' : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at h'
      linarith
    linarith
  have hkey : (1 : ℝ) / 2 ≤ (2 : ℝ) ^ n / ((2 : ℝ) ^ (n + 1) - 1) := by
    rw [le_div_iff₀ hDpos]
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
    have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
    rw [hpow]; nlinarith
  have hkey2 : (1 : ℝ) / 2 + r / 2 ≤ (2 : ℝ) ^ n / ((2 : ℝ) ^ (n + 1) - 1) := by
    have hstep : (1 : ℝ) / 2 + r / 2 ≤ (1 : ℝ) / 2 + (1 / ((2 : ℝ) ^ (n + 1) - 1)) / 2 := by
      linarith
    have heq : (1 : ℝ) / 2 + (1 / ((2 : ℝ) ^ (n + 1) - 1)) / 2 =
        (2 : ℝ) ^ n / ((2 : ℝ) ^ (n + 1) - 1) := by
      have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
      have hne : ((2 : ℝ) ^ (n + 1) - 1) ≠ 0 := ne_of_gt hDpos
      field_simp
      nlinarith [hpow]
    linarith
  show firstPlayerShare (pieceLengths (A ∪ B)) ≤ (2 : ℝ) ^ n / ((2 : ℝ) ^ (n + 1) - 1)
  by_cases hr : r = 0
  · have hlist' : (pieceLengths (A ∪ B)).mergeSort (· ≥ ·) =
        l1.flatMap (fun x => [x, x]) ++ l2.flatMap (fun x => [x, x]) := by
      rw [hlist]; simp [hr]
    have hsum' : (l1.flatMap (fun x => [x, x]) ++ l2.flatMap (fun x => [x, x])).sum = 1 := by
      rw [← hlist', List.Perm.sum_eq (List.mergeSort_perm _ _), hsum]
    rw [List.sum_append] at hsum'
    have hev : firstPlayerShare (pieceLengths (A ∪ B)) =
        (l1.flatMap (fun x => [x, x])).sum / 2 + (l2.flatMap (fun x => [x, x])).sum / 2 := by
      rw [Obl.Root.firstPlayerShare_eq_evenSum, hlist', Obl.Root.evenSum_flatMap_append,
        Obl.Root.evenSum_pairs]
    rw [hev]
    have : (l1.flatMap (fun x => [x, x])).sum / 2 + (l2.flatMap (fun x => [x, x])).sum / 2
        = 1 / 2 := by linarith
    rw [this]
    exact hkey
  · have hlist' : (pieceLengths (A ∪ B)).mergeSort (· ≥ ·) =
        l1.flatMap (fun x => [x, x]) ++ [r] ++ l2.flatMap (fun x => [x, x]) := by
      rw [hlist]; simp [hr]
    have hsum' : (l1.flatMap (fun x => [x, x]) ++ [r] ++ l2.flatMap (fun x => [x, x])).sum = 1 := by
      rw [← hlist', List.Perm.sum_eq (List.mergeSort_perm _ _), hsum]
    rw [List.sum_append, List.sum_append, List.sum_cons, List.sum_nil] at hsum'
    have hev : firstPlayerShare (pieceLengths (A ∪ B)) =
        (l1.flatMap (fun x => [x, x])).sum / 2 + r + (l2.flatMap (fun x => [x, x])).sum / 2 := by
      rw [Obl.Root.firstPlayerShare_eq_evenSum, hlist', List.append_assoc,
        Obl.Root.evenSum_flatMap_append]
      have hinner : Obl.Root.evenSum ([r] ++ l2.flatMap (fun x => [x, x])) =
          r + (l2.flatMap (fun x => [x, x])).sum / 2 := by
        simpa using Obl.Root.evenSum_cons_flatMap l2 r
      rw [hinner]
      ring
    rw [hev]
    have hgoal : (l1.flatMap (fun x => [x, x])).sum / 2 + r +
        (l2.flatMap (fun x => [x, x])).sum / 2 = (1 + r) / 2 := by linarith
    rw [hgoal]
    have hrw : (1 + r) / 2 = (1 : ℝ) / 2 + r / 2 := by ring
    rw [hrw]
    exact hkey2

/-- **Main statement.** For every positive integer `n`, Liu Bang's guaranteed
value equals `2^n / (2^(n+1) - 1)`. -/
theorem V_eq (n : ℕ) (hn : 0 < n) : V n = (2 : ℝ) ^ n / ((2 : ℝ) ^ (n + 1) - 1) := by
  haveI hne : Nonempty {A : Finset ℝ // AdmissibleMark n A} :=
    ⟨⟨∅, by simp [AdmissibleMark]⟩⟩
  apply le_antisymm
  · apply ciSup_le
    intro A
    obtain ⟨B, hBadm, hBdisj, hBLE⟩ := upper_bound n hn A.1 A.2
    have hbdd : BddBelow (Set.range (fun B : {B : Finset ℝ // AdmissibleMark n B ∧ Disjoint A.1 B} =>
        L A.1 B.1)) := by
      refine ⟨0, ?_⟩
      rintro y ⟨B, rfl⟩
      exact (L_mem_Icc A.1 B.1 A.2.1 B.2.1.1).1
    exact le_trans (ciInf_le hbdd ⟨B, hBadm, hBdisj⟩) hBLE
  · obtain ⟨A0, hA0adm, hA0bound⟩ := lower_bound n hn
    haveI hne2 : Nonempty {B : Finset ℝ // AdmissibleMark n B ∧ Disjoint A0 B} :=
      ⟨⟨∅, by simp [AdmissibleMark], by simp⟩⟩
    have hle : (2 : ℝ) ^ n / ((2 : ℝ) ^ (n + 1) - 1) ≤
        ⨅ B : {B : Finset ℝ // AdmissibleMark n B ∧ Disjoint A0 B}, L A0 B.1 := by
      apply le_ciInf
      intro B
      exact hA0bound B.1 B.2.1 B.2.2
    have hbdd : BddAbove (Set.range (fun A : {A : Finset ℝ // AdmissibleMark n A} =>
        ⨅ B : {B : Finset ℝ // AdmissibleMark n B ∧ Disjoint A.1 B}, L A.1 B.1)) := by
      refine ⟨1, ?_⟩
      rintro y ⟨A, rfl⟩
      have hbdd2 : BddBelow (Set.range (fun B : {B : Finset ℝ // AdmissibleMark n B ∧ Disjoint A.1 B} =>
          L A.1 B.1)) := by
        refine ⟨0, ?_⟩
        rintro z ⟨B, rfl⟩
        exact (L_mem_Icc A.1 B.1 A.2.1 B.2.1.1).1
      have h1 : ⨅ B : {B : Finset ℝ // AdmissibleMark n B ∧ Disjoint A.1 B}, L A.1 B.1 ≤ L A.1 ∅ :=
        ciInf_le hbdd2 ⟨∅, ⟨by simp [AdmissibleMark], by simp⟩, by simp⟩
      have h2 : L A.1 ∅ ≤ 1 := (L_mem_Icc A.1 ∅ A.2.1 (by simp)).2
      linarith
    exact le_trans hle (le_ciSup hbdd ⟨A0, hA0adm⟩)

end Submission
