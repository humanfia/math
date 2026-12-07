import Submission.E8CasimirCartan
import Submission.TensorRecurrenceData

namespace Submission.TensorDominantCertificate

open Submission.AmbientDominant

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev Label := Fin 8 → Nat

/-- The dominant label attached to the `i`th checked tensor-square datum. -/
def label (i : Fin 40) : Label :=
  fun j => (TensorSquareData.datum i).labels[j]!

def BelowDoubleHighest (l : Label) : Prop :=
  ∀ k : Fin 8,
    ∑ j : Fin 8, inverseCartan k j * l j ≤
      2 * (inverseCartan k 0 + inverseCartan k 7)

def labelCode (l : Label) : Nat :=
  1440 * l 0 + 480 * l 1 + 240 * l 2 + 120 * l 3 +
    60 * l 4 + 20 * l 5 + 5 * l 6 + l 7

def CodeBound (l : Label) : Prop :=
  l 0 ≤ 3 ∧ l 1 ≤ 2 ∧ l 2 ≤ 1 ∧ l 3 ≤ 1 ∧
    l 4 ≤ 1 ∧ l 5 ≤ 2 ∧ l 6 ≤ 2 ∧ l 7 ≤ 4

theorem labelCode_cases (l : Label) (hbelow : BelowDoubleHighest l) :
    labelCode l = 1 ∨ labelCode l = 60 ∨ labelCode l = 25 ∨
    labelCode l = 240 ∨ labelCode l = 20 ∨ labelCode l = 480 ∨
    labelCode l = 1460 ∨ labelCode l = 245 ∨ labelCode l = 61 ∨
    labelCode l = 1442 ∨ labelCode l = 481 ∨ labelCode l = 2880 ∨
    labelCode l = 1445 ∨ labelCode l = 0 ∨ labelCode l = 1443 ∨
    labelCode l = 1921 ∨ labelCode l = 120 ∨ labelCode l = 3 ∨
    labelCode l = 4320 ∨ labelCode l = 2882 ∨ labelCode l = 960 ∨
    labelCode l = 7 ∨ labelCode l = 2885 ∨ labelCode l = 21 ∨
    labelCode l = 485 ∨ labelCode l = 1441 ∨ labelCode l = 1680 ∨
    labelCode l = 22 ∨ labelCode l = 6 ∨ labelCode l = 5 ∨
    labelCode l = 2 ∨ labelCode l = 2881 ∨ labelCode l = 1920 ∨
    labelCode l = 10 ∨ labelCode l = 242 ∨ labelCode l = 1440 ∨
    labelCode l = 1446 ∨ labelCode l = 4 ∨ labelCode l = 482 ∨
    labelCode l = 241 := by
  have h0 :
      4 * l 0 + (5 * l 1 + (7 * l 2 + (10 * l 3 +
        (8 * l 4 + (6 * l 5 + (4 * l 6 + 2 * l 7)))))) ≤ 12 := by
    simpa [BelowDoubleHighest, inverseCartan, Fin.sum_univ_succ] using
      hbelow 0
  have h1 :
      5 * l 0 + (8 * l 1 + (10 * l 2 + (15 * l 3 +
        (12 * l 4 + (9 * l 5 + (6 * l 6 + 3 * l 7)))))) ≤ 16 := by
    simpa [BelowDoubleHighest, inverseCartan, Fin.sum_univ_succ] using
      hbelow 1
  have h2 :
      7 * l 0 + (10 * l 1 + (14 * l 2 + (20 * l 3 +
        (16 * l 4 + (12 * l 5 + (8 * l 6 + 4 * l 7)))))) ≤ 22 := by
    simpa [BelowDoubleHighest, inverseCartan, Fin.sum_univ_succ] using
      hbelow 2
  have h3 :
      10 * l 0 + (15 * l 1 + (20 * l 2 + (30 * l 3 +
        (24 * l 4 + (18 * l 5 + (12 * l 6 + 6 * l 7)))))) ≤ 32 := by
    simpa [BelowDoubleHighest, inverseCartan, Fin.sum_univ_succ] using
      hbelow 3
  have h4 :
      8 * l 0 + (12 * l 1 + (16 * l 2 + (24 * l 3 +
        (20 * l 4 + (15 * l 5 + (10 * l 6 + 5 * l 7)))))) ≤ 26 := by
    simpa [BelowDoubleHighest, inverseCartan, Fin.sum_univ_succ] using
      hbelow 4
  have h5 :
      6 * l 0 + (9 * l 1 + (12 * l 2 + (18 * l 3 +
        (15 * l 4 + (12 * l 5 + (8 * l 6 + 4 * l 7)))))) ≤ 20 := by
    simpa [BelowDoubleHighest, inverseCartan, Fin.sum_univ_succ] using
      hbelow 5
  have h6 :
      4 * l 0 + (6 * l 1 + (8 * l 2 + (12 * l 3 +
        (10 * l 4 + (8 * l 5 + (6 * l 6 + 3 * l 7)))))) ≤ 14 := by
    simpa [BelowDoubleHighest, inverseCartan, Fin.sum_univ_succ] using
      hbelow 6
  have h7 :
      2 * l 0 + (3 * l 1 + (4 * l 2 + (6 * l 3 +
        (5 * l 4 + (4 * l 5 + (3 * l 6 + 2 * l 7)))))) ≤ 8 := by
    simpa [BelowDoubleHighest, inverseCartan, Fin.sum_univ_succ] using
      hbelow 7
  unfold labelCode
  have ha : l 0 ≤ 3 := by omega
  have hb : l 1 ≤ 2 := by omega
  have hc : l 2 ≤ 1 := by omega
  have hd : l 3 ≤ 1 := by omega
  have he : l 4 ≤ 1 := by omega
  have hf : l 5 ≤ 2 := by omega
  have hg : l 6 ≤ 2 := by omega
  interval_cases haval : l 0 <;>
    interval_cases hbval : l 1 <;>
    interval_cases hcval : l 2 <;>
    interval_cases hdval : l 3 <;>
    interval_cases heval : l 4 <;>
    interval_cases hfval : l 5 <;>
    interval_cases hgval : l 6 <;>
    omega

theorem codeBound_of_below (l : Label) (hbelow : BelowDoubleHighest l) :
    CodeBound l := by
  have h0 :
      4 * l 0 + (5 * l 1 + (7 * l 2 + (10 * l 3 +
        (8 * l 4 + (6 * l 5 + (4 * l 6 + 2 * l 7)))))) ≤ 12 := by
    simpa [BelowDoubleHighest, inverseCartan, Fin.sum_univ_succ] using
      hbelow 0
  have h7 :
      2 * l 0 + (3 * l 1 + (4 * l 2 + (6 * l 3 +
        (5 * l 4 + (4 * l 5 + (3 * l 6 + 2 * l 7)))))) ≤ 8 := by
    simpa [BelowDoubleHighest, inverseCartan, Fin.sum_univ_succ] using
      hbelow 7
  exact ⟨by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega⟩

theorem labelCode_injective_of_bound {l m : Label}
    (hl : CodeBound l) (hm : CodeBound m)
    (hcode : labelCode l = labelCode m) :
    l = m := by
  rcases hl with ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7⟩
  rcases hm with ⟨hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7⟩
  unfold labelCode at hcode
  have h0 : l 0 = m 0 := by omega
  have h1 : l 1 = m 1 := by omega
  have h2 : l 2 = m 2 := by omega
  have h3 : l 3 = m 3 := by omega
  have h4 : l 4 = m 4 := by omega
  have h5 : l 5 = m 5 := by omega
  have h6 : l 6 = m 6 := by omega
  have h7 : l 7 = m 7 := by omega
  funext i
  fin_cases i <;> assumption

theorem label_codeBound (i : Fin 40) : CodeBound (label i) := by
  fin_cases i <;>
    norm_num [CodeBound, label, TensorSquareData.datum,
      TensorSquareData.summands]

private theorem labelCode_index_injective :
    Function.Injective fun i : Fin 40 => labelCode (label i) := by
  decide

theorem label_injective : Function.Injective label := by
  intro i j hij
  apply labelCode_index_injective
  exact congrArg labelCode hij

theorem label_below (i : Fin 40) : BelowDoubleHighest (label i) := by
  fin_cases i <;>
    intro k <;>
    fin_cases k <;>
    decide

theorem exists_labelCode_eq (l : Label)
    (hbelow : BelowDoubleHighest l) :
    ∃ i : Fin 40, labelCode l = labelCode (label i) := by
  rcases labelCode_cases l hbelow with
    h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h
  · exact ⟨0, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨1, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨2, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨3, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨4, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨5, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨6, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨7, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨8, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨9, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨10, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨11, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨12, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨13, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨14, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨15, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨16, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨17, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨18, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨19, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨20, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨21, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨22, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨23, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨24, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨25, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨26, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨27, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨28, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨29, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨30, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨31, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨32, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨33, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨34, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨35, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨36, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨37, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨38, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩
  · exact ⟨39, by simpa [labelCode, label, TensorSquareData.datum,
      TensorSquareData.summands] using h⟩

theorem mem_label_of_below (l : Label) (hbelow : BelowDoubleHighest l) :
    ∃ i : Fin 40, l = label i := by
  obtain ⟨i, hcode⟩ := exists_labelCode_eq l hbelow
  exact ⟨i, labelCode_injective_of_bound
    (codeBound_of_below l hbelow) (label_codeBound i) hcode⟩

end Submission.TensorDominantCertificate
