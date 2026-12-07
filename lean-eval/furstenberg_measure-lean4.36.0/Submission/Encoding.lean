import Submission.Helpers

open Combinatorics

namespace Submission.Helpers

def wordEncode (d m : ℕ) (word : Fin m → Fin (d + 1)) : ℕ :=
  Nat.ofDigits (d + 1) (List.ofFn fun i => (word i : ℕ))

def lineStep (d m : ℕ) (line : Line (Fin (d + 1)) (Fin m)) : ℕ :=
  ∑ i, if line.idxFun i = none then (d + 1) ^ (i : ℕ) else 0

lemma wordEncode_eq_sum (d m : ℕ) (word : Fin m → Fin (d + 1)) :
    wordEncode d m word = ∑ i, (word i : ℕ) * (d + 1) ^ (i : ℕ) := by
  simp [wordEncode, Nat.ofDigits_eq_sum_mapIdx, List.mapIdx_eq_ofFn, List.sum_ofFn]

lemma wordEncode_lt_pow (d m : ℕ) (hd : 1 ≤ d) (word : Fin m → Fin (d + 1)) :
    wordEncode d m word < (d + 1) ^ m := by
  unfold wordEncode
  simpa using Nat.ofDigits_lt_base_pow_length (b := d + 1)
    (l := List.ofFn fun i => (word i : ℕ)) (by omega) (by
      simp only [List.forall_mem_ofFn_iff]
      intro i
      omega)

lemma wordEncode_line (d m : ℕ) (line : Line (Fin (d + 1)) (Fin m))
    (j : Fin (d + 1)) :
    wordEncode d m (line j) =
      wordEncode d m (line 0) + (j : ℕ) * lineStep d m line := by
  rw [wordEncode_eq_sum, wordEncode_eq_sum, lineStep, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : line.idxFun i with
  | none => simp [Line.coe_apply, h]
  | some a => simp [Line.coe_apply, h]

lemma lineStep_pos (d m : ℕ) (line : Line (Fin (d + 1)) (Fin m)) :
    0 < lineStep d m line := by
  obtain ⟨i, hi⟩ := line.proper
  apply Finset.sum_pos'
  · intro j _
    exact Nat.zero_le _
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    simp [hi]

lemma lineEndpoint_lt_pow (d m : ℕ) (hd : 1 ≤ d)
    (line : Line (Fin (d + 1)) (Fin m)) :
    wordEncode d m (line 0) + d * lineStep d m line < (d + 1) ^ m := by
  have h := wordEncode_lt_pow d m hd (line ⟨d, by omega⟩)
  rw [wordEncode_line] at h
  simpa using h

lemma lineEncodesProgression (E : Finset ℕ) (d m : ℕ) (hd : 1 ≤ d)
    (line : Line (Fin (d + 1)) (Fin m))
    (hline : ∀ j, wordEncode d m (line j) ∈ E) :
    ContainsProgression E ((d + 1) ^ m) d := by
  refine ⟨wordEncode d m (line 0), lineStep d m line, lineStep_pos d m line,
    lineEndpoint_lt_pow d m hd line, ?_⟩
  intro j hj
  rw [Finset.mem_Icc] at hj
  rw [← wordEncode_line d m line ⟨j, by omega⟩]
  exact hline ⟨j, by omega⟩

lemma wordEncode_injective (d m : ℕ) (hd : 1 ≤ d) :
    Function.Injective (wordEncode d m) := by
  intro first second h
  have first_mem : List.ofFn (fun i => (first i : ℕ)) ∈
      {digits : List ℕ | digits.length = m ∧ ∀ digit ∈ digits, digit < d + 1} := by
    simp only [Set.mem_ofPred_eq, List.length_ofFn, true_and,
      List.forall_mem_ofFn_iff]
    intro i
    exact (first i).isLt
  have second_mem : List.ofFn (fun i => (second i : ℕ)) ∈
      {digits : List ℕ | digits.length = m ∧ ∀ digit ∈ digits, digit < d + 1} := by
    simp only [Set.mem_ofPred_eq, List.length_ofFn, true_and,
      List.forall_mem_ofFn_iff]
    intro i
    exact (second i).isLt
  have lists_equal := Nat.injOn_ofDigits (by omega : 1 < d + 1) m
    first_mem second_mem h
  have values_equal : (fun i => (first i : ℕ)) = fun i => (second i : ℕ) :=
    List.ofFn_injective lists_equal
  funext i
  exact Fin.ext (congrFun values_equal i)

def wordEncodeFin (d m : ℕ) (hd : 1 ≤ d) :
    (Fin m → Fin (d + 1)) → Fin ((d + 1) ^ m) :=
  fun word => ⟨wordEncode d m word, wordEncode_lt_pow d m hd word⟩

lemma wordEncodeFin_bijective (d m : ℕ) (hd : 1 ≤ d) :
    Function.Bijective (wordEncodeFin d m hd) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro first second h
    apply wordEncode_injective d m hd
    exact Fin.ext_iff.mp h
  · simp

end Submission.Helpers
