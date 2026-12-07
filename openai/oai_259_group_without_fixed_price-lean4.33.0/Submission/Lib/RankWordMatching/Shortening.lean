/-
Adapted from: here:o007
Original signed-word and marked-cut helpers written in this workspace by x0029/x0088.
-/

import Submission.Lib.RankWordMatching.Matches

/-! Turning a long interval match into the word required in the rank argument. -/

namespace Submission.Lib.RankWordMatching

open Submission.Lib.FixedPriceRankInfrastructure

variable {n : ℕ}

/-- Once an interval of `P` matches at least 88 exterior letters of a
mixed row, trimming it to exactly 88 gives the complete shortening
conclusion. No bound on coefficient-word lengths in `P` is needed. -/
theorem shortening_of_null_word_match {G : Type*} [Group G]
    (A : Finset (Fin n)) (x : Fin n → G)
    (P pre Q post : Word (Fin n)) (hP : P = pre ++ Q ++ post)
    (R : Word (Fin n)) (hRlen : R.length = 100)
    (hRval : value x R = 1) (hRnodup : (R.map Prod.fst).Nodup)
    (hlarge : 91 ≤ (exterior A R).length)
    (a q b : Word (Fin n)) (hrow : R = a ++ q ++ b)
    (hmatch : GapMatch A x Q q)
    (hQ : 88 ≤ (exterior A Q).length) :
    ∃ pre Q post z : Word (Fin n),
      P = pre ++ Q ++ post ∧ 88 ≤ (exterior A Q).length ∧
      ((exterior A Q).map Prod.fst).Nodup ∧
      (∀ d, Q.head? = some d → d.1 ∉ A) ∧
      (∀ d, Q.getLast? = some d → d.1 ∉ A) ∧
      1 ≤ z.length ∧ z.length ≤ 12 ∧
      value x z = value x Q := by
  obtain ⟨Q₁, Q₂, q₁, q₂, hQQ, hqq, hm, he⟩ := hmatch.take_exterior 88 (by omega) hQ
  have hrow' : R = a ++ q₁ ++ (q₂ ++ b) := by
    simpa only [hqq, List.append_assoc] using hrow
  have heq : (exterior A q₁).length = 88 := by rw [← hm.exterior_eq, he]
  have htotal : a.length + q₁.length + (q₂ ++ b).length = 100 := by
    simpa only [List.length_append, hRlen] using congrArg List.length hrow'.symm
  have hproper : q₁.length < 100 := by
    by_contra hnot
    have haz : a = [] := List.length_eq_zero_iff.mp (by omega)
    have hqz : q₂ ++ b = [] := List.length_eq_zero_iff.mp (by omega)
    have hf : R = q₁ := by simpa [haz, hqz] using hrow'
    rw [hf, heq] at hlarge
    omega
  have hq₁long : 88 ≤ q₁.length := by
    have hb := length_exterior_le A q₁
    omega
  let z := inverseWord ((q₂ ++ b) ++ a)
  obtain ⟨hzpos, hzsmall⟩ := short_complement a q₁ (q₂ ++ b)
    (by rw [← hrow', hRlen]) hq₁long hproper
  have hzval : value x z = value x q₁ :=
    value_interval_complement x a q₁ (q₂ ++ b) (by rw [← hrow']; exact hRval)
  have hnrow := hRnodup
  rw [hrow', List.map_append, List.map_append] at hnrow
  have hnq : (q₁.map Prod.fst).Nodup := hnrow.of_append_left.of_append_right
  have hn : ((exterior A Q₁).map Prod.fst).Nodup := by
    rw [hm.exterior_eq]
    exact nodup_exterior_indices A q₁ hnq
  refine ⟨pre, Q₁, Q₂ ++ post, z, ?_, by omega, hn, hm.head_exterior,
    hm.last_exterior, hzpos, hzsmall, ?_⟩
  · simpa [hQQ, List.append_assoc] using hP
  · exact hzval.trans hm.value_eq.symm

/-- Specialization to a cyclic orientation of a row. -/
theorem shortening_of_long_match {G : Type*} [Group G]
    (c : Fin n → Fin 100 → Fin n) (A : Finset (Fin n)) (x : Fin n → G)
    (P pre Q post : Word (Fin n)) (hP : P = pre ++ Q ++ post)
    (t : Fin n) (hi : Function.Injective (c t))
    (hrel : value x (rowWord c t) = 1) (hlarge : 91 ≤ (rowColumns c t \ A).card)
    (positive : Bool) (start : ℕ) (a q b : Word (Fin n))
    (hrow : orientedRow c t positive start = a ++ q ++ b)
    (hmatch : GapMatch A x Q q) (hQ : 88 ≤ (exterior A Q).length) :
    ∃ pre Q post z : Word (Fin n),
      P = pre ++ Q ++ post ∧ 88 ≤ (exterior A Q).length ∧
      ((exterior A Q).map Prod.fst).Nodup ∧
      (∀ d, Q.head? = some d → d.1 ∉ A) ∧
      (∀ d, Q.getLast? = some d → d.1 ∉ A) ∧
      1 ≤ z.length ∧ z.length ≤ 12 ∧ value x z = value x Q := by
  exact shortening_of_null_word_match A x P pre Q post hP
    (orientedRow c t positive start) (length_orientedRow c t positive start)
    (value_orientedRow_of_value_eq_one c t x hrel positive start)
    (nodup_orientedRow_indices c t hi positive start)
    (by rwa [exterior_orientedRow_length c A t hi positive start]) a q b hrow hmatch hQ

end Submission.Lib.RankWordMatching
