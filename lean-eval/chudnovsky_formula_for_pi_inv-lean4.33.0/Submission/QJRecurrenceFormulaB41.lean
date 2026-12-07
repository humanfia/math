import Submission.QJRecurrenceFormulaBChunk1341

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option maxHeartbeats 0

theorem jRecurrenceB_chunks_spec (i : Fin 14) :
    (listChunks128 jRecurrenceBFormula)[i.1]! =
      (listChunks128 jRecurrenceB)[i.1]! := by
  fin_cases i
  · simpa using jRecurrenceB_chunk_spec_00
  · simpa using jRecurrenceB_chunk_spec_01
  · simpa using jRecurrenceB_chunk_spec_02
  · simpa using jRecurrenceB_chunk_spec_03
  · simpa using jRecurrenceB_chunk_spec_04
  · simpa using jRecurrenceB_chunk_spec_05
  · simpa using jRecurrenceB_chunk_spec_06
  · simpa using jRecurrenceB_chunk_spec_07
  · simpa using jRecurrenceB_chunk_spec_08
  · simpa using jRecurrenceB_chunk_spec_09
  · simpa using jRecurrenceB_chunk_spec_10
  · simpa using jRecurrenceB_chunk_spec_11
  · simpa using jRecurrenceB_chunk_spec_12
  · simpa using jRecurrenceB_chunk_spec_13

theorem jRecurrenceB_spec : jRecurrenceBFormula = jRecurrenceB := by
  have hchunks :
      listChunks128 jRecurrenceBFormula = listChunks128 jRecurrenceB := by
    apply List.ext_get
    · simp [listChunks128_length]
    · intro i hleft hright
      have hi : i < 14 := by
        simpa [listChunks128_length] using hleft
      have h := jRecurrenceB_chunks_spec ⟨i, hi⟩
      rw [getElem!_pos _ i hleft, getElem!_pos _ i hright] at h
      exact h
  simpa only [listChunks128_flatten] using congrArg List.flatten hchunks

end Submission.Helpers
