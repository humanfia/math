import Submission.QJRecurrenceFormulaAChunk1341

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option maxHeartbeats 0

theorem jRecurrenceA_chunks_spec (i : Fin 14) :
    (listChunks128 jRecurrenceAFormula)[i.1]! =
      (listChunks128 jRecurrenceA)[i.1]! := by
  fin_cases i
  · simpa using jRecurrenceA_chunk_spec_00
  · simpa using jRecurrenceA_chunk_spec_01
  · simpa using jRecurrenceA_chunk_spec_02
  · simpa using jRecurrenceA_chunk_spec_03
  · simpa using jRecurrenceA_chunk_spec_04
  · simpa using jRecurrenceA_chunk_spec_05
  · simpa using jRecurrenceA_chunk_spec_06
  · simpa using jRecurrenceA_chunk_spec_07
  · simpa using jRecurrenceA_chunk_spec_08
  · simpa using jRecurrenceA_chunk_spec_09
  · simpa using jRecurrenceA_chunk_spec_10
  · simpa using jRecurrenceA_chunk_spec_11
  · simpa using jRecurrenceA_chunk_spec_12
  · simpa using jRecurrenceA_chunk_spec_13

theorem jRecurrenceA_spec : jRecurrenceAFormula = jRecurrenceA := by
  have hchunks :
      listChunks128 jRecurrenceAFormula = listChunks128 jRecurrenceA := by
    apply List.ext_get
    · simp [listChunks128_length]
    · intro i hleft hright
      have hi : i < 14 := by
        simpa [listChunks128_length] using hleft
      have h := jRecurrenceA_chunks_spec ⟨i, hi⟩
      rw [getElem!_pos _ i hleft, getElem!_pos _ i hright] at h
      exact h
  simpa only [listChunks128_flatten] using congrArg List.flatten hchunks

end Submission.Helpers
