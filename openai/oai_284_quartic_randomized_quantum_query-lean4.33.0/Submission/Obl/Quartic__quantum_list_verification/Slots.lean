import Mathlib

set_option autoImplicit false

namespace Submission.Obl.Quartic__quantum_list_verification

/-- Pad a finite candidate list to a fixed number of slots. -/
theorem exists_slots {α : Type*} {m r : ℕ} (output : α → Finset (Fin m))
    (hm : 1 ≤ m) (hcard : ∀ s, (output s).card ≤ r) :
    ∃ slots : α → Fin r → Fin m, ∀ s i, i ∈ output s → ∃ j, slots s j = i := by
  classical
  let i₀ : Fin m := ⟨0, by omega⟩
  let slots := fun (s : α) (j : Fin r) => ((output s).toList[j.val]?).getD i₀
  refine ⟨slots, ?_⟩
  intro s i hi
  have hmem : i ∈ (output s).toList := by simpa using hi
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
  have hklt : k < (output s).toList.length := List.getElem?_eq_some_iff.mp hk |>.1
  let j : Fin r := ⟨k, lt_of_lt_of_le hklt (by simpa using hcard s)⟩
  refine ⟨j, ?_⟩
  simp [slots, j, hk]

end Submission.Obl.Quartic__quantum_list_verification
