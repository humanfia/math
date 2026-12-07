import Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames.RailGrid

namespace Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

private theorem block0 : ∀ j : Fin 3, railTest (3 * 0 + j.val) = true := by decide +kernel
private theorem block1 : ∀ j : Fin 3, railTest (3 * 1 + j.val) = true := by decide +kernel
private theorem block2 : ∀ j : Fin 3, railTest (3 * 2 + j.val) = true := by decide +kernel
private theorem block3 : ∀ j : Fin 3, railTest (3 * 3 + j.val) = true := by decide +kernel
private theorem block4 : ∀ j : Fin 3, railTest (3 * 4 + j.val) = true := by decide +kernel
private theorem block5 : ∀ j : Fin 3, railTest (3 * 5 + j.val) = true := by decide +kernel
private theorem block6 : ∀ j : Fin 3, railTest (3 * 6 + j.val) = true := by decide +kernel
private theorem block7 : ∀ j : Fin 3, railTest (3 * 7 + j.val) = true := by decide +kernel
private theorem block8 : ∀ j : Fin 3, railTest (3 * 8 + j.val) = true := by decide +kernel
private theorem block9 : ∀ j : Fin 3, railTest (3 * 9 + j.val) = true := by decide +kernel
private theorem block10 : ∀ j : Fin 3, railTest (3 * 10 + j.val) = true := by decide +kernel

theorem rail_checks (j : ℕ) (hj : j < 33) : railTest j = true := by
  have blocks (k : ℕ) (hk : k < 11) : ∀ i : Fin 3, railTest (3 * k + i.val) = true := by
    interval_cases k
    · exact block0
    · exact block1
    · exact block2
    · exact block3
    · exact block4
    · exact block5
    · exact block6
    · exact block7
    · exact block8
    · exact block9
    · exact block10
  simpa only [Nat.div_add_mod] using blocks (j / 3) (by omega) ⟨j % 3, by omega⟩

end Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames
