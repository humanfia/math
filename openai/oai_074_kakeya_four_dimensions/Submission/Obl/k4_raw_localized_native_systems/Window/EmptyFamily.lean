import Submission.Obl.k4_raw_localized_native_systems.RawWitnesses

namespace Submission.Obl.k4_raw_localized_native_systems.Window

open MeasureTheory
open Submission.Obl.k4_finite_width_output_exclusion

/-- The empty current subfamily needs no earlier labels or default tag. -/
theorem raw_support_empty {N χ d s m : ℝ} (hχ : 0 < χ) (hN : 2 ≤ N)
    (hpow : 2 ≤ N ^ χ) (R : Fin 0 → ENNReal) (law : Fin 0 → Measure Point)
    (b : Fin 0 → Line → Fin 5 → ℝ) : RawSupport N χ d s m 0 R law b := by
  refine ⟨hχ, hN, hpow, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
    Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
    Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
    Fin.elim0, Fin.elim0, ?_⟩
  simp

end Submission.Obl.k4_raw_localized_native_systems.Window
