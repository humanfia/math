import Submission.Lib.CliffordScaleEnergy.Invert
import Submission.Lib.CliffordScaleEnergy.Source

/-! # Energy inversion on the fixed strip at positive scale

Two sign bounds suffice for a prescribed linearized equation. For a
variation F take Y in the negative plane so F+Y cancels both observations.
The test F+2Y cancels the mixed energy and controls the masses of F+Y and Y.
-/

open MeasureTheory Set
open Submission.Lib.CliffordAngular.Angular (Function2)
open Submission.Lib.CliffordWindow (strip rho)
open Submission.Lib.CliffordEnergy (amp)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordStripTrials (Margins)
set_option autoImplicit false
namespace Submission.Lib.CliffordScaleEnergy

variable {k : ℕ} {a f A F V : Function2} {t d : ℝ}

theorem estimate (hk : 3 ≤ k) (ha : Reference k a f) (ht : t ∈ Ioc (0:ℝ) 1)
    (hA : Amplitude A) (hm : Margins (1/100) A) (hF : Amplitude F)
    (hw : (∫ p in strip, density k p.1) ≤ 1)
    (hl : Lower k A) (hu : Upper k A) (he : Weak k f t d A F) :
    N k F ≤ 4/10^31*d^2 := by
  obtain ⟨Y,hy,h⟩ := correct hk hl hu hF
  rw [he Y hy.1] at h
  have e := h.trans (source_int hk ha ht hA hm hF.1.continuous hy.1.continuous hw d)
  linarith only [e,N_triangle hk hF.1.continuous hy.1.continuous,sq_nonneg d]

theorem inversion (hk : 3 ≤ k) (ha : Reference k a f) (ht : t ∈ Ioc (0:ℝ) 1)
    (hA : Amplitude A) (hm : Margins (1/100) A)
    (hw : (∫ p in strip, density k p.1) ≤ 1)
    (hw' : ∀ r ∈ Ioo (0:ℝ) 1, r*rho r ≤ 2*density k r)
    (hl : Lower k A) (hu : Upper k A)
    (he : ∀ V d, Linearized k f t A V d → Weak k f t d A (amp V)) :
    TrivialKernel k f t A ∧ ∀ V, Linearized k f t A V 1 → mass V ≤ 1/(10:ℝ)^30 := by
  constructor
  · intro V hV
    have h := estimate hk ha ht hA hm (amp_test hV.1) hw hl hu (he V 0 hV)
    exact N_zero hk hV.1 (le_antisymm (by simpa using h) (N_nonneg hk _))
  · intro V hV
    have h := estimate hk ha ht hA hm (amp_test hV.1) hw hl hu (he V 1 hV)
    linarith only [mass_le hk hV.1 hw', h]

end Submission.Lib.CliffordScaleEnergy
