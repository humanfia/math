import Submission.Lib.CliffordStripDrive
import Submission.Lib.CliffordGaussianLower
import Submission.Obl.Clifford__gaussianDriveEnergy.Weak
import Submission.Obl.Clifford__gaussianDriveEnergy.Localize

/-! # Gaussian drive energy

Use the two angular observations together with the negative trial plane.
The estimate keeps the parameter speed arbitrary to allow rescaling.
-/

set_option autoImplicit false

namespace Submission.Obl.Clifford__gaussianDriveEnergy

theorem lower (B : ℝ × ℝ → ℝ) (hb : Submission.Lib.CliffordTriangle.Triangle.Data B)
    (hw : Submission.Lib.CliffordWindow.Window B) :
    Submission.Lib.CliffordGaussianGap.Lower (1/100) B :=
  Submission.Lib.CliffordGaussianLower.lower hb hw

open Submission.Lib.CliffordStripDrive

theorem mass_bound {a A f V : ℝ × ℝ → ℝ} {t d : ℝ} (ha : Reference 1 a f)
    (ht : t ∈ Set.Ioc (0:ℝ) 1) (hu : Amplitude A) (hn : Near a A (1-t))
    (hs : Solves 1 f t A) (hv : Linearized 1 f t A V d) :
    mass V ≤ 7/10^36*d^2 :=
  Force.quantitative lower ha ht hu hn hs hv

end Submission.Obl.Clifford__gaussianDriveEnergy

theorem Submission.Clifford.gaussianDriveEnergy : ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference 1 a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves 1 f t A → Submission.Lib.CliffordStripDrive.TrivialKernel 1 f t A ∧ ∀ V : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized 1 f t A V 1 → Submission.Lib.CliffordStripDrive.mass V ≤ 1/(10:ℝ)^30 :=
  Submission.Obl.Clifford__gaussianDriveEnergy.Force.energy_of_lower
    Submission.Obl.Clifford__gaussianDriveEnergy.lower
