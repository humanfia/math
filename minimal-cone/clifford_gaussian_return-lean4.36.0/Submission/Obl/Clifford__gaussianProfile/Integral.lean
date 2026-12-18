import Submission.Obl.Clifford__gaussianProfile.Costs
import Submission.Obl.Clifford__gaussianProfile.Positive
import Submission.Obl.Clifford__gaussianDriveEnergy
import Submission.Obl.Clifford__triangleGaussianKernel
import Submission.Lib.CliffordStripSeed

/-! # First-order continuation of a Gaussian reference -/
open Set Filter
open scoped Topology ContDiff
open Submission.Lib
open Submission.Lib.CliffordAngular.Angular (Function2)
open Submission.Lib.CliffordEnergy (amp)
open Submission.Lib.CliffordGaussianGap
open Submission.Lib.CliffordStripDrive
open Submission.Obl.Clifford__gaussianDriveEnergy (lower)
open Submission.Obl.Clifford__gaussianDriveEnergy.Force (weak sharpen)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Drive

variable {a f V : Function2} {t d : ℝ} {s : Leaf} {S : Set Position}

/-- The reference bounds and window suffice for an integral estimate, with
no distance to the reference assumed in the high derivatives. -/
theorem motion (r : Reference 1 a f) (ht : t ∈ Ioc (0:ℝ) 1)
    (hs : Solves 1 f t s.A) (hv : Linearized 1 f t s.A V d) :
    N (amp V) ≤ (69/10^37)*d^2 := by
  have hA := s.matchG.data
  have hM := s.range.margin
  have hF := CliffordScaleEnergy.amp_test hv.1
  have hc := drive_continuous r.smooth s.amp.1.continuous hF.1.continuous t d
  have hi := inverse hA hM.window (by norm_num : (0:ℝ) < 1/100) le_rfl
    (lower s.A hA hM.window) (F := amp V) hF (normSq_integrable hc)
    (weak f t _ r.smooth s.amp hM hs V d hv)
  have hu := sharpen r ht hM s.amp.1.continuous hF.1.continuous d
  linarith only [hi,hu,sq_nonneg d]

theorem inversion (r : Reference 1 a f) (ht : t ∈ Ioc (0:ℝ) 1)
    (hs : Solves 1 f t s.A) : Invert 20 f t s.A := by
  constructor
  · intro V hv
    refine amp_zero hv.1 (le_antisymm ?_ (mass_nonneg _))
    simpa using motion r ht hs hv
  · intro V hv
    have H := motion r ht hs hv
    norm_num [amp_mass] at H ⊢
    exact H

theorem reference (r : CliffordStripSeed.Seed a f) : Reference 1 a f := by
  refine ⟨r.amplitude,r.smooth,r.odd,fun j hj p hp => (r.small j hj p hp).le,?_,r.room⟩
  have hm := (r.room a r.amplitude fun j _ p _ => by
    simp only [sub_self,norm_zero,allowance]; positivity).1
  intro p hp
  have hn := CliffordStripSpeed.speedSq_pos le_rfl (by norm_num) r.amplitude.1 hm hp
  unfold defect
  rw [show CliffordProfile.scale 1 = 0 by simp [CliffordProfile.scale],one_mul,
    show (p.1,CliffordSupport.Quadratic.T a p) = CliffordTriangle.Triangle.chart a p from rfl,
    ← r.start p hp,CliffordStripSeed.raw,div_mul_cancel₀ _ (pow_ne_zero 3
      (Real.sqrt_pos.mpr hn).ne'),sub_self]

theorem complete {n : ℕ} (r : Reference 1 a f) (h : Barrier n a f S)
    (hk : ∀ t ∈ Ioc (0:ℝ) 1, ∀ s : Leaf, Solves 1 f t s.A →
      mass (s.A-a) ≤ budget n t ^ 2 → Invert n f t s.A) :
    ∃ H : CliffordProfile.Profile, CliffordProfile.Admissible H ∧ CliffordReturn.Transverse H ∧
      CliffordProfile.Solves 0 H ∧ CliffordReturn.Nondegenerate H := by
  obtain ⟨s,_,hs,_⟩ := (contact h r hk).2
  have he : CliffordSupport.Quadratic.Triangle 0 s.A := by
    intro x y _ hx hy
    simpa [defect,CliffordProfile.scale] using hs (x,y) ⟨hy,hx⟩
  have hw := s.range.margin.window
  have ha := s.matchG.data
  exact Positive.from_triangle ha ((CliffordStripModel.Scalar.iff_equation 0 ha.smooth).mp he)
    hw (Submission.Clifford.triangleGaussianKernel s.A ha he hw)

end Submission.Obl.Clifford__gaussianProfile.Drive
