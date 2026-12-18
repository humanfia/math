import Submission.Obl.Clifford__trialGrowth.Repair.Residual
import Submission.Obl.Clifford__trialGrowth.Repair.Growth
import Submission.Obl.Clifford__trialGrowth.Repair.WindowResult

/-! ## Estimates for the fixed triangle and square polynomials -/
open Set Submission.Lib.CliffordEllipse.Ellipse
open Submission.Lib.CliffordFixed (U G F)
open Submission.Lib.CliffordLaurent.Candidate (polynomial)
open Submission.Lib.CliffordAngular.Angular (jet)
open scoped ContDiff
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Repair

namespace High

theorem base_eq : base = Series.sectionAt Rounded.g Rounded.input 0 0 := by
  have he : (Rounded.g.unit : ℝ) = (2:ℝ)^248 := by
    norm_num [Rounded.g,Tensor.Grid.unit,Pack.bit_eq]
  funext p
  rw [base,table,← he]
  rfl

theorem residual_form :
    ∃ r, Deg 2720 r ∧ ∀ s x, polynomial s x (jet corrected (s,x)) =
      s * r (s,s^2*x) := residual degree_G

end High

theorem fixed_degree : Deg 300 U := High.G_eq ▸ High.degree_G

theorem fixed_smooth : ContDiff ℝ ∞ U ∧ ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ F :=
  ⟨fixed_degree.smooth,fixed_degree.smooth.comp (contDiff_fst.prodMk (contDiff_snd.pow 2)),
    High.corrected_eq ▸ High.smooth⟩

theorem fixed_fits : Submission.Lib.CliffordJetTable.Fits F :=
  High.corrected_eq ▸ High.fits_corrected

theorem fixed_growth : ∃ P, Growth 300 P ∧ (∀ s y : ℝ, P (s,y) = (G (s,y) : ℂ)) ∧
    ∀ p ∈ tube (7/20), ‖P p‖ ≤ 10 := by
  simpa only [High.G_eq,Continues,G] using High.tube_bound

theorem fixed_form : ∃ r, Deg 2720 r ∧
    ∀ s x, polynomial s x (jet F (s,x)) = s * r (s,s^2*x) :=
  residual fixed_degree

theorem fixed_residual {s x : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1)
    (h : |polynomial s x (jet (Series.sectionAt Rounded.g Rounded.input 0 0) (s,x))| ≤ 19/10^47) :
    |polynomial s x (jet F (s,x))| ≤ 2/10^46 := by
  rw [← High.base_eq] at h
  rw [← High.corrected_eq]
  exact High.uniform hs hx h

end Submission.Obl.Clifford__trialGrowth.Repair
