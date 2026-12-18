import Submission.Obl.Clifford__triangleFirstBound.Kernel
import Submission.Lib.CliffordEven

/-! # Transferring the signed kernel test from the Gaussian triangle -/
open Submission.Lib
open Submission.Lib.CliffordAngular.Angular (Function2)
open Submission.Lib.CliffordTriangle.Triangle (Data Equation)
open Submission.Lib.CliffordWindow (Window)
open Submission.Obl.Clifford__triangleFirstBound (TrivialKernel angular_kernel reciprocal)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Positive

theorem from_triangle {A : Function2} (ha : Data A) (he : Equation 0 A)
    (_hw : Window A) (hi : TrivialKernel A) :
    ∃ H : CliffordProfile.Profile, CliffordProfile.Admissible H ∧ CliffordReturn.Transverse H ∧
      CliffordProfile.Solves 0 H ∧ CliffordReturn.Nondegenerate H := by
  obtain ⟨G,⟨hs,ho⟩,⟨ht,hr⟩,hg,hc'⟩ := CliffordTriangle.Triangle.produces ha he
  have hG : CliffordStrip.Regular G :=
    ⟨⟨hs,ho⟩,ht,fun z hz h => hr z.1 z.2 h hz.1 hz.2⟩
  have hed : ∀ w ∈ CliffordStrip.strip G, CliffordAngularCenter.defect 0 G w = 0 :=
    fun w h => hg w.1 w.2 h.1 h.2
  obtain ⟨m,hm⟩ := reciprocal ha hG.toSigned hc'
  exact ⟨_,CliffordAngularProfile.solution hG hed
    (angular_kernel ha hG.toSigned hc' hed hm hi) CliffordEven.signed_factor⟩

end Submission.Obl.Clifford__gaussianProfile.Positive
