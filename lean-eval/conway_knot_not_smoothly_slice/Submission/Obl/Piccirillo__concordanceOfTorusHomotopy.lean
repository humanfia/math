import Mathlib
import ChallengeDeps
import Submission.Lib.SolidTorusSlopes
import Submission.Obl.Piccirillo__sphereIsotopyOfHomotopy.Isotopy
import Submission.Obl.Piccirillo__concordanceOfTorusHomotopy.CyclicLift
import Submission.Obl.Piccirillo__concordanceOfTorusHomotopy.Rescale

/-! Extend a torus homeomorphism across a collar using its action on the cyclic
cover. The rescaled action extends over one boundary torus by the given map.
Straightening its germ on a disk fixes the opposite boundary pointwise. -/

namespace Submission.Obl.Piccirillo__concordanceOfTorusHomotopy

private theorem circleConcordance (b : CircleTorus ≃ₜ CircleTorus)
    (hb : ContinuousMap.Homotopic (.id CircleTorus) (b : C(CircleTorus, CircleTorus))) :
    ∃ H : Cylinder ≃ₜ Cylinder, (∀ p, H (0,p) = (0,b p)) ∧ ∀ p, H (1,p) = (1,p) := by
  obtain ⟨A,C,δ,hδ,hfix⟩ := CyclicLift.exists_corrected_cyclic_lift b hb
  let W (l : Circle) := (C.map l).symm.trans (A.recentered l)
  have hunit (p : CircleTorus) := A.cyclic_ne_zero p.1 p.2.coe_ne_zero
  apply shell_of_cyclic_lift b A.cyclic A.continuous_cyclic _ hunit _
    (fun l w => (C.map l).symm w) C.continuous_inv C.inverse_bound W _ hδ hfix
  · intro l q hq z
    exact A.cyclic_scale l hq z
  · intro p
    have hdir : direction (A.cyclic p.1 p.2) (hunit p) = CyclicLift.direction (A.cyclic p.1 p.2) := by
      apply Circle.ext
      rw [CyclicLift.direction_eq (hunit p)]
      simp [direction, Complex.real_smul, div_eq_inv_mul]
    rw [hdir]
    exact (A.project_cyclic p.1 p.2.coe_ne_zero).trans
      (congrArg b (CyclicLift.polar_circle p.1 p.2))
  · intro l w
    exact A.recentered_apply l ((C.map l).symm w)

end Submission.Obl.Piccirillo__concordanceOfTorusHomotopy

open Submission.Lib.SolidTorusSlopes (Torus)
open Submission.Obl.Piccirillo__concordanceOfTorusHomotopy

theorem Submission.Piccirillo.concordanceOfTorusHomotopy :
    ∀ b : Torus ≃ₜ Torus,
      ContinuousMap.Homotopic (ContinuousMap.id Torus) (b : C(Torus, Torus)) →
      ∃ K : (unitInterval × Torus) ≃ₜ (unitInterval × Torus),
        (∀ z : Torus, K (0, z) = (0, z)) ∧ ∀ z : Torus, K (1, z) = (1, b z) := by
  intro b hb
  let a := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let e := a.prodCongr a
  let c := (e.symm.trans b).trans e
  have hc := (Submission.Obl.Piccirillo__sphereIsotopyOfHomotopy.homotopic_conjugate e hb.symm).symm
  obtain ⟨H,h₀,h₁⟩ := circleConcordance c hc
  let j := unitInterval.symmHomeomorph.prodCongr e
  refine ⟨(j.trans H).trans j.symm, fun z => ?_, fun z => ?_⟩
  · change j.symm (H (unitInterval.symm 0, e z)) = (0,z)
    rw [unitInterval.symm_zero,h₁]
    exact Prod.ext unitInterval.symm_one (e.symm_apply_apply _)
  · change j.symm (H (unitInterval.symm 1, e z)) = (1,b z)
    rw [unitInterval.symm_one,h₀]
    refine Prod.ext unitInterval.symm_zero ?_
    change e.symm (e (b (e.symm (e z)))) = b z
    simp
