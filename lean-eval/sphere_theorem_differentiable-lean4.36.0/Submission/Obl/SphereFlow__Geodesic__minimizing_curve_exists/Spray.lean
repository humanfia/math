import Mathlib

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
namespace CoordinateSpray

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasDerivAt_fst {P : ℝ → E × E} {v : E × E} {t : ℝ} (h : HasDerivAt P v t) :
    HasDerivAt (fun s => (P s).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t h

theorem hasDerivAt_snd {P : ℝ → E × E} {v : E × E} {t : ℝ} (h : HasDerivAt P v t) :
    HasDerivAt (fun s => (P s).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t h

theorem hasDerivWithinAt_fst {P : ℝ → E × E} {v : E × E} {t : ℝ} {S : Set ℝ}
    (h : HasDerivWithinAt P v S t) : HasDerivWithinAt (fun s => (P s).1) v.1 S t :=
  (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t h

/-- The first-order vector field for the coordinate geodesic equation. -/
def spray (Γ : E → E →L[ℝ] E →L[ℝ] E) (p : E × E) : E × E :=
  (p.2, -Γ p.1 p.2 p.2)

/-- The linearization at a zero velocity, independent of the connection coefficients. -/
noncomputable def zeroVelocityLinearization : (E × E) →L[ℝ] (E × E) :=
  (ContinuousLinearMap.snd ℝ E E).prod 0

@[simp] theorem zeroVelocityLinearization_apply (p : E × E) :
    zeroVelocityLinearization p = (p.2, 0) := rfl

@[simp] theorem spray_zero (Γ : E → E →L[ℝ] E →L[ℝ] E) (q : E) :
    spray Γ (q, 0) = 0 := by simp [spray]

theorem linearization_square_zero (p : E × E) :
    zeroVelocityLinearization (zeroVelocityLinearization p) = 0 := rfl

theorem contDiffOn_spray {Γ : E → E →L[ℝ] E →L[ℝ] E} {U : Set E}
    (hΓ : ContDiffOn ℝ ∞ Γ U) : ContDiffOn ℝ ∞ (spray Γ) (U ×ˢ univ) := by
  have hg : ContDiffOn ℝ ∞ (fun p : E × E => Γ p.1) (U ×ˢ univ) :=
    hΓ.comp contDiffOn_fst (fun _ hp => hp.1)
  exact contDiffOn_snd.prodMk ((hg.clm_apply contDiffOn_snd).clm_apply contDiffOn_snd).neg

set_option backward.isDefEq.respectTransparency false in
theorem hasFDerivAt_zero {Γ : E → E →L[ℝ] E →L[ℝ] E} {q : E}
    (hΓ : DifferentiableAt ℝ Γ q) :
    HasFDerivAt (spray Γ) zeroVelocityLinearization (q, 0) := by
  have hfst : HasFDerivAt (Prod.fst : E × E → E) (ContinuousLinearMap.fst ℝ E E) (q, 0) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : E × E → E) (ContinuousLinearMap.snd ℝ E E) (q, 0) :=
    hasFDerivAt_snd
  have hg : HasFDerivAt (fun p : E × E => Γ p.1)
      ((fderiv ℝ Γ q).comp (ContinuousLinearMap.fst ℝ E E)) (q, 0) :=
    HasFDerivAt.comp (g := Γ) (f := Prod.fst) (q, (0 : E)) hΓ.hasFDerivAt hfst
  have h := hsnd.prodMk (((hg.clm_apply hsnd).clm_apply hsnd).neg)
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro p
  change (p.2, -(Γ q 0 p.2 + (Γ q p.2 + fderiv ℝ Γ q p.1 0) 0)) = (p.2, 0)
  simp only [map_zero, ContinuousLinearMap.zero_apply, zero_add, neg_zero]

end CoordinateSpray
end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
