import Mathlib

set_option maxSynthPendingDepth 3

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
namespace CoordinateVariation
open Set Filter
open scoped Topology
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- First derivative of a coordinate metric energy density. Here `v` is the
variation of the position and `w` the variation of the tangent. -/
noncomputable def firstDensity (G : F → F →L[ℝ] F →L[ℝ] ℝ)
    (p q v w : F) : ℝ :=
  fderiv ℝ G p v q q + G p w q + G p q w

/-- Second derivative, allowing nonzero variation acceleration `a` and tangent
acceleration `b`. Keeping these terms permits moving endpoints between charts. -/
noncomputable def secondDensity (G : F → F →L[ℝ] F →L[ℝ] ℝ)
    (p q v w a b : F) : ℝ :=
  fderiv ℝ (fderiv ℝ G) p v v q q + fderiv ℝ G p a q q +
    2 * fderiv ℝ G p v w q + 2 * fderiv ℝ G p v q w +
    2 * G p w w + G p b q + G p q b

/-- The first variation of a metric pairing, without symmetry assumptions. -/
theorem hasDerivAt_metric_density
    {G : F → F →L[ℝ] F →L[ℝ] ℝ} {p q : ℝ → F} {v w : F} {u : ℝ}
    (hG : HasFDerivAt G (fderiv ℝ G (p u)) (p u))
    (hp : HasDerivAt p v u) (hq : HasDerivAt q w u) :
    HasDerivAt (fun r => G (p r) (q r) (q r)) (firstDensity G (p u) (q u) v w) u := by
  have h := ((hG.comp_hasDerivAt u hp).clm_apply hq).clm_apply hq
  simpa only [firstDensity, Function.comp_def, add_apply] using h

/-- The second variation of a metric pairing in coordinates. -/
theorem hasDerivAt_firstDensity
    {G : F → F →L[ℝ] F →L[ℝ] ℝ} {p q v w : ℝ → F} {a b : F} {u : ℝ}
    (hG : HasFDerivAt G (fderiv ℝ G (p u)) (p u))
    (hD : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (p u)) (p u))
    (hp : HasDerivAt p (v u) u) (hq : HasDerivAt q (w u) u)
    (hv : HasDerivAt v a u) (hw : HasDerivAt w b u) :
    HasDerivAt (fun r => firstDensity G (p r) (q r) (v r) (w r))
      (secondDensity G (p u) (q u) (v u) (w u) a b) u := by
  have h₁ := (((hD.comp_hasDerivAt u hp).clm_apply hv).clm_apply hq).clm_apply hq
  have h₂ := ((hG.comp_hasDerivAt u hp).clm_apply hw).clm_apply hq
  have h₃ := ((hG.comp_hasDerivAt u hp).clm_apply hq).clm_apply hw
  convert (h₁.add h₂).add h₃ using 1
  · funext r
    rfl
  · simp only [secondDensity, Function.comp_apply, add_apply]
    ring

/-- Identifying the first density with the actual derivative on a neighbourhood
turns the preceding formula into a derivative of the derivative. -/
theorem hasDerivAt_deriv_metric_density
    {G : F → F →L[ℝ] F →L[ℝ] ℝ} {p q v w : ℝ → F} {a b : F} {u : ℝ}
    (hG : HasFDerivAt G (fderiv ℝ G (p u)) (p u))
    (hD : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (p u)) (p u))
    (hp : HasDerivAt p (v u) u) (hq : HasDerivAt q (w u) u)
    (hv : HasDerivAt v a u) (hw : HasDerivAt w b u)
    (hnear : ∀ᶠ r in 𝓝 u, HasFDerivAt G (fderiv ℝ G (p r)) (p r) ∧
      HasDerivAt p (v r) r ∧ HasDerivAt q (w r) r) :
    HasDerivAt (deriv (fun r => G (p r) (q r) (q r)))
      (secondDensity G (p u) (q u) (v u) (w u) a b) u := by
  apply (hasDerivAt_firstDensity hG hD hp hq hv hw).congr_of_eventuallyEq
  filter_upwards [hnear] with r hr
  exact (hasDerivAt_metric_density hr.1 hr.2.1 hr.2.2).deriv

end CoordinateVariation
end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
