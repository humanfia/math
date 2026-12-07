import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.MorseParameter
import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.Hessian
import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.SaddleChart
import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.SaddleBox

namespace Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion

open Submission.Lib.RibbonSurface LeanEval.KnotTheory Function Set Filter Metric
open scoped ContDiff Topology

/-- Obtain smooth signed-square coordinates on a spatial projection patch
from a chart assumed smooth only at the critical point. -/
theorem prepare_saddle {d : ℕ} {F : Plane → R3 × ℝ}
    (sF : ContDiff ℝ ∞ F) (inj : InjOn F (domain d))
    (imm : ∀ x ∈ domain d, Injective (fderiv ℝ F x))
    (floor : ∀ x ∈ domain d, 0 ≤ (F x).2 ∧ ((F x).2 = 0 ↔ x ∈ rim d))
    {p : Plane} (hp : p ∈ domain d) (pos : 0 < (F p).2)
    {φ : Plane → Plane} (center : φ p = 0) (smooth : ContDiffAt ℝ ∞ φ p)
    (rank : Bijective (fderiv ℝ φ p))
    (form : ∀ᶠ x in 𝓝 p, (F x).2 = (F p).2 - (φ x).1^2 + (φ x).2^2) :
    Nonempty (SaddleBox (domain d) F p) := by
  let h := Prod.snd ∘ F
  have sh : ContDiff ℝ ∞ h := sF.snd
  have signed : ∀ᶠ x in 𝓝 p, h x = h p - (φ x).1^2 + (1:ℝ)*(φ x).2^2 := by
    simpa [h] using form
  have critical := (critical_in_signed_chart one_ne_zero center smooth rank signed).self_of_nhds.mpr rfl
  obtain ⟨P⟩ := projectionPatch_at_critical (Submission.Lib.BranchedCoverSheets.domain_compact d)
    sF inj hp (imm p hp) critical
  obtain ⟨nondeg,neg,w,positive⟩ := saddle_hessian (h := h) sh smooth center rank form
  obtain ⟨m⟩ := morse_parameter sh critical nondeg neg
  have germ : ∀ᶠ x in 𝓝 p, h x = h p - (m.coord x).1^2 + m.sign*(m.coord x).2^2 := by
    have tc : Tendsto m.coord (𝓝 p) (𝓝 0) := m.coord_center ▸ m.smooth_coord.continuous.continuousAt
    filter_upwards [tc.eventually m.height,m.left] with x eh el
    rwa [el] at eh
  have sign : m.sign = 1 := m.sign_eq.resolve_right fun e => by
    have eq := signed_chart_hessian sh m.smooth_coord.contDiffAt m.coord_center germ w w
    rw [e] at eq
    nlinarith [sq_nonneg (fderiv ℝ m.coord p w).1, sq_nonneg (fderiv ℝ m.coord p w).2]
  have inside := Submission.Lib.BranchedCoverSheets.interior_nhds hp (fun e => pos.ne' ((floor p hp).2.mpr e))
  apply saddleBox_of_germs P sF (mem_interior_iff_mem_nhds.mpr inside) pos m.smooth_coord
    m.smooth_point m.coord_center m.point_origin m.left m.right
  filter_upwards [m.height] with z hz
  change h (m.point z) = h p + (z.2 ^ 2 - z.1 ^ 2)
  rw [hz,sign]
  ring

end Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion
