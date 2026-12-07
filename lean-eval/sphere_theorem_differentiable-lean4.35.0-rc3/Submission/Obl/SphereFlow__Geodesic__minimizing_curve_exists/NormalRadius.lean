import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.NormalNeighborhood
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.QuadraticCauchySchwarz

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
namespace CoordinateSpray.NormalNeighborhood

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E}
  {U : Set E} {q : E} (N : NormalNeighborhood g Γ U q)

noncomputable def radius (z : E) : ℝ := Real.sqrt (N.radiusSq z)

noncomputable def unitRadial (z : E) : E := (N.radius z)⁻¹ • N.radialVelocity z

theorem radiusSq_nonneg (hpos : ∀ v : E, v ≠ 0 → 0 < g q v v) (z : E) :
    0 ≤ N.radiusSq z := positive_quadratic_nonneg (g q) hpos (N.chart.symm z)

theorem radiusSq_pos (hpos : ∀ v : E, v ≠ 0 → 0 < g q v v)
    {z : E} (hz : z ∈ N.chart.target) (hzq : z ≠ q) : 0 < N.radiusSq z := by
  apply hpos
  intro hlog
  apply hzq
  calc
    z = N.chart (N.chart.symm z) := (N.chart.right_inv hz).symm
    _ = N.chart 0 := congrArg N.chart hlog
    _ = q := N.chart_zero

theorem radius_pos (hpos : ∀ v : E, v ≠ 0 → 0 < g q v v)
    {z : E} (hz : z ∈ N.chart.target) (hzq : z ≠ q) : 0 < N.radius z :=
  Real.sqrt_pos.mpr (N.radiusSq_pos hpos hz hzq)

theorem radius_center : N.radius q = 0 := by
  simp only [radius, N.radiusSq_center, Real.sqrt_zero]

theorem radius_smooth (hpos : ∀ v : E, v ≠ 0 → 0 < g q v v) :
    ContDiffOn ℝ ∞ N.radius (N.chart.target \ {q}) := by
  intro z hz
  have hS := N.radiusSq_smooth.contDiffAt (N.chart.open_target.mem_nhds hz.1)
  exact ((Real.contDiffAt_sqrt (N.radiusSq_pos hpos hz.1 hz.2).ne').comp z hS).contDiffWithinAt

theorem unitRadial_smooth (hpos : ∀ v : E, v ≠ 0 → 0 < g q v v) :
    ContDiffOn ℝ ∞ N.unitRadial (N.chart.target \ {q}) := by
  exact ((N.radius_smooth hpos).inv (fun z hz => (N.radius_pos hpos hz.1 hz.2).ne')).smul
    (N.radialVelocity_smooth.mono sdiff_subset)

theorem radius_hasFDerivAt (hsymm : ∀ a b, g q a b = g q b a)
    (hpos : ∀ v : E, v ≠ 0 → 0 < g q v v)
    {z : E} (hz : z ∈ N.chart.target) (hzq : z ≠ q) :
    HasFDerivAt N.radius (g z (N.unitRadial z)) z := by
  have hspos := N.radiusSq_pos hpos hz hzq
  have hrpos := N.radius_pos hpos hz hzq
  have h := (Real.hasDerivAt_sqrt hspos.ne').comp_hasFDerivAt z
    (N.radiusSq_hasFDerivAt hsymm hz)
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro w
  change (1 / (2 * Real.sqrt (N.radiusSq z))) * (2 * g z (N.radialVelocity z) w) =
    g z ((N.radius z)⁻¹ • N.radialVelocity z) w
  simp only [map_smul, smul_apply, smul_eq_mul, radius]
  ring

theorem unitRadial_energy
    (hg : ∀ z ∈ U, DifferentiableAt ℝ g z)
    (hcompat : ∀ z ∈ U, ∀ a b c,
      fderiv ℝ g z a b c = g z (Γ z a b) c + g z b (Γ z a c))
    (hpos : ∀ v : E, v ≠ 0 → 0 < g q v v)
    {z : E} (hz : z ∈ N.chart.target) (hzq : z ≠ q) :
    g z (N.unitRadial z) (N.unitRadial z) = 1 := by
  have hr := N.radius_pos hpos hz hzq
  have hs := Real.sq_sqrt (N.radiusSq_pos hpos hz hzq).le
  change (N.radius z) ^ 2 = N.radiusSq z at hs
  simp only [unitRadial, map_smul, smul_apply, smul_eq_mul]
  rw [N.radialVelocity_energy hg hcompat hz, ← hs]
  field_simp
  <;> ring

/-- The ordinary distance potential has unit dual differential away from its center. -/
theorem radius_fderiv_le
    (hg : ∀ z ∈ U, DifferentiableAt ℝ g z)
    (hcompat : ∀ z ∈ U, ∀ a b c,
      fderiv ℝ g z a b c = g z (Γ z a b) c + g z b (Γ z a c))
    (hsymm : ∀ z ∈ U, ∀ a b, g z a b = g z b a)
    (hpos : ∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 < g z v v)
    {z : E} (hz : z ∈ N.chart.target) (hzq : z ≠ q) (w : E) :
    |fderiv ℝ N.radius z w| ≤ Real.sqrt (g z w w) := by
  have hq : q ∈ U := N.target_subset N.center_mem
  rw [(N.radius_hasFDerivAt (hsymm q hq) (hpos q hq) hz hzq).fderiv]
  have h := quadratic_cauchy_schwarz (g z) (hsymm z (N.target_subset hz))
    (hpos z (N.target_subset hz)) (N.unitRadial z) w
  rw [N.unitRadial_energy hg hcompat (hpos q hq) hz hzq, Real.sqrt_one, one_mul] at h
  exact h

end CoordinateSpray.NormalNeighborhood
end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
