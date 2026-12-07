import Submission.Lib.MonopoleCurve
import Submission.Obl.Weinstein__hessianSpectralWindows.ActionVariation
import Submission.Obl.Weinstein__hessianSpectralWindows.ContactDivergence

/-! # Charge on the reducible locus -/

noncomputable section

namespace Submission.Obl.Weinstein__gradedMonopoleTubeCompactness

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__framedPrimitivePairing (framed_stokes framed_volume_finite)
open MeasureTheory Filter Set
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

omit [T2Space M] [CompactSpace M] [BorelSpace M] in
/-- In a unit adapted frame, the self-pairing of the contact form is twice the volume. -/
theorem contact_self_pairing :
    pairing g a (frameExterior g.frame a) = 2 * g.vol.real univ := by
  have hd := frameExterior_derivative g.frame a
  have hx (x : M) : ∑ j, g.frame.components a x j *
      g.frame.magnetic (frameExterior g.frame a) x j = 2 := by
    simp_rw [frame_magnetic_of_exterior _ hd, g.adapted,
      show ∀ z : ℝ, z * (2 * z) = 2 * z ^ 2 by intro; ring]
    rw [← Finset.mul_sum, g.unit, mul_one]
  simp only [pairing, hx, integral_const, smul_eq_mul, mul_comm]

/-- The charge of every reducible solution has the same quadratic dependence on the
coupling, including solutions whose potentials differ by a closed form. -/
theorem reducible_charge (h : OneForm I (M := M)) {r : ℝ} {u : Configuration I M}
    (hu : Solves g h r u) (hz : u.spinor = 0) :
    charge g h u = g.vol.real univ / 2 * r ^ 2 - pairing g h (frameExterior g.frame h) := by
  let : IsFiniteMeasure g.vol := framed_volume_finite g
  let da := frameExterior g.frame a
  let dh := frameExterior g.frame h
  have ha : IsExteriorDerivative I a da := frameExterior_derivative _ _
  have hh : IsExteriorDerivative I h dh := frameExterior_derivative _ _
  have iden (P : OneForm I (M := M)) (F : TwoForm I (M := M)) (hP : IsExteriorDerivative I P F) :
      2 * pairing g P u.curvature = 2 * pairing g P dh - r * pairing g P da := by
    have he := critical_magnetic_variation g ha hh hP hu
    rw [framed_stokes g hu.2.1 hP, framed_stokes g hh hP, framed_stokes g ha hP] at he
    have hz' : spinorMomentPair g P u = 0 := by
      simp [spinorMomentPair, hz, moment, realPair]
    rw [hz'] at he
    linarith
  have hP := iden u.potential u.curvature hu.2.1
  rw [framed_stokes g hu.2.1 hh, framed_stokes g hu.2.1 ha] at hP
  have h₁ := iden h dh hh
  have h₂ := iden a da ha
  rw [framed_stokes g hh ha] at h₁
  rw [show pairing g a da = 2 * g.vol.real univ from contact_self_pairing g] at h₂
  change pairing g u.potential u.curvature - 2 * pairing g h u.curvature =
    g.vol.real univ / 2 * r ^ 2 - pairing g h dh
  linear_combination hP / 2 - h₁ / 2 - r * h₂ / 4

/-- A fixed subquadratic bound misses the charge of every reducible on a tail. -/
theorem eventually_reducible_charge_gt [Nonempty M] (h : OneForm I (M := M)) (K : ℝ)
    {p : ℝ} (hp : p < 2) :
    ∀ᶠ r in atTop, ∀ u, Solves g h r u → u.spinor = 0 → K * r ^ p < |charge g h u| := by
  let : IsFiniteMeasure g.vol := framed_volume_finite g
  let : g.vol.IsOpenPosMeasure := framed_volume_open_pos g
  let C := pairing g h (frameExterior g.frame h)
  let V := g.vol.real univ / 2
  have hV : 0 < V := half_pos (measureReal_univ_pos (μ := g.vol))
  have hpow : Tendsto (fun r : ℝ => K * r ^ (p-2)) atTop (𝓝 0) := by
    simpa [neg_sub] using (tendsto_rpow_neg_atTop (sub_pos.mpr hp)).const_mul K
  have hconst : Tendsto (fun r : ℝ => C / r^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hs := (show Tendsto (fun r : ℝ => K * r ^ (p-2) + C / r^2) atTop (𝓝 0) by
    simpa using hpow.add hconst).eventually_lt_const hV
  filter_upwards [hs, eventually_gt_atTop (0 : ℝ)] with r hr hr0
  rw [Real.rpow_sub hr0, Real.rpow_two, ← mul_div_assoc, ← add_div,
    div_lt_iff₀ (sq_pos_of_pos hr0)] at hr
  intro u hu hz
  rw [reducible_charge g h hu hz]
  exact (lt_sub_iff_add_lt.mpr hr).trans_le (le_abs_self _)

end Submission.Obl.Weinstein__gradedMonopoleTubeCompactness
