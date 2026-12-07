import Submission.Port.RealIrreducible
import Mathlib

noncomputable section
open Filter Topology

namespace Submission.Obl.transit_gate_root_pair

lemma derivative_at_factor_root {F U : ℂ → ℂ} {s t : ℂ}
    (hF : DifferentiableAt ℂ F s) (hU : DifferentiableAt ℂ U s)
    (heq : ∀ᶠ w in 𝓝 s, F w - w = U w * ((w - s) * (w - t))) :
    deriv F s - 1 = U s * (s - t) := by
  have hh : HasDerivAt (fun w => U w * ((w - s) * (w - t)))
      (U s * (s - t)) s := by
    convert hU.hasDerivAt.mul (((hasDerivAt_id s).sub_const s).mul
      ((hasDerivAt_id s).sub_const t)) using 1 <;> simp <;> rfl
  exact ((hF.hasDerivAt.sub (hasDerivAt_id s)).unique
    (hh.congr_of_eventuallyEq heq))

lemma reciprocal_pair_bound {s t u v ls lt : ℂ} {K : ℝ}
    (hst : s ≠ t) (hu : u ≠ 0) (hv : v ≠ 0)
    (hs : ls - 1 = u * (s - t)) (ht : lt - 1 = v * (t - s))
    (hLip : ‖u⁻¹ - v⁻¹‖ ≤ K * ‖s - t‖) :
    ls ≠ 1 ∧ ‖(ls - 1)⁻¹ + (lt - 1)⁻¹‖ ≤ K := by
  have hst0 : s - t ≠ 0 := sub_ne_zero.mpr hst
  have hts0 : t - s ≠ 0 := sub_ne_zero.mpr hst.symm
  constructor
  · intro h
    have hn := mul_ne_zero hu hst0
    rw [← hs, h, sub_self] at hn
    exact hn rfl
  · have he : (ls - 1)⁻¹ + (lt - 1)⁻¹ = (u⁻¹ - v⁻¹) / (s - t) := by
      rw [hs, ht]
      field_simp
      <;> ring
    rw [he, norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr hst0)).2 hLip

end Submission.Obl.transit_gate_root_pair
