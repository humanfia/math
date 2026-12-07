import Submission.Obl.br3_obstacle_inward_rate_tuple_selection.TraceTransfer

namespace Submission.Obl.br3_obstacle_inward_rate_tuple_selection.TraceTransfer

open Filter Set MeasureTheory
open scoped Topology ENNReal

theorem isOpen_sideDomain (p : ℝ) (k : Fin 2) : IsOpen (sideDomain p k) := by
  unfold sideDomain Submission.Obl.br3_weak_contact_tangential_trace_identity.sideDomain
  split_ifs
  · exact (isOpen_lt continuous_norm continuous_const).and
      (isOpen_lt (by fun_prop) continuous_const)
  · exact (isOpen_lt continuous_norm continuous_const).and
      (isOpen_lt continuous_const (by fun_prop))

theorem sideDomain_nonempty (p : ℝ) (k : Fin 2) : (sideDomain p k).Nonempty := by
  by_cases hk : k = 0
  · refine ⟨(-(1 / 2), 0), ?_⟩
    norm_num [sideDomain, Submission.Obl.br3_weak_contact_tangential_trace_identity.sideDomain, hk, Prod.norm_def]
  · refine ⟨(1 / 2, 0), ?_⟩
    norm_num [sideDomain, Submission.Obl.br3_weak_contact_tangential_trace_identity.sideDomain, hk, Prod.norm_def]

/-- A pointwise lower bound is inherited by every frozen strong mean trace. -/
theorem halfTrace_ge_of_lower_bound {g : (ℝ × ℝ) → ℝ}
    {i u p t : ℝ} {k : Fin 2} (ht : HalfTrace g i u p t k)
    (hg : Measurable g) {M : ℝ} (hM : ∀ q, |g q| ≤ M)
    {γ : ℝ} (hlower : ∀ q, γ ≤ g q) : γ ≤ t := by
  have hfinite := sideDomain_finite p k
  have hpos := (isOpen_sideDomain p k).measure_pos volume (sideDomain_nonempty p k)
  have hV : 0 < volume.real (sideDomain p k) := ENNReal.toReal_pos hpos.ne' hfinite.ne
  have hcomparison (h : ℝ) : (γ - t) * volume.real (sideDomain p k) ≤
      ∫ q in sideDomain p k, |g ((i, u) + h • q) - t| := by
    have hci : IntegrableOn (fun _ : ℝ × ℝ => γ - t) (sideDomain p k) :=
      integrableOn_const hfinite.ne
    have hgi := integrableOn_error hg hM (i, u) h t hfinite
    have hle := integral_mono_ae hci hgi (Eventually.of_forall fun q =>
      (sub_le_sub_right (hlower ((i, u) + h • q)) t).trans (le_abs_self _))
    simpa only [setIntegral_const, smul_eq_mul, mul_comm] using hle
  have hzero : (γ - t) * volume.real (sideDomain p k) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall hcomparison)
  by_contra hnot
  exact (not_le_of_gt (mul_pos (sub_pos.mpr (lt_of_not_ge hnot)) hV)) hzero

end Submission.Obl.br3_obstacle_inward_rate_tuple_selection.TraceTransfer
