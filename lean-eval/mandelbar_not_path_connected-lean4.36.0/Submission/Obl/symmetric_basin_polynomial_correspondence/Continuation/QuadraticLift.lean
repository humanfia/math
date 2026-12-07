import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.PrimitiveIntersection

open Set Filter Function Topology Metric

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- A holomorphic parametrization whose image lies in a primitive quadratic
branch lifts holomorphically to its normalization, including at a cusp. -/
theorem analytic_lift_through_quadratic_pair {p q v : ℂ → ℂ} {R : ℝ}
    (hp : AnalyticAt ℂ p 0) (hp0 : p 0 = 0) (hq : AnalyticAt ℂ q 0)
    (hv : AnalyticOnNhd ℂ v (ball 0 R))
    (hi : InjOn (fun t : ℂ => (t ^ 2, v t)) (ball 0 R))
    (himage : ∀ᶠ w in 𝓝 (0 : ℂ), ∃ t : ℂ, ‖t‖ < R ∧ t ^ 2 = p w ∧ v t = q w) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), ψ w ^ 2 = p w ∧ v (ψ w) = q w := by
  classical
  obtain ⟨W, hW, hWo, h0W⟩ := _root_.mem_nhds_iff.mp
    ((hp.eventually_analyticAt.and hq.eventually_analyticAt).and himage)
  let ψ : ℂ → ℂ := fun w => if hw : w ∈ W then ((hW hw).2).choose else 0
  have hL (w : ℂ) (hw : w ∈ W) : ‖ψ w‖ < R ∧ ψ w ^ 2 = p w ∧ v (ψ w) = q w := by
    simpa only [ψ, dite_eq_left hw] using ((hW hw).2).choose_spec
  have hψ0 : ψ 0 = 0 := sq_eq_zero_iff.mp ((hL 0 h0W).2.1.trans hp0)
  have hψcont : ContinuousAt ψ 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hep : ∀ᶠ w in 𝓝 (0 : ℂ), ‖p w‖ < ε ^ 2 :=
      hp.continuousAt.norm.eventually_lt_const (by
        change ‖p 0‖ < ε ^ 2
        rw [hp0, norm_zero]
        positivity)
    obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff.mp
      (inter_mem (hWo.mem_nhds h0W) hep)
    refine ⟨δ, hδ, ?_⟩
    intro w hw
    obtain ⟨hwW, hwp⟩ := hδp hw
    change ‖p w‖ < ε ^ 2 at hwp
    have hn : ‖ψ w‖ ^ 2 = ‖p w‖ := by rw [← norm_pow, (hL w hwW).2.1]
    rw [hψ0, dist_zero_right]
    nlinarith [norm_nonneg (ψ w)]
  have hψan (w : ℂ) (hw : w ∈ W) (hpw : p w ≠ 0) : AnalyticAt ℂ ψ w := by
    have ht0 : ψ w ≠ 0 := by
      intro h
      exact hpw (by simpa only [h, zero_pow two_ne_zero] using (hL w hw).2.1.symm)
    have htR : ψ w ∈ ball (0 : ℂ) R := by simpa only [mem_ball_zero_iff] using (hL w hw).1
    have hntR : -ψ w ∈ ball (0 : ℂ) R := by
      simpa only [mem_ball_zero_iff, norm_neg] using (hL w hw).1
    have hpow : AnalyticAt ℂ (fun t : ℂ => t ^ 2) (ψ w) := analyticAt_id.pow 2
    have hd : deriv (fun t : ℂ => t ^ 2) (ψ w) ≠ 0 := by
      simpa using mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) ht0
    obtain ⟨φ, htφ, hφ, hφa, hφsa⟩ := RS.AnalyticAt.exists_openPartialHomeomorph hpow hd
    have hφw : φ (ψ w) = p w := (hφ (ψ w) htφ).trans (hL w hw).2.1
    have hpφ : p w ∈ φ.target := hφw ▸ φ.map_source htφ
    let r : ℂ → ℂ := fun u => φ.symm (p u)
    have hrw : r w = ψ w := by
      dsimp [r]
      rw [← hφw, φ.left_inv htφ]
    have hra : AnalyticAt ℂ r w := (hφsa _ hpφ).comp (hW hw).1.1
    have hgap : q w ≠ v (-r w) := by
      intro he
      have heq : ψ w = -ψ w := hi htR hntR (Prod.ext (by simp) (by
        change v (ψ w) = v (-ψ w)
        rw [(hL w hw).2.2, ← hrw]
        exact he))
      apply ht0
      linear_combination heq / 2
    have hvc : ContinuousAt (fun u => v (-r u)) w :=
      (hv _ (by simpa only [hrw] using hntR)).continuousAt.comp hra.neg.continuousAt
    have hgape : ∀ᶠ u in 𝓝 w, q u ≠ v (-r u) := by
      have hd := (hW hw).1.2.continuousAt.sub hvc
      filter_upwards [hd.eventually_ne (sub_ne_zero.mpr hgap)] with u hu
      exact sub_ne_zero.mp hu
    have hpφe : ∀ᶠ u in 𝓝 w, p u ∈ φ.target :=
      (hW hw).1.1.continuousAt.tendsto.eventually (φ.open_target.mem_nhds hpφ)
    apply hra.congr
    filter_upwards [hWo.mem_nhds hw, hpφe, hgape] with u hu hup hug
    have hrpow : r u ^ 2 = p u :=
      (hφ (φ.symm (p u)) (φ.map_target hup)).symm.trans (φ.right_inv hup)
    have hs : ψ u ^ 2 = r u ^ 2 := (hL u hu).2.1.trans hrpow.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
    · exact h.symm
    · exact (hug ((hL u hu).2.2.symm.trans (congrArg v h))).elim
  have hψa0 : AnalyticAt ℂ ψ 0 := by
    rcases hp.eventually_eq_zero_or_eventually_ne_zero with he | hn
    · apply (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) 0).congr
      filter_upwards [hWo.mem_nhds h0W, he] with w hw hwp
      exact (sq_eq_zero_iff.mp ((hL w hw).2.1.trans hwp)).symm
    · apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ hψcont
      have heW : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ∈ W :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds (hWo.mem_nhds h0W)
      filter_upwards [hn, heW] with w hw hwW
      exact (hψan w hwW hw).differentiableAt
  refine ⟨ψ, hψa0, hψ0, ?_⟩
  filter_upwards [hWo.mem_nhds h0W] with w hw
  exact (hL w hw).2

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
