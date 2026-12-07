import Submission.Port.RealIrreducible
import Submission.Obl.basin_graph_saturation_local_equations.Angles

/-!
# Access boxes cover all nearby escaping points

Uniform landing of the inverse Böttcher coordinate implies that every escaping point sufficiently
close to the parabolic point lies in a small logarithmic box at an angle landing there. The radius
of the box may depend on the landing angle. This covers every escaping point in a disc, including
components of the escaping set which do not themselves contain a terminal segment of a ray.
-/

namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open Submission.Obl.root_parabolic_basin_boettcher (Escapes)

variable {c z : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}

section Covering

variable (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
  (hfix : (Tantibar c)^[5] z = z)
  (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
  (hd : deriv ((Tantibar c)^[10]) z = 1)
  (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
  (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))

include hinj hfix hper hd hd2 ht

/-- Access boxes with individually chosen positive radii cover all escaping points near `z`. -/
theorem box_covering_variable (hb : IsBoettcher c b) {δ : ℂ → ℝ}
    (hδ : ∀ ξ ∈ anglesAt b z, 0 < δ ξ) :
    ∃ r > (0 : ℝ), ∀ v ∈ ball z r, Escapes c v →
      ∃ ξ ∈ anglesAt b z, ∃ Z : ℂ, 0 < Z.re ∧ ‖Z‖ < δ ξ ∧ b v = ξ * Complex.exp Z := by
  classical
  by_contra hfail
  have hseq : ∀ n : ℕ, ∃ v : ℂ, v ∈ ball z (1 / ((n : ℝ) + 1)) ∧ Escapes c v ∧
      ¬ ∃ ξ ∈ anglesAt b z, ∃ Z : ℂ,
        0 < Z.re ∧ ‖Z‖ < δ ξ ∧ b v = ξ * Complex.exp Z := by
    intro n
    by_contra! h
    apply hfail
    exact ⟨1 / ((n : ℝ) + 1), by positivity, h⟩
  choose v hv using hseq
  have hvlim : Tendsto v atTop (𝓝 z) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (mem_ball.mp (hv n).1).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hgz : green c b z = 0 := by
    have h := hb.green_iterate 5 z
    rw [hfix] at h
    norm_num at h
    linarith
  have hgn : Tendsto (fun n => green c b (v n)) atTop (𝓝 0) := by
    have h := (hb.continuous_green.tendsto z).comp hvlim
    rwa [hgz] at h
  have hbn : Tendsto (fun n => ‖b (v n)‖) atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp hgn
    rw [Real.exp_zero] at h
    apply h.congr
    intro n
    dsimp only [Function.comp_def]
    rw [green_of_escapes (hv n).2.1]
    exact Real.exp_log (lt_trans zero_lt_one (hb.one_lt_norm (hv n).2.1))
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto (fun n => ‖b (v n)‖) hbn).exists_norm_le
  have hbb : Bornology.IsBounded (range (fun n => b (v n))) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    simpa using hM ‖b (v n)‖ (mem_range_self n)
  obtain ⟨ξ, -, φ, hφ, hξlim⟩ := tendsto_subseq_of_bounded hbb
    (fun n => mem_range_self (f := fun k => b (v k)) n)
  have hξnorm : ‖ξ‖ = 1 :=
    tendsto_nhds_unique hξlim.norm (hbn.comp hφ.tendsto_atTop)
  obtain ⟨p, hp⟩ := hb.exists_landing hinj hfix hper hd hd2 ht hξnorm
  have hsymmlim : Tendsto (fun n => b.symm (b (v (φ n)))) atTop (𝓝 p) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨η, hη, hnear⟩ := hb.symm_near_landing hinj hfix hper hd hd2 ht hξnorm hp ε hε
    filter_upwards [hξlim.eventually_mem (ball_mem_nhds ξ hη)] with n hn
    exact hnear _ (hb.one_lt_norm (hv (φ n)).2.1) (by simpa [dist_eq_norm] using hn)
  have hvplim : Tendsto (fun n => v (φ n)) atTop (𝓝 p) :=
    hsymmlim.congr (fun n => b.left_inv (hb.mem_source (hv (φ n)).2.1))
  have hpz : p = z := tendsto_nhds_unique hvplim (hvlim.comp hφ.tendsto_atTop)
  have hξ : ξ ∈ anglesAt b z := ⟨hξnorm, hpz ▸ hp⟩
  have hξ0 : ξ ≠ 0 := by
    intro heq
    rw [heq, norm_zero] at hξnorm
    exact zero_ne_one hξnorm
  have hquot : Tendsto (fun n => b (v (φ n)) / ξ) atTop (𝓝 1) := by
    simpa only [Function.comp_def, div_self hξ0] using hξlim.div_const ξ
  have hlog : Tendsto (fun n => Complex.log (b (v (φ n)) / ξ)) atTop (𝓝 0) := by
    have h := hquot.clog (by simp : (1 : ℂ) ∈ Complex.slitPlane)
    simpa only [Complex.log_one] using h
  obtain ⟨n, hn⟩ := (hlog.norm.eventually (gt_mem_nhds (by simpa using hδ ξ hξ))).exists
  apply (hv (φ n)).2.2
  refine ⟨ξ, hξ, Complex.log (b (v (φ n)) / ξ), ?_, hn, ?_⟩
  · rw [Complex.log_re, norm_div, hξnorm, div_one]
    exact Real.log_pos (hb.one_lt_norm (hv (φ n)).2.1)
  · rw [Complex.exp_log (div_ne_zero (norm_pos_iff.mp
      (lt_trans zero_lt_one (hb.one_lt_norm (hv (φ n)).2.1))) hξ0)]
    exact (mul_div_cancel₀ _ hξ0).symm

/-- Uniform logarithmic boxes at the angles landing at `z` cover all nearby escaping points. -/
theorem box_covering (hb : IsBoettcher c b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > (0 : ℝ), ∀ v ∈ ball z r, Escapes c v →
      ∃ ξ ∈ anglesAt b z, ∃ Z : ℂ, 0 < Z.re ∧ ‖Z‖ < δ ∧ b v = ξ * Complex.exp Z :=
  box_covering_variable hinj hfix hper hd hd2 ht hb (fun _ _ => hδ)

end Covering

end Submission.Obl.basin_graph_saturation_local_equations
