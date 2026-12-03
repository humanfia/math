import Submission.Obl.br3_inward_smooth_realization_of_averaged_trace.Geometry

namespace Submission.Obl.br3_inward_smooth_realization_of_averaged_trace

open Set Filter Topology

/-- One cone clearance constant works over the entire characteristic plane. -/
theorem exists_inward_clearance {n : ℕ} (c : Fin n → ℝ) (hc : StrictMono c)
    (E : Finset (Fin n × Fin n)) (hE : ∀ e ∈ E, e.1 < e.2) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      Metric.ball (Pi.single (Fin.last n) (1 : ℝ)) r ⊆ cone c E ∧
      ∀ (t : ℝ) (q : ℝ × ℝ), 0 < t → 0 < q.2 → q.2 + t * (1 + r) < 1 →
        Metric.ball (plane c q + t • Pi.single (Fin.last n) 1) (t * r) ⊆
          {z | z ∈ cone c E ∧ z (Fin.last n) ∈ Ioo (0 : ℝ) 1} := by
  let e : Space n := Pi.single (Fin.last n) 1
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp (label_mem_interior_cone c hc E hE))
  refine ⟨min r₀ 1, lt_min hr₀ zero_lt_one, min_le_right _ _,
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball, ?_⟩
  intro t q ht hq hupper x hx
  have hdist : dist x (plane c q + t • e) < t * min r₀ 1 := hx
  have hnorm : ‖t⁻¹ • (x - plane c q) - e‖ =
      t⁻¹ * dist x (plane c q + t • e) := by
    have heq : t⁻¹ • (x - plane c q) - e =
        t⁻¹ • (x - (plane c q + t • e)) := by
      simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
      abel
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), dist_eq_norm]
  have hscaled : t⁻¹ • (x - plane c q) ∈ cone c E := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, hnorm]
    calc
      _ < t⁻¹ * (t * min r₀ 1) := mul_lt_mul_of_pos_left hdist (inv_pos.mpr ht)
      _ = min r₀ 1 := by field_simp
      _ ≤ r₀ := min_le_left _ _
  have hcone : x ∈ cone c E := by
    have hs := smul_mem_cone hscaled ht.le
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul] at hs
    have h := (add_plane_mem_cone_iff c E (x - plane c q) q).mpr hs
    simpa only [sub_add_cancel] using h
  have hcoord : |x (Fin.last n) - (q.2 + t)| < t * min r₀ 1 := by
    have hb := norm_le_pi_norm (x - (plane c q + t • e)) (Fin.last n)
    have heval : (x - (plane c q + t • e)) (Fin.last n) =
        x (Fin.last n) - (q.2 + t) := by simp [e, plane_last]
    rw [heval, Real.norm_eq_abs] at hb
    exact hb.trans_lt hdist
  refine ⟨hcone, ?_, ?_⟩
  · have hlow := (abs_lt.mp hcoord).1
    have htr := mul_le_mul_of_nonneg_left (min_le_right r₀ 1) ht.le
    nlinarith
  · have hhigh := (abs_lt.mp hcoord).2
    nlinarith

end Submission.Obl.br3_inward_smooth_realization_of_averaged_trace
