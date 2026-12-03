import Mathlib

namespace Submission.Obl.hs304_exponential_chart

open Filter Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {k : ℕ}

/-- A gauge defect and a lower Lipschitz bound for an exponential chart imply
the bilinear error bound in coordinates, after shrinking its source. -/
lemma product_bound_of_gauge_defect (l : G → ℝ)
    (γ : EuclideanSpace ℝ (Fin k) → ℝ → G)
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin k)) G)
    (hc : Continuous (fun p : EuclideanSpace ℝ (Fin k) × ℝ => γ p.1 p.2))
    (hz : ∀ t, γ 0 t = 1) (he0 : 0 ∈ e.source)
    (he : ∀ v ∈ e.source, e v = γ v 1)
    (a ρ δ D : ℝ) (ha : 0 < a) (hρ : 0 < ρ) (hδ : 0 < δ) (hD : 0 ≤ D)
    (hsource : Metric.ball 0 ρ ⊆ e.source)
    (hlower : ∀ v w : EuclideanSpace ℝ (Fin k), ‖v‖ < ρ → ‖w‖ < ρ →
      a * ‖v - w‖ ≤ l ((γ v 1)⁻¹ * γ w 1))
    (hdefect : ∀ v w : EuclideanSpace ℝ (Fin k), ‖v‖ < δ → ‖w‖ < δ →
      l ((γ (v + w) 1)⁻¹ * (γ v 1 * γ w 1)) ≤ D * ‖v‖ * ‖w‖) :
    ∃ r B : ℝ, 0 < r ∧ Metric.ball 0 r ⊆ e.source ∧ 0 ≤ B ∧
      ∀ v w : EuclideanSpace ℝ (Fin k), ‖v‖ < r → ‖w‖ < r →
        e v * e w ∈ e.target ∧
          ‖e.symm (e v * e w) - (v + w)‖ ≤ B * ‖v‖ * ‖w‖ := by
  have hezero : e 0 = 1 := (he 0 he0).trans (hz 1)
  have heone : (1 : G) ∈ e.target := hezero ▸ e.map_source he0
  have hinv : e.symm (1 : G) = 0 := hezero ▸ e.left_inv he0
  let P : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) → G :=
    fun p => γ p.1 1 * γ p.2 1
  have hP : Continuous P :=
    (hc.comp (continuous_fst.prodMk continuous_const)).mul
      (hc.comp (continuous_snd.prodMk continuous_const))
  have hP0 : P (0, 0) = 1 := by simp [P, hz]
  have hWopen : IsOpen (e.target ∩ e.symm ⁻¹' Metric.ball 0 ρ) :=
    e.isOpen_inter_preimage_symm Metric.isOpen_ball
  have hW : e.target ∩ e.symm ⁻¹' Metric.ball 0 ρ ∈ nhds (P (0, 0)) := by
    apply hWopen.mem_nhds
    simp only [hP0, Set.mem_inter_iff, Set.mem_preimage, hinv]
    exact ⟨heone, by simpa using hρ⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hP.continuousAt.preimage_mem_nhds hW)
  let r := min ε (min δ (ρ / 3))
  have hr : 0 < r := lt_min hε (lt_min hδ (by positivity))
  have hrε : r ≤ ε := min_le_left _ _
  have hrδ : r ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hrρ : r ≤ ρ / 3 := (min_le_right _ _).trans (min_le_right _ _)
  have hrρ' : r ≤ ρ := by linarith
  refine ⟨r, D / a, hr, ?_, div_nonneg hD ha.le, ?_⟩
  · exact (Metric.ball_subset_ball hrρ').trans hsource
  · intro v w hv hw
    have hvρ := hv.trans_le hrρ'
    have hwρ := hw.trans_le hrρ'
    have hvs : v ∈ e.source := hsource (by simpa using hvρ)
    have hws : w ∈ e.source := hsource (by simpa using hwρ)
    have hpair : (v, w) ∈ Metric.ball (0, 0) ε := by
      simpa only [Metric.mem_ball, Prod.dist_eq, dist_zero_right, max_lt_iff] using
        And.intro (hv.trans_le hrε) (hw.trans_le hrε)
    have hprod := hball hpair
    change P (v, w) ∈ e.target ∩ e.symm ⁻¹' Metric.ball 0 ρ at hprod
    have hident : P (v, w) = e v * e w := by
      change γ v 1 * γ w 1 = e v * e w
      rw [he v hvs, he w hws]
    rw [hident] at hprod
    refine ⟨hprod.1, ?_⟩
    have hzρ : ‖e.symm (e v * e w)‖ < ρ := by simpa using hprod.2
    have hzsource := e.map_target hprod.1
    have hsum : ‖v + w‖ < ρ := by
      calc
        ‖v + w‖ ≤ ‖v‖ + ‖w‖ := norm_add_le _ _
        _ < r + r := add_lt_add hv hw
        _ ≤ ρ := by linarith
    have hl := hlower (v + w) (e.symm (e v * e w)) hsum hzρ
    have hzγ : γ (e.symm (e v * e w)) 1 = e v * e w :=
      (he _ hzsource).symm.trans (e.right_inv hprod.1)
    rw [hzγ] at hl
    have hb := hdefect v w (hv.trans_le hrδ) (hw.trans_le hrδ)
    rw [← he v hvs, ← he w hws] at hb
    have hbound : a * ‖e.symm (e v * e w) - (v + w)‖ ≤ D * ‖v‖ * ‖w‖ := by
      simpa only [norm_sub_rev] using hl.trans hb
    have hdiv : ‖e.symm (e v * e w) - (v + w)‖ ≤ (D * ‖v‖ * ‖w‖) / a :=
      (le_div_iff₀ ha).2 (by simpa only [mul_comm] using hbound)
    simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hdiv

end Submission.Obl.hs304_exponential_chart
