import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.CriticalSlit
import Submission.Obl.attachment_periodic_access_height.RaySeparation
-- v4.36 port: heartbeats
set_option maxHeartbeats 4000000

/-!
# External angle coordinates above the critical potential
-/

open Complex Set Filter Topology Function Metric
open scoped ComplexConjugate Real
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

lemma rpt_div_rpt (u v θ φ : ℝ) : rpt u θ / rpt v φ = rpt (u - v) (θ - φ) := by
  unfold rpt
  rw [← Complex.exp_sub]
  congr 1
  push_cast
  ring

lemma rpt_conj_sq (u θ : ℝ) : conj (rpt u θ) ^ 2 = rpt (2 * u) (-2 * θ) := by
  unfold rpt
  rw [← Complex.exp_conj, pow_two, ← Complex.exp_add]
  congr 1
  simp only [map_add, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma rpt_add_half (u θ : ℝ) : rpt u (θ + 1 / 2) = -rpt u θ := by
  unfold rpt
  rw [show ((u : ℂ) + 2 * π * ((θ + 1 / 2 : ℝ) : ℂ) * I) =
    ((u : ℂ) + 2 * π * θ * I) + π * I by push_cast; ring]
  exact Complex.exp_add_pi_mul_I _

lemma rpt_positive_real_angle {u θ : ℝ} (hi : (rpt u θ).im = 0)
    (hr : 0 < (rpt u θ).re) : ∃ n : ℤ, θ = n := by
  have he : rpt u θ = ((rpt u θ).re : ℂ) := by
    apply Complex.ext <;> simp [hi]
  have hn : (rpt u θ).re = Real.exp u := by
    have hh := norm_rpt u θ
    rwa [he, Complex.norm_of_nonneg hr.le] at hh
  have hexp : Complex.exp ((u : ℂ) + 2 * π * θ * I) = Complex.exp (u : ℂ) := by
    change rpt u θ = _
    rw [he, hn, Complex.ofReal_exp]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  refine ⟨n, ?_⟩
  have hIm := congrArg Complex.im hn
  simp at hIm
  nlinarith [Real.pi_pos]

lemma rpt_mem_target_of_green_lt {c : ℂ} {u : ℝ} (hu : green c 0 < u) (θ : ℝ) :
    rpt u θ ∈ (bchart c).target := by
  rw [bchart_target]
  change Real.exp (green c 0) < ‖rpt u θ‖
  rw [norm_rpt, Real.exp_lt_exp]
  exact hu

lemma bpt_mem_source_of_green_lt {c : ℂ} {u : ℝ} (hu : green c 0 < u) (θ : ℝ) :
    bpt c u θ ∈ (bchart c).source :=
  (bchart c).map_target (rpt_mem_target_of_green_lt hu θ)

lemma bchart_bpt_of_green_lt {c : ℂ} {u : ℝ} (hu : green c 0 < u) (θ : ℝ) :
    bchart c (bpt c u θ) = rpt u θ :=
  (bchart c).right_inv (rpt_mem_target_of_green_lt hu θ)

lemma green_bpt_of_green_lt {c : ℂ} {u : ℝ} (hu : green c 0 < u) (θ : ℝ) :
    green c (bpt c u θ) = u := by
  rw [green_eq_log_bchart c _ (bpt_mem_source_of_green_lt hu θ),
    bchart_bpt_of_green_lt hu, norm_rpt, Real.log_exp]

lemma bpt_ne_zero_of_green_lt {c : ℂ} {u : ℝ} (hu : green c 0 < u) (θ : ℝ) :
    bpt c u θ ≠ 0 := by
  intro hz
  have hg := green_bpt_of_green_lt hu θ
  rw [hz] at hg
  exact lt_irrefl _ (hg ▸ hu)

lemma continuous_bpt_angle_of_green_lt {c : ℂ} {u : ℝ} (hu : green c 0 < u) :
    Continuous (bpt c u) := by
  have h1 : Continuous (fun θ : ℝ => rpt u θ) := by
    unfold rpt
    fun_prop
  have h2 := (bchart c).continuousOn_symm.comp_continuous h1 (rpt_mem_target_of_green_lt hu)
  exact h2

lemma bott_neg {c w : ℂ} (hw : w ∈ bdom c) : bott c (-w) = -bott c w := by
  rw [bott, inv_neg, rpsi_neg (inv_mem_rdom_of_mem_bdom hw), inv_neg]
  rfl

lemma bchart_neg {c w : ℂ} (hw : w ∈ (bchart c).source) : bchart c (-w) = -bchart c w := by
  rw [bchart_source] at hw
  rw [bchart_apply, bchart_apply, bott_neg hw]

lemma bpt_add_half {c : ℂ} {u : ℝ} (hu : green c 0 < u) (θ : ℝ) :
    bpt c u (θ + 1 / 2) = -bpt c u θ := by
  have hs := bpt_mem_source_of_green_lt hu θ
  apply (bchart c).injOn (bpt_mem_source_of_green_lt hu (θ + 1 / 2))
    (by rw [bchart_source, mem_ofPred_eq, green_neg, green_bpt_of_green_lt hu]; exact hu)
  rw [bchart_bpt_of_green_lt hu, bchart_neg hs, bchart_bpt_of_green_lt hu, rpt_add_half]

lemma bchart_tantibar_bpt {c : ℂ} {u : ℝ} (hu : green c 0 < u) (θ : ℝ) :
    bchart c (Tantibar c (bpt c u θ)) = rpt (2 * u) (-2 * θ) := by
  have hs := bpt_mem_source_of_green_lt hu θ
  rw [bchart_source] at hs
  rw [bchart_apply, bott_tantibar hs, ← bchart_apply, bchart_bpt_of_green_lt hu, rpt_conj_sq]

/-- An external point maps into the critical-value cut only at a critical
angle, characterized by an integral turn. -/
lemma integral_angle_of_tantibar_bpt_mem_cut {c : ℂ} {u φ θ : ℝ}
    (hu : green c 0 < u) (hφ : ppar c = rpt (2 * green c 0) φ)
    (hz : Tantibar c (bpt c u θ) ∈ criticalCut c) :
    ∃ n : ℤ, -2 * θ - φ = n := by
  have he : bchart c (Tantibar c (bpt c u θ)) / ppar c =
      rpt (2 * u - 2 * green c 0) (-2 * θ - φ) := by
    rw [bchart_tantibar_bpt hu, hφ, rpt_div_rpt]
  apply rpt_positive_real_angle
  · rw [← he]
    exact hz.2.1
  · rw [← he]
    exact zero_lt_one.trans_le hz.2.2

lemma tantibar_bpt_mem_slit_of_angle {c : ℂ} {u φ θ T : ℝ}
    (hu : green c 0 < u) (hφ : ppar c = rpt (2 * green c 0) φ)
    (hT : 2 * u < T) (hθ : ∀ n : ℤ, -2 * θ - φ ≠ n) :
    Tantibar c (bpt c u θ) ∈ criticalSlitDomain c T := by
  refine ⟨?_, ?_⟩
  · change green c (Tantibar c (bpt c u θ)) < T
    rw [green_tantibar, green_bpt_of_green_lt hu]
    exact hT
  · intro hh
    obtain ⟨n, hn⟩ := integral_angle_of_tantibar_bpt_mem_cut hu hφ hh
    exact hθ n hn

end Submission.Obl.attachment_periodic_access_height
