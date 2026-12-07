import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.EscapingInverseBranches

-- v4.36 port: noncomputable section
noncomputable section


/-!
# A bounded slit domain containing the critical sublevel

For angle comparisons the inverse branches must also reach the external
Böttcher collar. Remove the outward critical-value ray from a larger
bounded Green sublevel, then use the same moving-cut logarithm construction.
-/

open Complex Set Filter Topology Function Metric
open scoped ComplexConjugate unitInterval
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

/-- The outward critical-value ray, including the critical value. -/
def criticalCut (c : ℂ) : Set ℂ :=
  {z | 2 * green c 0 ≤ green c z ∧
    (bchart c z / ppar c).im = 0 ∧ 1 ≤ (bchart c z / ppar c).re}

lemma ppar_ne_zero {c : ℂ} (hc : c ∉ Mandelbar) : ppar c ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans (one_lt_norm_ppar hc))

lemma isClosed_criticalCut {c : ℂ} (hc : c ∉ Mandelbar) : IsClosed (criticalCut c) := by
  have hS : IsClosed {z | 2 * green c 0 ≤ green c z} :=
    isClosed_le continuous_const (continuous_green_left c)
  have hb : ContinuousOn (fun z => bchart c z / ppar c)
      {z | 2 * green c 0 ≤ green c z} := by
    apply ContinuousOn.div_const
    apply (bchart c).continuousOn.mono
    intro z hz
    rw [bchart_source]
    change green c 0 < green c z
    have hpos := green_zero_pos hc
    change 2 * green c 0 ≤ green c z at hz
    linarith
  exact hb.preimage_isClosed_of_isClosed hS
    ((isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re))

noncomputable def criticalOutward (c : ℂ) (u : ℝ) : ℂ :=
  (bchart c).symm (Complex.exp (u : ℂ) * ppar c)

lemma outward_mem_target {c : ℂ} (hc : c ∉ Mandelbar) {u : ℝ} (hu : 0 ≤ u) :
    Complex.exp (u : ℂ) * ppar c ∈ (bchart c).target := by
  rw [bchart_target]
  change Real.exp (green c 0) < ‖Complex.exp (u : ℂ) * ppar c‖
  rw [norm_mul, Complex.norm_exp, Complex.ofReal_re, norm_ppar hc, ← Real.exp_add,
    Real.exp_lt_exp]
  linarith [green_zero_pos hc]

lemma green_criticalOutward {c : ℂ} (hc : c ∉ Mandelbar) {u : ℝ} (hu : 0 ≤ u) :
    green c (criticalOutward c u) = u + 2 * green c 0 := by
  rw [criticalOutward, green_eq_log_bchart c _ ((bchart c).map_target (outward_mem_target hc hu)),
    (bchart c).right_inv (outward_mem_target hc hu), norm_mul, Complex.norm_exp,
    Complex.ofReal_re, norm_ppar hc, ← Real.exp_add, Real.log_exp]

lemma criticalOutward_mem_cut {c : ℂ} (hc : c ∉ Mandelbar) {u : ℝ} (hu : 0 ≤ u) :
    criticalOutward c u ∈ criticalCut c := by
  refine ⟨?_, ?_, ?_⟩
  · rw [green_criticalOutward hc hu]
    linarith
  · rw [criticalOutward, (bchart c).right_inv (outward_mem_target hc hu),
      mul_div_cancel_right₀ _ (ppar_ne_zero hc)]
    simp
  · rw [criticalOutward, (bchart c).right_inv (outward_mem_target hc hu),
      mul_div_cancel_right₀ _ (ppar_ne_zero hc)]
    simpa only [Complex.exp_re, Complex.ofReal_re, Complex.ofReal_im,
      Real.cos_zero, mul_one] using Real.one_le_exp_iff.mpr hu

lemma criticalOutward_zero {c : ℂ} (hc : c ∉ Mandelbar) : criticalOutward c 0 = c := by
  simp only [criticalOutward, Complex.ofReal_zero, Complex.exp_zero, one_mul]
  rw [ppar, ← bchart_apply]
  apply (bchart c).left_inv
  rw [bchart_source]
  exact param_mem_bdom hc

lemma continuousOn_criticalOutward {c : ℂ} (hc : c ∉ Mandelbar) :
    ContinuousOn (criticalOutward c) (Ici 0) := by
  apply (bchart c).continuousOn_symm.comp
    ((Complex.continuous_ofReal.cexp.mul continuous_const).continuousOn)
  intro u hu
  exact outward_mem_target hc hu

lemma exists_criticalCut_path {c : ℂ} (hc : c ∉ Mandelbar) (R : ℝ) :
    ∃ ρ : C(unitInterval, ℂ), ρ 0 = c ∧ (∀ t, ρ t ∈ criticalCut c) ∧ R < ‖ρ 1‖ := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (continuous_green_left c).continuousOn
  let T : ℝ := max B 0 + 1
  have hT : 0 ≤ T := by dsimp [T]; linarith [le_max_right B 0]
  let ρ : C(unitInterval, ℂ) := ⟨fun t => criticalOutward c ((t : ℝ) * T),
    (continuousOn_criticalOutward hc).comp_continuous
      (continuous_subtype_val.mul_const T) (fun t => mul_nonneg t.property.1 hT)⟩
  refine ⟨ρ, ?_, fun t => criticalOutward_mem_cut hc (mul_nonneg t.property.1 hT), ?_⟩
  · simpa [ρ] using criticalOutward_zero hc
  · change R < ‖criticalOutward c ((1 : ℝ) * T)‖
    rw [one_mul]
    by_contra hn
    have hbound := hB (criticalOutward c T)
      (by rw [mem_closedBall_zero_iff]; exact le_of_not_gt hn)
    rw [Real.norm_eq_abs, abs_of_nonneg (green_nonneg c _), green_criticalOutward hc hT] at hbound
    dsimp [T] at hbound
    linarith [le_max_left B 0, green_zero_pos hc]

/-- A Green sublevel with the outward critical-value ray removed. -/
def criticalSlitDomain (c : ℂ) (T : ℝ) : Set ℂ := {z | green c z < T} \ criticalCut c

lemma isOpen_criticalSlitDomain {c : ℂ} (hc : c ∉ Mandelbar) (T : ℝ) :
    IsOpen (criticalSlitDomain c T) :=
  (isOpen_lt (continuous_green_left c) continuous_const).sdiff (isClosed_criticalCut hc)

lemma criticalSublevel_subset_slit {c : ℂ} {T : ℝ} (hT : 2 * green c 0 ≤ T) :
    criticalSublevel c ⊆ criticalSlitDomain c T := by
  intro z hz
  exact ⟨hz.trans_le hT, fun hh => not_le_of_gt hz hh.1⟩

/-- The cut-plane square root exists far enough out to compare its branches
with external angles. -/
theorem exists_critical_slit_sqrt {c : ℂ} (hc : c ∉ Mandelbar) (T : ℝ) :
    ∃ s : ℂ → ℂ, DifferentiableOn ℂ s (criticalSlitDomain c T) ∧
      ∀ z ∈ criticalSlitDomain c T, s z ^ 2 = z - c := by
  let R : ℝ := max (2 * ‖c‖ + 2) (Real.exp (T + 1))
  obtain ⟨ρ, hρ0, hρ, hρfar⟩ := exists_criticalCut_path hc R
  obtain ⟨s, hs, he⟩ := exists_holomorphic_sqrt_of_cut_path
    (isOpen_criticalSlitDomain hc T) ρ (fun t ht => ht.2 (hρ t)) (by
      intro z hz
      exact (green_sublevel_norm_bound le_rfl hz.1.le).trans_lt hρfar)
  exact ⟨s, hs, fun z hz => by simpa only [hρ0] using he z hz⟩

end Submission.Obl.attachment_periodic_access_height
