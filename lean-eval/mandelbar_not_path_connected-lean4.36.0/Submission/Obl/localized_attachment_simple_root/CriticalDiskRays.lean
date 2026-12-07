import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_simple_root.PairTrapping
import Submission.Obl.attachment_periodic_access_height.RootSeparation
import Submission.Obl.simple_parabolic_five_component_gate.Param
import Submission.Obl.simple_parabolic_five_component_gate.Estimates
import Submission.Obl.transit_gate_root_pair.Basic

/-! Uniform confinement of the exchanged characteristic rays to the critical disk. -/

noncomputable section
open Complex Set Filter Topology Metric Function
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

open Submission.Obl.attachment_periodic_access_height

namespace Submission.Obl.localized_attachment_simple_root

lemma ray_index_add_multiple (b : OpenPartialHomeomorph ℂ ℂ) (k m : ℤ) (s : ℝ) :
    ray b (k + 1023 * m) s = ray b k s := by
  simp only [ray, rayPoint_eq_rpt]
  have he : ((k + 1023 * m : ℤ) : ℝ) / 1023 = (k : ℝ) / 1023 + m := by
    push_cast
    ring
  rw [he, rpt_add_int]

lemma critical_pair_first_step {c : ℂ} (hc : c ∈ Mandelbar) (s : ℝ) :
    (Tantibar c)^[5] (ray (bchart c) 371 s) = ray (bchart c) 404 (s + 1 / 2) := by
  rw [iterate_five_ray hc, show (-32 * (371 : ℤ)) = 404 + 1023 * (-12) by norm_num,
    ray_index_add_multiple]

lemma critical_pair_second_step {c : ℂ} (hc : c ∈ Mandelbar) (s : ℝ) :
    (Tantibar c)^[5] (ray (bchart c) 404 s) = ray (bchart c) 371 (s + 1 / 2) := by
  rw [iterate_five_ray hc, show (-32 * (404 : ℤ)) = 371 + 1023 * (-13) by norm_num,
    ray_index_add_multiple]

lemma canonical_ray_joint_continuousAt {c : ℂ} (hc : c ∈ Mandelbar) (k : ℤ) (s : ℝ) :
    ContinuousAt (fun v : ℂ × ℝ => ray (bchart v.1) k v.2) (c, s) :=
  family_ray_continuousAt_zero_level bchart
    (continuous_green.comp (continuous_id.prodMk continuous_const)) bchart_target
    continuousOn_bchart_symm_joint k ((mem_mandelbar_iff_green c).mp hc) s

/-- A common landing in the critical phase gives a uniform large disk containing
the two ray tails for nearby Mandelbar parameters, including at cusps. -/
theorem localized_ray_pair_tail_confined {c z : ℂ} (k : ℤ) (hcM : c ∈ Mandelbar)
    (hc : ‖c - cW‖ ≤ 1 / 100) (hz : ‖z‖ ≤ 1 / 27)
    (hfix : (Tantibar c)^[5] z = z)
    (hl₁ : Tendsto (ray (bchart c) k) atBot (𝓝 z))
    (hl₂ : Tendsto (ray (bchart c) (-32 * k)) atBot (𝓝 z)) :
    ∃ S : ℝ, ∀ᶠ a in 𝓝 c, a ∈ Mandelbar → ∀ s ≤ S,
      ‖ray (bchart a) k s‖ < 3 / 20 ∧ ‖ray (bchart a) (-32 * k) s‖ < 3 / 20 := by
  have hb : ∀ w : ℂ, dist w 0 = 3 / 20 → 3 / 20 < dist ((Tantibar c)^[5] w) 0 := by
    intro w hw
    simp only [dist_zero_right] at hw ⊢
    exact simple_parabolic_five_component_gate.quad_margin
      (simple_parabolic_five_component_gate.param_localize hc hz hfix)
      (simple_parabolic_five_component_gate.g0_small hc hz hfix) hw
  have hzr : dist z 0 < (3 / 20 : ℝ) := by rw [dist_zero_right]; linarith
  have hback (a : ℂ) (ha : a ∈ Mandelbar) (s : ℝ) :
      (Tantibar a)^[5] (ray (bchart a) (-32 * k) s) = ray (bchart a) k (s + 1 / 2) := by
    rw [iterate_five_ray ha, show -32 * (-32 * k) = k + 1023 * k by ring,
      ray_index_add_multiple]
  obtain ⟨S, hS⟩ := exchanged_curves_tail_stable (E := Mandelbar)
    (γ := fun a => ray (bchart a) k) (δ := fun a => ray (bchart a) (-32 * k))
    Submission.Obl.transit_gate_root_pair.continuous_five
    (fun a ha => (bchart_bottcher ha).continuous_ray k)
    (fun a ha => (bchart_bottcher ha).continuous_ray (-32 * k))
    (canonical_ray_joint_continuousAt hcM k) (canonical_ray_joint_continuousAt hcM (-32 * k))
    (fun a ha => iterate_five_ray ha k) hback
    hb hl₁ hl₂ hzr
  exact ⟨S, by simpa only [dist_zero_right] using hS⟩

theorem localized_ray_pair_landings_confined {c z : ℂ} (k : ℤ) (hcM : c ∈ Mandelbar)
    (hc : ‖c - cW‖ ≤ 1 / 100) (hz : ‖z‖ ≤ 1 / 27)
    (hfix : (Tantibar c)^[5] z = z)
    (hl₁ : Tendsto (ray (bchart c) k) atBot (𝓝 z))
    (hl₂ : Tendsto (ray (bchart c) (-32 * k)) atBot (𝓝 z)) :
    ∀ᶠ a in 𝓝 c, a ∈ Mandelbar → ∀ x y : ℂ,
      Tendsto (ray (bchart a) k) atBot (𝓝 x) →
      Tendsto (ray (bchart a) (-32 * k)) atBot (𝓝 y) → ‖x‖ ≤ 3 / 20 ∧ ‖y‖ ≤ 3 / 20 := by
  obtain ⟨S, hS⟩ := localized_ray_pair_tail_confined k hcM hc hz hfix hl₁ hl₂
  filter_upwards [hS] with a ha haM x y hx hy
  constructor
  · apply le_of_tendsto hx.norm
    filter_upwards [Iic_mem_atBot S] with s hs
    exact (ha haM s hs).1.le
  · apply le_of_tendsto hy.norm
    filter_upwards [Iic_mem_atBot S] with s hs
    exact (ha haM s hs).2.le

end Submission.Obl.localized_attachment_simple_root
