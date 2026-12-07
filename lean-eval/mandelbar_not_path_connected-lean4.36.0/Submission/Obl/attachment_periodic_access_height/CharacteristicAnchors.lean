import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.RepellingSideRealization
import Submission.Obl.attachment_periodic_access_height.MarkedRayAnchor
import Submission.Obl.attachment_periodic_access_height.ZeroParameter

/-! The marked parameter and zero lie strictly on opposite sides. -/

open Complex Set Filter Topology Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

lemma norm_deriv_lower_of_local_expansion {F : ℂ → ℂ} {p : ℂ} {μ : ℝ}
    (hF : DifferentiableAt ℂ F p)
    (h : ∀ᶠ x in 𝓝 p, μ * ‖x - p‖ ≤ ‖F x - F p‖) : μ ≤ ‖deriv F p‖ := by
  apply ge_of_tendsto hF.hasDerivAt.tendsto_slope.norm
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hxp
  have hne : x ≠ p := hxp
  rw [slope_def_field, norm_div]
  exact (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).mpr hx

lemma marked_fixed_repelling {p : ℂ} (hp : (Tantibar cW)^[10] p = p)
    (hball : ‖p - markedRayCenter‖ ≤ 1 / 5000) :
    1 < ‖deriv ((Tantibar cW)^[10]) p‖ := by
  have hcenter : ‖markedRayCenter - markedRayCenter‖ ≤ (1 / 5000 : ℝ) := by simp
  obtain ⟨hexp, herr⟩ := marked_ray_center_expansion hball hcenter
  rw [hp] at hexp
  have htri := norm_sub_le_norm_sub_add_norm_sub p markedRayCenter
    ((Tantibar cW)^[10] markedRayCenter)
  rw [norm_sub_rev markedRayCenter] at htri
  have hstrict : ‖p - markedRayCenter‖ < 1 / 5000 := by linarith
  have hn : ∀ᶠ x in 𝓝 p, ‖x - markedRayCenter‖ ≤ 1 / 5000 := by
    have hc : Continuous (fun x : ℂ => ‖x - markedRayCenter‖) :=
      (continuous_id.sub continuous_const).norm
    exact (hc.continuousAt.eventually_lt continuousAt_const hstrict).mono fun _ hx => hx.le
  have hd : (5 / 2 : ℝ) ≤ ‖deriv ((Tantibar cW)^[10]) p‖ := by
    apply norm_deriv_lower_of_local_expansion (differentiable_iterate_ten cW p)
    exact hn.mono fun x hx => (marked_ray_center_expansion hx hball).1
  linarith

theorem marked_characteristic_repelling :
    ∃ p : ℂ, (Tantibar cW)^[10] p = p ∧
      Tendsto (ray (bchart cW) 371) atBot (𝓝 p) ∧
      Tendsto (ray (bchart cW) 404) atBot (𝓝 p) ∧
      1 < ‖deriv ((Tantibar cW)^[10]) p‖ := by
  obtain ⟨p, hp, hl⟩ := (bchart_bottcher cW_mem_mandelbar).ray_lands 371
  obtain ⟨q, hql, hqr⟩ := marked_characteristic_common_landing
  have he : q = p := tendsto_nhds_unique hql hl
  subst q
  obtain ⟨S, hS⟩ := marked_pair_fundamental_segment marked_finite_ray_bound
  have hb : ‖p - markedRayCenter‖ ≤ 1 / 5000 :=
    marked_landing_mem_disk hl (by simpa [tracePairIndex, traceNumerator] using hS 0)
  exact ⟨p, hp, hl, hqr, marked_fixed_repelling hp hb⟩

theorem marked_mem_interior_characteristicSide : cW ∈ interior characteristicSide := by
  obtain ⟨p, hp, hl₁, hl₂, hrep⟩ := marked_characteristic_repelling
  apply mem_interior_iff_mem_nhds.mpr
  exact (characteristicSide_near_repelling cW_mem_mandelbar hl₁ hl₂ hp hp hrep hrep).mono
    fun _ ha => ha.mpr rfl

lemma iterate_ten_at_zero (w : ℂ) : (Tantibar 0)^[10] w = w ^ 1024 := by
  norm_num [Function.iterate_succ_apply', Tantibar, map_pow, ← pow_mul]

lemma zero_landing_repelling (k : ℤ) :
    1 < ‖deriv ((Tantibar (0 : ℂ))^[10])
      (exp (((2 * Real.pi * k / 1023 : ℝ) : ℂ) * I))‖ := by
  have he : (Tantibar (0 : ℂ))^[10] = fun w : ℂ => w ^ 1024 := funext iterate_ten_at_zero
  rw [he, deriv_pow_field]
  simp only [norm_mul, norm_pow, Complex.norm_exp]
  norm_num

theorem zero_not_mem_closure_characteristicSide : (0 : ℂ) ∉ closure characteristicSide := by
  let p (k : ℤ) : ℂ := exp (((2 * Real.pi * k / 1023 : ℝ) : ℂ) * I)
  have hfix (k : ℤ) : (Tantibar (0 : ℂ))^[10] (p k) = p k := by
    obtain ⟨q, hq, hlq⟩ := (bchart_bottcher Submission.zero_mem_mandelbar).ray_lands k
    have he : q = p k := tendsto_nhds_unique hlq (ray_zero_lands k)
    exact he ▸ hq
  have hn := characteristicSide_near_repelling Submission.zero_mem_mandelbar
    (ray_zero_lands 371) (ray_zero_lands 404) (hfix 371) (hfix 404)
    (zero_landing_repelling 371) (zero_landing_repelling 404)
  have hi : (0 : ℂ) ∈ interior characteristicSideᶜ :=
    mem_interior_iff_mem_nhds.mpr (hn.mono fun _ ha => mt ha.mp rays_zero_land_apart)
  rwa [interior_compl] at hi

end Submission.Obl.attachment_periodic_access_height
