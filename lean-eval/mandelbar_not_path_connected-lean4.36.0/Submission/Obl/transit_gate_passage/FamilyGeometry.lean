import Submission.Port.RealIrreducible
import Submission.Obl.transit_gate_passage.PreparedFamily
import Submission.Obl.transit_gate_passage.ModelEstimates

/-! Uniform analytic-unit bounds and exact normalized factorizations in the gate. -/

open Complex Filter Topology Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.transit_gate_passage.PreparedFamily

variable {c z q : ℂ} {β : ℝ}

theorem unit_cont (p : PreparedFamily c z q β) (hq : q ≠ 0) :
    ContinuousAt (fun x : ℂ × ℂ => p.U x.1 x.2) (c, z) := by
  have hu : (p.U c z)⁻¹ ≠ 0 := by rw [p.unit_zero]; exact inv_ne_zero hq
  have hc := p.reciprocal_cont.inv₀ hu
  have he : (fun x : ℂ × ℂ => (p.U x.1 x.2)⁻¹)⁻¹ = (fun x => p.U x.1 x.2) := by
    funext x
    exact inv_inv _
  rw [he] at hc
  exact hc

theorem chart_zero (p : PreparedFamily c z q β) (hq : q ≠ 0) (w : ℂ) :
    p.chart c w = q * (w - z) := by rw [chart, p.scale_zero hq, p.center_zero]

theorem unchart_zero (p : PreparedFamily c z q β) (hq : q ≠ 0) (v : ℂ) :
    p.unchart c v = z + v / q := by rw [unchart, p.scale_zero hq, p.center_zero]

theorem chart_cont (p : PreparedFamily c z q β) (hq : q ≠ 0) (w : ℂ) :
    ContinuousAt (fun x : ℂ × ℂ => p.chart x.1 x.2) (c, w) := by
  exact ((p.scale_cont hq).comp (f := fun x : ℂ × ℂ => x.1) (x := (c, w)) continuousAt_fst).mul
    (continuousAt_snd.sub (p.center_cont.comp (f := fun x : ℂ × ℂ => x.1) (x := (c, w)) continuousAt_fst))

theorem unchart_cont (p : PreparedFamily c z q β) (hq : q ≠ 0) (v : ℂ) :
    ContinuousAt (fun x : ℂ × ℂ => p.unchart x.1 x.2) (c, v) := by
  exact (p.center_cont.comp (f := fun x : ℂ × ℂ => x.1) (x := (c, v)) continuousAt_fst).add
    (continuousAt_snd.div ((p.scale_cont hq).comp (f := fun x : ℂ × ℂ => x.1) (x := (c, v)) continuousAt_fst) (by change p.scale c ≠ 0; rw [p.scale_zero hq]; exact hq))

theorem normalizedUnit_zero (p : PreparedFamily c z q β) (hq : q ≠ 0) :
    p.normalizedUnit c 0 = 1 := by
  rw [normalizedUnit, p.unchart_zero hq]
  simp only [zero_div, add_zero, p.unit_zero, p.scale_zero hq, div_self hq]

theorem normalizedUnit_cont (p : PreparedFamily c z q β) (hq : q ≠ 0) :
    ContinuousAt (fun x : ℂ × ℂ => p.normalizedUnit x.1 x.2) (c, 0) := by
  have hu := (p.unit_cont hq).comp_of_eq
    (f := fun x : ℂ × ℂ => (x.1, p.unchart x.1 x.2))
    (continuousAt_fst.prodMk (p.unchart_cont hq 0)) (by simp [p.unchart_zero hq])
  exact hu.div ((p.scale_cont hq).comp (f := fun x : ℂ × ℂ => x.1) (x := (c, 0)) continuousAt_fst) (by change p.scale c ≠ 0; rw [p.scale_zero hq]; exact hq)

theorem normalizedUnit_differentiable (p : PreparedFamily c z q β) (hq : q ≠ 0) :
    ∀ᶠ x : ℂ × ℂ in 𝓝 (c, 0),
      dist x.1 c < p.radius ∧ dist (p.unchart x.1 x.2) z < p.radius ∧
      DifferentiableAt ℂ (p.normalizedUnit x.1) x.2 := by
  have hu := (p.unchart_cont hq 0).eventually
    (ball_mem_nhds (p.unchart c 0) p.radius_pos)
  filter_upwards [continuousAt_fst.eventually (ball_mem_nhds c p.radius_pos), hu] with x ha hw
  have hw' : dist (p.unchart x.1 x.2) z < p.radius := by
    simpa only [mem_ball, p.unchart_zero hq, zero_div, add_zero] using hw
  refine ⟨ha, hw', ?_⟩
  have hd : DifferentiableAt ℂ (p.unchart x.1) x.2 := by
    unfold unchart
    fun_prop
  exact ((p.unit x.1 _ ha hw').2.comp x.2 hd).div_const _

/-- A single fixed disc supports all uniform one-step analytic estimates. -/
theorem uniform_unit_disc (p : PreparedFamily c z q β) (hq : q ≠ 0) :
    ∃ R > 0, ∀ᶠ a in 𝓝 c, p.scale a ≠ 0 ∧ dist a c < p.radius ∧
      ∀ v ∈ closedBall (0 : ℂ) (4 * R),
        dist (p.unchart a v) z < p.radius ∧ DifferentiableAt ℂ (p.normalizedUnit a) v ∧
        p.normalizedUnit a v ≠ 0 ∧ ‖p.normalizedUnit a v‖ ≤ 2 ∧
        ‖(p.normalizedUnit a v)⁻¹‖ ≤ 2 ∧ ‖p.normalizedUnit a v - 1‖ ≤ 1 / 16 := by
  have hc := (p.normalizedUnit_cont hq).eventually
    (ball_mem_nhds (p.normalizedUnit c 0) (by norm_num : (0 : ℝ) < 1 / 16))
  have he : ∀ᶠ x : ℂ × ℂ in 𝓝 (c, 0),
      dist x.1 c < p.radius ∧ dist (p.unchart x.1 x.2) z < p.radius ∧
      DifferentiableAt ℂ (p.normalizedUnit x.1) x.2 ∧
      ‖p.normalizedUnit x.1 x.2 - 1‖ ≤ 1 / 16 := by
    filter_upwards [p.normalizedUnit_differentiable hq, hc] with x hx hc
    exact ⟨hx.1, hx.2.1, hx.2.2,
      by simpa only [mem_ball, p.normalizedUnit_zero hq, dist_eq_norm] using hc.le⟩
  obtain ⟨d, hd, hdb⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨d / 8, by positivity, ?_⟩
  filter_upwards [ball_mem_nhds c (by positivity : 0 < d / 2),
    (p.scale_cont hq).eventually_ne (by rw [p.scale_zero hq]; exact hq)] with a ha hQa
  have hget (v : ℂ) (hv : v ∈ closedBall (0 : ℂ) (4 * (d / 8))) :=
    hdb (y := (a, v)) (by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨ha.trans (by linarith), ?_⟩
      have hv' : dist v 0 ≤ 4 * (d / 8) := hv
      linarith)
  have hz := hget 0 (mem_closedBall_self (by positivity))
  refine ⟨hQa, hz.1, ?_⟩
  intro v hv
  obtain ⟨_, hw, hdiff, hsmall⟩ := hget v hv
  have hl := norm_denominator_lower (D := p.normalizedUnit a v) (S := 1) (by norm_num)
    (hsmall.trans (by norm_num))
  have hpn : 0 < ‖p.normalizedUnit a v‖ := lt_of_lt_of_le (by norm_num) hl
  have hupper : ‖p.normalizedUnit a v‖ ≤ 2 := by
    have ht := norm_sub_le (p.normalizedUnit a v - 1) (-1)
    have hh : ‖p.normalizedUnit a v‖ ≤ ‖p.normalizedUnit a v - 1‖ + 1 := by simpa using ht
    linarith
  have hinv : ‖(p.normalizedUnit a v)⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    apply (inv_le_comm₀ hpn (by norm_num : (0 : ℝ) < 2)).mpr
    linarith
  exact ⟨hw, hdiff, norm_pos_iff.mp hpn, hupper, hinv, hsmall⟩

/-- In the open gate the extended parameters have the exact symmetric-root interpretation. -/
theorem normalized_gate (p : PreparedFamily c z q β) (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ a in 𝓝 c, (∀ v, dist v z < ρ → (Tantibar a)^[5] v ≠ v) →
      p.scale a ≠ 0 ∧ 0 < p.height a ∧
      p.chart a (p.s a) = Complex.I * (p.height a : ℂ) ∧
      p.chart a (p.t a) = -Complex.I * (p.height a : ℂ) ∧
      (p.normalizedUnit a (Complex.I * (p.height a : ℂ)))⁻¹ =
        modelReciprocal (p.residue a) (Complex.I * (p.height a : ℂ)) ∧
      (p.normalizedUnit a (-Complex.I * (p.height a : ℂ)))⁻¹ =
        modelReciprocal (p.residue a) (-Complex.I * (p.height a : ℂ)) := by
  obtain ⟨δ, hδ, hg⟩ := p.gate ρ hρ
  filter_upwards [ball_mem_nhds c hδ] with a ha
  intro hgate
  obtain ⟨hst, hconj, him, hs, ht⟩ := hg a ha hgate
  let As := residueWeight (deriv ((Tantibar a)^[10]) (p.s a))
  let At := residueWeight (deriv ((Tantibar a)^[10]) (p.t a))
  have hsum : As + At = 1 + dslope (fun w => (p.U a w)⁻¹) (p.s a) (p.t a) := by
    dsimp only [As, At]
    rw [hs, ht, dslope_of_ne _ hst.symm, slope_def_field]
    field_simp
    ring
  have hn := normalized_root_algebra hs ht hst hconj him
  change p.scale a ≠ 0 ∧ 0 < p.height a ∧
    p.chart a (p.s a) = Complex.I * (p.height a : ℂ) ∧
    p.chart a (p.t a) = -Complex.I * (p.height a : ℂ) ∧
    p.scale a * (p.U a (p.s a))⁻¹ = modelReciprocal ((As + At).re / 2) (Complex.I * (p.height a : ℂ)) ∧
    p.scale a * (p.U a (p.t a))⁻¹ = modelReciprocal ((As + At).re / 2) (-Complex.I * (p.height a : ℂ)) at hn
  have hA : (As + At).re / 2 = p.residue a := by rw [hsum]; rfl
  rw [hA] at hn
  obtain ⟨hQa, hh, hcs, hct, hRs, hRt⟩ := hn
  have hus : p.unchart a (Complex.I * (p.height a : ℂ)) = p.s a := by
    rw [← hcs]
    unfold unchart chart
    field_simp
    ring
  have hut : p.unchart a (-Complex.I * (p.height a : ℂ)) = p.t a := by
    rw [← hct]
    unfold unchart chart
    field_simp
    ring
  refine ⟨hQa, hh, hcs, hct, ?_, ?_⟩
  · rw [normalizedUnit, hus, inv_div]
    simpa only [div_eq_mul_inv] using hRs
  · rw [normalizedUnit, hut, inv_div]
    simpa only [div_eq_mul_inv] using hRt

/-- The actual return map in the normalized chart is the factored quadratic model. -/
theorem normalized_return (p : PreparedFamily c z q β) {a v : ℂ}
    (hQa : p.scale a ≠ 0)
    (hs : p.chart a (p.s a) = Complex.I * (p.height a : ℂ))
    (ht : p.chart a (p.t a) = -Complex.I * (p.height a : ℂ))
    (ha : dist a c < p.radius) (hv : dist (p.unchart a v) z < p.radius) :
    p.chart a ((Tantibar a)^[10] (p.unchart a v)) =
      v + (v ^ 2 + (p.height a : ℂ) ^ 2) * p.normalizedUnit a v := by
  exact normalized_factorization hQa hs ht (p.factor a (p.unchart a v) ha hv)

end Submission.Obl.transit_gate_passage.PreparedFamily
