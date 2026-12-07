import Submission.Port.RealIrreducible
import Submission.Obl.root_characteristic_loop_common_access.Components
import Submission.Obl.parabolic_basin_covering_of_jordan.Postcritical
import Submission.Obl.parabolic_characteristic_component_properties
import Submission.LeanPool.RiemannMappingTheorem.DerivInj

open Set Filter Topology Function
open LeanEval.ComplexAnalysis

namespace Submission.Obl.root_characteristic_loop_common_access

lemma RepellingData.deriv_ne_zero {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) {w : ℂ} (hw : w.re < -R) : deriv ψ w ≠ 0 :=
  deriv_ne_zero_of_inj (gate_critical_phase_sweep.halfplane_open (-R)) h.diff h.inj hw

/-- Every critical value of the extended chart is on the forward orbit of the critical
value of the original polynomial. In particular, branching cannot create a Julia access. -/
lemma RepellingData.extension_critical_value {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) {w : ℂ}
    (hd : deriv (repellingExtension c ψ R) w = 0) :
    repellingExtension c ψ R w ∈ range (fun n : ℕ => (Tantibar c)^[n] c) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (w.re + R + 1)
  have hw : w.re < -R - 1 + n := by linarith
  have hsub : (w - (n : ℂ)).re < -R := by
    simp only [Complex.sub_re, Complex.natCast_re]
    linarith
  have hψd : DifferentiableAt ℂ ψ (w - (n : ℂ)) :=
    h.diff.differentiableAt ((gate_critical_phase_sweep.halfplane_open (-R)).mem_nhds hsub)
  have he : repellingExtension c ψ R =ᶠ[𝓝 w]
      fun v => (Tantibar c)^[10 * n] (ψ (v - (n : ℂ))) := by
    filter_upwards [(gate_critical_phase_sweep.halfplane_open (-R - 1 + n)).mem_nhds hw]
      with v hv
    exact h.extension_eq_stage hv
  have hF : Differentiable ℂ ((Tantibar c)^[10 * n]) := by
    simpa only [parabolic_characteristic_component_properties.returnMap_iterate] using
      (parabolic_characteristic_component_properties.differentiable_returnMap c).iterate n
  have hchain := (hF (ψ (w - (n : ℂ)))).hasDerivAt.comp w
    (hψd.hasDerivAt.comp w ((hasDerivAt_id w).sub_const (n : ℂ)))
  simp only [Function.comp_def, id_eq, mul_one] at hchain
  have hz : deriv ((Tantibar c)^[10 * n]) (ψ (w - (n : ℂ))) = 0 := by
    rw [he.deriv_eq, hchain.deriv] at hd
    exact (mul_eq_zero.mp hd).resolve_right (h.deriv_ne_zero hsub)
  rw [h.extension_eq_stage hw]
  rw [← parabolic_characteristic_component_properties.returnMap_iterate] at hz ⊢
  exact parabolic_basin_covering_of_jordan.critical_return_iterate_value hz

lemma RepellingData.extension_deriv_ne_zero {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) {w : ℂ}
    (hw : repellingExtension c ψ R w ∉ range (fun n : ℕ => (Tantibar c)^[n] c)) :
    deriv (repellingExtension c ψ R) w ≠ 0 :=
  fun hd => hw (h.extension_critical_value hd)

lemma RepellingData.extension_deriv_ne_zero_of_escaping {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) (hc : c ∈ filledSet c) {w : ℂ}
    (hw : w ∈ escapingCoordinates c ψ R) : deriv (repellingExtension c ψ R) w ≠ 0 := by
  apply h.extension_deriv_ne_zero
  rintro ⟨n, hn⟩
  rw [h.escapingCoordinates_eq_preimage] at hw
  exact hw (hn ▸ (mem_filledSet_iterate_iff c c n).mpr hc)

lemma mapsTo_interior_filledSet (c : ℂ) :
    MapsTo (Tantibar c) (interior (filledSet c)) (interior (filledSet c)) :=
  parabolic_characteristic_component_properties.mapsTo_interior_of_mapsTo
    (parabolic_characteristic_component_properties.isOpenMap_tantibar c)
    (fun _ hw => (mem_filledSet_step_iff c _).mpr hw)

/-- The parabolic assumptions place the critical value in the interior of the filled set. -/
lemma critical_value_mem_interior_filledSet {c z : ℂ}
    (hi : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hf : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    c ∈ interior (filledSet c) := by
  obtain ⟨U, hU, hc, hUo, -⟩ :=
    Submission.parabolic_characteristic_component_properties c z hi hf hper hd hd2 ht
  apply interior_maximal (s := filledSet c) ?_ hUo hc
  intro w hw
  have hb : w ∈ parabolic_characteristic_component_properties.basin
      (parabolic_characteristic_component_properties.returnMap c) z := by
    rw [hU] at hw
    have ht' := interior_subset (connectedComponentIn_subset _ _ hw)
    simpa only [parabolic_characteristic_component_properties.basin,
      mem_ofPred_eq, parabolic_characteristic_component_properties.returnMap_iterate] using ht'
  apply mem_filledSet_of_return_norm_le
  intro n
  simpa only [parabolic_characteristic_component_properties.returnMap_iterate] using
    parabolic_characteristic_component_properties.norm_iterate_le_of_mem_basin hb n

/-- At a boundary point of the escaping coordinate set, the image cannot lie in
the interior of the filled Julia set. -/
lemma RepellingData.extension_frontier_not_interior {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) {w : ℂ} (hw : w ∈ frontier (escapingCoordinates c ψ R)) :
    repellingExtension c ψ R w ∉ interior (filledSet c) := by
  have hm : MapsTo (repellingExtension c ψ R) (escapingCoordinates c ψ R) (filledSet c)ᶜ := by
    intro v hv
    simpa only [h.escapingCoordinates_eq_preimage, mem_preimage] using hv
  have hh := map_mem_closure h.extension_differentiable.continuous
    (frontier_subset_closure hw) hm
  simpa only [closure_compl, mem_compl_iff] using hh

lemma RepellingData.extension_frontier_not_critical_orbit {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) (hc : c ∈ interior (filledSet c))
    {w : ℂ} (hw : w ∈ frontier (escapingCoordinates c ψ R)) :
    repellingExtension c ψ R w ∉ range (fun n : ℕ => (Tantibar c)^[n] c) := by
  rintro ⟨n, hn⟩
  exact h.extension_frontier_not_interior hw (hn ▸ (mapsTo_interior_filledSet c).iterate n hc)

/-- The extended chart is unbranched along the entire escaping-set boundary when
the critical value belongs to the interior of the filled set. -/
lemma RepellingData.extension_deriv_ne_zero_of_frontier {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) (hc : c ∈ interior (filledSet c))
    {w : ℂ} (hw : w ∈ frontier (escapingCoordinates c ψ R)) :
    deriv (repellingExtension c ψ R) w ≠ 0 :=
  h.extension_deriv_ne_zero (h.extension_frontier_not_critical_orbit hc hw)

/-- A local analytic inverse at any point lying over the complement of the critical orbit.
Both inverse identities are included, so an access in the dynamical plane can be lifted
with its landing point. -/
lemma RepellingData.extension_local_inverse {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) {w : ℂ}
    (hw : repellingExtension c ψ R w ∉ range (fun n : ℕ => (Tantibar c)^[n] c)) :
    ∃ q : ℂ → ℂ, q (repellingExtension c ψ R w) = w ∧
      AnalyticAt ℂ q (repellingExtension c ψ R w) ∧
      (∀ᶠ v in 𝓝 (repellingExtension c ψ R w), repellingExtension c ψ R (q v) = v) ∧
      (∀ᶠ v in 𝓝 w, q (repellingExtension c ψ R v) = v) := by
  have hA := h.extension_differentiable.analyticAt w
  have hd := h.extension_deriv_ne_zero hw
  refine ⟨hA.hasStrictDerivAt.localInverse _ _ _ hd, ?_,
    hA.analyticAt_localInverse hd, hA.hasStrictDerivAt.eventually_right_inverse hd,
    hA.hasStrictDerivAt.eventually_left_inverse hd⟩
  exact HasStrictFDerivAt.localInverse_apply_image ..

end Submission.Obl.root_characteristic_loop_common_access
