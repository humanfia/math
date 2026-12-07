import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_characteristic_component_properties.Bounded

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_characteristic_component_properties

lemma iteratedDeriv_two_eq (F : ℂ → ℂ) : iteratedDeriv 2 F = deriv (deriv F) := by
  rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

lemma parabolic_iterate_second_deriv {F : ℂ → ℂ} {z : ℂ}
    (hF : Differentiable ℂ F) (hz : F z = z) (hd : deriv F z = 1) (n : ℕ) :
    deriv (deriv (F^[n])) z = (n : ℂ) * deriv (deriv F) z := by
  have hd1 : HasDerivAt F 1 z := hd ▸ (hF z).hasDerivAt
  have hiter (k : ℕ) : F^[k] z = z := IsFixedPt.iterate hz k
  have hder (k : ℕ) : deriv (F^[k]) z = 1 := by
    simpa using (hd1.iterate z hz k).deriv
  induction n with
  | zero => simp [Function.iterate_zero, deriv_id'']
  | succ n ih =>
      have h := iteratedDeriv_comp_two (hF.contDiff.contDiffAt (x := F^[n] z))
        (hF.iterate n).contDiff.contDiffAt
      rw [← iteratedDeriv_two_eq, Function.iterate_succ', h, hiter n,
        hder n, hd, iteratedDeriv_two_eq, iteratedDeriv_two_eq, ih]
      push_cast
      ring

lemma parabolic_not_mem_interior_basin {F : ℂ → ℂ} {z : ℂ} {R : ℝ}
    (hF : Differentiable ℂ F) (hz : F z = z) (hd : deriv F z = 1)
    (hd2 : deriv (deriv F) z ≠ 0)
    (hb : ∀ w ∈ basin F z, ‖w‖ ≤ R) : z ∉ interior (basin F z) := by
  intro hzin
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hzin)
  have hr2 : 0 < r / 2 := half_pos hr
  have hbound (n : ℕ) : ‖deriv (deriv (F^[n])) z‖ ≤ 2 * R / (r / 2) ^ 2 := by
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := z) (f := F^[n]) 2 hr2
      (hF.iterate n).diffContOnCl (fun w hw =>
        hb (F^[n] w) ((iterate_mem_basin_iff F z w n).mpr
          (hball (by
            rw [Metric.mem_ball, Metric.mem_sphere] at *
            linarith))))
    simpa only [iteratedDeriv_two_eq, Nat.factorial_two, Nat.cast_ofNat] using hc
  have hpos : 0 < ‖deriv (deriv F) z‖ := norm_pos_iff.mpr hd2
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * R / (r / 2) ^ 2) / ‖deriv (deriv F) z‖)
  have hlarge : 2 * R / (r / 2) ^ 2 < (n : ℝ) * ‖deriv (deriv F) z‖ :=
    (div_lt_iff₀ hpos).mp hn
  have hc := hbound n
  rw [parabolic_iterate_second_deriv hF hz hd, norm_mul, Complex.norm_natCast] at hc
  linarith

lemma isOpenMap_of_deriv_one {F : ℂ → ℂ} {z : ℂ}
    (hF : Differentiable ℂ F) (hd : deriv F z = 1) : IsOpenMap F := by
  rcases (show AnalyticOnNhd ℂ F univ from fun w _ => hF.analyticAt w).is_constant_or_isOpenMap
    with ⟨v, hv⟩ | ho
  · have he : F = fun _ => v := funext hv
    rw [he, deriv_const] at hd
    exact (zero_ne_one hd).elim
  · exact ho

lemma returnMap_fixed {c z : ℂ} (hfix : (Tantibar c)^[5] z = z) : returnMap c z = z := by
  change (Tantibar c)^[10] z = z
  rw [show 10 = 5 + 5 from rfl, Function.iterate_add_apply, hfix, hfix]

/-- All six required basin properties reduce to membership of the first return. -/
lemma component_properties_of_return_mem {c z : ℂ}
    (h_inj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (h_fix : (Tantibar c)^[5] z = z)
    (h_d1 : deriv ((Tantibar c)^[10]) z = 1)
    (h_d2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (h_tend : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hret : returnMap c c ∈ connectedComponentIn (interior (basin (returnMap c) z)) c) :
    let U := connectedComponentIn (interior (basin (returnMap c) z)) c
    c ∈ U ∧ IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧
      z ∈ frontier U ∧ MapsTo (returnMap c) U U := by
  have hc := critical_value_mem_interior h_inj h_fix h_d1 h_d2 h_tend
  have hmc := mem_connectedComponentIn hc
  have hmaps := mapsTo_component_of_return_mem (continuous_returnMap c)
    (isOpenMap_of_deriv_one (differentiable_returnMap c) h_d1) hc hret
  have hOpen : IsOpen (connectedComponentIn (interior (basin (returnMap c) z)) c) :=
    isOpen_interior.connectedComponentIn
  refine ⟨hmc, hOpen,
    isConnected_connectedComponentIn_iff.mpr hc,
    (isBounded_basin c z).subset ((connectedComponentIn_subset _ _).trans interior_subset),
    ?_, hmaps⟩
  rw [hOpen.frontier_eq]
  refine ⟨?_, ?_⟩
  · exact limit_mem_closure_of_mapsTo hmc hmaps (interior_subset hc)
  · intro hzU
    exact parabolic_not_mem_interior_basin (differentiable_returnMap c) (returnMap_fixed h_fix)
      h_d1 h_d2 (fun _ hw => norm_le_of_mem_basin hw) (connectedComponentIn_subset _ _ hzU)

end Submission.Obl.parabolic_characteristic_component_properties
