import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_characteristic_component_properties.Dynamics
import Submission.Obl.parabolic_characteristic_component_properties.Inverse
-- v4.36 port: heartbeats
set_option maxHeartbeats 4000000

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.parabolic_characteristic_component_properties

lemma returnMap_closed_finite {c z : ℂ} (hd : deriv (returnMap c) z = 1) :
    IsClosedMap (returnMap c) ∧ ∀ y : ℂ, (returnMap c ⁻¹' {y}).Finite := by
  obtain ⟨Q, hQ⟩ := normalized_fatou_coordinates_five.exists_Q c
  let p := (Q.map (starRingEnd ℂ)).comp Q
  have he : returnMap c = p.eval := normalized_fatou_coordinates_five.iterate_ten_eq hQ
  constructor
  · rw [he]; exact p.isClosedMap_eval
  · intro y
    have hp : p ≠ Polynomial.C y := by
      intro hh
      have hc : returnMap c = fun _ => y := by simp only [he, hh, Polynomial.eval_C]
      rw [hc, deriv_const] at hd
      exact zero_ne_one hd
    rw [he, Polynomial.preimage_eval_singleton hp]
    exact Polynomial.rootSet_finite _ _

/-- The unique critical orbit belongs to the immediate component of its parabolic phase. -/
lemma critical_value_return_mem {c z : ℂ}
    (h_inj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (h_fix : (Tantibar c)^[5] z = z)
    (h_per : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (h_d1 : deriv ((Tantibar c)^[10]) z = 1)
    (h_d2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (h_tend : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    returnMap c c ∈ connectedComponentIn (interior (basin (returnMap c) z)) c := by
  classical
  obtain ⟨⟨Φ, P, hPo, hPc, hPm, hPt, hΦd, hΦi, hΦeq, hΦsur, hPe⟩, _⟩ :=
    normalized_fatou_coordinates_five.main_theorem c z h_inj h_fix h_d1 h_d2 h_tend
  have hPF : MapsTo (returnMap c) P P := by
    intro w hw
    change (Tantibar c)^[10] w ∈ P
    rw [show 10 = 5 + 5 from rfl, Function.iterate_add_apply]
    exact hPm (hPm hw)
  have hΦF : ∀ w ∈ P, Φ (returnMap c w) = Φ w + 1 := by
    intro w hw
    change Φ ((Tantibar c)^[10] w) = Φ w + 1
    rw [show 10 = 5 + 5 from rfl, Function.iterate_add_apply,
      hΦeq _ (hPm hw), hΦeq _ hw]
    simp only [map_add, map_div₀, map_one, map_ofNat, Complex.conj_conj]
    ring
  obtain ⟨R, ψ, hψd, hψm, hψne, hψF⟩ :=
    exists_fatou_inverse hPo hΦd hΦi hPF hΦF hΦsur
  let ξ : ℂ := (R + 1 : ℝ)
  have hξ : ξ ∈ rightHalfPlane R := by
    change R < (R + 1 : ℝ)
    linarith
  let a := ψ ξ
  let S := interior (basin (returnMap c) z)
  let U := connectedComponentIn S a
  have hPS : P ⊆ S := by
    apply interior_maximal ?_ hPo
    intro w hw
    rw [basin_returnMap]
    exact hPt w hw
  have haP : a ∈ P := hψm hξ
  have haS : a ∈ S := hPS haP
  have hPU : P ⊆ U := hPc.subset_connectedComponentIn haP hPS
  have hTU : MapsTo ((Tantibar c)^[5]) U U :=
    firstReturn_mapsTo_component h_fix hPc haP hPS hPm
  have hFU : MapsTo (returnMap c) U U := by
    intro w hw
    change (Tantibar c)^[10] w ∈ U
    rw [show 10 = 5 + 5 from rfl, Function.iterate_add_apply]
    exact hTU (hTU hw)
  have hcrit : ∃ w ∈ U, deriv (returnMap c) w = 0 := by
    by_contra hn
    push_neg at hn
    obtain ⟨hclosed, hfinite⟩ := returnMap_closed_finite h_d1
    have hback : returnMap c ⁻¹' S ⊆ S := by
      intro w hw
      exact mem_interior_basin_of_iterate (continuous_returnMap c) 1 hw
    have hloc : IsLocalHomeomorphOn (returnMap c) U := by
      intro w hw
      have hA := (differentiable_returnMap c).analyticAt w
      exact ⟨_, (hA.hasStrictDerivAt.hasStrictFDerivAt_equiv (hn w hw)).mem_toOpenPartialHomeomorph_source,
        by simp⟩
    have hcov := covering_component isOpen_interior haS (continuous_returnMap c)
      hclosed hfinite hback hFU hloc
    exact no_bounded_cover_with_fatou_inverse (differentiable_returnMap c) hFU hcov hn
      (fun w hw => norm_le_of_mem_basin (interior_subset (connectedComponentIn_subset S a hw)))
      hψd (fun w hw => hPU (hψm hw)) hψF hξ (hψne ξ hξ)
  obtain ⟨w, hwU, hwd⟩ := hcrit
  obtain ⟨j, hj, hj0⟩ := critical_returnMap_hits_zero hwd
  have hjc : (Tantibar c)^[j + 1] w = c := by
    rw [Function.iterate_succ_apply', hj0]
    simp [Tantibar]
  have hwB : w ∈ basin (returnMap c) z :=
    interior_subset (connectedComponentIn_subset S a hwU)
  have hcB : c ∈ basin (returnMap c) z :=
    interior_subset (critical_value_mem_interior h_inj h_fix h_d1 h_d2 h_tend)
  have hjfix : (Tantibar c)^[j + 1] z = z := by
    have hh := (((continuous_tantibar c).iterate (j + 1)).tendsto z).comp hwB
    have ht : Tendsto (fun n : ℕ => (returnMap c)^[n] c) atTop
        (𝓝 ((Tantibar c)^[j + 1] z)) := by
      refine hh.congr fun n => ?_
      have hcom := (Commute.iterate_iterate_self (Tantibar c) (j + 1) 10).iterate_right n
      exact (hcom w).trans (by rw [hjc]; rfl)
    exact tendsto_nhds_unique ht hcB
  have hcU : c ∈ U := by
    rcases short_period_multiple_five h_fix h_per (by omega : 0 < j + 1)
      (by omega : j + 1 ≤ 10) hjfix with he | he
    · rw [he] at hjc
      exact hjc ▸ hTU hwU
    · rw [he] at hjc
      exact hjc ▸ hFU hwU
  rw [← connectedComponentIn_eq hcU]
  exact hFU hcU

end Submission.Obl.parabolic_characteristic_component_properties
