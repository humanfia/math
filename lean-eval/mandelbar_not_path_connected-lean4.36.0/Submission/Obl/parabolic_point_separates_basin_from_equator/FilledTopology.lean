import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_point_separates_basin_from_equator.Basic
import Submission.Obl.parabolic_boundary_conjugacy_germs.CircleSeparation

open Set Filter Topology Metric Function
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_point_separates_basin_from_equator

/-- The filled set contains every bounded domain whose boundary it contains. -/
lemma filled_contains_domain {c : ℂ} {D : Set ℂ} (hD : Bornology.IsBounded D)
    (hfront : frontier D ⊆ filled c) : closure D ⊆ filled c := by
  intro w hw
  apply mem_filled_of_return_bounded (M := ‖c‖ + 2)
  intro n
  have hd : Differentiable ℂ ((Tantibar c)^[10 * n]) := by
    rw [Function.iterate_mul]
    exact (parabolic_characteristic_component_properties.differentiable_returnMap c).iterate n
  exact Complex.norm_le_of_forall_mem_frontier_norm_le hD hd.diffContOnCl
    (fun v hv => (norm_lt_of_mem_filled
      ((iterate_mem_filled_iff (10 * n)).mpr (hfront hv))).le) hw

lemma exterior_component_unbounded {c w : ℂ} (hw : w ∉ filled c) :
    ¬ Bornology.IsBounded (connectedComponentIn (filled c)ᶜ w) := by
  intro hb
  have hfront : frontier (connectedComponentIn (filled c)ᶜ w) ⊆ filled c := by
    simpa only [compl_compl] using
      parabolic_boundary_conjugacy_germs.frontier_component_subset
        (isClosed_filled c).isOpen_compl w
  exact hw (filled_contains_domain hb hfront (subset_closure (mem_connectedComponentIn hw)))

lemma outside_disk_preconnected (R : ℝ) (hR : 0 < R) :
    IsPreconnected {w : ℂ | R < ‖w‖} := by
  have hs : IsPreconnected (sphere (0 : ℂ) 1 ×ˢ Ioi R) :=
    (isPreconnected_sphere (by simp : 1 < Module.rank ℝ ℂ) 0 1).prod isPreconnected_Ioi
  have hi := hs.image (fun p : ℂ × ℝ => (p.2 : ℂ) * p.1)
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst).continuousOn
  have heq : (fun p : ℂ × ℝ => (p.2 : ℂ) * p.1) '' (sphere (0 : ℂ) 1 ×ˢ Ioi R) =
      {w : ℂ | R < ‖w‖} := by
    ext w
    constructor
    · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
      simp only [mem_sphere, dist_zero_right] at hu
      simpa only [mem_ofPred, mem_Ioi, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hR.trans ht), hu, mul_one] using ht
    · intro hw
      have hwpos : 0 < ‖w‖ := hR.trans hw
      have hn : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hwpos.ne'
      refine ⟨(w / (‖w‖ : ℂ), ‖w‖), ⟨?_, hw⟩, ?_⟩
      · simp [hwpos.ne']
      · exact mul_div_cancel₀ w hn
  rwa [heq] at hi

lemma exterior_preconnected (c : ℂ) : IsPreconnected (filled c)ᶜ := by
  let S : Set ℂ := {w | ‖c‖ + 2 < ‖w‖}
  have hs : IsPreconnected S := outside_disk_preconnected _ (by positivity)
  have hSK : S ⊆ (filled c)ᶜ := fun w hw hK =>
    (norm_lt_of_mem_filled hK).not_gt hw
  let a : ℂ := (‖c‖ + 3 : ℝ)
  have ha : a ∈ S := by
    change ‖c‖ + 2 < ‖((‖c‖ + 3 : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith
  have hScomp := hs.subset_connectedComponentIn ha hSK
  have hcover : (filled c)ᶜ ⊆ connectedComponentIn (filled c)ᶜ a := by
    intro w hw
    obtain ⟨v, hv, hvn⟩ : ∃ v ∈ connectedComponentIn (filled c)ᶜ w, ‖c‖ + 2 < ‖v‖ := by
      by_contra h
      apply exterior_component_unbounded hw
      refine isBounded_iff_forall_norm_le.mpr ⟨‖c‖ + 2, fun v hv => ?_⟩
      exact le_of_not_gt (fun hvn => h ⟨v, hv, hvn⟩)
    have hc1 := connectedComponentIn_eq hv
    have hc2 := connectedComponentIn_eq (hScomp hvn)
    rw [hc2, ← hc1]
    exact mem_connectedComponentIn hw
  have heq : (filled c)ᶜ = connectedComponentIn (filled c)ᶜ a :=
    hcover.antisymm (connectedComponentIn_subset _ _)
  rw [heq]
  exact isPreconnected_connectedComponentIn

lemma exterior_connected (c : ℂ) : IsConnected (filled c)ᶜ := by
  refine ⟨?_, exterior_preconnected c⟩
  refine ⟨((‖c‖ + 3 : ℝ) : ℂ), fun h => ?_⟩
  have hb := norm_lt_of_mem_filled h
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hb
  linarith

end Submission.Obl.parabolic_point_separates_basin_from_equator
