import Submission.Port.RealIrreducible
import Submission.Obl.equator_fatou_free_points_accumulate.Reduction
import Submission.Obl.parabolic_characteristic_component_properties.Parabolic

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open Submission.Obl.parabolic_characteristic_component_properties

namespace Submission.Obl.equator_fatou_free_points_accumulate

lemma filled_uniform_bound {c w : ℂ} :
    w ∈ filledSet c ↔ ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ ‖c‖ + 2 := by
  constructor
  · rintro ⟨M, hM⟩ n
    by_contra hn
    obtain ⟨k, hk⟩ := exists_nat_gt M
    have h := linear_escape (le_of_not_ge hn) k
    have hb : ‖(Tantibar c)^[k] ((Tantibar c)^[n] w)‖ ≤ M := by
      rw [← iterate_add_apply]
      exact hM _
    linarith [norm_nonneg ((Tantibar c)^[n] w)]
  · exact fun h => ⟨‖c‖ + 2, h⟩

lemma isClosed_filledSet (c : ℂ) : IsClosed (filledSet c) := by
  have heq : filledSet c = ⋂ n : ℕ, {w : ℂ | ‖(Tantibar c)^[n] w‖ ≤ ‖c‖ + 2} := by
    ext w
    simpa only [mem_iInter, mem_ofPred_eq] using (filled_uniform_bound (c := c) (w := w))
  rw [heq]
  exact isClosed_iInter (fun n => isClosed_le ((continuous_tantibar c).iterate n).norm
    continuous_const)

lemma isCompact_filledSet (c : ℂ) : IsCompact (filledSet c) := by
  apply (isCompact_iff_isClosed_bounded).mpr
  refine ⟨isClosed_filledSet c, ?_⟩
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨‖c‖ + 2, fun w hw => ?_⟩
  simpa using (filled_uniform_bound.mp hw 0)

lemma mapsTo_filledSet (c : ℂ) (n : ℕ) : MapsTo ((Tantibar c)^[n]) (filledSet c) (filledSet c) := by
  rintro w ⟨M, hM⟩
  refine ⟨M, fun k => ?_⟩
  rw [← iterate_add_apply]
  exact hM _

lemma basin_subset_filledSet (c z : ℂ) : basin (returnMap c) z ⊆ filledSet c := by
  intro w hw
  apply filled_uniform_bound.mpr
  intro n
  apply norm_le_of_mem_basin (z := (Tantibar c)^[n] z)
  have ht := (((continuous_tantibar c).iterate n).tendsto z).comp hw
  simpa only [basin, mem_ofPred_eq, returnMap_iterate, Function.comp_def,
    ← iterate_add_apply, Nat.add_comm] using ht

lemma parabolic_not_mem_interior_filledSet {c z : ℂ}
    (hfix : (Tantibar c)^[5] z = z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0) :
    z ∉ interior (filledSet c) := by
  intro hz
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  have hF := differentiable_returnMap c
  have hFix : returnMap c z = z := returnMap_fixed hfix
  have hdF : deriv (returnMap c) z = 1 := hd
  have hb (n : ℕ) : ‖deriv (deriv ((returnMap c)^[n])) z‖ ≤
      2 * (‖c‖ + 2) / (r / 2) ^ 2 := by
    have he := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      (c := z) (C := ‖c‖ + 2) (f := (returnMap c)^[n]) 2 (half_pos hr) (hF.iterate n).diffContOnCl
      (fun w hw => ?_)
    · simpa only [iteratedDeriv_two_eq, Nat.factorial_two, Nat.cast_ofNat] using he
    · rw [returnMap_iterate]
      apply filled_uniform_bound.mp (hball ?_) (10 * n)
      rw [Metric.mem_sphere] at hw
      rw [Metric.mem_ball]
      linarith
  have hp : 0 < ‖deriv (deriv (returnMap c)) z‖ := norm_pos_iff.mpr hd2
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * (‖c‖ + 2) / (r / 2) ^ 2) /
    ‖deriv (deriv (returnMap c)) z‖)
  have hn' := (div_lt_iff₀ hp).mp hn
  have he := hb n
  rw [parabolic_iterate_second_deriv hF hFix hdF, norm_mul, Complex.norm_natCast] at he
  linarith

end Submission.Obl.equator_fatou_free_points_accumulate
