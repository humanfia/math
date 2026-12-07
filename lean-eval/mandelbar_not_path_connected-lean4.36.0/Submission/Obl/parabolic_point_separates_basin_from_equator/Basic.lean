import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_characteristic_component_properties

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Topology Metric Function
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_point_separates_basin_from_equator

def filled (c : ℂ) : Set ℂ :=
  {w | ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M}

def characteristic (c z : ℂ) : Set ℂ :=
  connectedComponentIn (interior
    {w : ℂ | Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)}) c

lemma norm_lt_of_mem_filled {c w : ℂ} (hw : w ∈ filled c) : ‖w‖ < ‖c‖ + 2 := by
  by_contra hsmall
  obtain ⟨M, hM⟩ := hw
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have h := parabolic_characteristic_component_properties.linear_escape (le_of_not_gt hsmall) n
  have hm := hM n
  linarith [norm_nonneg w]

lemma iterate_mem_filled_iff {c w : ℂ} (k : ℕ) :
    (Tantibar c)^[k] w ∈ filled c ↔ w ∈ filled c := by
  constructor
  · rintro ⟨M, hM⟩
    let B := max M (∑ j ∈ Finset.range k, ‖(Tantibar c)^[j] w‖)
    refine ⟨B, fun n => ?_⟩
    by_cases hn : n < k
    · exact (Finset.single_le_sum (fun j _ => norm_nonneg ((Tantibar c)^[j] w))
        (Finset.mem_range.mpr hn)).trans
        (le_max_right _ _)
    · have heq : n = (n - k) + k := by omega
      rw [heq, Function.iterate_add_apply]
      exact (hM (n - k)).trans (le_max_left _ _)
  · rintro ⟨M, hM⟩
    refine ⟨M, fun n => ?_⟩
    rw [← Function.iterate_add_apply]
    exact hM (n + k)

lemma filled_eq_inter_closed (c : ℂ) :
    filled c = ⋂ n : ℕ, {w | ‖(Tantibar c)^[n] w‖ ≤ ‖c‖ + 2} := by
  ext w
  simp only [mem_iInter, mem_ofPred]
  exact ⟨fun hw n => (norm_lt_of_mem_filled ((iterate_mem_filled_iff n).mpr hw)).le,
    fun hw => ⟨‖c‖ + 2, hw⟩⟩

lemma isClosed_filled (c : ℂ) : IsClosed (filled c) := by
  rw [filled_eq_inter_closed]
  exact isClosed_iInter fun n => isClosed_le
    ((parabolic_characteristic_component_properties.continuous_tantibar c).iterate n).norm
    continuous_const

lemma isCompact_filled (c : ℂ) : IsCompact (filled c) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_filled c) (isBounded_iff_forall_norm_le.mpr
    ⟨‖c‖ + 2, fun _ hw => (norm_lt_of_mem_filled hw).le⟩)

lemma mem_filled_of_return_bounded {c w : ℂ} {M : ℝ}
    (hM : ∀ n : ℕ, ‖(Tantibar c)^[10 * n] w‖ ≤ M) : w ∈ filled c := by
  by_contra hnot
  have hex : ∃ n : ℕ, ‖c‖ + 2 ≤ ‖(Tantibar c)^[n] w‖ := by
    by_contra h
    apply hnot
    refine ⟨‖c‖ + 2, fun n => ?_⟩
    exact le_of_lt (lt_of_not_ge (fun hn => h ⟨n, hn⟩))
  obtain ⟨k, hk⟩ := hex
  obtain ⟨n, hn⟩ := exists_nat_gt (M + k)
  have hkn : k ≤ 10 * n := by
    have hM0 : 0 ≤ M := (norm_nonneg w).trans (by simpa using hM 0)
    have hnk : (k : ℝ) < n := by linarith
    have : k < n := by exact_mod_cast hnk
    omega
  have h := parabolic_characteristic_component_properties.linear_escape hk (10 * n - k)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hkn] at h
  have hb := hM n
  rw [Nat.cast_sub hkn] at h
  push_cast at h
  nlinarith [norm_nonneg ((Tantibar c)^[k] w), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

lemma basin_subset_filled (c z : ℂ) :
    {w : ℂ | Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)} ⊆ filled c := by
  intro w hw
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (Metric.isBounded_range_of_tendsto _ hw)
  exact mem_filled_of_return_bounded (fun n => hM _ (mem_range_self n))

lemma characteristic_subset_filled (c z : ℂ) : characteristic c z ⊆ filled c :=
  (connectedComponentIn_subset _ _).trans (interior_subset.trans (basin_subset_filled c z))

lemma parabolic_not_mem_interior_filled {c z : ℂ}
    (hz : (Tantibar c)^[5] z = z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0) : z ∉ interior (filled c) := by
  intro hin
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hin)
  let F := (Tantibar c)^[10]
  have hF : Differentiable ℂ F :=
    parabolic_characteristic_component_properties.differentiable_returnMap c
  have hfix : F z = z :=
    parabolic_characteristic_component_properties.returnMap_fixed hz
  have hbound (n : ℕ) : ‖deriv (deriv (F^[n])) z‖ ≤
      2 * (‖c‖ + 2) / (r / 2) ^ 2 := by
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      (c := z) (f := F^[n]) (C := ‖c‖ + 2) 2 (half_pos hr) (hF.iterate n).diffContOnCl
      (fun w hw => ?_)
    · simpa only [parabolic_characteristic_component_properties.iteratedDeriv_two_eq,
        Nat.factorial_two, Nat.cast_ofNat] using h
    · have hwK : w ∈ filled c := hb (by
        rw [Metric.mem_ball, Metric.mem_sphere] at *
        linarith)
      have hnK := (iterate_mem_filled_iff (10 * n)).mpr hwK
      have hi : F^[n] = (Tantibar c)^[10 * n] := (Function.iterate_mul _ _ _).symm
      rw [hi]
      exact (norm_lt_of_mem_filled hnK).le
  have hpos : 0 < ‖deriv (deriv F) z‖ := norm_pos_iff.mpr hd2
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * (‖c‖ + 2) / (r / 2) ^ 2) /
    ‖deriv (deriv F) z‖)
  have hn' := (div_lt_iff₀ hpos).mp hn
  have h := hbound n
  rw [parabolic_characteristic_component_properties.parabolic_iterate_second_deriv hF hfix hd,
    norm_mul, Complex.norm_natCast] at h
  linarith

lemma characteristic_avoids_parabolic {c z : ℂ}
    (hz : (Tantibar c)^[5] z = z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0) : z ∉ characteristic c z := by
  intro h
  apply parabolic_not_mem_interior_filled hz hd hd2
  exact interior_mono (basin_subset_filled c z) (connectedComponentIn_subset _ _ h)

lemma separation_of_equator_component_exclusion {K A E : Set ℂ} {c z : ℂ}
    (hA : IsPreconnected A) (hc : c ∈ A) (hAK : A ⊆ K) (hzA : z ∉ A)
    (hE : Disjoint E (connectedComponentIn (K \ {z}) c))
    {C : Set ℂ} (hCK : C ⊆ K) (hC : IsPreconnected C)
    (hCA : (C ∩ A).Nonempty) (hCE : (C ∩ E).Nonempty) : z ∈ C := by
  by_contra hzC
  have hAs : A ⊆ K \ {z} := fun w hw => ⟨hAK hw, fun hwz => hzA (hwz ▸ hw)⟩
  have hCs : C ⊆ K \ {z} := fun w hw => ⟨hCK hw, fun hwz => hzC (hwz ▸ hw)⟩
  obtain ⟨a, haC, haA⟩ := hCA
  obtain ⟨e, heC, heE⟩ := hCE
  have ha := hA.subset_connectedComponentIn hc hAs haA
  have he := hC.subset_connectedComponentIn haC hCs heC
  rw [← connectedComponentIn_eq ha] at he
  exact Set.disjoint_left.mp hE heE he

end Submission.Obl.parabolic_point_separates_basin_from_equator
