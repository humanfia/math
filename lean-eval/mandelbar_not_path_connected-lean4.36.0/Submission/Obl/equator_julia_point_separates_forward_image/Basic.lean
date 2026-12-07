import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_characteristic_component_properties.Bounded

-- v4.36 port: noncomputable section
noncomputable section


namespace Submission.Obl.equator_julia_point_separates_forward_image

open Set Function Filter Topology Metric
open LeanEval.ComplexAnalysis

/-- The filled Julia set, expressed by bounded forward orbits. -/
def filled (c : ℂ) : Set ℂ :=
  {w | ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M}

lemma iterate_mem_filled {c w : ℂ} (hw : w ∈ filled c) (n : ℕ) :
    (Tantibar c)^[n] w ∈ filled c := by
  obtain ⟨M, hM⟩ := hw
  exact ⟨M, fun k => by simpa only [← iterate_add_apply] using hM (k + n)⟩

lemma norm_le_of_mem_filled {c w : ℂ} (hw : w ∈ filled c) : ‖w‖ ≤ ‖c‖ + 2 := by
  by_contra hn
  obtain ⟨M, hM⟩ := hw
  obtain ⟨n, hnM⟩ := exists_nat_gt M
  have he := parabolic_characteristic_component_properties.linear_escape (le_of_not_ge hn) n
  have hb := hM n
  linarith [norm_nonneg w]

lemma mem_filled_iff {c w : ℂ} :
    w ∈ filled c ↔ ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ ‖c‖ + 2 :=
  ⟨fun hw n => norm_le_of_mem_filled (iterate_mem_filled hw n), fun h => ⟨_, h⟩⟩

lemma isClosed_filled (c : ℂ) : IsClosed (filled c) := by
  have heq : filled c = ⋂ n : ℕ, {w : ℂ | ‖(Tantibar c)^[n] w‖ ≤ ‖c‖ + 2} := by
    ext w
    simp only [mem_iInter, mem_ofPred_eq, mem_filled_iff]
  rw [heq]
  apply isClosed_iInter
  intro n
  exact isClosed_le ((Submission.Seed.Mandelbar.continuous_iterate_tantibar n).comp
    (continuous_const.prodMk continuous_id)).norm continuous_const

lemma isCompact_filled (c : ℂ) : IsCompact (filled c) :=
  isCompact_iff_isClosed_bounded.mpr ⟨isClosed_filled c,
    isBounded_iff_forall_norm_le.mpr ⟨‖c‖ + 2, fun _ hw => norm_le_of_mem_filled hw⟩⟩

/-- Bounding all even iterates is sufficient to bound the full orbit. -/
lemma mem_filled_of_even_bounded {c w : ℂ} {M : ℝ}
    (h : ∀ n : ℕ, ‖(Tantibar c)^[2 * n] w‖ ≤ M) : w ∈ filled c := by
  refine ⟨max M (M ^ 2 + ‖c‖), fun n => ?_⟩
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact (h k).trans (le_max_left _ _)
  · rw [iterate_succ_apply']
    have hMk : ‖(Tantibar c)^[2 * k] w‖ ≤ M := h k
    calc
      ‖Tantibar c ((Tantibar c)^[2 * k] w)‖ ≤
          ‖(Tantibar c)^[2 * k] w‖ ^ 2 + ‖c‖ := by
        have hnorm := norm_add_le ((starRingEnd ℂ ((Tantibar c)^[2 * k] w)) ^ 2) c
        rw [Complex.norm_pow, Complex.norm_conj] at hnorm
        exact hnorm
      _ ≤ M ^ 2 + ‖c‖ := by gcongr
      _ ≤ max M (M ^ 2 + ‖c‖) := le_max_right _ _

/-- A bounded domain with frontier in the filled set is itself filled, by the
maximum modulus principle applied to every even iterate. -/
lemma subset_filled_of_frontier_subset {c : ℂ} {D : Set ℂ}
    (hDb : Bornology.IsBounded D) (hfr : frontier D ⊆ filled c) :
    closure D ⊆ filled c := by
  intro w hw
  apply mem_filled_of_even_bounded (M := ‖c‖ + 2)
  intro n
  have hd : Differentiable ℂ ((Tantibar c)^[2 * n]) := by
    rw [Submission.Seed.Mandelbar.iterate_two_mul]
    exact (Polynomial.differentiable (Submission.Seed.Mandelbar.secondIterate c)).iterate n
  exact Complex.norm_le_of_forall_mem_frontier_norm_le hDb
    hd.diffContOnCl (fun v hv => norm_le_of_mem_filled (iterate_mem_filled (hfr hv) (2 * n))) hw

/-- Fatou-freeness excludes the closure of every connected bounded domain whose
frontier is contained in the filled set. -/
lemma fatou_free_notMem_closure_domain {c w : ℂ}
    (hw : ∀ v ∈ interior (filled c),
      w ∉ closure (connectedComponentIn (interior (filled c)) v))
    {D : Set ℂ} (hDo : IsOpen D) (hDc : IsPreconnected D)
    (hDb : Bornology.IsBounded D) (hfr : frontier D ⊆ filled c) : w ∉ closure D := by
  intro hwD
  obtain ⟨v, hv⟩ := (show (closure D).Nonempty from ⟨w, hwD⟩).of_closure
  have hDi : D ⊆ interior (filled c) :=
    interior_maximal (subset_closure.trans (subset_filled_of_frontier_subset hDb hfr)) hDo
  exact hw v (hDi hv)
    (closure_mono (hDc.subset_connectedComponentIn hv hDi) hwD)

end Submission.Obl.equator_julia_point_separates_forward_image
