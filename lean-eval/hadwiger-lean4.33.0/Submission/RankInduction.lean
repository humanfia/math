import Submission.HyperplaneRestriction

open LeanEval.ConvexGeometry
open scoped Cardinal Classical

namespace Submission

theorem hadwiger_succ_of_simple_classification (n : ℕ)
    (hclass : ∀ f : valuations (n + 1),
      IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ) →
        ∃ c : ℝ, f = c • intrinsicValuation (n + 1) (Fin.last (n + 1)))
    (ih : Module.finrank ℝ (valuations n) = n + 1) :
    Module.finrank ℝ (valuations (n + 1)) = n + 2 := by
  let volumeValuation := intrinsicValuation (n + 1) (Fin.last (n + 1))
  have hvolumeKer : volumeValuation ∈ LinearMap.ker (restrictValuation n) := by
    exact LinearMap.mem_ker.mpr (restrictValuation_intrinsicValuation_top n)
  have hkerLe : LinearMap.ker (restrictValuation n) ≤ ℝ ∙ volumeValuation := by
    intro f hf
    obtain ⟨c, rfl⟩ := hclass f (ker_restrictValuation_isSimple n f hf)
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self volumeValuation)
  have hkerRank : Module.rank ℝ (LinearMap.ker (restrictValuation n)) ≤ 1 := by
    calc
      Module.rank ℝ (LinearMap.ker (restrictValuation n)) ≤
          Module.rank ℝ (ℝ ∙ volumeValuation) := Submodule.rank_mono hkerLe
      _ ≤ Cardinal.mk ({volumeValuation} : Set (valuations (n + 1))) := rank_span_le _
      _ = 1 := Cardinal.mk_singleton _
  letI : Module.Finite ℝ (valuations n) :=
    Module.finite_of_finrank_eq_succ ih
  have hlowerRank : Module.rank ℝ (valuations n) = (n + 1 : ℕ) := by
    rw [← Module.finrank_eq_rank, ih]
  have hupper : Module.rank ℝ (valuations (n + 1)) ≤ (n + 2 : ℕ) := by
    rw [← LinearMap.rank_range_add_rank_ker (restrictValuation n)]
    calc
      Module.rank ℝ (LinearMap.range (restrictValuation n)) +
          Module.rank ℝ (LinearMap.ker (restrictValuation n)) ≤
          Module.rank ℝ (valuations n) + 1 :=
        add_le_add (LinearMap.range (restrictValuation n)).rank_le hkerRank
      _ = (n + 2 : ℕ) := by rw [hlowerRank]; norm_cast
  have hlower : (n + 2 : ℕ) ≤ Module.rank ℝ (valuations (n + 1)) := by
    have hli := (intrinsicValuation_linearIndependent (n + 1)).cardinal_le_rank
    simpa [Cardinal.mk_fin, Nat.add_assoc] using hli
  have hrank : Module.rank ℝ (valuations (n + 1)) = (n + 2 : ℕ) :=
    le_antisymm hupper hlower
  exact Module.finrank_eq_of_rank_eq hrank

end Submission
