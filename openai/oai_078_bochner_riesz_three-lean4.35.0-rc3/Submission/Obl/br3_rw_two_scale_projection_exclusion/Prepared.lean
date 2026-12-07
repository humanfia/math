import Submission.Obl.br3_rw_two_scale_projection_exclusion.Interface
import Submission.Obl.br3_rw_two_scale_projection_exclusion.StripPruning

namespace Submission.Obl.br3_rw_two_scale_projection_exclusion

open Finset

/-- Prune the whole weighted system without imposing conditions on
zero-weight direction tags or changing any original weights. -/
theorem ProjectionSystem.exists_pruned_family {a b g h ζ ε r δ : ℝ}
    (sys : ProjectionSystem a b g h ζ ε r δ) {T : ℝ}
    (hδ : 0 < δ) (hδr : δ ≤ r) (hT : 0 < T)
    (hbudget : 2 * δ ^ (-a - ε) < r ^ (-a + h) * T) :
    ∃ P : ℕ → Finset (EuclideanSpace ℝ (Fin 2)),
      (∀ k, P k ⊆ sys.F k) ∧
      (∀ k ∈ sys.C, 0 < sys.ω k → ∀ j : ℤ,
        ((((P k).filter (fun x => ⌊(x 1 - sys.w k * x 0) / r⌋ = j)).image
          (fun x => ⌊(x 1 - sys.w k * x 0) / δ⌋)).card : ℝ) ≤ T) ∧
      (∀ k ∈ sys.C, 0 < sys.ω k → ∀ x ∈ P k, ∀ y ∈ sys.F k,
        ⌊(y 1 - sys.w k * y 0) / r⌋ = ⌊(x 1 - sys.w k * x 0) / r⌋ → y ∈ P k) ∧
      δ ^ ε - δ ^ ζ ≤ ∑ k ∈ sys.C, sys.ω k * (∑ x ∈ P k, sys.μ x) := by
  classical
  have hex (k : ℕ) : ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), P ⊆ sys.F k ∧
      (k ∈ sys.C → 0 < sys.ω k →
        (∑ x ∈ sys.F k \ P, sys.μ x) < δ ^ ζ ∧
        (∀ j : ℤ,
          (((P.filter (fun x => ⌊(x 1 - sys.w k * x 0) / r⌋ = j)).image
            (fun x => ⌊(x 1 - sys.w k * x 0) / δ⌋)).card : ℝ) ≤ T) ∧
        ∀ x ∈ P, ∀ y ∈ sys.F k,
          ⌊(y 1 - sys.w k * y 0) / r⌋ = ⌊(x 1 - sys.w k * x 0) / r⌋ → y ∈ P) := by
    by_cases hk : k ∈ sys.C ∧ 0 < sys.ω k
    · obtain ⟨P, hPF, hloss, hstrip, hfull⟩ := prune_projection_strips (sys.F k) sys.μ
        (sys.w k) hδ hδr hT (sys.fine_upper k hk.1 hk.2) hbudget
        (sys.coarse_robust k hk.1 hk.2)
      exact ⟨P, hPF, fun _ _ => ⟨hloss, hstrip, hfull⟩⟩
    · exact ⟨sys.F k, Subset.rfl, fun hkC hω => False.elim (hk ⟨hkC, hω⟩)⟩
  choose P hP using hex
  refine ⟨P, fun k => (hP k).1,
    fun k hk hω => ((hP k).2 hk hω).2.1,
    fun k hk hω => ((hP k).2 hk hω).2.2, ?_⟩
  have hterm (k : ℕ) (hk : k ∈ sys.C) :
      sys.ω k * (∑ x ∈ sys.F k, sys.μ x) ≤
        sys.ω k * (∑ x ∈ P k, sys.μ x) + sys.ω k * δ ^ ζ := by
    rcases (sys.direction_support k hk).1.eq_or_lt with hzero | hpos
    · rw [← hzero]
      simp only [zero_mul, zero_add, le_refl]
    · have hsplit := sum_sdiff (f := sys.μ) (hP k).1
      have hloss := ((hP k).2 hk hpos).1
      have hh : (∑ x ∈ sys.F k, sys.μ x) ≤ (∑ x ∈ P k, sys.μ x) + δ ^ ζ := by
        linarith
      simpa only [mul_add] using mul_le_mul_of_nonneg_left hh hpos.le
  have hh := sum_le_sum hterm
  rw [sum_add_distrib, ← sum_mul, sys.direction_total, one_mul] at hh
  linarith [sys.retained]

end Submission.Obl.br3_rw_two_scale_projection_exclusion
