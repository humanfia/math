import Submission.Obl.br3_rw_original_marginal_robust_completion.Interfaces

namespace Submission.Obl.br3_rw_original_marginal_robust_completion

open Finset
open scoped Classical

def Bad (X : Finset Plane) (μ : Plane → ℝ) (f : Plane → ℤ) (τ L : ℝ) : Prop :=
  ∃ Q : Finset Plane, Q ⊆ X ∧ τ ≤ ∑ x ∈ Q, μ x ∧ ((Q.image f).card : ℝ) < L

theorem not_bad_iff (X : Finset Plane) (μ : Plane → ℝ) (f : Plane → ℤ) (τ L : ℝ) :
    ¬ Bad X μ f τ L ↔ ∀ Q : Finset Plane, Q ⊆ X → τ ≤ ∑ x ∈ Q, μ x →
      L ≤ ((Q.image f).card : ℝ) := by
  simp only [Bad, not_exists, not_and, not_lt]

/-- The graph of finite direction fibres has the usual iterated weighted mass. -/
theorem graph_mass (X : Finset Plane) (B : Finset ℕ) (Q : ℕ → Finset Plane)
    (μ : Plane → ℝ) (ω : ℕ → ℝ) (hQ : ∀ k ∈ B, Q k ⊆ X) :
    let H := (X ×ˢ B).filter (fun p => p.1 ∈ Q p.2)
    (∑ p ∈ H.filter (fun p => p.1 ∈ X ∧ p.2 ∈ B), μ p.1 * ω p.2) =
      ∑ k ∈ B, ω k * (∑ x ∈ Q k, μ x) := by
  classical
  dsimp only
  have hf : ((X ×ˢ B).filter (fun p => p.1 ∈ Q p.2)).filter
      (fun p => p.1 ∈ X ∧ p.2 ∈ B) =
      (X ×ˢ B).filter (fun p => p.1 ∈ Q p.2) := by
    ext p
    simp only [mem_filter, mem_product]
    tauto
  rw [hf, sum_filter, sum_product, sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [mul_sum, ← sum_filter]
  have hfilter : X.filter (fun x => x ∈ Q k) = Q k := by
    rw [filter_mem_eq_inter, inter_eq_right.mpr (hQ k hk)]
  rw [hfilter]
  exact sum_congr rfl fun x hx => mul_comm _ _

/-- Integer projection bins themselves supply an error-r cover. -/
theorem bin_cover {r : ℝ} (hr : 0 < r) (w : ℝ) (Q : Finset Plane) :
    ∃ S : Finset ℝ, S.card ≤ (Q.image (proj r w)).card ∧
      ∀ x ∈ Q, ∃ c ∈ S, |x 1 - w * x 0 - c| ≤ r := by
  classical
  refine ⟨(Q.image (proj r w)).image (fun m : ℤ => (m : ℝ) * r), card_image_le, ?_⟩
  intro x hx
  refine ⟨(proj r w x : ℝ) * r, mem_image_of_mem _ (mem_image_of_mem _ hx), ?_⟩
  have hlo := (le_div_iff₀ hr).mp (Int.floor_le ((x 1 - w * x 0) / r))
  have hhi := (div_lt_iff₀ hr).mp (Int.lt_floor_add_one ((x 1 - w * x 0) / r))
  change |x 1 - w * x 0 - (⌊(x 1 - w * x 0) / r⌋ : ℝ) * r| ≤ r
  rw [abs_le]
  constructor <;> nlinarith

/-- A weighted projection bound controls the original weight of directions
with a robust witness of small projection. No direction law is conditioned. -/
theorem bad_weight_lt {r η τ L A : ℝ} (hr : 0 < r) (hτ : 0 < τ)
    (hbudget : r ^ η ≤ τ * τ) (hL : L < A)
    (X : Finset Plane) (μ : Plane → ℝ) (B : Finset ℕ) (w ω : ℕ → ℝ)
    (hω : ∀ k ∈ B, 0 ≤ ω k)
    (htest : ∀ (H : Finset (Plane × ℕ)) (M : ℕ),
      r ^ η ≤ ∑ p ∈ H.filter (fun p => p.1 ∈ X ∧ p.2 ∈ B), μ p.1 * ω p.2 →
      (∀ k ∈ B, ∃ S : Finset ℝ, S.card ≤ M ∧ ∀ x ∈ X, (x, k) ∈ H →
        ∃ c ∈ S, |x 1 - w k * x 0 - c| ≤ r) → A ≤ (M : ℝ)) :
    (∑ k ∈ B.filter (fun k => Bad X μ (proj r (w k)) τ L), ω k) < τ := by
  classical
  let C := B.filter (fun k => Bad X μ (proj r (w k)) τ L)
  by_contra hn
  have hmass : τ ≤ ∑ k ∈ C, ω k := le_of_not_gt hn
  have hC : C.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, sum_empty] at hmass
    linarith
  have hwitness : ∀ k, ∃ Q : Finset Plane, Q ⊆ X ∧
      (k ∈ C → τ ≤ ∑ x ∈ Q, μ x ∧ ((Q.image (proj r (w k))).card : ℝ) < L) ∧
      (k ∉ C → Q = ∅) := by
    intro k
    by_cases hk : k ∈ C
    · obtain ⟨Q, hQ, hm, hc⟩ := (mem_filter.mp hk).2
      exact ⟨Q, hQ, fun _ => ⟨hm, hc⟩, fun hn => (hn hk).elim⟩
    · exact ⟨∅, empty_subset _, fun h => (hk h).elim, fun _ => rfl⟩
  choose Q hQ hQbad hQempty using hwitness
  let M := C.sup fun k => (Q k |>.image (proj r (w k))).card
  obtain ⟨k₀, hk₀, hmax⟩ := C.exists_mem_eq_sup hC
    (fun k => (Q k |>.image (proj r (w k))).card)
  have hMA : (M : ℝ) < A := by
    change ((C.sup _ : ℕ) : ℝ) < A
    rw [hmax]
    exact (hQbad k₀ hk₀).2.trans hL
  let H := (X ×ˢ B).filter (fun p => p.1 ∈ Q p.2)
  have hgraph : r ^ η ≤ ∑ p ∈ H.filter
      (fun p => p.1 ∈ X ∧ p.2 ∈ B), μ p.1 * ω p.2 := by
    rw [graph_mass X B Q μ ω (fun k hk => hQ k)]
    calc
      r ^ η ≤ τ * τ := hbudget
      _ ≤ (∑ k ∈ C, ω k) * τ := mul_le_mul_of_nonneg_right hmass hτ.le
      _ = ∑ k ∈ C, ω k * τ := sum_mul _ _ _
      _ ≤ ∑ k ∈ C, ω k * (∑ x ∈ Q k, μ x) :=
        sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hQbad k hk).1
          (hω k (mem_filter.mp hk).1)
      _ = ∑ k ∈ B, ω k * (∑ x ∈ Q k, μ x) := by
        apply sum_subset (filter_subset _ _)
        intro k hkB hkC
        rw [hQempty k hkC, sum_empty, mul_zero]
  have hcover : ∀ k ∈ B, ∃ S : Finset ℝ, S.card ≤ M ∧
      ∀ x ∈ X, (x, k) ∈ H → ∃ c ∈ S, |x 1 - w k * x 0 - c| ≤ r := by
    intro k hkB
    by_cases hkC : k ∈ C
    · obtain ⟨S, hc, hcov⟩ := bin_cover hr (w k) (Q k)
      refine ⟨S, hc.trans (show (Q k |>.image (proj r (w k))).card ≤ M from
        le_sup (f := fun j => (Q j |>.image (proj r (w j))).card) hkC), fun x hx hxH => ?_⟩
      exact hcov x (mem_filter.mp hxH).2
    · refine ⟨∅, Nat.zero_le _, fun x hx hxH => ?_⟩
      have := (mem_filter.mp hxH).2
      rw [hQempty k hkC] at this
      exact (notMem_empty x this).elim
  exact (not_le_of_gt hMA) (htest H M hgraph hcover)

end Submission.Obl.br3_rw_original_marginal_robust_completion
