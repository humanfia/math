import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Pruning

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision

open scoped BigOperators
open Submission.Lib.BR3TwoSided (Configuration Lower)

/-- Upfront pruning at finitely many scales, followed by one simultaneous repair.
The scale menu and its restrictions may be chosen after the source is given. -/
theorem prune_many_scales {s d t ε e₀ e eCap η : ℝ}
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2) (hε : 0 < ε)
    (he : e₀ + 2 * ε ≤ e) (hη : 4 * ε ≤ η) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ ≤ 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      Configuration ρ ε s d P m T → Lower ρ ε d P →
      (∀ x ∈ P, Lower ρ ε s (T x)) →
      ((P.biUnion T).card : ℝ) < ρ ^ (-(t + e₀)) * m →
      ∀ (K : Type*) (levels : Finset K) (a loss : K → ℝ)
        (V : K → Plane → Finset Plane),
      (∀ k ∈ levels, ∀ x ∈ P, V k x ⊆ T x) →
      (∀ k ∈ levels,
        (∑ x ∈ P, (((T x).card : ℝ) - (V k x).card)) ≤ loss k) →
      (∑ k ∈ levels, loss k) ≤ P.card * m / 2 →
      (∀ k ∈ levels, DegreeCap ρ eCap (a k) d t P (V k)) →
      ∃ (Q : Finset Plane) (n : ℕ) (U : Plane → Finset Plane),
        Q ⊆ P ∧ (∀ k ∈ levels, ∀ x ∈ Q, U x ⊆ V k x) ∧
        Configuration ρ η s d Q n U ∧ Lower ρ η d Q ∧
        (∀ x ∈ Q, Lower ρ η s (U x)) ∧
        ((Q.biUnion U).card : ℝ) < ρ ^ (-(t + e)) * n ∧
        ∀ k ∈ levels, DegreeCap ρ eCap (a k) d t Q U := by
  classical
  obtain ⟨D, hD, hreg⟩ := regularize_pruned_source hs hs2 hd hd2 hε he hη
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρD hρ1 P m T hC hLP hLT hbudget K levels a loss V hV hloss htotal hcap
  let W := trimFibre T levels V
  have hWP : ∀ x ∈ P, W x ⊆ T x := fun x _ => trimFibre_subset T levels V x
  have hWcap : ∀ k ∈ levels, DegreeCap ρ eCap (a k) d t P W := by
    intro k hk
    exact (hcap k hk).restrict (fun _ hx => hx)
      (fun x _ => trimFibre_subset_at T levels V x hk)
  have hWloss : (∑ x ∈ P, (((T x).card : ℝ) - (W x).card)) ≤ P.card * m / 2 :=
    (trimFibre_loss P T levels V hV).trans
      ((Finset.sum_le_sum hloss).trans htotal)
  obtain ⟨Q, n, U, hQP, hU, hC', hLP', hLT', hbudget', hcap'⟩ :=
    hreg ρ hρ hρD hρ1 P m T W hC hLP hLT hbudget hWP
      (fun Q U => ∀ k ∈ levels, DegreeCap ρ eCap (a k) d t Q U)
      (fun h QP UT k hk => (h k hk).restrict QP UT) hWcap hWloss
  refine ⟨Q, n, U, hQP, ?_, hC', hLP', hLT', hbudget', hcap'⟩
  intro k hk x hx
  exact (hU x hx).trans (trimFibre_subset_at T levels V x hk)

end Submission.Obl.br3_rw_interior_pruned_spatial_collision
