/-
Adapted from this LOT tree, o078, branch x0518, commit 8af322e04b402c7050d3c81763d9a8a11308f1e6.
Source: Submission/Obl/br3_rw_subcritical_step/DenseSubfibers.lean.
The source file and its own attribution comments are retained below,
with its local module and namespace names changed for o162.
-/
import Submission.Obl.br3_heavy_transverse_projection_grid.Family

namespace Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

open scoped BigOperators

/-- Equalize a dense subrelation inside `Q`, filling all other source
fibers from the original families. Thus the original point set can be
used in a subsequent local incidence estimate. -/
theorem dense_common_subfibers {I X : Type*}
    (P Q : Finset I) (T W : I → Finset X) (m : ℕ) {θ : ℝ}
    (hθ : 0 < θ) (hm : 0 < m) (hQP : Q ⊆ P) (hQ : Q.Nonempty)
    (hcard : ∀ x ∈ P, (T x).card = m)
    (hW : ∀ x ∈ Q, W x ⊆ T x)
    (hdense : θ * (Q.card : ℝ) * m ≤ ∑ x ∈ Q, ((W x).card : ℝ)) :
    ∃ (S : Finset I) (n : ℕ) (V : I → Finset X),
      S ⊆ Q ∧ S.Nonempty ∧ (θ / 2) * Q.card ≤ (S.card : ℝ) ∧
      0 < n ∧ n ≤ m ∧ (θ / 2) * m ≤ (n : ℝ) ∧
      (∀ x ∈ P, V x ⊆ T x ∧ (V x).card = n) ∧
      (∀ x ∈ S, V x ⊆ W x) := by
  classical
  have hmr : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨S, hSQ, hScard, hSdegree⟩ :=
    Submission.Obl.br3_heavy_transverse_projection_grid.SP.finite_many_large_values
      Q (fun x => ((W x).card : ℝ)) hmr hθ.le
      (fun x hx => ⟨Nat.cast_nonneg _, by
        exact_mod_cast (Finset.card_le_card (hW x hx)).trans_eq (hcard x (hQP hx))⟩)
      (by nlinarith only [hdense])
  have hS : S.Nonempty := by
    apply Finset.card_pos.mp
    have hh : (0 : ℝ) < S.card :=
      (mul_pos (half_pos hθ) (Nat.cast_pos.mpr hQ.card_pos)).trans_le hScard
    exact_mod_cast hh
  let n : ℕ := ⌈(θ / 2) * m⌉₊
  have hnreal : (θ / 2) * m ≤ (n : ℝ) := Nat.le_ceil _
  have hn : 0 < n := by
    have hh : (0 : ℝ) < n := (mul_pos (half_pos hθ) hmr).trans_le hnreal
    exact_mod_cast hh
  have hnW : ∀ x ∈ S, n ≤ (W x).card :=
    fun x hx => Nat.ceil_le.mpr (hSdegree x hx)
  have hnm : n ≤ m := by
    obtain ⟨x, hx⟩ := hS
    exact (hnW x hx).trans
      ((Finset.card_le_card (hW x (hSQ hx))).trans_eq (hcard x (hQP (hSQ hx))))
  have hselect : ∀ x ∈ P, ∃ V : Finset X, V ⊆ T x ∧ V.card = n ∧
      (x ∈ S → V ⊆ W x) := by
    intro x hx
    by_cases hxS : x ∈ S
    · obtain ⟨V, hVW, hVcard⟩ := Finset.exists_subset_card_eq (hnW x hxS)
      exact ⟨V, hVW.trans (hW x (hSQ hxS)), hVcard, fun _ => hVW⟩
    · obtain ⟨V, hVT, hVcard⟩ := Finset.exists_subset_card_eq
        (hnm.trans_eq (hcard x hx).symm)
      exact ⟨V, hVT, hVcard, fun hh => (hxS hh).elim⟩
  choose! V hVT hVcard hVW using hselect
  exact ⟨S, n, V, hSQ, hS, hScard, hn, hnm, hnreal,
    fun x hx => ⟨hVT x hx, hVcard x hx⟩,
    fun x hx => hVW x (hQP (hSQ hx)) hx⟩

end Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
