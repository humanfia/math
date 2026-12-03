import Submission.Obl.br3_rw_original_marginal_robust_completion.ProjectionEstimates
import Submission.Obl.br3_rw_original_marginal_robust_completion.FinitePruning

namespace Submission.Obl.br3_rw_original_marginal_robust_completion

open Finset
open scoped Classical

theorem robust_mono {a h ζ r : ℝ} {X : Finset Plane} {μ : Plane → ℝ}
    {B : Finset ℕ} {w ω : ℕ → ℝ} {F G : ℕ → Finset Plane}
    (HF : Robust a h ζ r X μ B w ω F) (hG : ∀ k ∈ B, G k ⊆ F k) :
    Robust a h ζ r X μ B w ω G := by
  constructor
  · intro k hk hw Q hQ hm
    exact HF.1 k hk hw Q (hQ.trans (hG k hk)) hm
  · intro k hk hw i hi Q hQ hm
    exact HF.2 k hk hw i hi Q (hQ.trans (filter_subset_filter _ (hG k hk))) hm

/-- Remove bad directions globally and bad direction/cell pairs locally,
without changing either of the original probability laws. -/
theorem select_robust {a h ζ r : ℝ} (hr : 0 < r)
    (X : Finset Plane) (μ : Plane → ℝ) (B : Finset ℕ) (w ω : ℕ → ℝ)
    (F : ℕ → Finset Plane)
    (hμ : ∀ x ∈ X, 0 ≤ μ x) (hμprob : ∑ x ∈ X, μ x = 1)
    (hω : ∀ k ∈ B, 0 ≤ ω k) (hF : ∀ k ∈ B, F k ⊆ X)
    (hglobal : (∑ k ∈ B.filter (fun k =>
      Bad X μ (proj r (w k)) ((r * r) ^ ζ) (r ^ (-a + h))), ω k) ≤ (r * r) ^ ζ)
    (hlocal : ∀ i ∈ X.image (cell r),
      0 < ∑ x ∈ X.filter (fun x => cell r x = i), μ x →
      (∑ k ∈ B.filter (fun k => Bad (X.filter (fun x => cell r x = i)) μ
        (proj (r * r) (w k))
        ((r * r) ^ ζ * (∑ x ∈ X.filter (fun x => cell r x = i), μ x))
        (r ^ (-a + h))), ω k) ≤ (r * r) ^ ζ) :
    ∃ Y : ℕ → Finset Plane, (∀ k ∈ B, Y k ⊆ F k) ∧
      (∑ k ∈ B, ω k * (∑ x ∈ F k, μ x)) - 2 * (r * r) ^ ζ ≤
        ∑ k ∈ B, ω k * (∑ x ∈ Y k, μ x) ∧
      Robust a h ζ r X μ B w ω Y := by
  classical
  let τ := (r * r) ^ ζ
  let L := r ^ (-a + h)
  let BadG := fun k => Bad X μ (proj r (w k)) τ L
  let BadC := fun i k => Bad (X.filter (fun x => cell r x = i)) μ
    (proj (r * r) (w k)) (τ * (∑ x ∈ X.filter (fun x => cell r x = i), μ x)) L
  let V := fun k => if BadG k then ∅ else F k
  let Y := fun k => (V k).filter (fun x => ¬ BadC (cell r x) k)
  have hτ : 0 < τ := Real.rpow_pos_of_pos (mul_pos hr hr) _
  have hV : ∀ k ∈ B, V k ⊆ F k := by
    intro k hk
    dsimp only [V]
    split_ifs
    · exact empty_subset _
    · exact Subset.rfl
  have hY : ∀ k ∈ B, Y k ⊆ F k :=
    fun k hk => (filter_subset _ _).trans (hV k hk)
  refine ⟨Y, hY, ?_, ?_⟩
  · have hg := prune_directions_mass X μ B ω F BadG hμ hμprob hω hF
    have hl := prune_cells_mass X μ B ω V (cell r) BadC hτ.le hμ hω
      (fun k hk => (hV k hk).trans (hF k hk)) hlocal
    rw [hμprob, mul_one] at hl
    change _ - (∑ k ∈ B.filter BadG, ω k) ≤
      ∑ k ∈ B, ω k * (∑ x ∈ V k, μ x) at hg
    change _ - τ ≤ ∑ k ∈ B, ω k * (∑ x ∈ Y k, μ x) at hl
    change (∑ k ∈ B.filter BadG, ω k) ≤ τ at hglobal
    dsimp only [τ] at *
    linarith
  · constructor
    · intro k hk hw Q hQ hm
      have hQne : Q.Nonempty := by
        by_contra hn
        rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hm
        linarith
      obtain ⟨x, hx⟩ := hQne
      have hgood : ¬ BadG k := by
        intro hb
        have hy := hQ hx
        simp only [Y, V, hb, ↓reduceIte, filter_empty, notMem_empty] at hy
      exact (not_bad_iff X μ (proj r (w k)) τ L).mp hgood Q
        (hQ.trans ((hY k hk).trans (hF k hk))) hm
    · intro k hk hw i hi Q hQ hm
      have hQne : Q.Nonempty := by
        by_contra hn
        rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hm
        exact (not_le_of_gt (mul_pos hτ hi)) hm
      obtain ⟨x, hx⟩ := hQne
      obtain ⟨hxY, hxi⟩ := mem_filter.mp (hQ hx)
      have hgood : ¬ BadC i k := by
        have hh := (mem_filter.mp hxY).2
        simpa only [hxi] using hh
      apply (not_bad_iff _ _ _ _ _).mp hgood Q _ hm
      intro y hy
      obtain ⟨hyY, hyi⟩ := mem_filter.mp (hQ hy)
      exact mem_filter.mpr ⟨hF k hk (hY k hk hyY), hyi⟩

end Submission.Obl.br3_rw_original_marginal_robust_completion
