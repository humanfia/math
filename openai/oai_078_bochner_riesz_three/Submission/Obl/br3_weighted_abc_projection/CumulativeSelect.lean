import Submission.Obl.br3_weighted_abc_projection.OrderedSelection

namespace Submission.Obl.br3_weighted_abc_projection

open Finset

/-- Cumulative-mass binning and a parity choice give a separated set of
original tags, retaining a scalar score and every interval mass bound. -/
theorem cumulative_select (T : Finset ℕ) (pos μ s : ℕ → ℝ) (q δ : ℝ)
    (hδ : 0 < δ) (hq : 0 < q)
    (hμ : ∀ j ∈ T, 0 ≤ μ j) (hs : ∀ j ∈ T, 0 ≤ s j)
    (hball : ∀ z : ℝ, ∑ j ∈ T.filter (fun j => |pos j - z| ≤ δ), μ j < 1 / q) :
    ∃ J ⊆ T,
      (∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → δ ≤ |pos j - pos j'|) ∧
      (∀ z r : ℝ, ((J.filter (fun j => |pos j - z| ≤ r)).card : ℝ)
          ≤ q * ∑ j ∈ T.filter (fun j => |pos j - z| ≤ r), μ j + 2) ∧
      q * ∑ j ∈ T, μ j * s j ≤ 4 * ∑ j ∈ J, s j := by
  classical
  have hball' (z : ℝ) : (∑ j ∈ T.filter (fun j => |pos j - z| ≤ δ), μ j) < q⁻¹ := by
    simpa only [one_div] using hball z
  have hAtom : ∀ j ∈ T, μ j ≤ q⁻¹ := by
    intro j hj
    refine (single_le_sum (fun i hi => hμ i (mem_filter.mp hi).1)
      (show j ∈ T.filter (fun i => |pos i - pos j| ≤ δ) from
        mem_filter.mpr ⟨hj, by simpa using hδ.le⟩)).trans (hball' (pos j)).le
  let key : ℕ → ℝ ×ₗ ℕ := fun j => toLex (pos j, j)
  have hkey : Function.Injective key := by
    intro i j hij
    exact congrArg (fun p : ℝ ×ₗ ℕ => (ofLex p).2) hij
  let ord : LinearOrder ℕ := LinearOrder.lift' key hkey
  have hpos : @Monotone ℕ ℝ ord.toPreorder _ pos := by
    intro i j hij
    change key i ≤ key j at hij
    exact Prod.Lex.monotone_fst (key i) (key j) hij
  obtain ⟨J, hJT, hsep, hretain⟩ := @Ordered.select ℕ ord T μ s q hq hμ hAtom hs
  refine ⟨J, hJT, @Ordered.spatial_separated ℕ ord T J μ pos q δ hq hδ hμ hpos hJT hball' hsep,
    ?_, hretain⟩
  intro z r
  have hc := @Ordered.card_le_mass ℕ ord T (T.filter (fun j => |pos j - z| ≤ r))
    (J.filter (fun j => |pos j - z| ≤ r)) μ q hq hμ (filter_subset _ _)
    (filter_subset_filter _ hJT) (@Ordered.ball_order_convex ℕ ord T pos hpos z r)
    (fun i hi j hj hij => hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij)
  linarith

end Submission.Obl.br3_weighted_abc_projection
