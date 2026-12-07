import Submission.Obl.br3_weighted_abc_projection.OrderedSelection

namespace Submission.Obl.br3_weighted_abc_projection

open Finset

/-- Deterministic sampling of arbitrary weighted real positions. It retains a
scalar score, separates the original positive-mass tags, and controls every
interval count. The original total mass may be less than one. -/
theorem tag_selection (S : Finset ℕ) (μ loc score : ℕ → ℝ) {δ q : ℝ}
    (hδ : 0 < δ) (hq : 0 < q) (hμ : ∀ j ∈ S, 0 ≤ μ j)
    (hmass : ∑ j ∈ S, μ j ≤ 1) (hscore : ∀ j ∈ S, 0 ≤ score j)
    (hball : ∀ z : ℝ, (∑ j ∈ S.filter (fun j => |loc j - z| ≤ δ), μ j) < q⁻¹) :
    ∃ J : Finset ℕ, J ⊆ S ∧ (∀ j ∈ J, 0 < μ j) ∧
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j → δ ≤ |loc i - loc j|) ∧
      (J.card : ℝ) ≤ q + 1 ∧
      (∀ z r : ℝ, ((J.filter (fun j => |loc j - z| ≤ r)).card : ℝ) ≤
        q * (∑ j ∈ S.filter (fun j => |loc j - z| ≤ r), μ j) + 1) ∧
      q * (∑ j ∈ S, μ j * score j) ≤ 4 * ∑ j ∈ J, score j := by
  classical
  let P := S.filter (fun j => 0 < μ j)
  have hPS : P ⊆ S := filter_subset _ _
  have hμP : ∀ j ∈ P, 0 ≤ μ j := fun j hj => hμ j (hPS hj)
  have hscoreP : ∀ j ∈ P, 0 ≤ score j := fun j hj => hscore j (hPS hj)
  have hmassP : ∑ j ∈ P, μ j ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg hPS (fun j hj _ => hμ j hj)).trans hmass
  have hballP (z : ℝ) : (∑ j ∈ P.filter (fun j => |loc j - z| ≤ δ), μ j) < q⁻¹ :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hPS)
      (fun j hj _ => hμ j (mem_filter.mp hj).1)).trans_lt (hball z)
  have hAtom : ∀ j ∈ P, μ j ≤ q⁻¹ := by
    intro j hj
    refine (single_le_sum (fun i hi => hμP i (mem_filter.mp hi).1)
      (show j ∈ P.filter (fun i => |loc i - loc j| ≤ δ) from
        mem_filter.mpr ⟨hj, by simpa using hδ.le⟩)).trans (hballP (loc j)).le
  let key : ℕ → ℝ ×ₗ ℕ := fun j => toLex (loc j, j)
  have hkey : Function.Injective key := by
    intro i j hij
    exact congrArg (fun p : ℝ ×ₗ ℕ => (ofLex p).2) hij
  let ord : LinearOrder ℕ := LinearOrder.lift' key hkey
  have hloc : @Monotone ℕ ℝ ord.toPreorder _ loc := by
    intro i j hij
    change key i ≤ key j at hij
    exact Prod.Lex.monotone_fst (key i) (key j) hij
  obtain ⟨J, hJP, hsep, hretain⟩ := @Ordered.select ℕ ord P μ score q hq hμP hAtom hscoreP
  have hJS : J ⊆ S := hJP.trans hPS
  refine ⟨J, hJS, fun j hj => (mem_filter.mp (hJP hj)).2,
    @Ordered.spatial_separated ℕ ord P J μ loc q δ hq hδ hμP hloc hJP hballP hsep, ?_, ?_, ?_⟩
  · have hc := @Ordered.card_le_mass ℕ ord P P J μ q hq hμP (Subset.refl _) hJP
      (fun _ _ _ _ _ hz _ _ => hz) hsep
    exact hc.trans (by nlinarith [mul_le_mul_of_nonneg_left hmassP hq.le])
  · intro z r
    have hc := @Ordered.card_le_mass ℕ ord P (P.filter (fun j => |loc j - z| ≤ r))
      (J.filter (fun j => |loc j - z| ≤ r)) μ q hq hμP (filter_subset _ _)
      (filter_subset_filter _ hJP) (@Ordered.ball_order_convex ℕ ord P loc hloc z r)
      (fun i hi j hj hij => hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij)
    refine hc.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hq.le) (le_refl 1))
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hPS)
      (fun j hj _ => hμ j (mem_filter.mp hj).1)
  · have heq : (∑ j ∈ P, μ j * score j) = ∑ j ∈ S, μ j * score j := by
      apply sum_subset hPS
      intro j hj hjP
      have hz : μ j = 0 := le_antisymm
        (le_of_not_gt (fun hp => hjP (mem_filter.mpr ⟨hj, hp⟩))) (hμ j hj)
      simp [hz]
    rwa [heq] at hretain

end Submission.Obl.br3_weighted_abc_projection
