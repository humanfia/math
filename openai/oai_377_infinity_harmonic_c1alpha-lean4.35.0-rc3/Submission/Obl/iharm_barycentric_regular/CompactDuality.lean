import Submission.Obl.iharm_barycentric_regular.CompactConvexHull

/-!
Written on o011 branch x0029 for this child of Proposition 5.4.
 The barycenter condition at a local minimum of a compact dual envelope. -/

open scoped BigOperators Topology
open Set

namespace Submission.Obl.iharm_barycentric_regular

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

lemma barycenter_in_argmax_of_stationary {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : Continuous f) (x : E) (M : ℝ)
    (hupper : ∀ y ∈ K, f y ≤ M)
    (hstat : ∀ q : E, ‖q‖ ≤ 1 → ∃ y ∈ K, M ≤ f y - inner ℝ q (y - x)) :
    x ∈ convexHull ℝ {y ∈ K | f y = M} := by
  classical
  let S := {y ∈ K | f y = M}
  have hS : IsCompact S := hK.inter_right (isClosed_eq hf continuous_const)
  have hSne : S.Nonempty := by
    obtain ⟨y, hy, h⟩ := hstat 0 (by simp)
    simp only [inner_zero_left, sub_zero] at h
    exact ⟨y, hy, le_antisymm (hupper y hy) h⟩
  by_contra hnot
  obtain ⟨l, u, hxu, hsep⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ S) (compact_convexHull hS).isClosed hnot
  let e := (InnerProductSpace.toDual ℝ E).symm l
  have he : ∀ v, inner ℝ e v = l v := by
    intro v
    change (InnerProductSpace.toDual ℝ E) e v = l v
    simp [e]
  have hlpos : ∀ y ∈ S, 0 < inner ℝ e (y - x) := by
    intro y hy
    rw [he, map_sub]
    have h := hsep y (subset_convexHull ℝ S hy)
    linarith
  obtain ⟨y₀, hy₀⟩ := hSne
  have hKne : K.Nonempty := ⟨y₀, hy₀.1⟩
  have hlin : Continuous (fun y => inner ℝ e (y - x)) := by fun_prop
  obtain ⟨z₀, hz₀, hlinmin⟩ := hK.exists_isMinOn hKne hlin.continuousOn
  let B := |inner ℝ e (z₀ - x)| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hlower : ∀ y ∈ K, -B ≤ inner ℝ e (y - x) := by
    intro y hy
    have h : inner ℝ e (z₀ - x) ≤ inner ℝ e (y - x) := hlinmin hy
    have ha := neg_abs_le (inner ℝ e (z₀ - x))
    dsimp [B]
    linarith
  let T := K ∩ {y | inner ℝ e (y - x) ≤ 0}
  have hT : IsCompact T := hK.inter_right (isClosed_le hlin continuous_const)
  have hstrict : ∀ y ∈ T, f y < M := by
    intro y hy
    apply lt_of_le_of_ne (hupper y hy.1)
    intro heq
    have hp := hlpos y ⟨hy.1, heq⟩
    exact (not_le_of_gt hp) hy.2
  have hδ : 0 < (‖e‖ + 1)⁻¹ := by positivity
  have hchoose : ∃ ε : ℝ, 0 < ε ∧ ε ≤ (‖e‖ + 1)⁻¹ ∧
      ∀ y ∈ K, f y - ε * inner ℝ e (y - x) < M := by
    rcases T.eq_empty_or_nonempty with hTempty | hTne
    · refine ⟨(‖e‖ + 1)⁻¹, hδ, le_refl _, ?_⟩
      intro y hy
      have hp : 0 < inner ℝ e (y - x) := by
        by_contra! h
        have : y ∈ T := ⟨hy, h⟩
        simpa only [hTempty, Set.mem_empty_iff_false] using this
      have hm := hupper y hy
      nlinarith
    · obtain ⟨z, hz, hmax⟩ := hT.exists_isMaxOn hTne hf.continuousOn
      let ε := min ((‖e‖ + 1)⁻¹) ((M - f z) / (2 * B))
      have hgap : 0 < M - f z := sub_pos.mpr (hstrict z hz)
      have hε : 0 < ε := lt_min hδ (by positivity)
      have hεB : ε * B ≤ (M - f z) / 2 := by
        have hε' : ε ≤ (M - f z) / (2 * B) := min_le_right _ _
        have hmul := (le_div_iff₀ (by positivity : 0 < 2 * B)).1 hε'
        nlinarith
      refine ⟨ε, hε, min_le_left _ _, ?_⟩
      intro y hy
      by_cases hyl : 0 < inner ℝ e (y - x)
      · have hm := hupper y hy
        nlinarith
      · have hyT : y ∈ T := ⟨hy, le_of_not_gt hyl⟩
        have hm : f y ≤ f z := hmax hyT
        have hl := hlower y hy
        have hmul := mul_le_mul_of_nonneg_left hl hε.le
        nlinarith
  obtain ⟨ε, hε, hεsmall, hbelow⟩ := hchoose
  have hnorm : ‖ε • e‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    have h := mul_le_mul_of_nonneg_right hεsmall (by positivity : 0 ≤ ‖e‖ + 1)
    rw [inv_mul_cancel₀ (by positivity : ‖e‖ + 1 ≠ 0)] at h
    nlinarith [norm_nonneg e]
  obtain ⟨y, hy, hm⟩ := hstat (ε • e) hnorm
  rw [real_inner_smul_left] at hm
  exact (not_lt_of_ge hm) (hbelow y hy)

end Submission.Obl.iharm_barycentric_regular
