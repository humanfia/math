import Mathlib

/-!
# Dyadic grid sums bound the variation of a continuous function

Written by session x0380 (o104 branch x0380) for o126.
-/

noncomputable section

namespace Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

/-- Dyadic grid sum of `g` on `[α, β]` at level `N`. -/
def gridSum (g : ℝ → ℝ) (α β : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ N),
    |g (α + (k + 1) * (β - α) / 2 ^ N) - g (α + k * (β - α) / 2 ^ N)|

/-- Regrouping a sum over `range (2 * m)` into consecutive pairs. -/
private lemma grid_sum_range_two_mul (f : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m), f j = ∑ k ∈ Finset.range m, (f (2 * k) + f (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring

theorem gridSum_mono (g : ℝ → ℝ) (α β : ℝ) : Monotone (gridSum g α β) := by
  refine monotone_nat_of_le_succ fun N => ?_
  unfold gridSum
  rw [show (2:ℕ) ^ (N + 1) = 2 * 2 ^ N by ring, grid_sum_range_two_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have h2 : (2:ℝ) ^ (N + 1) = 2 * 2 ^ N := by ring
  have hpos : (0:ℝ) < 2 ^ N := by positivity
  -- the level-`N` points `k` and `k + 1` are the level-`(N+1)` points `2k` and `2k + 2`
  have ha : α + ((((2 * k + 1 : ℕ) : ℝ)) + 1) * (β - α) / 2 ^ (N + 1)
      = α + ((k : ℝ) + 1) * (β - α) / 2 ^ N := by
    rw [h2]; push_cast; field_simp; ring
  have hb : α + (((2 * k : ℕ) : ℝ)) * (β - α) / 2 ^ (N + 1)
      = α + (k : ℝ) * (β - α) / 2 ^ N := by
    rw [h2]; push_cast; field_simp
  have hm : α + (((2 * k + 1 : ℕ) : ℝ)) * (β - α) / 2 ^ (N + 1)
      = α + (((2 * k : ℕ) : ℝ) + 1) * (β - α) / 2 ^ (N + 1) := by
    push_cast; ring
  rw [ha, hb, hm]
  exact (abs_sub_le _ _ _).trans (le_of_eq (add_comm _ _))

/-- Telescoping bound for consecutive differences. -/
private lemma grid_abs_sub_le_sum_Ico (F : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    |F b - F a| ≤ ∑ j ∈ Finset.Ico a b, |F (j + 1) - F j| := by
  rw [← Finset.sum_Ico_sub F hab]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Sub-partition bound along a monotone sequence of indices. -/
private lemma grid_sum_le_sum_Ico (F : ℕ → ℝ) {K : ℕ → ℕ} (hK : Monotone K) (n : ℕ) :
    ∑ i ∈ Finset.range n, |F (K (i + 1)) - F (K i)|
      ≤ ∑ j ∈ Finset.Ico (K 0) (K n), |F (j + 1) - F j| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,
      ← Finset.sum_Ico_consecutive _ (hK (Nat.zero_le n)) (hK (Nat.le_succ n))]
    exact add_le_add ih (grid_abs_sub_le_sum_Ico F (hK (Nat.le_succ n)))

/-- Sub-partition bound: indices `K 0 ≤ … ≤ K n ≤ M` give a sum below the full sum up to `M`. -/
private lemma grid_sum_le_sum_range (F : ℕ → ℝ) {K : ℕ → ℕ} (hK : Monotone K) {n M : ℕ}
    (hM : K n ≤ M) :
    ∑ i ∈ Finset.range n, |F (K (i + 1)) - F (K i)|
      ≤ ∑ j ∈ Finset.range M, |F (j + 1) - F j| := by
  refine (grid_sum_le_sum_Ico F hK n).trans ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _
  intro j hj
  rw [Finset.mem_Ico] at hj
  rw [Finset.mem_range]
  omega

/-- Rounding down to the level-`N` grid does not increase the point. -/
private lemma grid_floor_le {α β x : ℝ} (hαβ : α < β) (hx : α ≤ x) (N : ℕ) :
    α + (⌊(x - α) * 2 ^ N / (β - α)⌋₊ : ℝ) * (β - α) / 2 ^ N ≤ x := by
  have hh : 0 < β - α := sub_pos.2 hαβ
  have hp : (0:ℝ) < 2 ^ N := by positivity
  have h1 : (⌊(x - α) * 2 ^ N / (β - α)⌋₊ : ℝ) ≤ (x - α) * 2 ^ N / (β - α) :=
    Nat.floor_le (by have := sub_nonneg.2 hx; positivity)
  have h2 : (⌊(x - α) * 2 ^ N / (β - α)⌋₊ : ℝ) * (β - α) / 2 ^ N ≤ x - α := by
    rw [div_le_iff₀ hp]
    calc (⌊(x - α) * 2 ^ N / (β - α)⌋₊ : ℝ) * (β - α)
        ≤ (x - α) * 2 ^ N / (β - α) * (β - α) := mul_le_mul_of_nonneg_right h1 hh.le
      _ = (x - α) * 2 ^ N := div_mul_cancel₀ _ hh.ne'
  linarith

/-- Rounding down to the level-`N` grid moves a point by less than the mesh `(β - α) / 2 ^ N`. -/
private lemma grid_floor_gt {α β x : ℝ} (hαβ : α < β) (N : ℕ) :
    x - (β - α) / 2 ^ N < α + (⌊(x - α) * 2 ^ N / (β - α)⌋₊ : ℝ) * (β - α) / 2 ^ N := by
  have hh : 0 < β - α := sub_pos.2 hαβ
  have hp : (0:ℝ) < 2 ^ N := by positivity
  have h1 : (x - α) * 2 ^ N / (β - α) < (⌊(x - α) * 2 ^ N / (β - α)⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  set k := (⌊(x - α) * 2 ^ N / (β - α)⌋₊ : ℝ)
  have h2 : (x - α) * 2 ^ N < (k + 1) * (β - α) := by
    rwa [div_lt_iff₀ hh] at h1
  have h3 : x - α < (k + 1) * (β - α) / 2 ^ N := by
    rw [lt_div_iff₀ hp]; exact h2
  have h4 : (k + 1) * (β - α) / 2 ^ N = k * (β - α) / 2 ^ N + (β - α) / 2 ^ N := by ring
  linarith

/-- The grid index of a point of `[α, β]` is at most `2 ^ N`. -/
private lemma grid_floor_le_pow {α β x : ℝ} (hαβ : α < β) (hx : x ≤ β) (N : ℕ) :
    ⌊(x - α) * 2 ^ N / (β - α)⌋₊ ≤ 2 ^ N := by
  have hh : 0 < β - α := sub_pos.2 hαβ
  apply Nat.floor_le_of_le
  rw [div_le_iff₀ hh]
  push_cast
  have : x - α ≤ β - α := by linarith
  nlinarith [pow_pos (two_pos : (0:ℝ) < 2) N]

/-- The grid index is monotone in the point. -/
private lemma grid_floor_mono {α β : ℝ} (hαβ : α < β) (N : ℕ) :
    Monotone fun x : ℝ => ⌊(x - α) * 2 ^ N / (β - α)⌋₊ := by
  have hh : 0 < β - α := sub_pos.2 hαβ
  intro x y hxy
  apply Nat.floor_mono
  have : x - α ≤ y - α := by linarith
  gcongr

/-- The roundings of a point of `[α, β]` to finer and finer grids converge to it in `[α, β]`. -/
private lemma grid_round_tendsto {α β x : ℝ} (hαβ : α < β) (hx : x ∈ Icc α β) :
    Tendsto (fun N : ℕ => α + (⌊(x - α) * 2 ^ N / (β - α)⌋₊ : ℝ) * (β - α) / 2 ^ N) atTop
      (𝓝[Icc α β] x) := by
  have hh : 0 < β - α := sub_pos.2 hαβ
  have h0 : Tendsto (fun N : ℕ => x - (β - α) / 2 ^ N) atTop (𝓝 x) := by
    have := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2)).const_div_atTop (β - α)
    simpa using tendsto_const_nhds.sub this
  have h1 : Tendsto (fun N : ℕ => α + (⌊(x - α) * 2 ^ N / (β - α)⌋₊ : ℝ) * (β - α) / 2 ^ N)
      atTop (𝓝 x) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds
      (fun N => (grid_floor_gt hαβ N).le) (fun N => grid_floor_le hαβ hx.1 N)
  refine tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun N => ⟨?_, ?_⟩⟩
  · have : (0:ℝ) ≤ (⌊(x - α) * 2 ^ N / (β - α)⌋₊ : ℝ) * (β - α) / 2 ^ N := by positivity
    linarith
  · exact (grid_floor_le hαβ hx.1 N).trans hx.2

theorem eVariationOn_le_iSup_gridSum {g : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hg : ContinuousOn g (Icc α β)) :
    eVariationOn g (Icc α β) ≤ ⨆ N, ENNReal.ofReal (gridSum g α β N) := by
  rcases hαβ.eq_or_lt with rfl | hlt
  · rw [eVariationOn.subsingleton g (by simp)]
    exact zero_le
  unfold eVariationOn
  refine iSup_le ?_
  rintro ⟨n, u, hu, hmem⟩
  dsimp only
  -- round each point `u i` down to the level-`N` grid and let `N → ∞`
  have hlim : ∀ x ∈ Icc α β, Tendsto
      (fun N : ℕ => g (α + (⌊(x - α) * 2 ^ N / (β - α)⌋₊ : ℝ) * (β - α) / 2 ^ N)) atTop
      (𝓝 (g x)) := fun x hx => (hg x hx).tendsto.comp (grid_round_tendsto hlt hx)
  have hS : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range n,
      |g (α + (⌊(u (i + 1) - α) * 2 ^ N / (β - α)⌋₊ : ℝ) * (β - α) / 2 ^ N)
        - g (α + (⌊(u i - α) * 2 ^ N / (β - α)⌋₊ : ℝ) * (β - α) / 2 ^ N)|) atTop
      (𝓝 (∑ i ∈ Finset.range n, |g (u (i + 1)) - g (u i)|)) :=
    tendsto_finsetSum _ fun i _ => ((hlim _ (hmem _)).sub (hlim _ (hmem _))).abs
  have hle : ∀ N : ℕ, ∑ i ∈ Finset.range n,
      |g (α + (⌊(u (i + 1) - α) * 2 ^ N / (β - α)⌋₊ : ℝ) * (β - α) / 2 ^ N)
        - g (α + (⌊(u i - α) * 2 ^ N / (β - α)⌋₊ : ℝ) * (β - α) / 2 ^ N)|
      ≤ gridSum g α β N := by
    intro N
    have hK : Monotone fun i => ⌊(u i - α) * 2 ^ N / (β - α)⌋₊ :=
      (grid_floor_mono hlt N).comp hu
    refine le_of_le_of_eq (grid_sum_le_sum_range (fun k : ℕ => g (α + (k : ℝ) * (β - α) / 2 ^ N))
      hK (grid_floor_le_pow hlt (hmem n).2 N)) ?_
    simp only [gridSum, Nat.cast_add, Nat.cast_one]
  have hsum : ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i))
      = ENNReal.ofReal (∑ i ∈ Finset.range n, |g (u (i + 1)) - g (u i)|) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _]
    simp only [edist_dist, Real.dist_eq]
  rw [hsum]
  exact le_of_tendsto' (ENNReal.tendsto_ofReal hS) fun N =>
    (ENNReal.ofReal_le_ofReal (hle N)).trans
      (le_iSup (fun N => ENNReal.ofReal (gridSum g α β N)) N)

end Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces
