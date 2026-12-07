import Submission.Obl.br3_affine_block_law_closure_rules.FiniteLaw

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset

/-- A strip close to the vertical axis is contained in a short time interval. -/
theorem strip_in_time_interval {g e c d u v w : ℝ}
    (he : |e| ≤ 1 / 4) (hd : |d| ≤ 1 / 4) (hv : 1 / 2 ≤ |v|)
    (hstrip : |v * (g - c) - u * (e - d)| ≤ w) :
    |g - c| ≤ 2 * w + |u| := by
  have hed : |e - d| ≤ 1 / 2 :=
    (abs_sub e d).trans (by linarith)
  have htri : |v| * |g - c| ≤ w + |u| / 2 := by
    calc
      |v| * |g - c| = |v * (g - c)| := (abs_mul _ _).symm
      _ = |(v * (g - c) - u * (e - d)) + u * (e - d)| := by congr 1; ring
      _ ≤ |v * (g - c) - u * (e - d)| + |u * (e - d)| := abs_add_le _ _
      _ = |v * (g - c) - u * (e - d)| + |u| * |e - d| := by rw [abs_mul]
      _ ≤ w + |u| * (1 / 2) := add_le_add hstrip
        (mul_le_mul_of_nonneg_left hed (abs_nonneg u))
      _ = w + |u| / 2 := by ring
  have hlow := mul_le_mul_of_nonneg_right hv (abs_nonneg (g - c))
  linarith

/-- A strip close to the horizontal axis is contained in a short normal interval. -/
theorem strip_in_normal_interval {g e c d u v w : ℝ}
    (hg : |g| ≤ 1 / 4) (hc : |c| ≤ 1 / 4) (hu : 1 / 2 ≤ |u|)
    (hstrip : |v * (g - c) - u * (e - d)| ≤ w) :
    |e - d| ≤ 2 * w + |v| := by
  apply strip_in_time_interval hg hc hu
  simpa only [abs_sub_comm] using hstrip

namespace GroupedBlockLaw

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ : ℝ}
  (D : GroupedBlockLaw r A s σ ρ κ)

/-- The time cap controls a heavy strip with small horizontal direction component. -/
theorem strip_time_cap (c d u v w : ℝ) (hd : |d| ≤ 1 / 4) (hv : 1 / 2 ≤ |v|)
    (hscale : ρ ≤ 2 * w + |u|) :
    ∑ k ∈ univ.filter (fun k => |v * (D.g k - c) - u * (D.e k - d)| ≤ w), D.ν k ≤
      ρ ^ (-κ) * (2 * w + |u|) ^ s := by
  calc
    _ ≤ ∑ k ∈ univ.filter (fun k => |D.g k - c| ≤ 2 * w + |u|), D.ν k := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro k hk
        exact mem_filter.mpr ⟨mem_univ k,
          strip_in_time_interval (D.parameter_bound k).2 hd hv (mem_filter.mp hk).2⟩
      · intro k _ _
        exact D.label_nonneg k
    _ ≤ _ := (D.parameter_caps c (2 * w + |u|) hscale).1

/-- The positive normal cap gives the symmetric obstruction to a horizontal strip. -/
theorem strip_normal_cap (c d u v w : ℝ) (hc : |c| ≤ 1 / 4) (hu : 1 / 2 ≤ |u|)
    (hscale : ρ ≤ 2 * w + |v|) :
    ∑ k ∈ univ.filter (fun k => |v * (D.g k - c) - u * (D.e k - d)| ≤ w), D.ν k ≤
      ρ ^ (-κ) * (2 * w + |v|) ^ σ := by
  calc
    _ ≤ ∑ k ∈ univ.filter (fun k => |D.e k - d| ≤ 2 * w + |v|), D.ν k := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro k hk
        exact mem_filter.mpr ⟨mem_univ k,
          strip_in_normal_interval (D.parameter_bound k).1 hc hu (mem_filter.mp hk).2⟩
      · intro k _ _
        exact D.label_nonneg k
    _ ≤ _ := (D.parameter_caps d (2 * w + |v|) hscale).2

end GroupedBlockLaw

end Submission.Obl.br3_affine_block_law_closure_rules
