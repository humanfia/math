import Submission.P2M.Context_bcc9cd5b010b4909bce779dae5376a53
import Submission.Definitions.Def_Topology_JordanBrouwer_SpernerGrid
                                                         

open Set

namespace Topology.JordanBrouwer

@[simp]
private theorem GridVertex.point_apply {d N : ℕ} (hN : 0 < N) (v : GridVertex d N) (i : Fin d) :
    v.point hN i = (v.coord i : ℝ) / N :=
  rfl

@[simp]
private theorem KuhnSimplex.vertex_coord {d N : ℕ} (s : KuhnSimplex d N) (k : Fin (d + 1)) (i : Fin d) :
    (s.vertex k).coord i =
      if (s.perm.symm i).val < k.val then
        ⟨(s.base i).val + 1, by omega⟩
      else
        ⟨(s.base i).val, by omega⟩ := by
  simp [vertex]

@[simp]

private theorem KuhnSimplex.vertex_coord_abs_sub_le_one {d N : ℕ} (s : KuhnSimplex d N)
    (k l : Fin (d + 1)) (i : Fin d) :
    |((s.vertex k).coord i : ℝ) - (s.vertex l).coord i| ≤ 1 := by
  simp only [KuhnSimplex.vertex_coord]
  split_ifs <;> simp

private theorem KuhnSimplex.vertex_point_coord_abs_sub_le {d N : ℕ} (hN : 0 < N)
    (s : KuhnSimplex d N) (k l : Fin (d + 1)) (i : Fin d) :
    |(s.vertex k).point hN i - (s.vertex l).point hN i| ≤ 1 / (N : ℝ) := by
  have hNabs : |(N : ℝ)| = N := abs_of_pos (Nat.cast_pos.mpr hN)
  rw [GridVertex.point_apply, GridVertex.point_apply, ← sub_div, abs_div, hNabs]
  exact (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hN)).2
    (s.vertex_coord_abs_sub_le_one k l i)

end Topology.JordanBrouwer

open Topology.JordanBrouwer

theorem _root_.P2M_Sol_8730e2536b1441f5bbe29a231dfb4407.solution {d N : ℕ} (hN : 0 < N)
    (s : KuhnSimplex d N) (k l : Fin (d + 1)) :
    dist ((s.vertex k).point hN) ((s.vertex l).point hN) ^ 2 ≤ (d : ℝ) / N := by
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hinv_nonneg : 0 ≤ (1 : ℝ) / N := le_of_lt (div_pos zero_lt_one hNreal)
  have hinv_le_one : (1 : ℝ) / N ≤ 1 := by
    rw [div_le_one hNreal]
    exact_mod_cast hN
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  calc
    ∑ i, ((s.vertex k).point hN i - (s.vertex l).point hN i) ^ 2 ≤
        ∑ _i : Fin d, ((1 : ℝ) / N) ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          have hi := s.vertex_point_coord_abs_sub_le hN k l i
          have hi_sq := (sq_le_sq₀
            (abs_nonneg ((s.vertex k).point hN i - (s.vertex l).point hN i))
            hinv_nonneg).2 hi
          simpa only [sq_abs] using hi_sq
    _ = (d : ℝ) * ((1 : ℝ) / N) ^ 2 := by simp
    _ ≤ (d : ℝ) * ((1 : ℝ) / N) := by
      gcongr
      nlinarith
    _ = (d : ℝ) / N := by ring

private noncomputable def fixedPointLabel {d N : ℕ} (hN : 0 < N)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (v : GridVertex d N) : CubeLabel d :=
  if hupper : ∃ i, (v.coord i).val = N then
    some (Classical.choose hupper)
  else if hsign : ∃ i, 0 < (v.coord i).val ∧
      0 ≤ v.point hN i - g (v.point hN) i then
    some (Classical.choose hsign)
  else
    none

