import Mathlib

namespace Submission.Obl.iharm_propagation_finite_laws

open Filter
open scoped Topology

noncomputable section

def mesh (m N : ℕ) : ℝ := (1 / 2 : ℝ) ^ (m + N + 3)

def startLevel (m N : ℕ) : ℤ := 2 ^ (m + N + 3)

def markLevel (m N j : ℕ) : ℤ := 2 ^ (m + N + 2 - j)

def lowerLevel (m : ℕ) : ℤ := 2 ^ (m + 2)

theorem mesh_pos (m N : ℕ) : 0 < mesh m N := by dsimp [mesh]; positivity

theorem mesh_le_one (m N : ℕ) : mesh m N ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem mesh_tendsto (m : ℕ) : Tendsto (mesh m) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul
      ((1 / 2 : ℝ) ^ (m + 3))
  convert h using 1
  · funext N
    dsimp [mesh]
    rw [← pow_add]
    congr 1
    omega
  · simp

theorem startLevel_mesh (m N : ℕ) : (startLevel m N : ℝ) * mesh m N = 1 := by
  simp only [startLevel, mesh, Int.cast_pow, Int.cast_ofNat, ← mul_pow]
  norm_num

theorem markLevel_mesh (m N j : ℕ) (hj : j ≤ N) :
    (markLevel m N j : ℝ) * mesh m N = (1 / 2 : ℝ) ^ (j + 1) := by
  have he : m + N + 3 = (m + N + 2 - j) + (j + 1) := by omega
  simp only [markLevel, mesh, Int.cast_pow, Int.cast_ofNat]
  rw [he, pow_add, ← mul_assoc, ← mul_pow]
  norm_num

theorem lowerLevel_mesh (m N : ℕ) :
    (lowerLevel m : ℝ) * mesh m N = (1 / 2 : ℝ) ^ (N + 1) := by
  have he : m + N + 2 - N = m + 2 := by omega
  simpa [markLevel, lowerLevel, he] using markLevel_mesh m N N le_rfl

theorem lowerLevel_pos (m : ℕ) : 0 < lowerLevel m := by dsimp [lowerLevel]; positivity

theorem lowerLevel_ge_four (m : ℕ) : 4 ≤ lowerLevel m := by
  dsimp [lowerLevel]
  have he : m + 2 = 2 + m := by omega
  rw [he, pow_add]
  have h : (1 : ℤ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  norm_num at *
  linarith

theorem markLevel_bounds (m N j : ℕ) (hj : j ≤ N) :
    lowerLevel m ≤ markLevel m N j ∧ markLevel m N j < startLevel m N := by
  constructor
  · apply pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2)
    omega
  · apply pow_lt_pow_right₀ (by norm_num : (1 : ℤ) < 2)
    omega

theorem choose_mesh_offset {f : ℝ → ℝ} {H δ : ℝ} (hδ : 0 < δ)
    (hf : Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (𝓝 H)) :
    ∃ m : ℕ, ∀ N : ℕ, mesh m N ≤ δ ∧ H - 1 ≤ f (mesh m N) := by
  have hpow : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k)
      atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Eventually.of_forall (fun k => by
        change 0 < (1 / 2 : ℝ) ^ k
        positivity)⟩
  have hsmall := hpow.mono_right nhdsWithin_le_nhds |>.eventually (gt_mem_nhds hδ)
  have hlarge := (hf.comp hpow).eventually (lt_mem_nhds (by linarith : H - 1 < H))
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hsmall.and hlarge)
  refine ⟨m, fun N => ?_⟩
  obtain ⟨h1, h2⟩ := hm (m + N + 3) (by omega)
  exact ⟨h1.le, h2.le⟩

end
end Submission.Obl.iharm_propagation_finite_laws
