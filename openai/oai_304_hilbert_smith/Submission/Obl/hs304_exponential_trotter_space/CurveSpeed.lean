import Submission.Obl.hs304_exponential_trotter_space.Refinement
import Submission.Obl.hs304_exponential_trotter_defect.Speed

namespace Submission.Obl.hs304_exponential_trotter_space

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Every continuous one-parameter subgroup has a global linear speed bound. -/
theorem exists_speedLE (l : GroupNorm G) {R C : ℝ}
    (hl : Continuous l) (hR : 0 < R) (hC : 1 ≤ C) (hesc : EscapeEstimate l R C)
    (φ : ℝ → G) (hcφ : Continuous φ) (hφ : OneParam φ) :
    ∃ L : ℝ, 0 < L ∧ SpeedLE l φ L := by
  have hcont : Continuous (fun p : ℝ × ℝ => φ (p.1 * p.2)) :=
    hcφ.comp (continuous_fst.mul continuous_snd)
  have hadd : ∀ v s t : ℝ, φ (v * (s + t)) = φ (v * s) * φ (v * t) := by
    intro v s t
    rw [mul_add, hφ]
  have hzero : ∀ t : ℝ, φ (0 * t) = 1 := by intro t; simpa using hφ.map_zero
  have hsmul : ∀ v s t : ℝ, φ ((s • v) * t) = φ (v * (s * t)) := by
    intro v s t
    congr 1
    change (s * v) * t = v * (s * t)
    ring
  obtain ⟨r, M, hr, hM, hbound⟩ :=
    Submission.Obl.hs304_exponential_trotter_defect.speed_bound l R C
      (fun v t : ℝ => φ (v * t)) hl hR hC hesc hcont hadd hzero hsmul
  refine ⟨M, hM, ?_⟩
  intro t
  obtain ⟨n, hn⟩ := exists_nat_gt (|t| / r)
  have hnpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hnlarge : |t| ≤ r * ((n + 1 : ℕ) : ℝ) := by
    have h := (div_lt_iff₀ hr).mp hn
    push_cast
    nlinarith
  have hu : |t / ((n + 1 : ℕ) : ℝ)| ≤ r := by
    rw [abs_div, abs_of_pos hnpos]
    exact (div_le_iff₀ hnpos).mpr (by nlinarith only [hnlarge])
  have hlocal : l (φ (t / ((n + 1 : ℕ) : ℝ))) ≤ M * |t / ((n + 1 : ℕ) : ℝ)| := by
    simpa only [one_mul, norm_one, mul_one] using (hbound 1 (t / ((n + 1 : ℕ) : ℝ))
      (by simpa only [norm_one, mul_one] using hu)).2
  have hφpow : φ (t / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) = φ t := by
    rw [← hφ.map_nat_mul]
    congr 1
    field_simp
  calc
    l (φ t) = l (φ (t / ((n + 1 : ℕ) : ℝ)) ^ (n + 1)) := by rw [hφpow]
    _ ≤ ((n + 1 : ℕ) : ℝ) * l (φ (t / ((n + 1 : ℕ) : ℝ))) := norm_pow_le l _ _
    _ ≤ ((n + 1 : ℕ) : ℝ) * (M * |t / ((n + 1 : ℕ) : ℝ)|) := by gcongr
    _ = M * |t| := by
      rw [abs_div, abs_of_pos hnpos]
      field_simp

end Submission.Obl.hs304_exponential_trotter_space
