import Mathlib

noncomputable section

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Filter Metric
open scoped Topology ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_side_sign, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SideSign.lean:22-154, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o273/x0477, hs_level_loop_theorem_smooth_neat_surface_disk/SideSign.lean.
/-- **Side sign**: near `0`, a smooth function vanishing exactly on `{Re = 0}` with nonzero
differential has the sign of `σ · Re` for some `σ = ±1`. -/
theorem exists_side_sign {g : ℂ × ℝ → ℝ} {W : Set (ℂ × ℝ)} (hW : W ∈ 𝓝 (0 : ℂ × ℝ))
    (hg : ContDiffOn ℝ 1 g W) (hzero : ∀ p ∈ W, g p = 0 ↔ p.1.re = 0)
    (hreg : fderiv ℝ g 0 ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ p in 𝓝 (0 : ℂ × ℝ),
      (0 < g p ↔ 0 < σ * p.1.re) ∧ (g p < 0 ↔ σ * p.1.re < 0) := by
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp hW
  have hWo : ball (0 : ℂ × ℝ) r ⊆ W := hrW
  have hdiff : ∀ p ∈ ball (0 : ℂ × ℝ) r, HasFDerivAt g (fderiv ℝ g p) p := fun p hp =>
    ((hg p (hWo hp)).differentiableWithinAt one_ne_zero).differentiableAt
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hp) hWo) |>.hasFDerivAt
  set L := fderiv ℝ g 0
  set c := L ((1 : ℂ), (0 : ℝ))
  -- `L` vanishes on the hyperplane
  have hLH : ∀ b t : ℝ, L (⟨0, b⟩, t) = 0 := by
    intro b t
    set v : ℂ × ℝ := (⟨0, b⟩, t)
    have hd : HasDerivAt (fun s : ℝ => g (s • v)) (L v) 0 := by
      have h0 : (0 : ℂ × ℝ) = (fun s : ℝ => s • v) 0 := (zero_smul ℝ v).symm
      have := (hdiff 0 (mem_ball_self hr)).comp_hasDerivAt_of_eq (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).smul_const v) h0
      rw [one_smul] at this
      exact this
    have hev : (fun s : ℝ => g (s • v)) =ᶠ[𝓝 0] fun _ => 0 := by
      have hc : Continuous fun s : ℝ => s • v := continuous_id.smul continuous_const
      have hmem : (fun s : ℝ => s • v) ⁻¹' ball 0 r ∈ 𝓝 (0 : ℝ) :=
        hc.continuousAt.preimage_mem_nhds (by simpa using isOpen_ball.mem_nhds (mem_ball_self hr))
      filter_upwards [hmem] with s hs
      refine (hzero _ (hWo hs)).mpr ?_
      simp [v]
    exact (hd.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hLc : ∀ p : ℂ × ℝ, L p = p.1.re * c := by
    intro p
    have hdec : p = p.1.re • (((1 : ℂ), (0 : ℝ)) : ℂ × ℝ) + (⟨0, p.1.im⟩, p.2) := by
      apply Prod.ext
      · apply Complex.ext <;> simp
      · simp
    rw [hdec, map_add, map_smul, hLH]
    simp [c]
  have hc0 : c ≠ 0 := by
    intro h
    apply hreg
    refine ContinuousLinearMap.ext fun p => ?_
    rw [hLc p, h, mul_zero]
    rfl
  -- `σ` and a ball where `σ · ∂_{Re} g > 0`
  set σ : ℝ := if 0 < c then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by
    simp only [σ]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hσc : 0 < σ * c := by
    simp only [σ]
    split_ifs with h
    · simpa using h
    · have : c < 0 := lt_of_le_of_ne (not_lt.mp h) hc0
      linarith
  have hcont : ContinuousAt (fun p : ℂ × ℝ => σ * fderiv ℝ g p ((1 : ℂ), (0 : ℝ))) 0 := by
    have hcf : ContinuousOn (fderiv ℝ g) (ball 0 r) :=
      (hg.mono hWo).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
    exact continuousAt_const.mul ((hcf.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))).clm_apply
      continuousAt_const)
  obtain ⟨ε, hε, hεpos⟩ := Metric.mem_nhds_iff.mp (hcont.preimage_mem_nhds (Ioi_mem_nhds (by
    show (0 : ℝ) < σ * L ((1 : ℂ), (0 : ℝ))
    exact hσc)))
  refine ⟨σ, hσ, ?_⟩
  have hball : ball (0 : ℂ × ℝ) (min ε r) ∈ 𝓝 (0 : ℂ × ℝ) := ball_mem_nhds _ (lt_min hε hr)
  filter_upwards [hball] with p hp
  have hpε : p ∈ ball (0 : ℂ × ℝ) ε := ball_subset_ball (min_le_left _ _) hp
  have hpr : p ∈ ball (0 : ℂ × ℝ) r := ball_subset_ball (min_le_right _ _) hp
  -- the segment from the hyperplane to `p` along `Re`
  let γ : ℝ → ℂ × ℝ := fun s => (⟨s, p.1.im⟩, p.2)
  have hγ : ∀ s, |s| ≤ |p.1.re| → γ s ∈ ball (0 : ℂ × ℝ) (min ε r) := by
    intro s hs
    rw [mem_ball_zero_iff] at hp ⊢
    have h1 : ‖(⟨s, p.1.im⟩ : ℂ)‖ ≤ ‖p.1‖ := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
      apply Real.sqrt_le_sqrt
      have := sq_le_sq' (abs_le.mp hs).1 (abs_le.mp hs).2
      simp only at this ⊢
      nlinarith [sq_abs s, sq_abs p.1.re, sq_nonneg s]
    calc ‖γ s‖ = max ‖(⟨s, p.1.im⟩ : ℂ)‖ ‖p.2‖ := rfl
      _ ≤ max ‖p.1‖ ‖p.2‖ := max_le_max h1 le_rfl
      _ = ‖p‖ := rfl
      _ < min ε r := hp
  have hγ0 : g (γ 0) = 0 := (hzero _ (hWo (ball_subset_ball (min_le_right _ _)
    (hγ 0 (by simp))))).mpr rfl
  have hγp : γ p.1.re = p := by ext <;> simp [γ]
  have hderiv : ∀ s, |s| ≤ |p.1.re| →
      HasDerivAt (fun s => g (γ s)) (fderiv ℝ g (γ s) ((1 : ℂ), (0 : ℝ))) s := by
    intro s hs
    have hγd : HasDerivAt γ (((1 : ℂ), (0 : ℝ)) : ℂ × ℝ) s := by
      have h1 : HasDerivAt (fun s : ℝ => (⟨s, p.1.im⟩ : ℂ)) 1 s := by
        have := ((hasDerivAt_id s).ofReal_comp).add_const ((p.1.im : ℂ) * Complex.I)
        convert this using 1
        · funext x
          apply Complex.ext <;> simp
      exact h1.prodMk (hasDerivAt_const s p.2)
    exact (hdiff _ (ball_subset_ball (min_le_right _ _) (hγ s hs))).comp_hasDerivAt s hγd
  have hpos' : ∀ s, |s| ≤ |p.1.re| → 0 < σ * fderiv ℝ g (γ s) ((1 : ℂ), (0 : ℝ)) :=
    fun s hs => hεpos (ball_subset_ball (min_le_left _ _) (hγ s hs))
  -- mean value theorem
  rcases lt_trichotomy p.1.re 0 with hneg | hzero' | hpos
  · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun s => g (γ s))
      (fun s => fderiv ℝ g (γ s) ((1 : ℂ), (0 : ℝ))) hneg
      (fun s hs => (hderiv s (by
        rw [abs_le]; constructor <;> [skip; skip] <;>
        cases abs_cases p.1.re <;> cases abs_cases s <;> linarith [hs.1, hs.2])).continuousAt.continuousWithinAt)
      (fun s hs => hderiv s (by
        rw [abs_le]; constructor <;> cases abs_cases p.1.re <;> linarith [hs.1, hs.2]))
    have hξs := hpos' ξ (by rw [abs_le]; constructor <;> cases abs_cases p.1.re <;> linarith [hξ.1, hξ.2])
    rw [hγ0, hγp] at hξeq
    have hgp : g p = -p.1.re * -fderiv ℝ g (γ ξ) ((1 : ℂ), (0 : ℝ)) := by
      rw [hξeq]; field_simp; ring
    rcases hσ with h | h <;> rw [h] at hξs ⊢ <;> constructor <;> constructor <;> intro hh <;>
      nlinarith [hgp]
  · have : g p = 0 := (hzero p (hWo hpr)).mpr hzero'
    rw [this, hzero']
    simp
  · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun s => g (γ s))
      (fun s => fderiv ℝ g (γ s) ((1 : ℂ), (0 : ℝ))) hpos
      (fun s hs => (hderiv s (by
        rw [abs_le]; constructor <;> cases abs_cases p.1.re <;> linarith [hs.1, hs.2])).continuousAt.continuousWithinAt)
      (fun s hs => hderiv s (by
        rw [abs_le]; constructor <;> cases abs_cases p.1.re <;> linarith [hs.1, hs.2]))
    have hξs := hpos' ξ (by rw [abs_le]; constructor <;> cases abs_cases p.1.re <;> linarith [hξ.1, hξ.2])
    rw [hγ0, hγp] at hξeq
    have hgp : g p = p.1.re * fderiv ℝ g (γ ξ) ((1 : ℂ), (0 : ℝ)) := by
      rw [hξeq]; field_simp; ring
    rcases hσ with h | h <;> rw [h] at hξs ⊢ <;> constructor <;> constructor <;> intro hh <;>
      nlinarith [hgp]

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
