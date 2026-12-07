import Mathlib

/-!
# Operations preserving uniform bounds on all spatial derivatives

These lemmas separate the algebraic bootstrap for a time derivative from the
parabolic estimate that must first bound the spatial derivatives of a solution.
-/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

variable {α E F G J : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup J] [NormedSpace ℝ J]

/-- A smooth family whose spatial derivatives of each order have a common bound. -/
structure UniformSmoothFamily (f : α → E → F) (s : Set α) (U : Set E) : Prop where
  smooth : ∀ a ∈ s, ContDiffOn ℝ ∞ (f a) U
  bound : ∀ m : ℕ, ∃ B : ℝ, ∀ a ∈ s, ∀ x ∈ U, ‖iteratedFDeriv ℝ m (f a) x‖ ≤ B

namespace UniformSmoothFamily

variable {f : α → E → F} {g : α → E → G} {s : Set α} {U : Set E}

/-- Finitely many derivative orders can share a bound at least one. -/
theorem boundsUpTo (hf : UniformSmoothFamily f s U) (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i ≤ m, ∀ a ∈ s, ∀ x ∈ U,
      ‖iteratedFDeriv ℝ i (f a) x‖ ≤ B := by
  induction m with
  | zero =>
    obtain ⟨B, hB⟩ := hf.bound 0
    refine ⟨max 1 B, le_max_left _ _, ?_⟩
    intro i hi a ha x hx
    have : i = 0 := Nat.eq_zero_of_le_zero hi
    subst i
    exact (hB a ha x hx).trans (le_max_right _ _)
  | succ m ih =>
    obtain ⟨B₀, hB₀, h₀⟩ := ih
    obtain ⟨B₁, h₁⟩ := hf.bound (m + 1)
    refine ⟨max B₀ B₁, hB₀.trans (le_max_left _ _), ?_⟩
    intro i hi a ha x hx
    rcases Nat.le_succ_iff.mp hi with hi | hi
    · exact (h₀ i hi a ha x hx).trans (le_max_left _ _)
    · subst i
      exact (h₁ a ha x hx).trans (le_max_right _ _)

/-- Restricting either the parameter set or the spatial domain preserves the bounds. -/
theorem mono (hf : UniformSmoothFamily f s U) {s' : Set α} {V : Set E}
    (hs : s' ⊆ s) (hV : V ⊆ U) : UniformSmoothFamily f s' V := by
  refine ⟨fun a ha => (hf.smooth a (hs ha)).mono hV, ?_⟩
  intro m
  obtain ⟨B, hB⟩ := hf.bound m
  exact ⟨B, fun a ha x hx => hB a (hs ha) x (hV hx)⟩

/-- Equality on an open domain transfers every spatial derivative bound. -/
theorem congr (hf : UniformSmoothFamily f s U) (hU : IsOpen U) {f' : α → E → F}
    (he : ∀ a ∈ s, EqOn (f a) (f' a) U) : UniformSmoothFamily f' s U := by
  refine ⟨fun a ha => (hf.smooth a ha).congr (he a ha).symm, ?_⟩
  intro m
  obtain ⟨B, hB⟩ := hf.bound m
  refine ⟨B, fun a ha x hx => ?_⟩
  have hev : f a =ᶠ[𝓝 x] f' a := Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨U, hU.mem_nhds hx, he a ha⟩
  have heq := (hev.iteratedFDeriv (𝕜 := ℝ) m).self_of_nhds
  rw [← heq]
  exact hB a ha x hx

/-- A fixed smooth function has uniform jets on any set in a compact subdomain. -/
theorem fixed {f₀ : E → F} {Ω K : Set E} (hΩ : IsOpen Ω)
    (hf₀ : ContDiffOn ℝ ∞ f₀ Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hUK : U ⊆ K) : UniformSmoothFamily (fun _ : α => f₀) s U := by
  refine ⟨fun _ _ => hf₀.mono (hUK.trans hKΩ), ?_⟩
  intro m
  have hc : ContinuousOn (iteratedFDeriv ℝ m f₀) K := fun x hx =>
    ((hf₀.contDiffAt (hΩ.mem_nhds (hKΩ hx))).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
  exact ⟨B, fun _ _ x hx => hB x (hUK hx)⟩

/-- Constant families have uniform jets. -/
theorem const (c : F) : UniformSmoothFamily (fun (_ : α) (_ : E) => c) s U := by
  refine ⟨fun _ _ => contDiffOn_const, ?_⟩
  intro m
  cases m with
  | zero => exact ⟨‖c‖, by simp [norm_iteratedFDeriv_zero]⟩
  | succ m => exact ⟨0, by simp [iteratedFDeriv_succ_const]⟩

/-- Addition preserves uniform bounds on spatial jets. -/
theorem add (hf : UniformSmoothFamily f s U) {g : α → E → F}
    (hg : UniformSmoothFamily g s U) (hU : IsOpen U) :
    UniformSmoothFamily (fun a x => f a x + g a x) s U := by
  refine ⟨fun a ha => (hf.smooth a ha).add (hg.smooth a ha), ?_⟩
  intro m
  obtain ⟨Bf, hBf⟩ := hf.bound m
  obtain ⟨Bg, hBg⟩ := hg.bound m
  refine ⟨Bf + Bg, fun a ha x hx => ?_⟩
  have hs := iteratedFDeriv_add_apply
    (((hf.smooth a ha).contDiffAt (hU.mem_nhds hx)).of_le (show (m : ℕ∞ω) ≤ ∞ by simp))
    (((hg.smooth a ha).contDiffAt (hU.mem_nhds hx)).of_le (show (m : ℕ∞ω) ≤ ∞ by simp))
  change ‖iteratedFDeriv ℝ m (f a + g a) x‖ ≤ _
  rw [hs]
  exact (norm_add_le _ _).trans (add_le_add (hBf a ha x hx) (hBg a ha x hx))

/-- Subtraction preserves uniform bounds on spatial jets. -/
theorem sub (hf : UniformSmoothFamily f s U) {g : α → E → F}
    (hg : UniformSmoothFamily g s U) (hU : IsOpen U) :
    UniformSmoothFamily (fun a x => f a x - g a x) s U := by
  refine ⟨fun a ha => (hf.smooth a ha).sub (hg.smooth a ha), ?_⟩
  intro m
  obtain ⟨Bf, hBf⟩ := hf.bound m
  obtain ⟨Bg, hBg⟩ := hg.bound m
  refine ⟨Bf + Bg, fun a ha x hx => ?_⟩
  have hs := iteratedFDeriv_sub_apply
    (((hf.smooth a ha).contDiffAt (hU.mem_nhds hx)).of_le (show (m : ℕ∞ω) ≤ ∞ by simp))
    (((hg.smooth a ha).contDiffAt (hU.mem_nhds hx)).of_le (show (m : ℕ∞ω) ≤ ∞ by simp))
  change ‖iteratedFDeriv ℝ m (f a - g a) x‖ ≤ _
  rw [hs]
  exact (norm_sub_le _ _).trans (add_le_add (hBf a ha x hx) (hBg a ha x hx))

/-- Differentiation only shifts the index of the derivative bound. -/
theorem fderiv (hf : UniformSmoothFamily f s U) (hU : IsOpen U) :
    UniformSmoothFamily (fun a => _root_.fderiv ℝ (f a)) s U := by
  refine ⟨fun a ha x hx =>
    (((hf.smooth a ha).contDiffAt (hU.mem_nhds hx)).fderiv_right
      (m := ∞) (by simp)).contDiffWithinAt, ?_⟩
  intro m
  obtain ⟨B, hB⟩ := hf.bound (m + 1)
  refine ⟨B, fun a ha x hx => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact hB a ha x hx

/-- Applying a fixed continuous bilinear map preserves uniform jet bounds. -/
theorem bilinear (hf : UniformSmoothFamily f s U) (hg : UniformSmoothFamily g s U)
    (hU : IsOpen U) (L : F →L[ℝ] G →L[ℝ] J) :
    UniformSmoothFamily (fun a x => L (f a x) (g a x)) s U := by
  refine ⟨fun a ha => (L.contDiff.comp_contDiffOn (hf.smooth a ha)).clm_apply
    (hg.smooth a ha), ?_⟩
  intro m
  obtain ⟨Bf, hBf₀, hBf⟩ := hf.boundsUpTo m
  obtain ⟨Bg, hBg₀, hBg⟩ := hg.boundsUpTo m
  refine ⟨‖L‖ * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * Bf * Bg,
    fun a ha x hx => ?_⟩
  have h := L.norm_iteratedFDerivWithin_le_of_bilinear (hf.smooth a ha) (hg.smooth a ha)
    hU.uniqueDiffOn hx (n := m) (by simp)
  simp only [iteratedFDerivWithin_of_isOpen _ hU hx] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg L)
  apply Finset.sum_le_sum
  intro i hi
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (hBf i him a ha x hx) (Nat.cast_nonneg _))
    (hBg (m - i) (Nat.sub_le _ _) a ha x hx) (norm_nonneg _) (by positivity)

/-- Evaluation of a family of linear maps on a family of vectors. -/
theorem clm_apply {f : α → E → F →L[ℝ] G} {g : α → E → F}
    (hf : UniformSmoothFamily f s U) (hg : UniformSmoothFamily g s U) (hU : IsOpen U) :
    UniformSmoothFamily (fun a x => f a x (g a x)) s U :=
  hf.bilinear hg hU (ContinuousLinearMap.apply ℝ G).flip

/-- Multiplication of scalar families preserves all spatial derivative bounds. -/
theorem mul {f g : α → E → ℝ} (hf : UniformSmoothFamily f s U)
    (hg : UniformSmoothFamily g s U) (hU : IsOpen U) :
    UniformSmoothFamily (fun a x => f a x * g a x) s U :=
  hf.bilinear hg hU (ContinuousLinearMap.mul ℝ ℝ)

/-- A globally smooth function of a uniformly bounded smooth finite-dimensional
family again has uniformly bounded spatial jets. -/
theorem comp [FiniteDimensional ℝ F] (hf : UniformSmoothFamily f s U)
    (hU : IsOpen U) {g₀ : F → G} (hg₀ : ContDiff ℝ ∞ g₀) :
    UniformSmoothFamily (fun a x => g₀ (f a x)) s U := by
  refine ⟨fun a ha => hg₀.comp_contDiffOn (hf.smooth a ha), ?_⟩
  intro m
  obtain ⟨D, hD₀, hD⟩ := hf.boundsUpTo m
  obtain ⟨R, hR⟩ := hf.bound 0
  have hgK : UniformSmoothFamily (fun _ : Unit => g₀) univ (Metric.closedBall 0 R) :=
    fixed isOpen_univ hg₀.contDiffOn (isCompact_closedBall 0 R) (subset_univ _) Subset.rfl
  obtain ⟨C, hC₀, hC⟩ := hgK.boundsUpTo m
  refine ⟨m.factorial * C * D ^ m, fun a ha x hx => ?_⟩
  have hmem : f a x ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    simpa only [norm_iteratedFDeriv_zero] using hR a ha x hx
  have h := norm_iteratedFDerivWithin_comp_le hg₀.contDiffOn (hf.smooth a ha)
    (n := m) (by simp) uniqueDiffOn_univ hU.uniqueDiffOn
    (mapsTo_univ _ _) hx
    (C := C) (D := D)
    (fun i hi => by
      rw [iteratedFDerivWithin_univ]
      exact hC i hi () (mem_univ _) (f a x) hmem)
    (fun i hi him => by
      rw [iteratedFDerivWithin_of_isOpen _ hU hx]
      exact (hD i him a ha x hx).trans (le_self_pow₀ hD₀ (by omega)))
  rwa [iteratedFDerivWithin_of_isOpen _ hU hx] at h

end UniformSmoothFamily

/-- For a scalar conformal parabolic equation with fixed smooth coefficients,
uniform bounds on all spatial derivatives imply the same bounds for the time
derivative. The analytic estimate for `w` itself remains a separate hypothesis. -/
theorem timeDeriv_bounds_of_spatial [FiniteDimensional ℝ E]
    {w : ℝ → E → ℝ} {s : Set ℝ} {Ω K U : Set E}
    (hΩ : IsOpen Ω) (hU : IsOpen U) (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hUK : U ⊆ K)
    (A₁ A₂ b : E → E) (K₀ : E → ℝ)
    (hA₁ : ContDiffOn ℝ ∞ A₁ Ω) (hA₂ : ContDiffOn ℝ ∞ A₂ Ω)
    (hb : ContDiffOn ℝ ∞ b Ω) (hK₀ : ContDiffOn ℝ ∞ K₀ Ω)
    (k : ℝ) (hw : UniformSmoothFamily w s U)
    (heq : ∀ t ∈ s, ∀ x ∈ U,
      deriv (fun τ : ℝ => w τ x) t = k + Real.exp (-2 * w t x) *
        (fderiv ℝ (fderiv ℝ (w t)) x (A₁ x) (A₁ x) +
          fderiv ℝ (fderiv ℝ (w t)) x (A₂ x) (A₂ x) +
          fderiv ℝ (w t) x (b x) - K₀ x)) :
    UniformSmoothFamily (fun t x => deriv (fun τ : ℝ => w τ x) t) s U := by
  have hAf₁ : UniformSmoothFamily (fun _ : ℝ => A₁) s U :=
    .fixed hΩ hA₁ hK hKΩ hUK
  have hAf₂ : UniformSmoothFamily (fun _ : ℝ => A₂) s U :=
    .fixed hΩ hA₂ hK hKΩ hUK
  have hbf : UniformSmoothFamily (fun _ : ℝ => b) s U :=
    .fixed hΩ hb hK hKΩ hUK
  have hKf : UniformSmoothFamily (fun _ : ℝ => K₀) s U :=
    .fixed hΩ hK₀ hK hKΩ hUK
  have hd := hw.fderiv hU
  have hdd := hd.fderiv hU
  have hQ₁ := (hdd.clm_apply hAf₁ hU).clm_apply hAf₁ hU
  have hQ₂ := (hdd.clm_apply hAf₂ hU).clm_apply hAf₂ hU
  have hL := (((hQ₁.add hQ₂ hU).add (hd.clm_apply hbf hU) hU).sub hKf hU)
  have hminus : UniformSmoothFamily (fun t x => (-2 : ℝ) * w t x) s U :=
    (UniformSmoothFamily.const (-2 : ℝ)).mul hw hU
  have he := hminus.comp hU Real.contDiff_exp
  have hrhs := (UniformSmoothFamily.const k).add (he.mul hL hU) hU
  exact hrhs.congr hU (fun t ht x hx => (heq t ht x hx).symm)

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
