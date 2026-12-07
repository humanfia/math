import Mathlib

/-!
# Conservation of mass for the normalized density equation

This is the scalar integral argument used after integrating the conformal flow
and the Poisson normalization. It only needs a finite measure on a compact space.
-/

open Set Filter Topology MeasureTheory

namespace Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- A continuous time slice of a jointly continuous family is integrable. -/
lemma integrable_slice {F : ℝ → X → ℝ} {S : Set ℝ}
    (hF : ContinuousOn (fun p : ℝ × X => F p.1 p.2) (S ×ˢ univ))
    {t : ℝ} (ht : t ∈ S) : Integrable (F t) μ := by
  have hc : Continuous (F t) := continuousOn_univ.mp
    (hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨ht, mem_univ x⟩))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Differentiation under the integral on a compact space, using only local
joint continuity of the derivative. -/
theorem hasDerivAt_integral_compact {F D : ℝ → X → ℝ} {T : ℝ}
    (hF : ContinuousOn (fun p : ℝ × X => F p.1 p.2) (Ioo 0 T ×ˢ univ))
    (hD : ContinuousOn (fun p : ℝ × X => D p.1 p.2) (Ioo 0 T ×ˢ univ))
    (hd : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => F s x) (D t x) t)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => ∫ x, F s x ∂μ) (∫ x, D t x ∂μ) t := by
  let S := Icc (t / 2) ((t + T) / 2)
  have hS : S ⊆ Ioo 0 T := by intro s hs; constructor <;> dsimp [S] at hs <;> linarith [ht.1, ht.2, hs.1, hs.2]
  have hn : S ∈ 𝓝 t := Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set X))).exists_bound_of_continuousOn
    (hD.mono (show S ×ˢ univ ⊆ Ioo 0 T ×ˢ univ from fun p hp => ⟨hS hp.1, hp.2⟩))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F)
    (F' := D) (bound := fun _ => B) hn ?_ (integrable_slice μ hF ht) ?_
    ?_ (integrable_const B) ?_).2
  · filter_upwards [hn] with s hs
    exact (integrable_slice μ hF (hS hs)).aestronglyMeasurable
  · exact (integrable_slice μ hD ht).aestronglyMeasurable
  · exact ae_of_all _ fun x s hs => hB (s, x) ⟨hs, mem_univ x⟩
  · exact ae_of_all _ fun x s hs => hd s (hS hs) x

/-- The normalization identity makes the area constant and the weighted time
 derivative have mean zero. -/
theorem mass_preserved {ρ u : ℝ → X → ℝ} {T k V : ℝ}
    (_hT : 0 < T)
    (hρ : ContinuousOn (fun p : ℝ × X => ρ p.1 p.2) (Ico 0 T ×ˢ univ))
    (hu : ContinuousOn (fun p : ℝ × X => u p.1 p.2) (Ico 0 T ×ˢ univ))
    (hd : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => ρ s x) (2 * (u t x * ρ t x)) t)
    (hzero : ∫ x, ρ 0 x ∂μ = V)
    (hnorm : ∀ t ∈ Ioo 0 T, ∫ x, (u t x - k) * ρ t x ∂μ = -(k * V)) :
    (∀ t ∈ Ico 0 T, ∫ x, ρ t x ∂μ = V) ∧
      ∀ t ∈ Ioo 0 T, ∫ x, u t x * ρ t x ∂μ = 0 := by
  let m : ℝ → ℝ := fun t => ∫ x, ρ t x ∂μ
  have hmc : ContinuousOn m (Ico 0 T) :=
    continuousOn_integral_of_compact_support isCompact_univ hρ (fun _ x _ hx => (hx (mem_univ x)).elim)
  have hprod : ContinuousOn (fun p : ℝ × X => u p.1 p.2 * ρ p.1 p.2) (Ico 0 T ×ˢ univ) := hu.mul hρ
  have hid : ∀ t ∈ Ioo 0 T, ∫ x, u t x * ρ t x ∂μ = k * (m t - V) := by
    intro t ht
    have h := hnorm t ht
    have hiρ := integrable_slice μ hρ (Ioo_subset_Ico_self ht)
    have hip := integrable_slice μ (F := fun s x => u s x * ρ s x) hprod (Ioo_subset_Ico_self ht)
    simp_rw [sub_mul] at h
    rw [integral_sub hip (hiρ.const_mul k), integral_const_mul] at h
    dsimp [m]
    linarith
  have hmd : ∀ t ∈ Ioo 0 T, HasDerivAt m (2 * k * (m t - V)) t := by
    intro t ht
    have h := hasDerivAt_integral_compact μ
      (hρ.mono (prod_mono Ioo_subset_Ico_self Subset.rfl))
      ((continuousOn_const.mul hprod).mono (prod_mono Ioo_subset_Ico_self Subset.rfl)) hd ht
    rw [integral_const_mul, hid t ht] at h
    convert h using 1; ring
  let f : ℝ → ℝ := fun t => Real.exp (-2 * k * t) * (m t - V)
  have hfc : ContinuousOn f (Ico 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hmc.sub continuousOn_const)
  have hfd : ∀ t ∈ Ioo 0 T, HasDerivAt f 0 t := by
    intro t ht
    have he := ((hasDerivAt_id t).const_mul (-2 * k)).exp
    convert he.mul ((hmd t ht).sub_const V) using 1
    · ext s; rfl
    · dsimp; ring
  have hmass : ∀ t ∈ Ico 0 T, m t = V := by
    intro t ht
    rcases ht.1.eq_or_lt with ht0 | ht0
    · simpa [← ht0, m] using hzero
    have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
    obtain ⟨s, hs, heq⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) ht0
      (hfc.mono hsub) (fun s hs => hfd s ⟨hs.1, hs.2.trans ht.2⟩)
    have hf0 : f 0 = 0 := by simp [f, m, hzero]
    have hft : f t = 0 := by
      rw [hf0, sub_zero, sub_zero] at heq
      exact (div_eq_zero_iff.mp heq.symm).resolve_right (ne_of_gt ht0)
    dsimp [f] at hft
    exact sub_eq_zero.mp ((mul_eq_zero.mp hft).resolve_left (Real.exp_ne_zero _))
  refine ⟨hmass, ?_⟩
  intro t ht
  rw [hid t ht, hmass t (Ioo_subset_Ico_self ht), sub_self, mul_zero]

end Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay
