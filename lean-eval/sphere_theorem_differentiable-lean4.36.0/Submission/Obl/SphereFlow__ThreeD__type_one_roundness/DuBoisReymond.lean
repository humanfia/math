import Mathlib

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
namespace DuBoisReymond

open MeasureTheory Set intervalIntegral

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
/-- A bounded a.e.-strongly measurable function is interval integrable. -/
theorem intervalIntegrable_of_bdd {a b : ℝ} (hab : a ≤ b) {f : ℝ → F}
    (hm : AEStronglyMeasurable f (volume.restrict (Ioc a b)))
    (hb : ∃ K, ∀ s ∈ Icc a b, ‖f s‖ ≤ K) : IntervalIntegrable f volume a b := by
  obtain ⟨K, hK⟩ := hb
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Integrable.of_bound hm K ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact hK s (Ioc_subset_Icc_self hs)

omit [FiniteDimensional ℝ F] in
/-- The inner product of an interval integrable function with a bounded measurable one is
interval integrable. -/
theorem intervalIntegrable_inner_right_bdd {a b : ℝ} (hab : a ≤ b) {f g : ℝ → F}
    (hf : IntervalIntegrable f volume a b)
    (hgm : AEStronglyMeasurable g (volume.restrict (Ioc a b)))
    (hgb : ∃ K, ∀ s ∈ Icc a b, ‖g s‖ ≤ K) :
    IntervalIntegrable (fun s => inner ℝ (f s) (g s)) volume a b := by
  obtain ⟨K, hK⟩ := hgb
  have hf' : Integrable f (volume.restrict (Ioc a b)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hf
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Integrable.mono' (hf'.norm.mul_const K) (hf'.1.inner hgm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (hK s (Ioc_subset_Icc_self hs)) (norm_nonneg _))

omit [FiniteDimensional ℝ F] in
/-- Variant of `intervalIntegrable_inner_right_bdd` with the bounded factor on the left. -/
theorem intervalIntegrable_inner_left_bdd {a b : ℝ} (hab : a ≤ b) {f g : ℝ → F}
    (hf : IntervalIntegrable f volume a b)
    (hgm : AEStronglyMeasurable g (volume.restrict (Ioc a b)))
    (hgb : ∃ K, ∀ s ∈ Icc a b, ‖g s‖ ≤ K) :
    IntervalIntegrable (fun s => inner ℝ (g s) (f s)) volume a b := by
  have h := intervalIntegrable_inner_right_bdd hab hf hgm hgb
  have : (fun s => inner ℝ (g s) (f s)) = (fun s => inner ℝ (f s) (g s)) := by
    funext s
    exact real_inner_comm (f s) (g s)
  rw [this]
  exact h

/-- Fubini on the triangle `a < t ≤ s ≤ b`:
`∫ₐᵇ ⟪A s, ∫ₐˢ ψ⟫ ds = ∫ₐᵇ ⟪∫ₛᵇ A, ψ s⟫ ds`. -/
theorem integral_inner_primitive {a b : ℝ} (hab : a ≤ b) (A ψ : ℝ → F)
    (hA : IntervalIntegrable A volume a b) (hψ : IntervalIntegrable ψ volume a b) :
    ∫ s in a..b, inner ℝ (A s) (∫ t in a..s, ψ t) =
      ∫ s in a..b, inner ℝ (∫ t in s..b, A t) (ψ s) := by
  have hAi : IntegrableOn A (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hA
  have hψi : IntegrableOn ψ (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hψ
  let S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hSm : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  let g : ℝ → ℝ → ℝ := fun s t => (Iic s).indicator (fun t => inner ℝ (A s) (ψ t)) t
  have hg : Integrable (Function.uncurry g)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
    have h0 : Integrable (fun p : ℝ × ℝ => inner ℝ (A p.1) (ψ p.2))
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) :=
      Integrable.op_fst_snd (op := fun x y => inner ℝ x y) continuous_inner
        ⟨1, fun x y => by simpa using norm_inner_le_norm (𝕜 := ℝ) x y⟩ hAi hψi
    have h1 : Function.uncurry g = S.indicator (fun p : ℝ × ℝ => inner ℝ (A p.1) (ψ p.2)) := by
      funext p
      rfl
    rw [h1]
    exact h0.indicator hSm
  have h1 : ∀ s ∈ Ioc a b, inner ℝ (A s) (∫ t in a..s, ψ t) = ∫ t in Ioc a b, g s t := by
    intro s hs
    simp only [g]
    rw [MeasureTheory.setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic,
      inf_eq_right.2 hs.2, integral_inner (hψi.mono_set (Ioc_subset_Ioc_right hs.2)),
      intervalIntegral.integral_of_le hs.1.le]
  have h2 : ∀ t ∈ Ioc a b, inner ℝ (∫ s in t..b, A s) (ψ t) = ∫ s in Ioc a b, g s t := by
    intro t ht
    have hgt : ∀ s, g s t = (Ici t).indicator (fun s => inner ℝ (A s) (ψ t)) s := fun s => rfl
    have hset : Ioc a b ∩ Ici t = Icc t b := by
      ext x
      simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩
        exact ⟨h3, h2⟩
      · rintro ⟨h3, h2⟩
        exact ⟨⟨lt_of_lt_of_le ht.1 h3, h2⟩, h3⟩
    have hcongr : ∫ s in Ioc a b, g s t =
        ∫ s in Ioc a b, (Ici t).indicator (fun s => inner ℝ (A s) (ψ t)) s :=
      MeasureTheory.integral_congr_ae (ae_of_all _ hgt)
    rw [hcongr, MeasureTheory.setIntegral_indicator measurableSet_Ici, hset,
      MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le ht.2,
      real_inner_comm (ψ t),
      ← integral_inner (𝕜 := ℝ) (hAi.mono_set (Ioc_subset_Ioc_left ht.1.le))]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun s => ?_)
    exact real_inner_comm (A s) (ψ t)
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc h1,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc h2]
  exact MeasureTheory.integral_integral_swap hg

/-- If `∫ₐᵇ ⟪A s, Ψ s⟫ + ⟪B s, ψ s⟫ = 0` for every bounded measurable `ψ` with zero mean,
where `Ψ s = ∫ₐˢ ψ`, then `B` agrees a.e. on `[a,b]` with `s ↦ ∫ₐˢ A + C`. -/
theorem du_bois_reymond {a b : ℝ} (hab : a < b) (A B : ℝ → F)
    (hA : IntervalIntegrable A volume a b)
    (hBm : AEStronglyMeasurable B (volume.restrict (Ioc a b)))
    (hBb : ∃ K, ∀ s ∈ Icc a b, ‖B s‖ ≤ K)
    (h : ∀ ψ : ℝ → F, AEStronglyMeasurable ψ (volume.restrict (Ioc a b)) →
      (∃ K, ∀ s ∈ Icc a b, ‖ψ s‖ ≤ K) → ∫ s in a..b, ψ s = 0 →
      ∫ s in a..b, (inner ℝ (A s) (∫ t in a..s, ψ t) + inner ℝ (B s) (ψ s)) = 0) :
    ∃ C : F, ∀ᵐ s ∂(volume.restrict (Ioc a b)), B s = (∫ t in a..s, A t) + C := by
  -- the primitive `P` of `A`
  set P : ℝ → F := fun s => ∫ t in a..s, A t with hP
  have hPc : ContinuousOn P (Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval' hA left_mem_uIcc
    rwa [uIcc_of_le hab.le] at this
  obtain ⟨KP, hKP⟩ := isCompact_Icc.exists_bound_of_continuousOn hPc
  have hPm : AEStronglyMeasurable P (volume.restrict (Ioc a b)) :=
    (hPc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  obtain ⟨KB, hKB⟩ := hBb
  have hBi : IntervalIntegrable B volume a b := intervalIntegrable_of_bdd hab.le hBm ⟨KB, hKB⟩
  -- `D = B - P`
  set D : ℝ → F := fun s => B s - P s with hD
  have hDm : AEStronglyMeasurable D (volume.restrict (Ioc a b)) := hBm.sub hPm
  have hDb : ∀ s ∈ Icc a b, ‖D s‖ ≤ KB + KP := fun s hs =>
    (norm_sub_le _ _).trans (add_le_add (hKB s hs) (hKP s hs))
  have hDi : IntervalIntegrable D volume a b := intervalIntegrable_of_bdd hab.le hDm ⟨_, hDb⟩
  -- the mean `c` of `D` and the test function `ψ = D - c`
  set c : F := (b - a)⁻¹ • ∫ s in a..b, D s with hc
  set ψ : ℝ → F := fun s => D s - c with hψ
  have hψm : AEStronglyMeasurable ψ (volume.restrict (Ioc a b)) :=
    hDm.sub aestronglyMeasurable_const
  have hψb : ∀ s ∈ Icc a b, ‖ψ s‖ ≤ KB + KP + ‖c‖ := fun s hs =>
    (norm_sub_le _ _).trans (add_le_add (hDb s hs) le_rfl)
  have hψi : IntervalIntegrable ψ volume a b := intervalIntegrable_of_bdd hab.le hψm ⟨_, hψb⟩
  have hψ0 : ∫ s in a..b, ψ s = 0 := by
    show ∫ s in a..b, (D s - c) = 0
    rw [intervalIntegral.integral_sub hDi intervalIntegrable_const, intervalIntegral.integral_const,
      hc, smul_smul, mul_inv_cancel₀ (sub_ne_zero.2 hab.ne'), one_smul, sub_self]
  -- the primitive `Ψ` of `ψ`
  have hΨc : ContinuousOn (fun s => ∫ t in a..s, ψ t) (Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval' hψi left_mem_uIcc
    rwa [uIcc_of_le hab.le] at this
  obtain ⟨KΨ, hKΨ⟩ := isCompact_Icc.exists_bound_of_continuousOn hΨc
  have hΨm : AEStronglyMeasurable (fun s => ∫ t in a..s, ψ t) (volume.restrict (Ioc a b)) :=
    (hΨc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  -- integrability facts
  have hI1i : IntervalIntegrable (fun s => inner ℝ (A s) (∫ t in a..s, ψ t)) volume a b :=
    intervalIntegrable_inner_right_bdd hab.le hA hΨm ⟨KΨ, hKΨ⟩
  have hI2i : IntervalIntegrable (fun s => inner ℝ (B s) (ψ s)) volume a b :=
    intervalIntegrable_inner_right_bdd hab.le hBi hψm ⟨_, hψb⟩
  have hI3i : IntervalIntegrable (fun s => inner ℝ (P s) (ψ s)) volume a b :=
    intervalIntegrable_inner_left_bdd hab.le hψi hPm ⟨KP, hKP⟩
  have hI4i : IntervalIntegrable (fun s => inner ℝ (P b) (ψ s)) volume a b :=
    intervalIntegrable_inner_left_bdd hab.le hψi aestronglyMeasurable_const
      ⟨‖P b‖, fun _ _ => le_rfl⟩
  have hI5i : IntervalIntegrable (fun s => inner ℝ c (ψ s)) volume a b :=
    intervalIntegrable_inner_left_bdd hab.le hψi aestronglyMeasurable_const
      ⟨‖c‖, fun _ _ => le_rfl⟩
  have hI6i : IntervalIntegrable (fun s => inner ℝ (D s) (ψ s)) volume a b :=
    intervalIntegrable_inner_right_bdd hab.le hDi hψm ⟨_, hψb⟩
  have hψi' : Integrable ψ (volume.restrict (Ioc a b)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1 hψi
  have hconst : ∀ v : F, ∫ s in a..b, inner ℝ v (ψ s) = 0 := by
    intro v
    rw [intervalIntegral.integral_of_le hab.le, integral_inner hψi',
      ← intervalIntegral.integral_of_le hab.le, hψ0, inner_zero_right]
  -- Step 1: integration by parts
  have hstep : ∫ s in a..b, inner ℝ (A s) (∫ t in a..s, ψ t) =
      -∫ s in a..b, inner ℝ (P s) (ψ s) := by
    rw [integral_inner_primitive hab.le A ψ hA hψi]
    have hcongr : EqOn (fun s => inner ℝ (∫ t in s..b, A t) (ψ s))
        (fun s => inner ℝ (P b) (ψ s) - inner ℝ (P s) (ψ s)) (uIcc a b) := by
      intro s hs
      show inner ℝ (∫ t in s..b, A t) (ψ s) = inner ℝ (P b) (ψ s) - inner ℝ (P s) (ψ s)
      rw [← inner_sub_left]
      congr 1
      exact (integral_interval_sub_left hA (hA.mono_set (uIcc_subset_uIcc left_mem_uIcc hs))).symm
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub hI4i hI3i, hconst,
      zero_sub]
  -- Step 2
  have key := h ψ hψm ⟨_, hψb⟩ hψ0
  rw [intervalIntegral.integral_add hI1i hI2i, hstep] at key
  have hDψ : ∫ s in a..b, inner ℝ (D s) (ψ s) = 0 := by
    have hcongr : EqOn (fun s => inner ℝ (D s) (ψ s))
        (fun s => inner ℝ (B s) (ψ s) - inner ℝ (P s) (ψ s)) (uIcc a b) := by
      intro s _
      exact inner_sub_left (B s) (P s) (ψ s)
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub hI2i hI3i]
    linarith
  have hψψ : ∫ s in a..b, inner ℝ (ψ s) (ψ s) = 0 := by
    have hcongr : EqOn (fun s => inner ℝ (ψ s) (ψ s))
        (fun s => inner ℝ (D s) (ψ s) - inner ℝ c (ψ s)) (uIcc a b) := by
      intro s _
      exact inner_sub_left (D s) c (ψ s)
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub hI6i hI5i, hDψ,
      hconst, sub_zero]
  have hsqi : Integrable (fun s => inner ℝ (ψ s) (ψ s)) (volume.restrict (Ioc a b)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1
      (intervalIntegrable_inner_right_bdd hab.le hψi hψm ⟨_, hψb⟩)
  rw [intervalIntegral.integral_of_le hab.le] at hψψ
  have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun s => real_inner_self_nonneg) hsqi).1 hψψ
  refine ⟨c, ?_⟩
  filter_upwards [hae] with s hs
  have h0 : ψ s = 0 := inner_self_eq_zero.1 hs
  have h1 : B s - P s - c = 0 := h0
  rw [sub_sub, sub_eq_zero] at h1
  exact h1

end DuBoisReymond
end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
