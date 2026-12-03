import Mathlib

open Topology Filter

abbrev putnam_2011_b3_solution : Prop := True
-- True

private lemma putnam_2011_b3_zero_case
    {f g : ℝ → ℝ} (hg0 : g 0 ≠ 0) (hgc : ContinuousAt g 0)
    (hfg : DifferentiableAt ℝ (fun x ↦ f x * g x) 0) (hf0 : f 0 = 0) :
  DifferentiableAt ℝ f 0 := by
  let A : ℝ → ℝ := fun x ↦ f x * g x
  have hA0 : A 0 = 0 := by simp [A, hf0]
  have hAslope :
      Tendsto (fun t : ℝ => t⁻¹ • (A (0 + t) - A 0)) (𝓝[≠] (0 : ℝ))
        (𝓝 (deriv A 0)) :=
    hfg.hasDerivAt.tendsto_slope_zero
  have hg_tend : Tendsto (fun t : ℝ => g (0 + t)) (𝓝[≠] (0 : ℝ)) (𝓝 (g 0)) := by
    simpa only [zero_add] using hgc.tendsto.mono_left nhdsWithin_le_nhds
  have hquot :
      Tendsto
        (fun t : ℝ => (t⁻¹ • (A (0 + t) - A 0)) / g (0 + t))
        (𝓝[≠] (0 : ℝ)) (𝓝 (deriv A 0 / g 0)) :=
    hAslope.div hg_tend hg0
  have heq :
      (fun t : ℝ => t⁻¹ • (f (0 + t) - f 0)) =ᶠ[𝓝[≠] (0 : ℝ)]
        (fun t : ℝ => (t⁻¹ • (A (0 + t) - A 0)) / g (0 + t)) := by
    have hg_ne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), g (0 + t) ≠ 0 := by
      simpa only [zero_add] using (hgc.eventually_ne hg0).filter_mono nhdsWithin_le_nhds
    filter_upwards [hg_ne] with t hgt
    have hgt' : g t ≠ 0 := by simpa only [zero_add] using hgt
    simp only [zero_add, hA0, hf0, sub_zero, A, div_eq_mul_inv, smul_eq_mul]
    field_simp [hgt']
  exact
    (hasDerivAt_iff_tendsto_slope_zero.2
      (Filter.Tendsto.congr' heq.symm hquot)).differentiableAt

private lemma putnam_2011_b3_nonzero_case
    {f g : ℝ → ℝ} (hg0 : g 0 ≠ 0) (hgc : ContinuousAt g 0)
    (hfg : DifferentiableAt ℝ (fun x ↦ f x * g x) 0)
    (hfdiv : DifferentiableAt ℝ (fun x ↦ f x / g x) 0) (hf0 : f 0 ≠ 0) :
  DifferentiableAt ℝ f 0 := by
  let A : ℝ → ℝ := fun x ↦ f x * g x
  let B : ℝ → ℝ := fun x ↦ f x / g x
  have hB0 : B 0 ≠ 0 := by
    simp [B, div_ne_zero hf0 hg0]
  have hqdiff : DifferentiableAt ℝ (fun x ↦ A x / B x) 0 := hfg.div hfdiv hB0
  have hg_ne : ∀ᶠ x in 𝓝 (0 : ℝ), g x ≠ 0 := hgc.eventually_ne hg0
  have hB_ne : ∀ᶠ x in 𝓝 (0 : ℝ), B x ≠ 0 := hfdiv.continuousAt.eventually_ne hB0
  have hsq_eq :
      (fun x ↦ g x ^ 2) =ᶠ[𝓝 (0 : ℝ)] (fun x ↦ A x / B x) := by
    filter_upwards [hg_ne, hB_ne] with x hgx hBx
    have hfx : f x ≠ 0 := by
      intro hfx
      apply hBx
      simp [B, hfx]
    simp only [A, B]
    field_simp [hgx, hfx]
  have hgsq : DifferentiableAt ℝ (fun x ↦ g x ^ 2) 0 :=
    hqdiff.congr_of_eventuallyEq hsq_eq
  have hgsq0 : (fun x ↦ g x ^ 2) 0 ≠ 0 := by
    exact pow_ne_zero 2 hg0
  have hsqrt : DifferentiableAt ℝ (fun x ↦ √(g x ^ 2)) 0 := hgsq.sqrt hgsq0
  have hgdiff : DifferentiableAt ℝ g 0 := by
    by_cases hpos : 0 < g 0
    · have hpos_ev : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < g x :=
        hgc.eventually (Ioi_mem_nhds hpos)
      have heq : g =ᶠ[𝓝 (0 : ℝ)] (fun x ↦ √(g x ^ 2)) := by
        filter_upwards [hpos_ev] with x hx
        exact (Real.sqrt_sq hx.le).symm
      exact hsqrt.congr_of_eventuallyEq heq
    · have hneg : g 0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hg0
      have hneg_ev : ∀ᶠ x in 𝓝 (0 : ℝ), g x < 0 :=
        hgc.eventually (Iio_mem_nhds hneg)
      have heq : g =ᶠ[𝓝 (0 : ℝ)] (fun x ↦ -√(g x ^ 2)) := by
        filter_upwards [hneg_ev] with x hx
        rw [Real.sqrt_sq_eq_abs, abs_of_neg hx]
        ring
      exact hsqrt.neg.congr_of_eventuallyEq heq
  have hf_from_A : DifferentiableAt ℝ (fun x ↦ A x / g x) 0 := hfg.div hgdiff hg0
  have hf_eq : f =ᶠ[𝓝 (0 : ℝ)] (fun x ↦ A x / g x) := by
    filter_upwards [hg_ne] with x hgx
    simp [A, hgx]
  exact hf_from_A.congr_of_eventuallyEq hf_eq

/--
Let $f$ and $g$ be (real-valued) functions defined on an open interval containing $0$, with $g$ nonzero and continuous at $0$. If $fg$ and $f/g$ are differentiable at $0$, must $f$ be differentiable at $0$?
-/
theorem putnam_2011_b3 :
  ((∀ f g : ℝ → ℝ,
    g 0 ≠ 0 → ContinuousAt g 0 →
    DifferentiableAt ℝ (fun x ↦ f x * g x) 0 →
    DifferentiableAt ℝ (fun x ↦ f x / g x) 0 →
    (DifferentiableAt ℝ f 0))
  ↔ putnam_2011_b3_solution) :=
by
  rw [putnam_2011_b3_solution]
  constructor
  · intro
    trivial
  · intro _ f g hg0 hgc hfg hfdiv
    by_cases hf0 : f 0 = 0
    · exact putnam_2011_b3_zero_case hg0 hgc hfg hf0
    · exact putnam_2011_b3_nonzero_case hg0 hgc hfg hfdiv hf0
