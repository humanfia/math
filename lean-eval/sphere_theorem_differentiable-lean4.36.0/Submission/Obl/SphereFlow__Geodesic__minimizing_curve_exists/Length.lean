import Mathlib

open Bundle Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Topology Bundle ENNReal

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]

private theorem continuous_unit_section :
    Continuous (fun t : ℝ => TotalSpace.mk' ℝ t (1 : TangentSpace 𝓘(ℝ, ℝ) t)) :=
  (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
    (continuous_id.prodMk continuous_const)

/-- The speed defined using the derivative within a nondegenerate closed interval is continuous. -/
theorem continuousOn_norm_mfderivWithin {σ : ℝ → M} {a b : ℝ}
    (hab : a < b) (hσ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 σ (Icc a b)) :
    ContinuousOn (fun t => ‖mfderivWithin 𝓘(ℝ, ℝ) I σ (Icc a b) t 1‖) (Icc a b) := by
  have hs : UniqueMDiffOn 𝓘(ℝ, ℝ) (Icc a b) := by
    rw [uniqueMDiffOn_iff_uniqueDiffOn]
    exact uniqueDiffOn_Icc hab
  have hv : ContinuousOn (fun t => TotalSpace.mk' E (σ t)
      (mfderivWithin 𝓘(ℝ, ℝ) I σ (Icc a b) t 1)) (Icc a b) :=
    (hσ.continuousOn_tangentMapWithin le_rfl hs).comp
      continuous_unit_section.continuousOn (fun t ht => ht)
  simpa only [norm_eq_sqrt_real_inner] using (hv.inner_bundle hv).sqrt

omit [IsManifold I 1 M]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)] in
/-- The unrestricted and within derivatives give the same speed almost everywhere on an interval. -/
theorem norm_mfderiv_ae_eq_within (σ : ℝ → M) (a b : ℝ) :
    (fun t => ‖mfderiv 𝓘(ℝ, ℝ) I σ t 1‖) =ᵐ[volume.restrict (Icc a b)]
      (fun t => ‖mfderivWithin 𝓘(ℝ, ℝ) I σ (Icc a b) t 1‖) := by
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [mfderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

/-- The real speed of a C1 curve is integrable on its parameter interval. -/
theorem integrableOn_norm_mfderiv {σ : ℝ → M} {a b : ℝ}
    (hab : a ≤ b) (hσ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 σ (Icc a b)) :
    IntegrableOn (fun t => ‖mfderiv 𝓘(ℝ, ℝ) I σ t 1‖) (Icc a b) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  exact (continuousOn_norm_mfderivWithin hab hσ).integrableOn_Icc.congr
    (norm_mfderiv_ae_eq_within σ a b).symm

/-- Mathlib's extended path length is the nonnegative real interval integral of speed. -/
theorem pathELength_eq_ofReal_integral {σ : ℝ → M} {a b : ℝ}
    (hab : a ≤ b) (hσ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 σ (Icc a b)) :
    pathELength I σ a b = ENNReal.ofReal (∫ t in a..b, ‖mfderiv 𝓘(ℝ, ℝ) I σ t 1‖) := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_norm_mfderiv hab hσ)
      (Filter.Eventually.of_forall (fun _ => norm_nonneg _)),
    pathELength_eq_lintegral_mfderiv_Icc]
  simp only [ofReal_norm]

/-- Every C1 competitor bounds the real Riemannian distance by its speed integral. -/
theorem riemannianEDist_toReal_le_integral {σ : ℝ → M} {a b : ℝ}
    (hab : a ≤ b) (hσ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 σ (Icc a b)) :
    (riemannianEDist I (σ a) (σ b)).toReal ≤
      ∫ t in a..b, ‖mfderiv 𝓘(ℝ, ℝ) I σ t 1‖ := by
  have h := riemannianEDist_le_pathELength hσ rfl rfl hab
  rw [pathELength_eq_ofReal_integral hab hσ] at h
  have hn : 0 ≤ ∫ t in a..b, ‖mfderiv 𝓘(ℝ, ℝ) I σ t 1‖ :=
    intervalIntegral.integral_nonneg hab (fun _ _ => norm_nonneg _)
  simpa only [ENNReal.toReal_ofReal hn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h

omit [IsManifold I 1 M]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)] in
/-- A unit-speed curve has extended length equal to the length of the parameter interval. -/
theorem pathELength_unit_speed {γ : ℝ → M} {a b : ℝ}
    (hspeed : ∀ t ∈ Icc a b, ‖mfderiv 𝓘(ℝ, ℝ) I γ t 1‖ = 1) :
    pathELength I γ a b = ENNReal.ofReal (b - a) := by
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  calc
    (∫⁻ t in Icc a b, ‖mfderiv 𝓘(ℝ, ℝ) I γ t 1‖ₑ) = ∫⁻ _t in Icc a b, (1 : ℝ≥0∞) := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro t ht
      change ‖mfderiv 𝓘(ℝ, ℝ) I γ t 1‖ₑ = 1
      rw [← ofReal_norm, hspeed t ht, ENNReal.ofReal_one]
    _ = ENNReal.ofReal (b - a) := by simp [Real.volume_Icc]

/-- Endpoint minimality of a unit-speed curve implies minimality of every initial arc. -/
theorem initial_arc_minimizes {γ : ℝ → M} {L : ℝ}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ)
    (hspeed : ∀ t ∈ Icc 0 L, ‖mfderiv 𝓘(ℝ, ℝ) I γ t 1‖ = 1)
    (hminimal : ENNReal.ofReal L ≤ riemannianEDist I (γ 0) (γ L)) :
    ∀ t ∈ Icc 0 L, ∀ (σ : ℝ → M) (a b : ℝ), a ≤ b →
      ContMDiffOn 𝓘(ℝ, ℝ) I 1 σ (Icc a b) → σ a = γ 0 → σ b = γ t →
      t ≤ ∫ u in a..b, ‖mfderiv 𝓘(ℝ, ℝ) I σ u 1‖ := by
  intro t ht σ a b hab hσ hσa hσb
  have hrest : riemannianEDist I (γ t) (γ L) ≤ ENNReal.ofReal (L - t) := by
    calc
      riemannianEDist I (γ t) (γ L) ≤ pathELength I γ t L :=
        riemannianEDist_le_pathELength hγ.contMDiffOn rfl rfl ht.2
      _ = ENNReal.ofReal (L - t) :=
        pathELength_unit_speed (fun u hu => hspeed u ⟨ht.1.trans hu.1, hu.2⟩)
  have hstart : ENNReal.ofReal t ≤ riemannianEDist I (γ 0) (γ t) := by
    apply ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top
      (a := ENNReal.ofReal (L - t))
    calc
      ENNReal.ofReal t + ENNReal.ofReal (L - t) = ENNReal.ofReal L := by
        rw [← ENNReal.ofReal_add ht.1 (sub_nonneg.mpr ht.2)]
        congr 1
        ring
      _ ≤ riemannianEDist I (γ 0) (γ L) := hminimal
      _ ≤ riemannianEDist I (γ 0) (γ t) + riemannianEDist I (γ t) (γ L) :=
        riemannianEDist_triangle
      _ ≤ riemannianEDist I (γ 0) (γ t) + ENNReal.ofReal (L - t) := add_le_add le_rfl hrest
  have hcomp := riemannianEDist_le_pathELength hσ hσa hσb hab
  rw [pathELength_eq_ofReal_integral hab hσ] at hcomp
  exact (ENNReal.ofReal_le_ofReal_iff
    (intervalIntegral.integral_nonneg hab (fun _ _ => norm_nonneg _))).mp (hstart.trans hcomp)

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
