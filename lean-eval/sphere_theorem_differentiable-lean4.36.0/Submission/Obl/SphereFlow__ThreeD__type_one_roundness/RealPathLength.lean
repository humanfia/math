import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.PathClosing

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
open Set Bundle Manifold MeasureTheory
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The real value of path length is the integral of the norm of the within derivative. -/
theorem pathLength_eq_integral_norm_within
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 γ (Icc a b)) :
    (pathELength I γ a b).toReal = ∫ t in a..b,
      ‖mfderivWithin (modelWithCornersSelf ℝ ℝ) I γ (Icc a b) t 1‖ := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  rw [pathELength_eq_lintegral_mfderivWithin_Icc, intervalIntegral.integral_of_le hab.le,
    ← integral_Icc_eq_integral_Ioc]
  symm
  simpa only [ofReal_norm] using integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (fun t => norm_nonneg (mfderivWithin
      (modelWithCornersSelf ℝ ℝ) I γ (Icc a b) t 1)))
    ((continuousOn_curve_speed hab hγ).integrableOn_Icc.aestronglyMeasurable)

/-- Match Mathlib's path length with the real integral used in the frozen geodesic
statements, even for curves assumed smooth only on the closed interval. -/
theorem pathLength_eq_integral_sqrt
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : Continuous (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 γ (Icc a b)) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    (pathELength I γ a b).toReal = ∫ t in a..b,
      Real.sqrt (g.inner (γ t) (mfderiv (modelWithCornersSelf ℝ ℝ) I γ t 1)
        (mfderiv (modelWithCornersSelf ℝ ℝ) I γ t 1)) := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  rw [pathLength_eq_integral_norm_within hab hγ]
  simp only [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  rw [mfderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  change ‖mfderiv (modelWithCornersSelf ℝ ℝ) I γ t 1‖ =
    Real.sqrt (inner ℝ (mfderiv (modelWithCornersSelf ℝ ℝ) I γ t 1)
      (mfderiv (modelWithCornersSelf ℝ ℝ) I γ t 1))
  simp only [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_norm]

/-- Distance supplies the lower bound by the real length of every `C¹` competitor. -/
theorem riemannianDist_le_integral_sqrt
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : Continuous (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 γ (Icc a b)) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    (riemannianEDist I (γ a) (γ b)).toReal ≤ ∫ t in a..b,
      Real.sqrt (g.inner (γ t) (mfderiv (modelWithCornersSelf ℝ ℝ) I γ t 1)
        (mfderiv (modelWithCornersSelf ℝ ℝ) I γ t 1)) := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  rw [← pathLength_eq_integral_sqrt g hg hab hγ]
  exact ENNReal.toReal_mono (pathELength_ne_top_of_contMDiffOn hab hγ)
    (riemannianEDist_le_pathELength hγ rfl rfl hab)


/-- A smooth unit-speed curve realizing the distance has exactly the initial-segment
minimality required by the frozen minimizing-curve statement. -/
theorem unit_speed_curve_minimal
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : Continuous (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    {γ : ℝ → M} {L : ℝ} (hL : 0 ≤ L)
    (hγ : ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 γ)
    (hspeed : ∀ t ∈ Icc 0 L, g.inner (γ t)
      (mfderiv (modelWithCornersSelf ℝ ℝ) I γ t 1)
      (mfderiv (modelWithCornersSelf ℝ ℝ) I γ t 1) = 1) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    pathELength I γ 0 L = riemannianEDist I (γ 0) (γ L) →
    ∀ t ∈ Icc 0 L, ∀ (σ : ℝ → M) (a b : ℝ), a ≤ b →
      ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 σ (Icc a b) →
      σ a = γ 0 → σ b = γ t →
      t ≤ ∫ u in a..b, Real.sqrt (g.inner (σ u)
        (mfderiv (modelWithCornersSelf ℝ ℝ) I σ u 1)
        (mfderiv (modelWithCornersSelf ℝ ℝ) I σ u 1)) := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  intro hmin t ht σ a b hab hσ hσa hσb
  have hinit := initial_length_eq_distance_of_minimizing ht hγ.contMDiffOn
    (pathELength_ne_top_of_contMDiffOn hL hγ.contMDiffOn) hmin
  have hlen : (pathELength I γ 0 t).toReal = t := by
    rw [pathLength_eq_integral_sqrt g hg ht.1 hγ.contMDiffOn]
    calc
      _ = ∫ u in (0 : ℝ)..t, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        have hu' : u ∈ Icc (0 : ℝ) t := by simpa only [uIcc_of_le ht.1] using hu
        dsimp only
        rw [hspeed u ⟨hu'.1, hu'.2.trans ht.2⟩, Real.sqrt_one]
      _ = t := by simp
  have hcomp := riemannianDist_le_integral_sqrt g hg hab hσ
  rw [hσa, hσb, ← hinit, hlen] at hcomp
  exact hcomp

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
