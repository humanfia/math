import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.RealPathLength

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
open Set Bundle Manifold MeasureTheory
open scoped Manifold ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Every subinterval of a finite distance-realizing curve realizes its distance. -/
theorem segment_length_eq_distance_of_minimizing
    [RiemannianBundle (TangentSpace I : M → Type _)]
    {γ : ℝ → M} {a b s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (hγ : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 γ (Icc a b))
    (hfinite : pathELength I γ a b ≠ ⊤)
    (hmin : pathELength I γ a b = riemannianEDist I (γ a) (γ b)) :
    pathELength I γ s t = riemannianEDist I (γ s) (γ t) := by
  have hleft := initial_length_eq_distance_of_minimizing ⟨has, hst.trans htb⟩
    hγ hfinite hmin
  have hwhole := initial_length_eq_distance_of_minimizing ⟨has.trans hst, htb⟩
    hγ hfinite hmin
  refine le_antisymm ?_
    (riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc has htb)) rfl rfl hst)
  apply ENNReal.le_of_add_le_add_left
    (ne_top_of_le_ne_top hfinite (pathELength_mono le_rfl (hst.trans htb)))
  calc
    pathELength I γ a s + pathELength I γ s t = pathELength I γ a t :=
      pathELength_add has hst
    _ = riemannianEDist I (γ a) (γ t) := hwhole
    _ ≤ riemannianEDist I (γ a) (γ s) + riemannianEDist I (γ s) (γ t) :=
      riemannianEDist_triangle
    _ = pathELength I γ a s + riemannianEDist I (γ s) (γ t) := by rw [hleft]

/-- The length of a unit-speed curve on a subinterval is its parameter length. -/
theorem pathELength_eq_of_unit_speed
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : Continuous (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 γ (Icc a b))
    (hspeed : ∀ t ∈ Icc a b, g.inner (γ t)
      (mfderiv (modelWithCornersSelf ℝ ℝ) I γ t 1)
      (mfderiv (modelWithCornersSelf ℝ ℝ) I γ t 1) = 1) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    pathELength I γ a b = ENNReal.ofReal (b - a) := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  have hfin := pathELength_ne_top_of_contMDiffOn hab hγ
  rw [← ENNReal.ofReal_toReal hfin, pathLength_eq_integral_sqrt g hg hab hγ]
  congr 1
  calc
    _ = ∫ t in a..b, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc a b := by simpa only [uIcc_of_le hab] using ht
      dsimp only
      rw [hspeed t ht', Real.sqrt_one]
    _ = b - a := by simp

/-- The global competitor inequality of the Myers statement forces a smooth
unit-speed curve to be a unit-speed metric segment on every subinterval. -/
theorem metric_segment_of_unit_speed_minimal
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : Continuous (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    {γ : ℝ → M} {L : ℝ} (hL : 0 ≤ L)
    (hγ : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 γ (Icc 0 L))
    (hspeed : ∀ t ∈ Icc 0 L, g.inner (γ t)
      (mfderiv (modelWithCornersSelf ℝ ℝ) I γ t 1)
      (mfderiv (modelWithCornersSelf ℝ ℝ) I γ t 1) = 1)
    (hmin : ∀ (σ : ℝ → M) (a b : ℝ), a ≤ b →
      ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 σ (Icc a b) →
      σ a = γ 0 → σ b = γ L →
      L ≤ ∫ u in a..b, Real.sqrt (g.inner (σ u)
        (mfderiv (modelWithCornersSelf ℝ ℝ) I σ u 1)
        (mfderiv (modelWithCornersSelf ℝ ℝ) I σ u 1))) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    ∀ s ∈ Icc (0 : ℝ) L, ∀ t ∈ Icc (0 : ℝ) L,
      riemannianEDist I (γ s) (γ t) = ENNReal.ofReal |s - t| := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  have hlen : pathELength I γ 0 L = ENNReal.ofReal L := by
    simpa only [sub_zero] using pathELength_eq_of_unit_speed g hg hL hγ hspeed
  have hrealize : pathELength I γ 0 L = riemannianEDist I (γ 0) (γ L) := by
    apply le_antisymm ?_ (riemannianEDist_le_pathELength hγ rfl rfl hL)
    rw [hlen]
    apply le_of_not_gt
    intro hlt
    obtain ⟨σ, hσ0, hσ1, hσ, hshort⟩ := exists_lt_of_riemannianEDist_lt hlt
    have hbound := hmin σ 0 1 zero_le_one hσ hσ0 hσ1
    rw [← pathLength_eq_integral_sqrt g hg zero_le_one hσ] at hbound
    have hh := (ENNReal.toReal_lt_toReal
      (pathELength_ne_top_of_contMDiffOn zero_le_one hσ) (by simp)).mpr hshort
    rw [ENNReal.toReal_ofReal hL] at hh
    exact (not_lt_of_ge hbound) hh
  have hordered : ∀ s ∈ Icc (0 : ℝ) L, ∀ t ∈ Icc (0 : ℝ) L, s ≤ t →
      riemannianEDist I (γ s) (γ t) = ENNReal.ofReal (t - s) := by
    intro s hs t ht hst
    rw [← segment_length_eq_distance_of_minimizing hs.1 hst ht.2 hγ
      (pathELength_ne_top_of_contMDiffOn hL hγ) hrealize]
    exact pathELength_eq_of_unit_speed g hg hst
      (hγ.mono (Icc_subset_Icc hs.1 ht.2))
      (fun u hu => hspeed u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩)
  intro s hs t ht
  rcases le_total s t with hst | hts
  · rw [hordered s hs t ht hst, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
  · rw [riemannianEDist_comm, hordered t ht s hs hts, abs_of_nonneg (sub_nonneg.mpr hts)]

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
