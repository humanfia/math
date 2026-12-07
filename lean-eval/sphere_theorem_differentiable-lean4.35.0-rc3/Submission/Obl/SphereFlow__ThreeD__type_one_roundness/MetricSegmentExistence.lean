import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.CompactMetricSegments
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.PathGradient

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
open Set Bundle Manifold
open scoped Manifold Topology NNReal ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A C¹ path admits an arclength reparameterization with Lipschitz constant its
length. The parameter choices on constant pieces do not affect the resulting path. -/
theorem exists_lipschitz_reparam_of_contMDiffOn
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    [MetricSpace M] [IsRiemannianManifold I M]
    {c : ℝ → M} (hc : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 c (Icc 0 1)) :
    ∃ g : ℝ → M, g 0 = c 0 ∧ g 1 = c 1 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        dist (g s) (g t) ≤ (pathELength I c 0 1).toReal * |s - t| := by
  let ℓ : ℝ → ℝ := fun t => (pathELength I c 0 t).toReal
  apply exists_lipschitz_reparam_of_length_function c ℓ
    (continuousOn_pathLength_initial zero_lt_one hc)
    (monotoneOn_pathLength_initial zero_le_one hc) (by simp [ℓ])
  intro s hs t ht hst
  have hfin := pathELength_ne_top_of_contMDiffOn zero_le_one hc
  have hfin₀s : pathELength I c 0 s ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (pathELength_mono le_rfl hs.2)
  have hfinst : pathELength I c s t ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (pathELength_mono hs.1 ht.2)
  have hadd := congrArg ENNReal.toReal (pathELength_add (I := I) (γ := c) hs.1 hst)
  rw [ENNReal.toReal_add hfin₀s hfinst] at hadd
  have hd := ENNReal.toReal_mono hfinst
    (riemannianEDist_le_pathELength (hc.mono (Icc_subset_Icc hs.1 ht.2)) rfl rfl hst)
  rw [← IsRiemannianManifold.out (I := I), ← dist_edist] at hd
  dsimp only [ℓ]
  linarith

/-- The Riemannian distance on a compact connected manifold is realized by a
unit-speed metric segment. This is a metric statement; its smoothness follows
separately from local variational regularity. -/
theorem exists_unit_metric_segment [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : Continuous (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (x y : M) (hxy : x ≠ y) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    ∃ (L : ℝ) (c : ℝ → M), 0 < L ∧ L = (riemannianEDist I x y).toReal ∧
      c 0 = x ∧ c L = y ∧
      ∀ s ∈ Icc (0 : ℝ) L, ∀ t ∈ Icc (0 : ℝ) L,
        riemannianEDist I (c s) (c t) = ENNReal.ofReal |s - t| := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  letI : EMetricSpace M := .ofRiemannianMetric I M
  letI : MetricSpace M := EMetricSpace.toMetricSpace edist_ne_top_of_preconnected
  letI : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  have happrox : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ → M, c 0 = x ∧ c 1 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        dist (c s) (c t) ≤ (dist x y + ε) * |s - t| := by
    intro ε hε
    have hr : riemannianEDist I x y < ENNReal.ofReal (dist x y + ε) := by
      rw [← IsRiemannianManifold.out (I := I), edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    obtain ⟨c, hc0, hc1, hc, hlen⟩ := exists_lt_of_riemannianEDist_lt hr
    obtain ⟨d, hd0, hd1, hd⟩ := exists_lipschitz_reparam_of_contMDiffOn hc
    have hlen' : (pathELength I c 0 1).toReal < dist x y + ε := by
      have h := (ENNReal.toReal_lt_toReal
        (pathELength_ne_top_of_contMDiffOn zero_le_one hc) (by simp)).mpr hlen
      simpa only [ENNReal.toReal_ofReal (show 0 ≤ dist x y + ε by positivity)] using h
    refine ⟨d, hd0.trans hc0, hd1.trans hc1, ?_⟩
    intro s hs t ht
    exact (hd s hs t ht).trans (mul_le_mul_of_nonneg_right hlen'.le (abs_nonneg _))
  obtain ⟨c, hc0, hc1, hc⟩ := exists_metric_segment_of_approximate_lipschitz x y happrox
  have hD : 0 < dist x y := dist_pos.mpr hxy
  refine ⟨dist x y, fun t => c (t / dist x y), hD, rfl, ?_, ?_, ?_⟩
  · simpa only [zero_div] using hc0
  · simpa only [div_self hD.ne'] using hc1
  · intro s hs t ht
    have hs' : s / dist x y ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1 hD.le, (div_le_one hD).mpr hs.2⟩
    have ht' : t / dist x y ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 hD.le, (div_le_one hD).mpr ht.2⟩
    rw [← IsRiemannianManifold.out (I := I), edist_dist, hc _ hs' _ ht']
    congr 1
    rw [← sub_div, abs_div, abs_of_pos hD]
    exact mul_div_cancel₀ _ hD.ne'

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
