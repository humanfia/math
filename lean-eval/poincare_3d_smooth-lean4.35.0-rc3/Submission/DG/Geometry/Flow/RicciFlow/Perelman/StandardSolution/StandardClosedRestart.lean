-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/GluedSpatialJets.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/ClosedGluing.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/StandardClosedRestart.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.ContinuousOn
import Submission.DG.Geometry.Flow.RicciFlow.Extension.Limit.Smooth
import Submission.DG.Geometry.Operator.Hessian.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.ClosedRegularity
import Submission.DG.Geometry.Metric.Coordinates.ChartGram
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialExistence

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/GluedSpatialJets.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem gluedFamily_spatial_gram_jets
    (G H : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (T τ : ℝ) (hT : 0 < T) (hτ : 0 < τ)
    (hzero : H 0 = G T)
    (hG : ∀ (r : ℕ) (x₀ : E) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun p : ℝ × E =>
          iteratedFDeriv ℝ r (chartGramOnE (G p.1) x₀ i j) p.2)
        (Icc 0 T ×ˢ interior (extChartAt 𝓘(ℝ, E) x₀).target))
    (hH : ∀ (r : ℕ) (x₀ : E) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun p : ℝ × E =>
          iteratedFDeriv ℝ r (chartGramOnE (H p.1) x₀ i j) p.2)
        (Icc 0 τ ×ˢ interior (extChartAt 𝓘(ℝ, E) x₀).target)) :
    ∀ (r : ℕ) (x₀ : E) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun p : ℝ × E =>
          iteratedFDeriv ℝ r
            (chartGramOnE (gluedFamily G H T p.1) x₀ i j) p.2)
        (Icc 0 (T + τ) ×ˢ
          interior (extChartAt 𝓘(ℝ, E) x₀).target) := by
  intro r x₀ i j
  have htarget :
      interior (extChartAt 𝓘(ℝ, E) x₀).target = (univ : Set E) := by
    simp only [extChartAt_model_space_eq_id,
      PartialEquiv.refl_target, interior_univ]
  rw [htarget]
  have hGc := hG r x₀ i j
  have hHc := hH r x₀ i j
  rw [htarget] at hGc hHc
  let f : ℝ × E → E [×r]→L[ℝ] ℝ := fun p =>
    iteratedFDeriv ℝ r
      (chartGramOnE (gluedFamily G H T p.1) x₀ i j) p.2
  change ContinuousOn f (Icc 0 (T + τ) ×ˢ (univ : Set E))
  have hleftSlice (t : ℝ) (ht : t ∈ Icc 0 T) :
      gluedFamily G H T t = G t := by
    rcases lt_or_eq_of_le ht.2 with hlt | heq
    · exact gluedFamily_of_lt G H T hlt
    · rw [heq, gluedFamily_at_endpoint, hzero]
  have hleft : ContinuousOn f (Icc 0 T ×ˢ (univ : Set E)) := by
    apply hGc.congr
    intro p hp
    dsimp only [f]
    rw [hleftSlice p.1 hp.1]
  have hshift : Continuous (fun p : ℝ × E => (p.1 - T, p.2)) :=
    (continuous_fst.sub continuous_const).prodMk continuous_snd
  have hmaps :
      MapsTo (fun p : ℝ × E => (p.1 - T, p.2))
        (Icc T (T + τ) ×ˢ (univ : Set E))
        (Icc 0 τ ×ˢ (univ : Set E)) := by
    intro p hp
    refine ⟨⟨sub_nonneg.mpr hp.1.1, ?_⟩, mem_univ _⟩
    linarith [hp.1.2]
  have hrightTranslated := hHc.comp hshift.continuousOn hmaps
  have hright :
      ContinuousOn f (Icc T (T + τ) ×ˢ (univ : Set E)) := by
    apply hrightTranslated.congr
    intro p hp
    change
      iteratedFDeriv ℝ r
          (chartGramOnE (gluedFamily G H T p.1) x₀ i j) p.2 =
        iteratedFDeriv ℝ r
          (chartGramOnE (H (p.1 - T)) x₀ i j) p.2
    rw [gluedFamily_of_ge G H T hp.1.1]
  have hunion := hleft.union_of_isClosed hright
    (isClosed_Icc.prod isClosed_univ)
    (isClosed_Icc.prod isClosed_univ)
  rw [← union_prod,
    Icc_union_Icc_eq_Icc hT.le
      (le_add_of_nonneg_right hτ.le)] at hunion
  exact hunion

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/GluedSpatialJets.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/ClosedGluing.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Bundle Manifold Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem gluedFamily_closed_regularity
    (G H : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (T τ : ℝ) (hT : 0 < T) (hτ : 0 < τ)
    (hzero : H 0 = G T)
    (hGjets :
      ∀ (r : ℕ) (x₀ : E) (i j : Fin (Module.finrank ℝ E)),
        ContinuousOn
          (fun p : ℝ × E =>
            iteratedFDeriv ℝ r (chartGramOnE (G p.1) x₀ i j) p.2)
          (Icc 0 T ×ˢ interior (extChartAt 𝓘(ℝ, E) x₀).target))
    (hHjets :
      ∀ (r : ℕ) (x₀ : E) (i j : Fin (Module.finrank ℝ E)),
        ContinuousOn
          (fun p : ℝ × E =>
            iteratedFDeriv ℝ r (chartGramOnE (H p.1) x₀ i j) p.2)
          (Icc 0 τ ×ˢ interior (extChartAt 𝓘(ℝ, E) x₀).target))
    (hGright :
      ∀ t ∈ Ico 0 T, ∀ (x : E) (v w : TangentSpace 𝓘(ℝ, E) x),
        HasDerivWithinAt (fun s => (G s).inner x v w)
          (-2 * ricciTensor (G t) x v w) (Ici 0) t)
    (hGend :
      ∀ (x : E) (v w : TangentSpace 𝓘(ℝ, E) x),
        HasDerivWithinAt (fun s => (G s).inner x v w)
          (-2 * ricciTensor (G T) x v w) (Icc 0 T) T)
    (hHinterior :
      ∀ t ∈ Ioo 0 τ, ∀ (x : E) (v w : TangentSpace 𝓘(ℝ, E) x),
        HasDerivAt (fun s => (H s).inner x v w)
          (-2 * ricciTensor (H t) x v w) t) :
    let Q := gluedFamily G H T
    (∀ (r : ℕ) (x₀ : E) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun p : ℝ × E =>
          iteratedFDeriv ℝ r (chartGramOnE (Q p.1) x₀ i j) p.2)
        (Icc 0 (T + τ) ×ˢ
          interior (extChartAt 𝓘(ℝ, E) x₀).target)) ∧
    (∀ (x₀ : E) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × E => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (Q p.1) x₀ p.2 i j)
        (Icc 0 (T + τ) ×ˢ
          (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet)) ∧
    (∀ t ∈ Icc 0 (T + τ),
      ∀ (x : E) (v w : TangentSpace 𝓘(ℝ, E) x),
        HasDerivWithinAt (fun s => (Q s).inner x v w)
          (-2 * ricciTensor (Q t) x v w) (Icc 0 (T + τ)) t) ∧
    ∀ t ∈ Ico 0 (T + τ),
      ∀ (x : E) (v w : TangentSpace 𝓘(ℝ, E) x),
        HasDerivWithinAt (fun s => (Q s).inner x v w)
          (-2 * ricciTensor (Q t) x v w) (Ici 0) t := by
  let Q := gluedFamily G H T
  have hHclosed :=
    (contMDiffOn_and_equation_Icc_of_spatial_jets
      H 0 τ hτ hHjets hHinterior).2
  have hHright :
      ∀ t ∈ Ico 0 τ,
        ∀ (x : E) (v w : TangentSpace 𝓘(ℝ, E) x),
          HasDerivWithinAt (fun s => (H s).inner x v w)
            (-2 * ricciTensor (H t) x v w) (Ici 0) t := by
    intro t ht x v w
    have hgerm : Icc (0 : ℝ) τ =ᶠ[𝓝 t] Ici 0 := by
      filter_upwards [Iio_mem_nhds ht.2] with s hs
      exact propext
        ⟨fun h => h.1, fun h => ⟨h, (show s < τ from hs).le⟩⟩
    exact (hasDerivWithinAt_congr_set hgerm).mp
      (hHclosed t (Ico_subset_Icc_self ht) x v w)
  have hleftSlice (s : ℝ) (hs : s ≤ T) : Q s = G s := by
    change gluedFamily G H T s = G s
    rcases lt_or_eq_of_le hs with hlt | heq
    · exact gluedFamily_of_lt G H T hlt
    · rw [heq, gluedFamily_at_endpoint, hzero]
  have hleftGerm : Icc (0 : ℝ) T =ᶠ[𝓝 T] Iic T := by
    filter_upwards [Ioi_mem_nhds hT] with s hs
    exact propext
      ⟨fun h => h.2, fun h => ⟨(show 0 < s from hs).le, h⟩⟩
  have hcross :
      ∀ (x : E) (v w : TangentSpace 𝓘(ℝ, E) x),
        HasDerivWithinAt (fun s => (Q s).inner x v w)
          (-2 * ricciTensor (Q T) x v w) (Iic T) T := by
    intro x v w
    have hleft :
        HasDerivWithinAt (fun s => (G s).inner x v w)
          (-2 * ricciTensor (G T) x v w) (Iic T) T :=
      (hasDerivWithinAt_congr_set hleftGerm).mp (hGend x v w)
    rw [hleftSlice T le_rfl]
    apply hleft.congr
    · intro s hs
      rw [hleftSlice s hs]
    · rw [hleftSlice T le_rfl]
  have hQright :
      ∀ t ∈ Ico 0 (T + τ),
        ∀ (x : E) (v w : TangentSpace 𝓘(ℝ, E) x),
          HasDerivWithinAt (fun s => (Q s).inner x v w)
            (-2 * ricciTensor (Q t) x v w) (Ici 0) t :=
    gluedFamily_pde (I := 𝓘(ℝ, E)) G H
      (α := 0) (omega := T) (ε := τ) (T := τ)
      hT hτ le_rfl hGright hHright hcross
  have hQinterior :
      ∀ t ∈ Ioo 0 (T + τ),
        ∀ (x : E) (v w : TangentSpace 𝓘(ℝ, E) x),
          HasDerivAt (fun s => (Q s).inner x v w)
            (-2 * ricciTensor (Q t) x v w) t := by
    intro t ht x v w
    exact (hQright t ⟨ht.1.le, ht.2⟩ x v w).hasDerivAt
      (Ici_mem_nhds ht.1)
  have hQjets := gluedFamily_spatial_gram_jets
    G H T τ hT hτ hzero hGjets hHjets
  obtain ⟨hQgram, hQclosed⟩ :=
    contMDiffOn_and_equation_Icc_of_spatial_jets
      Q 0 (T + τ) (add_pos hT hτ) hQjets hQinterior
  exact ⟨hQjets, hQgram, hQclosed, hQright⟩

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/ClosedGluing.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/StandardClosedRestart.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem PartialStandardSolution.exists_strict_extension_of_closed_restart
    (S : PartialStandardSolution)
    (T τ : ℝ) (hT : 0 < T) (hτ : 0 < τ)
    (hlifetime : S.lifetime = ENNReal.ofReal T)
    (G H : ℝ → SmoothRiemannianMetric (𝓡 3) E3)
    (hagree : ∀ t ∈ Ico 0 T, G t = S.metric t)
    (hGinitial : G 0 = DifferentialGeometry.PDE.RicciFlow.StandardCap.metric)
    (hGcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (G t))
    (hGjets :
      ∀ (r : ℕ) (x₀ : E3) (i j : Fin (Module.finrank ℝ E3)),
        ContinuousOn
          (fun p : ℝ × E3 =>
            iteratedFDeriv ℝ r (chartGramOnE (G p.1) x₀ i j) p.2)
          (Icc 0 T ×ˢ interior (extChartAt (𝓡 3) x₀).target))
    (hGright :
      ∀ t ∈ Ico 0 T, ∀ (x : E3) (v w : TangentSpace (𝓡 3) x),
        HasDerivWithinAt (fun s => (G s).inner x v w)
          (-2 * ricciTensor (G t) x v w) (Ici 0) t)
    (hGend :
      ∀ (x : E3) (v w : TangentSpace (𝓡 3) x),
        HasDerivWithinAt (fun s => (G s).inner x v w)
          (-2 * ricciTensor (G T) x v w) (Icc 0 T) T)
    (hHzero : H 0 = G T)
    (hHcomplete : ∀ t ∈ Icc 0 τ, RiemannianMetricComplete (H t))
    (hHjets :
      ∀ (r : ℕ) (x₀ : E3) (i j : Fin (Module.finrank ℝ E3)),
        ContinuousOn
          (fun p : ℝ × E3 =>
            iteratedFDeriv ℝ r (chartGramOnE (H p.1) x₀ i j) p.2)
          (Icc 0 τ ×ˢ interior (extChartAt (𝓡 3) x₀).target))
    (hHinterior :
      ∀ t ∈ Ioo 0 τ, ∀ (x : E3) (v w : TangentSpace (𝓡 3) x),
        HasDerivAt (fun s => (H s).inner x v w)
          (-2 * ricciTensor (H t) x v w) t)
    (KG KH : ℝ)
    (hKG :
      ∀ t ∈ Ico 0 T, ∀ x : E3,
        Real.sqrt (normSq0S (S.metric t) x 4
          (metricRm04 (S.metric t) x)) ≤ KG)
    (hKH :
      ∀ t ∈ Icc 0 τ, ∀ x : E3,
        Real.sqrt (normSq0S (H t) x 4
          (metricRm04 (H t) x)) ≤ KH) :
    ∃ Q : PartialStandardSolution,
      Q.lifetime = ENNReal.ofReal (T + τ) ∧
      Q.metric = gluedFamily G H T ∧
      S.IsExtendedBy Q ∧
      S.lifetime < Q.lifetime ∧
      (∀ t ∈ Icc 0 (T + τ),
        RiemannianMetricComplete (Q.metric t)) ∧
      ∀ t ∈ Icc 0 (T + τ), ∀ x : E3,
        Real.sqrt (normSq0S (Q.metric t) x 4
          (metricRm04 (Q.metric t) x)) ≤ max 0 (max KG KH) := by
  let F := gluedFamily G H T
  have hsum : 0 < T + τ := add_pos hT hτ
  have hregular := gluedFamily_closed_regularity
    G H T τ hT hτ hHzero hGjets hHjets hGright hGend hHinterior
  have hCartesian := cartesian_contDiffOn_of_chartGram
    F (Icc 0 (T + τ)) hregular.2.1
  have hleftSlice (t : ℝ) (ht : t < T) : F t = G t :=
    gluedFamily_of_lt G H T ht
  have hrightSlice (t : ℝ) (ht : T ≤ t) : F t = H (t - T) :=
    gluedFamily_of_ge G H T ht
  have hFzero : F 0 = DifferentialGeometry.PDE.RicciFlow.StandardCap.metric :=
    (hleftSlice 0 hT).trans hGinitial
  have hFcomplete :
      ∀ t ∈ Icc 0 (T + τ), RiemannianMetricComplete (F t) := by
    intro t ht
    by_cases hlt : t < T
    · rw [hleftSlice t hlt]
      exact hGcomplete t ⟨ht.1, hlt.le⟩
    · have hge : T ≤ t := le_of_not_gt hlt
      rw [hrightSlice t hge]
      exact hHcomplete (t - T)
        ⟨sub_nonneg.mpr hge, by linarith [ht.2]⟩
  let K : ℝ := max 0 (max KG KH)
  have hK : 0 ≤ K := le_max_left _ _
  have hKGK : KG ≤ K :=
    (le_max_left KG KH).trans (le_max_right 0 (max KG KH))
  have hKHK : KH ≤ K :=
    (le_max_right KG KH).trans (le_max_right 0 (max KG KH))
  have hFcurvature :
      ∀ t ∈ Icc 0 (T + τ), ∀ x : E3,
        Real.sqrt (normSq0S (F t) x 4
          (metricRm04 (F t) x)) ≤ K := by
    intro t ht x
    by_cases hlt : t < T
    · rw [hleftSlice t hlt, hagree t ⟨ht.1, hlt⟩]
      exact (hKG t ⟨ht.1, hlt⟩ x).trans hKGK
    · have hge : T ≤ t := le_of_not_gt hlt
      rw [hrightSlice t hge]
      exact (hKH (t - T)
        ⟨sub_nonneg.mpr hge, by linarith [ht.2]⟩ x).trans hKHK
  have hdomain :
      (lifetimeInterval (ENNReal.ofReal (T + τ))
        (ENNReal.ofReal_pos.mpr hsum)).carrier = Ico 0 (T + τ) := by
    rw [lifetimeInterval_ofReal (T + τ) hsum]
    rfl
  let Q : PartialStandardSolution :=
    { lifetime := ENNReal.ofReal (T + τ)
      lifetime_pos := ENNReal.ofReal_pos.mpr hsum
      metric := F
      smooth := by
        rw [hdomain]
        exact hCartesian.mono (prod_mono Ico_subset_Icc_self subset_rfl)
      equation := by
        rw [hdomain]
        exact hregular.2.2.2
      initial := hFzero
      complete := by
        rw [hdomain]
        exact fun t ht => hFcomplete t (Ico_subset_Icc_self ht)
      curvature_bound := by
        intro θ _ hθlifetime
        have hθ : θ < T + τ :=
          (ENNReal.ofReal_lt_ofReal_iff hsum).mp hθlifetime
        exact ⟨K, hK, fun t ht x =>
          hFcurvature t ⟨ht.1, ht.2.trans hθ.le⟩ x⟩ }
  have hstrict : S.lifetime < Q.lifetime := by
    change S.lifetime < ENNReal.ofReal (T + τ)
    rw [hlifetime]
    exact (ENNReal.ofReal_lt_ofReal_iff hsum).mpr (by linarith)
  have hextends : S.IsExtendedBy Q := by
    refine ⟨hstrict.le, ?_⟩
    intro t ht
    have htdomain :=
      (mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos t).mp ht
    rw [hlifetime] at htdomain
    have htT : t < T :=
      (ENNReal.ofReal_lt_ofReal_iff hT).mp htdomain.2
    change F t = S.metric t
    exact (hleftSlice t htT).trans (hagree t ⟨htdomain.1, htT⟩)
  exact ⟨Q, rfl, rfl, hextends, hstrict, hFcomplete, hFcurvature⟩

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/StandardClosedRestart.lean ======
