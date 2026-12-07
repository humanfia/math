-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/ExponentialNeighborhood.lean, DifferentialGeometry/Geometry/Metric/ShortGeodesic.lean, DifferentialGeometry/Geometry/Metric/ShortGeodesicBounds.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.SmoothLog
import Submission.DG.Geometry.Metric.SmoothTangentScaling
import Submission.DG.Geometry.Metric.CompactSourceDerivative
import Submission.DG.Geometry.Metric.NeighborhoodRetraction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/ExponentialNeighborhood.lean ======
section









noncomputable section

open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [T2Space (TangentBundle I M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]



theorem exists_smooth_exp_neighborhood (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm (I := I) (M := M) g) (p : M) :
    ∃ W : Set (TangentBundle I M), IsOpen W ∧ TotalSpace.mk' E p 0 ∈ W ∧
      ContMDiffOn I.tangent I ∞ (fun u : TangentBundle I M =>
        expMapIntrinsic (I := I) g hg u.proj u.2) W := by
  obtain ⟨Φ, ρ, T, t, hρ, hT, ht, htpos, hG, hinit, hode, htarget, _⟩ :=
    exists_chartExp_jointContDiffOn_infty (I := I) g p
  let c := extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)
  let R : E × E → E × E := fun z => (z.1, t⁻¹ • z.2)
  let G : E × E → E := fun z => (Φ (z, t)).1
  have hR : ContDiff ℝ ∞ R := contDiff_fst.prodMk (contDiff_const.smul contDiff_snd)
  let W := c.source ∩ (fun u => R (c u)) ⁻¹' Metric.ball (extChartAt I p p, 0) ρ
  have hc : ContMDiffOn I.tangent 𝓘(ℝ, E × E) ∞ c c.source := by
    simpa only [c, extChartAt_source] using
      (contMDiffOn_extChartAt (I := I.tangent)
        (x := (⟨p, (0 : E)⟩ : TangentBundle I M)) (n := ∞))
  have hRC := hR.contMDiff.comp_contMDiffOn hc
  have hW : IsOpen W := hRC.continuousOn.isOpen_inter_preimage
    (by simpa only [c, extChartAt_source] using
      (chartAt (ModelProd H E) (⟨p, (0 : E)⟩ : TangentBundle I M)).open_source)
    Metric.isOpen_ball
  have hpW : TotalSpace.mk' E p (0 : TangentSpace I p) ∈ W := by
    refine ⟨mem_extChartAt_source _, ?_⟩
    change R (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)
      (⟨p, (0 : E)⟩ : TangentBundle I M)) ∈ Metric.ball (extChartAt I p p, 0) ρ
    rw [TangentBundle.extChartAt_tangent_zero_apply_chartFiber (I := I) p (mem_chart_source H p),
      TangentBundle.chartFiberCoord_self_zero]
    simpa only [R, smul_zero] using Metric.mem_ball_self hρ
  have hRG : ContMDiffOn I.tangent 𝓘(ℝ, E) ∞ (fun u => G (R (c u))) W :=
    hG.contMDiffOn.comp (hRC.mono inter_subset_left) (fun _ hu => hu.2)
  have hfinal : ContMDiffOn I.tangent I ∞
      (fun u => (extChartAt I p).symm (G (R (c u)))) W := by
    apply (contMDiffOn_extChartAt_symm p).comp hRG
    intro u hu
    change G (R (c u)) ∈ (extChartAt I p).target
    exact interior_subset (htarget (R (c u)) hu.2 t (Ioo_subset_Icc_self ht)).1
  refine ⟨W, hW, hpW, hfinal.congr ?_⟩
  intro u hu
  have hubase : u.proj ∈ (chartAt H p).source :=
    (mem_chartAt_modelProd_zero_source_iff (I := I) p u).mp
      (by simpa only [c, extChartAt_source] using! hu.1)
  have hphase : (extChartAt I p u.proj,
      TangentBundle.chartFiberCoord (I := I) p (TotalSpace.mk' E u.proj (t⁻¹ • u.2))) = R (c u) := by
    rw [chartFiberCoord_fiberScale (I := I) p t⁻¹ hubase]
    dsimp only [R, c]
    rw [TangentBundle.extChartAt_tangent_zero_apply_chartFiber (I := I) p hubase]
  have hb := expMapIntrinsic_eq_chartFlow_proj_residual (I := I) g hg p 1 Φ ρ T t
    ⟨hρ, hT, ht, htpos, hG.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)),
      hinit, hode, htarget⟩ u.proj hubase u.2 (hphase.symm ▸ hu.2)
  simpa only [hphase, G] using hb



theorem exists_smooth_exp_zeroSection_neighborhood (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm (I := I) (M := M) g) :
    ∃ W : Set (TangentBundle I M), IsOpen W ∧ (∀ p, TotalSpace.mk' E p 0 ∈ W) ∧
      ContMDiffOn I.tangent I ∞ (fun u : TangentBundle I M =>
        expMapIntrinsic (I := I) g hg u.proj u.2) W := by
  choose W hW hp hs using exists_smooth_exp_neighborhood g hg
  refine ⟨⋃ p, W p, isOpen_iUnion hW, fun p => mem_iUnion.mpr ⟨p, hp p⟩, ?_⟩
  intro u hu
  obtain ⟨p, hup⟩ := mem_iUnion.mp hu
  exact ((hs p u hup).contMDiffAt ((hW p).mem_nhds hup)).contMDiffWithinAt

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/ExponentialNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/ShortGeodesic.lean ======
section




noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [T2Space (TangentBundle I M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]


theorem minimizingLog_self (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm (I := I) (M := M) g) (x : M) : minimizingLog g hg x x = 0 := by
  have h := (minimizingDiagLog_eventually_eq_branch g hg x).eq_of_nhds
  rw [standardDiagonalInverseBranch_inv, diagExpInv_center] at h
  exact congrArg (fun u : TangentBundle I M => (u.2 : E)) h



def shortGeodesic (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm (I := I) (M := M) g) (x y : M) : ℝ → M :=
  intrinsicGeodesic (I := I) g hg x (minimizingLog g hg x y)


theorem shortGeodesic_eq_exp (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm (I := I) (M := M) g) (x y : M) (t : ℝ) :
    shortGeodesic g hg x y t =
      expMapIntrinsic (I := I) g hg x (t • minimizingLog g hg x y) := by
  rw [expMapIntrinsic_def, intrinsicGeodesic_smul]
  rfl

theorem shortGeodesic_zero (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm (I := I) (M := M) g) (x y : M) :
    shortGeodesic g hg x y 0 = x := intrinsicGeodesic_zero (I := I) g hg x _

theorem shortGeodesic_one (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm (I := I) (M := M) g) {x y : M}
    (h : Manifold.riemannianEDist I x y ≠ ⊤) : shortGeodesic g hg x y 1 = y := by
  rw [shortGeodesic_eq_exp, one_smul]
  exact minimizingLog_exp g hg h

theorem shortGeodesic_self (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm (I := I) (M := M) g) (x : M) (t : ℝ) :
    shortGeodesic g hg x x t = x := by
  rw [shortGeodesic_eq_exp, minimizingLog_self, smul_zero, expMapIntrinsic_zero]



theorem shortGeodesic_speed (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm (I := I) (M := M) g) {x y : M}
    (h : Manifold.riemannianEDist I x y ≠ ⊤) (t : ℝ) :
    Real.sqrt (g.inner (shortGeodesic g hg x y t)
      (mfderiv 𝓘(ℝ, ℝ) I (shortGeodesic g hg x y) t 1)
      (mfderiv 𝓘(ℝ, ℝ) I (shortGeodesic g hg x y) t 1)) =
      (Manifold.riemannianEDist I x y).toReal := by
  rw [shortGeodesic, intrinsicGeodesic_speedSq_eq]
  exact minimizingLog_norm g hg h



theorem exists_smooth_shortGeodesic_neighborhood (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm (I := I) (M := M) g) :
    ∃ W : Set (ℝ × (M × M)), IsOpen W ∧ (∀ t x, (t, (x, x)) ∈ W) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) I ∞
        (fun p : ℝ × (M × M) => shortGeodesic g hg p.2.1 p.2.2 p.1) W := by
  obtain ⟨U, hU, hdiag, hlog⟩ := exists_smooth_minimizingDiagLog_neighborhood g hg
  obtain ⟨V, hV, hzero, hexp⟩ := exists_smooth_exp_zeroSection_neighborhood g hg
  let A : Set (ℝ × (M × M)) := Prod.snd ⁻¹' U
  have hA : IsOpen A := hU.preimage continuous_snd
  let S : ℝ × (M × M) → TangentBundle I M := fun p =>
    TotalSpace.mk' E p.2.1 (p.1 • minimizingLog g hg p.2.1 p.2.2)
  have hS : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) I.tangent ∞ S A :=
    contMDiff_tangent_scaling.comp_contMDiffOn
      (contMDiff_fst.contMDiffOn.prodMk
        (hlog.comp contMDiff_snd.contMDiffOn (fun _ hp => hp)))
  let W := A ∩ S ⁻¹' V
  have hW : IsOpen W := hS.continuousOn.isOpen_inter_preimage hA hV
  refine ⟨W, hW, ?_, ?_⟩
  · intro t x
    refine ⟨hdiag x, ?_⟩
    change TotalSpace.mk' E x (t • minimizingLog g hg x x) ∈ V
    rw [minimizingLog_self, smul_zero]
    exact hzero x
  · apply (hexp.comp (hS.mono inter_subset_left) (fun _ hp => hp.2)).congr
    intro p _
    exact shortGeodesic_eq_exp g hg p.2.1 p.2.2 p.1



theorem exists_uniform_smooth_shortGeodesic (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm (I := I) (M := M) g) :
    ∃ (ρ : ℝ≥0) (W : Set (ℝ × (M × M))), 0 < ρ ∧ IsOpen W ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x y,
        Manifold.riemannianEDist I x y ≤ (ρ : ℝ≥0∞) → (t, (x, y)) ∈ W) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) I ∞
        (fun p : ℝ × (M × M) => shortGeodesic g hg p.2.1 p.2.2 p.1) W := by
  obtain ⟨W, hW, hdiag, hs⟩ := exists_smooth_shortGeodesic_neighborhood g hg
  have hcompact : IsCompact (range (fun x : M => (x, x))) :=
    isCompact_range (continuous_id.prodMk continuous_id)
  obtain ⟨A, U, _, hU, htime, hdiagU, hAU⟩ :=
    generalized_tube_lemma (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)) hcompact hW (by
      rintro ⟨t, z⟩ ⟨_, ⟨p, hp⟩⟩
      change (p, p) = z at hp
      subst z
      exact hdiag t p)
  obtain ⟨ρ, hρ, hρU⟩ : ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ x y,
      Manifold.riemannianEDist I x y ≤ (ρ : ℝ≥0∞) → (x, y) ∈ U := by
    let : PseudoEMetricSpace M := .ofRiemannianMetric I M
    exact DifferentialGeometry.Analysis.exists_uniform_diagonal_radius hU
      (fun x => hdiagU (mem_range_self x))
  exact ⟨ρ, W, hρ, hW, fun t ht x y hxy => hAU ⟨htime ht, hρU x y hxy⟩, hs⟩

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/ShortGeodesic.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/ShortGeodesicBounds.lean ======
section









noncomputable section

open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _)]
  [PseudoEMetricSpace M] [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _)]



def ambientShortGeodesic (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : IsMetricNorm (I := 𝓘(ℝ, E)) (M := M) g) (r : V → M)
    (p : ℝ × (V × V)) : M := shortGeodesic g hg (r p.2.1) (r p.2.2) p.1

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem ambientShortGeodesic_embed (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : IsMetricNorm (I := 𝓘(ℝ, E)) (M := M) g) {r : V → M} {e : M → V}
    (hleft : ∀ x, r (e x) = x) (t : ℝ) (x y : M) :
    ambientShortGeodesic g hg r (t, (e x, e y)) = shortGeodesic g hg x y t := by
  simp only [ambientShortGeodesic, hleft]




theorem exists_ambientShortGeodesic_bound (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : IsMetricNorm (I := 𝓘(ℝ, E)) (M := M) g)
    {e : M → V} (he : Continuous e) {r : V → M} {U : Set V} (hU : IsOpen U)
    (heU : range e ⊆ U) (hr : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ r U)
    (hleft : ∀ x, r (e x) = x) :
    ∃ (ρ C : ℝ≥0) (O : Set (ℝ × (V × V))), 0 < ρ ∧ IsOpen O ∧
      ContMDiffOn 𝓘(ℝ, ℝ × (V × V)) 𝓘(ℝ, E) ∞ (ambientShortGeodesic g hg r) O ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y,
        Manifold.riemannianEDist 𝓘(ℝ, E) x y ≤ (ρ : ℝ≥0∞) →
          (t, (e x, e y)) ∈ O ∧ ∀ v : ℝ × (V × V),
            Real.sqrt (g.inner (ambientShortGeodesic g hg r (t, (e x, e y)))
              (mfderiv 𝓘(ℝ, ℝ × (V × V)) 𝓘(ℝ, E) (ambientShortGeodesic g hg r)
                (t, (e x, e y)) v)
              (mfderiv 𝓘(ℝ, ℝ × (V × V)) 𝓘(ℝ, E) (ambientShortGeodesic g hg r)
                (t, (e x, e y)) v)) ≤ C * ‖v‖ := by
  obtain ⟨ρ, W, hρ, hW, hregion, hG⟩ := exists_uniform_smooth_shortGeodesic g hg
  let R : ℝ × (V × V) → ℝ × (M × M) := fun p => (p.1, (r p.2.1, r p.2.2))
  let A : Set (ℝ × (V × V)) := univ ×ˢ (U ×ˢ U)
  have hA : IsOpen A := isOpen_univ.prod (hU.prod hU)
  have hx : ContMDiff 𝓘(ℝ, ℝ × (V × V)) 𝓘(ℝ, V) ∞
      (fun p : ℝ × (V × V) => p.2.1) :=
    (contDiff_fst.comp contDiff_snd).contMDiff
  have hy : ContMDiff 𝓘(ℝ, ℝ × (V × V)) 𝓘(ℝ, V) ∞
      (fun p : ℝ × (V × V) => p.2.2) :=
    (contDiff_snd.comp contDiff_snd).contMDiff
  have ht : ContMDiff 𝓘(ℝ, ℝ × (V × V)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × (V × V) => p.1) := contDiff_fst.contMDiff
  have hR : ContMDiffOn 𝓘(ℝ, ℝ × (V × V))
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E))) ∞ R A := by
    exact ht.contMDiffOn.prodMk
      ((hr.comp hx.contMDiffOn (fun _ (hp : _ ∈ A) => hp.2.1)).prodMk
        (hr.comp hy.contMDiffOn (fun _ (hp : _ ∈ A) => hp.2.2)))
  let O := A ∩ R ⁻¹' W
  have hO : IsOpen O := hR.continuousOn.isOpen_inter_preimage hA hW
  have hF : ContMDiffOn 𝓘(ℝ, ℝ × (V × V)) 𝓘(ℝ, E) ∞
      (ambientShortGeodesic g hg r) O :=
    hG.comp (hR.mono inter_subset_left) (fun _ hp => hp.2)
  let K : Set (ℝ × (M × M)) := Icc 0 1 ×ˢ
    {p | Manifold.riemannianEDist 𝓘(ℝ, E) p.1 p.2 ≤ (ρ : ℝ≥0∞)}
  have hK : IsCompact K := by
    let : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
    exact isCompact_Icc.prod (isClosed_le (continuous_fst.edist continuous_snd)
      continuous_const).isCompact
  let eK : ℝ × (M × M) → ℝ × (V × V) := fun p => (p.1, (e p.2.1, e p.2.2))
  have heK : Continuous eK := continuous_fst.prodMk
    ((he.comp (continuous_fst.comp continuous_snd)).prodMk
      (he.comp (continuous_snd.comp continuous_snd)))
  have hKO : eK '' K ⊆ O := by
    rintro _ ⟨⟨t, x, y⟩, hp, rfl⟩
    refine ⟨⟨mem_univ _, heU (mem_range_self x), heU (mem_range_self y)⟩, ?_⟩
    change (t, (r (e x), r (e y))) ∈ W
    rw [hleft, hleft]
    exact hregion t hp.1 x y hp.2
  obtain ⟨C, hC⟩ := exists_compact_source_mfderiv_bound g hO
    (hF.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) (hK.image heK) hKO
  refine ⟨ρ, C, O, hρ, hO, hF, fun t ht x y hxy => ?_⟩
  have hp : (t, (e x, e y)) ∈ eK '' K :=
    mem_image_of_mem eK (show (t, (x, y)) ∈ K from ⟨ht, hxy⟩)
  exact ⟨hKO hp, hC _ hp⟩

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/ShortGeodesicBounds.lean ======
