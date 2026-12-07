-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CutNullComplete.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/InjGeometry.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/InjGeometryComplete.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/ReducedVolumeMonotonicity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CutAlternativeComplete
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CutMultiNull
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.InjOpen
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.MinUnique
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.MinNonconjugacy
import Submission.DG.Geometry.Comparison.NormalCoordinates.ExponentialBallPartialDiffeomorph
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Minimizer.CompleteManifoldExistence
import Submission.DG.Geometry.Metric.Path.Length
import Submission.DG.Geometry.Exponential.MinimizingGeodesic
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.ReducedVolumeComplete
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.RedJacobian

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CutNullComplete.lean ======
section


set_option autoImplicit false
noncomputable section

open Bundle Manifold Set MeasureTheory
open DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.PDE.RicciFlow

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  {D : RealTimeInterval}

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem lCut_null_of_rm
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (K T : ℝ)
    (hg : RiemannianMetricComplete (I := I) (S.base.metric T))
    (x : M) (tau rho : ℝ) (htau : 0 < tau) (htr : tau < rho)
    (hreg : Icc (T - rho) T ⊆ D.regular)
    (hRm : ∀ t ∈ Icc (T - rho) T, ∀ y : M,
      normSq0S (I := I) (S.base.metric t) y 4
        (S.base.rm04 t y) ≤ K)
    (g : SmoothRiemannianMetric I M) :
    riemannianVolumeMeasure (I := I) (M := M) g
      (lCutImage S T x tau) = 0 := by
  have hsub : Icc (T - tau) T ⊆ Icc (T - rho) T := by
    intro t ht
    exact ⟨(sub_le_sub_left htr.le T).trans ht.1, ht.2⟩
  have hregTau : Icc (T - tau) T ⊆ D.regular := fun t ht ↦
    hreg (hsub ht)
  have hRmTau : ∀ t ∈ Icc (T - tau) T, ∀ y : M,
      normSq0S (I := I) (S.base.metric t) y 4
        (S.base.rm04 t y) ≤ K := fun t ht y ↦
    hRm t (hsub ht) y
  rw [lCut_split_of_rm S hS K T hg x tau rho htr hreg hRm]
  exact measure_union_null
    (DifferentialGeometry.PDE.RicciFlow.Perelman.lCutConj_null S hS T x tau g)
    (lCutMulti_null_of_rm S hS K T hg x tau htau hregTau hRmTau g)

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CutNullComplete.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/InjGeometry.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Set
open DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.PDE.RicciFlow

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

private theorem rm_bound_of_original_min
    (S : SolutionOn (I := I) (M := M) D) (T : ℝ) (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
        normSq0S (I := I) (S.base.metric t) z 4
          (S.base.rm04 t z) ≤ K)
    {Z : TangentSpace I x} {sigma : ℝ}
    (hmin : (Z, sigma) ∈ lMinDomain S T x) :
    ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric t) z 4
        (S.base.rm04 t z) ≤ K := by
  have hsigma : 0 < sigma := lMinDomain_pos S T x Z sigma hmin
  have hdom : (Z, sigma) ∈ lExpPosDom S T x :=
    ((mem_lMinDomain S T x Z sigma).mp hmin).1
  apply hRm sigma hsigma
  intro t ht
  have hnonneg : 0 ≤ T - t := sub_nonneg.mpr ht.2
  have hback : T - t ≤ sigma := by linarith only [ht.1]
  have hsqrt : Real.sqrt (T - t) ∈ Icc (0 : ℝ) (Real.sqrt sigma) :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt hback⟩
  have hclock := lExpPosDom_regularity S T x Z hdom hsqrt
  have heq : T - (Real.sqrt (T - t)) ^ 2 = t := by
    rw [Real.sq_sqrt hnonneg]
    ring
  simpa only [heq] using hclock

theorem lInj_local_of_rm
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : ℝ) (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
        normSq0S (I := I) (S.base.metric t) z 4
          (S.base.rm04 t z) ≤ K)
    (tau : ℝ) (htau : 0 < tau) {Z : E}
    (hZ : Z ∈ lInjDomain S T x tau) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞
      (fun W : E ↦ lExp S T x W tau) Z := by
  obtain ⟨sigma, hsigma, hmin⟩ := hZ
  obtain ⟨K, hK⟩ := rm_bound_of_original_min S T x hRm hmin
  have hminTau : (Z, tau) ∈ lMinDomain S T x :=
    lMinDomain_down_of_rm S hS K T x Z hmin htau hsigma.le hK
  have hdom : (Z, tau) ∈ lExpPosDom S T x :=
    ((mem_lMinDomain S T x Z tau).mp hminTau).1
  have hconj : ¬ IsLConjugate S T x Z tau :=
    lMinVec_nconj_lt_of_rm S hS K T x hmin hsigma hK
  exact lExp_localDiffeo S hS T x Z tau hdom hconj

variable [NeZero (Module.finrank ℝ E)]

theorem lInj_inj_of_rm
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : ℝ) (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
        normSq0S (I := I) (S.base.metric t) z 4
          (S.base.rm04 t z) ≤ K)
    (tau : ℝ) (htau : 0 < tau) :
    Set.InjOn (fun Z : E ↦ lExp S T x Z tau)
      (lInjDomain S T x tau) := by
  intro Z hZ W hW hend
  obtain ⟨sigmaZ, hsigmaZ, hZmin⟩ := hZ
  obtain ⟨sigmaW, hsigmaW, hWmin⟩ := hW
  obtain ⟨KZ, hKZ⟩ := rm_bound_of_original_min S T x hRm hZmin
  obtain ⟨KW, hKW⟩ := rm_bound_of_original_min S T x hRm hWmin
  have hWtau : (W, tau) ∈ lMinDomain S T x :=
    lMinDomain_down_of_rm S hS KW T x W hWmin htau hsigmaW.le hKW
  exact (lMinVec_unique_lt_of_rm S hS KZ T x
    hZmin htau hsigmaZ hWtau hend.symm hKZ).symm

variable [T2Space (TangentBundle I M)] [SigmaCompactSpace M]

theorem exists_lExpPartial_of_rm
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : ℝ)
    (hg : RiemannianMetricComplete (I := I) (S.base.metric T))
    (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
        normSq0S (I := I) (S.base.metric t) z 4
          (S.base.rm04 t z) ≤ K)
    (tau : ℝ) (htau : 0 < tau) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
      Φ.source = lInjDomain S T x tau ∧
      Φ.target =
        (fun Z : E ↦ lExp S T x Z tau) '' lInjDomain S T x tau ∧
      Set.EqOn Φ (fun Z : E ↦ lExp S T x Z tau)
        (lInjDomain S T x tau) := by
  have hlocal : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (fun Z : E ↦ lExp S T x Z tau) (lInjDomain S T x tau) := by
    intro Z
    exact lInj_local_of_rm S hS T x hRm tau htau Z.property
  exact exists_partial_diffeomorph_of_is_local_diffeomorph_on_inj_on
    hlocal (lInj_isOpen_of_rm S hS T hg x hRm tau)
    (lInj_inj_of_rm S hS T x hRm tau htau)

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/InjGeometry.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/InjGeometryComplete.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory
open DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.PDE.RicciFlow

private theorem exists_larger_regular_slab
    (D : RealTimeInterval) (T tau : ℝ) (htau : 0 < tau)
    (hslab : Icc (T - tau) T ⊆ D.regular) :
    ∃ rho : ℝ, tau < rho ∧ Icc (T - rho) T ⊆ D.regular := by
  have hleft : T - tau ∈ D.regular :=
    hslab ⟨le_rfl, sub_le_self T htau.le⟩
  obtain ⟨a, b, hwin, hreg⟩ := D.exists_Icc_regular hleft
  refine ⟨T - a, ?_, ?_⟩
  · linarith only [hwin.1]
  · intro t ht
    by_cases hold : T - tau ≤ t
    · exact hslab ⟨hold, ht.2⟩
    · apply hreg
      exact ⟨by linarith only [ht.1], by linarith only [hold, hwin.2]⟩

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [ConnectedSpace M]
  {D : RealTimeInterval}

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_lMin_slab_of_rm
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (K T : ℝ)
    (hg : RiemannianMetricComplete (I := I) (S.base.metric T))
    (x y : M) (tau : ℝ) (htau : 0 < tau)
    (hslab : Icc (T - tau) T ⊆ D.regular)
    (hRm : ∀ t ∈ Icc (T - tau) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric t) z 4
        (S.base.rm04 t z) ≤ K) :
    ∃ Z : TangentSpace I x,
      (Z, tau) ∈ lMinDomain S T x ∧ lExp S T x Z tau = y := by
  obtain ⟨alpha, halpha, ha0, hat⟩ :
      ∃ alpha : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 alpha ∧
        alpha 0 = x ∧ alpha (Real.sqrt tau) = y := by
    let g := S.base.metric T
    let : RiemannianBundle (TangentSpace I : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E
        (TangentSpace I : M → Type _) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    have hxy : Manifold.riemannianEDist I x y < (⊤ : ENNReal) :=
      lt_of_le_of_ne le_top
        (DifferentialGeometry.Geometry.Riemannian.Exponential.riemannianEDist_ne_top
          (I := I) x y)
    obtain ⟨p, hp, _hlen⟩ :=
      Manifold.exists_path_isContMDiffWithSittingInstants_of_riemannianEDist_lt
        (I := I) hxy
    let b : ℝ := Real.sqrt tau
    have hb : 0 < b := Real.sqrt_pos.mpr htau
    let alpha : ℝ → M := fun s ↦ p.extend (s / b)
    have halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha := by
      apply hp.contMDiff.comp
      rw [contMDiff_iff_contDiff]
      fun_prop
    refine ⟨alpha, halpha, ?_, ?_⟩
    · simp only [alpha, zero_div, Path.extend_zero]
    · change p.extend (b / b) = y
      simp only [div_self hb.ne', Path.extend_one]
  exact exists_lMinimizingVector_rm (I := I) S hS K T hg tau htau hslab hRm
    x y alpha halpha ha0 hat

theorem lExp_inj_image_eq_compl_cut_of_rm
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : ℝ)
    (hg : RiemannianMetricComplete (I := I) (S.base.metric T))
    (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
        normSq0S (I := I) (S.base.metric t) z 4
          (S.base.rm04 t z) ≤ K)
    (tau : ℝ) (htau : 0 < tau)
    (hslab : Icc (T - tau) T ⊆ D.regular) :
    (fun Z : E ↦ lExp S T x Z tau) '' lInjDomain S T x tau =
      (lCutImage S T x tau)ᶜ := by
  classical
  ext y
  constructor
  · rintro ⟨Z, hZ, hZy⟩ hcut
    obtain ⟨W, hWcut, hWy⟩ := hcut
    obtain ⟨hWmin, hWnot⟩ := (mem_lCutDomain S T x tau W).mp hWcut
    obtain ⟨sigma, hsigma, hZmin⟩ := hZ
    have hsigmapos : 0 < sigma := htau.trans hsigma
    have hZdom : (Z, sigma) ∈ lExpPosDom S T x :=
      ((mem_lMinDomain S T x Z sigma).mp hZmin).1
    have hregSigma : Icc (T - sigma) T ⊆ D.regular := by
      intro t ht
      have hnonneg : 0 ≤ T - t := sub_nonneg.mpr ht.2
      have hback : T - t ≤ sigma := by linarith only [ht.1]
      have hsqrt : Real.sqrt (T - t) ∈ Icc (0 : ℝ) (Real.sqrt sigma) :=
        ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt hback⟩
      have hclock := lExpPosDom_regularity S T x Z hZdom hsqrt
      have heq : T - (Real.sqrt (T - t)) ^ 2 = t := by
        rw [Real.sq_sqrt hnonneg]
        ring
      simpa only [heq] using hclock
    obtain ⟨K, hK⟩ := hRm sigma hsigmapos hregSigma
    have hWZ : W = Z := lMinVec_unique_lt_of_rm S hS K T x
      hZmin htau hsigma hWmin (hWy.trans hZy.symm) hK
    apply hWnot
    rw [hWZ]
    exact ⟨sigma, hsigma, hZmin⟩
  · intro hy
    obtain ⟨K, hK⟩ := hRm tau htau hslab
    obtain ⟨Z, hZmin, hZy⟩ :=
      exists_lMin_slab_of_rm S hS K T hg x y tau htau hslab hK
    have hZinj : (Z : E) ∈ lInjDomain S T x tau := by
      by_contra hnot
      exact hy ⟨(Z : E),
        (mem_lCutDomain S T x tau (Z : E)).mpr ⟨hZmin, hnot⟩, hZy⟩
    exact ⟨(Z : E), hZinj, hZy⟩

theorem exists_lExpPartial_full_of_rm
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : ℝ)
    (hg : RiemannianMetricComplete (I := I) (S.base.metric T))
    (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
        normSq0S (I := I) (S.base.metric t) z 4
          (S.base.rm04 t z) ≤ K)
    (tau : ℝ) (htau : 0 < tau)
    (hslab : Icc (T - tau) T ⊆ D.regular) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
      Φ.source = lInjDomain S T x tau ∧
      Φ.target =
        (fun Z : E ↦ lExp S T x Z tau) '' lInjDomain S T x tau ∧
      Set.EqOn Φ (fun Z : E ↦ lExp S T x Z tau)
        (lInjDomain S T x tau) ∧
      Φ.target = (lCutImage S T x tau)ᶜ ∧
      riemannianVolumeMeasure (I := I) (M := M)
        (S.base.metric (T - tau)) (Φ.targetᶜ) = 0 := by
  obtain ⟨Φ, hsource, himage, hmap⟩ :=
    exists_lExpPartial_of_rm S hS T hg x hRm tau htau
  have hcut : Φ.target = (lCutImage S T x tau)ᶜ :=
    himage.trans
      (lExp_inj_image_eq_compl_cut_of_rm S hS T hg x hRm tau htau hslab)
  obtain ⟨rho, htr, hreg⟩ := exists_larger_regular_slab D T tau htau hslab
  obtain ⟨K, hK⟩ := hRm rho (htau.trans htr) hreg
  have hnull :
      riemannianVolumeMeasure (I := I) (M := M)
        (S.base.metric (T - tau)) (lCutImage S T x tau) = 0 :=
    lCut_null_of_rm S hS K T hg x tau rho htau htr hreg hK
      (S.base.metric (T - tau))
  refine ⟨Φ, hsource, himage, hmap, hcut, ?_⟩
  rw [hcut, compl_compl]
  exact hnull

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/InjGeometryComplete.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/ReducedVolumeMonotonicity.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Set MeasureTheory
open DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.PDE.RicciFlow

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [ConnectedSpace M]
  {D : RealTimeInterval}

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

theorem redVolume_lint_of_rm
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : ℝ)
    (hg : RiemannianMetricComplete (I := I) (S.base.metric T))
    (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
        normSq0S (I := I) (S.base.metric t) z 4
          (S.base.rm04 t z) ≤ K)
    (tau : ℝ) (htau : 0 < tau)
    (hslab : Icc (T - tau) T ⊆ D.regular) :
    DifferentialGeometry.PDE.RicciFlow.redVolume S T x tau =
      ∫⁻ Z in lInjDomain S T x tau,
        ENNReal.ofReal (lReducedJacobian S T x Z tau * lSourceDensity S T x)
        ∂modelHaar (E := E) := by
  obtain ⟨Φ, hsource, _himage, hmap, _hcut, hnull⟩ :=
    exists_lExpPartial_full_of_rm S hS T hg x hRm tau htau hslab
  exact redVolume_lint_of_param S hS T x hRm tau htau
    Φ hsource hmap hnull

theorem redVolume_anti_of_rm
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : ℝ)
    (hg : RiemannianMetricComplete (I := I) (S.base.metric T))
    (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
        normSq0S (I := I) (S.base.metric t) z 4
          (S.base.rm04 t z) ≤ K)
    {tau₁ tau₂ : ℝ} (htau₁ : 0 < tau₁) (h12 : tau₁ ≤ tau₂)
    (hslab : Icc (T - tau₂) T ⊆ D.regular) :
    DifferentialGeometry.PDE.RicciFlow.redVolume S T x tau₂ ≤
      DifferentialGeometry.PDE.RicciFlow.redVolume S T x tau₁ := by
  have htau₂ : 0 < tau₂ := htau₁.trans_le h12
  have hslab₁ : Icc (T - tau₁) T ⊆ D.regular := by
    intro t ht
    exact hslab ⟨(sub_le_sub_left h12 T).trans ht.1, ht.2⟩
  have hdomain : lInjDomain S T x tau₂ ⊆ lInjDomain S T x tau₁ := by
    rintro Z ⟨sigma, hsigma, hmin⟩
    exact ⟨sigma, lt_of_le_of_lt h12 hsigma, hmin⟩
  have hpoint : ∀ Z ∈ lInjDomain S T x tau₂,
      lReducedJacobian S T x Z tau₂ ≤ lReducedJacobian S T x Z tau₁ := by
    rintro Z ⟨sigma, hsigma, hmin⟩
    have hsigmapos : 0 < sigma := htau₂.trans hsigma
    have hdom : (Z, sigma) ∈ lExpPosDom S T x :=
      ((mem_lMinDomain S T x Z sigma).mp hmin).1
    have hregSigma : Icc (T - sigma) T ⊆ D.regular := by
      intro t ht
      have hnonneg : 0 ≤ T - t := sub_nonneg.mpr ht.2
      have hback : T - t ≤ sigma := by linarith only [ht.1]
      have hsqrt : Real.sqrt (T - t) ∈ Icc (0 : ℝ) (Real.sqrt sigma) :=
        ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt hback⟩
      have hclock := lExpPosDom_regularity S T x Z hdom hsqrt
      have heq : T - (Real.sqrt (T - t)) ^ 2 = t := by
        rw [Real.sq_sqrt hnonneg]
        ring
      simpa only [heq] using hclock
    obtain ⟨K, hK⟩ := hRm sigma hsigmapos hregSigma
    exact (lRedJac_antitoneOn_of_rm S hS K T x hmin hK)
      ⟨htau₁, lt_of_le_of_lt h12 hsigma⟩ ⟨htau₂, hsigma⟩ h12
  rw [redVolume_lint_of_rm S hS T hg x hRm tau₂ htau₂ hslab,
    redVolume_lint_of_rm S hS T hg x hRm tau₁ htau₁ hslab₁]
  calc
    (∫⁻ Z in lInjDomain S T x tau₂,
        ENNReal.ofReal (lReducedJacobian S T x Z tau₂ * lSourceDensity S T x)
        ∂modelHaar (E := E)) ≤
        ∫⁻ Z in lInjDomain S T x tau₂,
          ENNReal.ofReal (lReducedJacobian S T x Z tau₁ * lSourceDensity S T x)
          ∂modelHaar (E := E) := by
      refine MeasureTheory.setLIntegral_mono'
        (lInj_isOpen_of_rm S hS T hg x hRm tau₂).measurableSet ?_
      intro Z hZ
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hpoint Z hZ)
          (lSourceDensity_pos S T x).le)
    _ ≤ ∫⁻ Z in lInjDomain S T x tau₁,
        ENNReal.ofReal (lReducedJacobian S T x Z tau₁ * lSourceDensity S T x)
        ∂modelHaar (E := E) :=
      MeasureTheory.lintegral_mono_set hdomain

namespace Perelman

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space (TangentBundle I M)]
  [ConnectedSpace M] in
theorem redVolume_congr_base {D D' : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (S' : SolutionOn (I := I) (M := M) D')
    (h : S'.base = S.base) (T : ℝ) (x : M) (tau : ℝ) :
    redVolume S' T x tau = redVolume S T x tau := by
  simp only [redVolume, redDensity, redLength, lCost, lLength, lDensity, lSpeedSq,
    SolutionOn.scalar, SolutionFamily.scalar]
  rw [h]

omit [T2Space (TangentBundle I M)] in
theorem redVolume_anti_Ico_of_base_eq
    [CompactSpace M]
    {D D' : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (S' : SolutionOn (I := I) (M := M) D')
    (hbase : S'.base = S.base) (hS' : IsSolutionOn (I := I) S')
    (T : ℝ) (x : M) {tau₁ tau₂ : ℝ}
    (htau₁ : 0 < tau₁) (h12 : tau₁ ≤ tau₂)
    (hslab : Set.Icc (T - tau₂) T ⊆ D'.regular) :
    redVolume (I := I) (M := M) S T x tau₂ ≤ redVolume (I := I) (M := M) S T x tau₁ := by
  have h := redVolume_anti (I := I) (M := M) (D := D') S' hS' T x htau₁ h12 hslab
  rw [redVolume_congr_base (I := I) (M := M) (D := D) (D' := D') S S' hbase T x tau₂,
    redVolume_congr_base (I := I) (M := M) (D := D) (D' := D') S S' hbase T x tau₁] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space (TangentBundle I M)]
  [ConnectedSpace M] in
set_option backward.isDefEq.respectTransparency false in
theorem redVolume_standard_eq {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (T : ℝ) (x : M) (tau : ℝ) :
    DifferentialGeometry.PDE.RicciFlow.redVolume S T x tau = redVolume S T x tau := rfl

theorem redVolume_anti_of_rm_Ico_of_base_eq
    {D D' : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (S' : SolutionOn (I := I) (M := M) D')
    (hbase : S'.base = S.base) (hS' : IsSolutionOn (I := I) S')
    (T : ℝ) (x : M)
    (hg : RiemannianMetricComplete (I := I) (S.base.metric T))
    (hRm : ∀ sigma : ℝ, 0 < sigma → Set.Icc (T - sigma) T ⊆ D'.regular →
      ∃ K : ℝ, ∀ t ∈ Set.Icc (T - sigma) T, ∀ z : M,
        normSq0S (I := I) (S.base.metric t) z 4 (S.base.rm04 t z) ≤ K)
    {tau₁ tau₂ : ℝ} (htau₁ : 0 < tau₁) (h12 : tau₁ ≤ tau₂)
    (hslab : Set.Icc (T - tau₂) T ⊆ D'.regular) :
    redVolume (I := I) (M := M) S T x tau₂ ≤ redVolume (I := I) (M := M) S T x tau₁ := by
  have hg' : RiemannianMetricComplete (I := I) (S'.base.metric T) := by
    rw [hbase]; exact hg
  have hRm' : ∀ sigma : ℝ, 0 < sigma → Set.Icc (T - sigma) T ⊆ D'.regular →
      ∃ K : ℝ, ∀ t ∈ Set.Icc (T - sigma) T, ∀ z : M,
        normSq0S (I := I) (S'.base.metric t) z 4 (S'.base.rm04 t z) ≤ K := by
    intro sigma hsigma hsub
    obtain ⟨K, hK⟩ := hRm sigma hsigma hsub
    exact ⟨K, fun t ht z => by rw [hbase]; exact hK t ht z⟩
  have h := DifferentialGeometry.PDE.RicciFlow.redVolume_anti_of_rm (I := I) (M := M)
    (D := D') S' hS' T hg' x hRm' htau₁ h12 hslab
  rw [redVolume_standard_eq (I := I) (M := M) (D := D') S' T x tau₂,
    redVolume_standard_eq (I := I) (M := M) (D := D') S' T x tau₁] at h
  rw [redVolume_congr_base (I := I) (M := M) (D := D) (D' := D') S S' hbase T x tau₂,
    redVolume_congr_base (I := I) (M := M) (D := D) (D' := D') S S' hbase T x tau₁] at h
  exact h

end Perelman

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/ReducedVolumeMonotonicity.lean ======
