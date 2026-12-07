-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/MinimalDiskAreaVariation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/LoopFamilyContinuity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/LeastAreaConvergence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.AreaEvolution.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Width.Comparison
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Width.Loops
import Mathlib.Topology.Sequences
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Width.ClassWidth

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/MinimalDiskAreaVariation.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [hBoundary : I.Boundaryless] [hT2 : T2Space M] [hCompact : CompactSpace M]
  [hNonempty : Nonempty M] [SigmaCompactSpace M]
  {D : RealTimeInterval} {a b : ℝ}

include hBoundary hT2 hCompact hNonempty

def MinimalDiskAreaVariation (B : RicciBackground (I := I) (M := M) D a b)
    (γ : ℝ → ContinuousFreeLoop M) : Prop :=
  ∀ t ∈ Ico a b, ∃ (u : Width.DiskCompetitor (B.family.metric t) (γ t))
      (φ : ℝ → M → M),
    Width.diskArea (B.family.metric t) u.1.map = loopFamilyLeastArea B.family.metric γ t ∧
    (∀ x : M, φ 0 x = x) ∧
    (∀ h : ℝ, Continuous (φ h)) ∧
    (∀ h : ℝ, 0 < h → t + h ≤ b →
      ∀ θ : Surgery.Topology.Circle, φ h (γ t θ) = γ (t + h) θ) ∧
    (∀ h : ℝ, 0 < h → t + h ≤ b → ∃ L : ℝ≥0,
      ∀ x y : M, riemannianEDistOf (B.family.metric (t + h)) (φ h x) (φ h y) ≤
        (L : ℝ≥0∞) * riemannianEDistOf (B.family.metric t) x y) ∧
    ∃ c : ℝ, c ≤ -2 * Real.pi - scalarMinimum B.family t *
        loopFamilyLeastArea B.family.metric γ t / 2 +
        (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) t ∧
      Tendsto (fun h : ℝ =>
        (Width.diskArea (B.family.metric (t + h)) (fun z : Width.Disk => φ h (u.1.map z)) -
          Width.diskArea (B.family.metric t) u.1.map) / h)
        (𝓝[>] (0 : ℝ)) (𝓝 c)

omit hBoundary hCompact hNonempty [SigmaCompactSpace M] in
theorem rfs_csf_embedded_area_of_minimalDiskAreaVariation
    (B : RicciBackground (I := I) (M := M) D a b) (γ : ℝ → ContinuousFreeLoop M)
    (hvar : MinimalDiskAreaVariation (I := I) (M := M) B γ) :
    ∀ t ∈ Ico a b, ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
      (loopFamilyLeastArea B.family.metric γ (t + h) -
          loopFamilyLeastArea B.family.metric γ t) / h ≤
        -2 * Real.pi - scalarMinimum B.family t * loopFamilyLeastArea B.family.metric γ t / 2 +
          (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) t + ε := by
  intro t ht ε hε
  obtain ⟨u, φ, harea, hid, hcont, htraj, hlip, c, hc, htend⟩ := hvar t ht
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨δ, hδpos, hδ⟩ :=
    (Metric.tendsto_nhdsWithin_nhds.mp htend) (ε / 2) hε2
  refine ⟨δ, hδpos, fun h hh hb => ?_⟩
  have hpos : 0 < h := hh.1
  have hle : loopFamilyLeastArea B.family.metric γ (t + h) ≤
      Width.diskArea (B.family.metric (t + h)) (fun z : Width.Disk => φ h (u.1.map z)) := by
    obtain ⟨L, hL⟩ := hlip h hpos hb
    let f : C(M, M) := ⟨φ h, hcont h⟩
    let hv : Width.DiskCompetitor (B.family.metric (t + h)) (γ (t + h)) :=
      ⟨{ map := f.comp u.1.map
         isLipschitz := by
           obtain ⟨V, hV⟩ := u.1.isLipschitz
           refine ⟨L * V, fun z w => ?_⟩
           exact (hL (u.1.map z) (u.1.map w)).trans (by
             simpa only [ENNReal.coe_mul, mul_assoc] using
               mul_le_mul' (le_refl (L : ℝ≥0∞)) (hV z w)) },
        fun θ => by
          rw [ContinuousMap.comp_apply, u.2 θ]
          exact htraj h hpos hb θ⟩
    have hmem : Width.diskArea (B.family.metric (t + h)) (fun z : Width.Disk => φ h (u.1.map z))
        ∈ Width.competitorAreas (B.family.metric (t + h)) (γ (t + h)) :=
      ⟨hv, by
        simp only [hv, f]
        congr 1⟩
    exact csInf_le (Width.competitorAreas_bddBelow _ _) hmem
  have hdist : dist h 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
    exact hh.2
  have hlt : (Width.diskArea (B.family.metric (t + h)) (fun z : Width.Disk => φ h (u.1.map z)) -
      Width.diskArea (B.family.metric t) u.1.map) / h < c + ε / 2 := by
    have h1 := hδ (Set.mem_Ioi.mpr hpos) hdist
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).2]
  have hsub : loopFamilyLeastArea B.family.metric γ (t + h) -
      loopFamilyLeastArea B.family.metric γ t ≤
      Width.diskArea (B.family.metric (t + h)) (fun z : Width.Disk => φ h (u.1.map z)) -
        Width.diskArea (B.family.metric t) u.1.map := by
    have h1 : loopFamilyLeastArea B.family.metric γ t =
        Width.diskArea (B.family.metric t) u.1.map := harea.symm
    linarith [hle, h1]
  have hstep : (loopFamilyLeastArea B.family.metric γ (t + h) -
      loopFamilyLeastArea B.family.metric γ t) / h ≤
      (Width.diskArea (B.family.metric (t + h)) (fun z : Width.Disk => φ h (u.1.map z)) -
        Width.diskArea (B.family.metric t) u.1.map) / h :=
    div_le_div_of_nonneg_right hsub hpos.le
  have htail : c + ε / 2 ≤ -2 * Real.pi - scalarMinimum B.family t *
      loopFamilyLeastArea B.family.metric γ t / 2 +
      (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) t + ε := by linarith
  exact hstep.trans (hlt.le.trans htail)

omit hNonempty [SigmaCompactSpace M] in
theorem rfs_csf_immersed_area_of_continuousOn_leastArea_of_minimalDiskAreaVariation
    (B : RicciBackground (I := I) (M := M) D a b) (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b))
    (hA : ContinuousOn (loopFamilyLeastArea B.family.metric γ) (Icc a b))
    (hvar : MinimalDiskAreaVariation (I := I) (M := M) B γ) :
    ContinuousOn (loopFamilyLeastArea B.family.metric γ) (Icc a b) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
        areaIntegratingFactor B.family s t * loopFamilyLeastArea B.family.metric γ t ≤
          loopFamilyLeastArea B.family.metric γ s +
            ∫ v in s..t, areaIntegratingFactor B.family s v *
              (-2 * Real.pi + (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) v)) ∧
      (∀ t ∈ Ico a b, ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
        (loopFamilyLeastArea B.family.metric γ (t + h) -
            loopFamilyLeastArea B.family.metric γ t) / h ≤
          -2 * Real.pi - scalarMinimum B.family t * loopFamilyLeastArea B.family.metric γ t / 2 +
            (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) t + ε) :=
  rfs_csf_immersed_area_of_continuousOn_leastArea_of_slope B γ hγ hi hA
    (rfs_csf_embedded_area_of_minimalDiskAreaVariation B γ hvar)

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/MinimalDiskAreaVariation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/LoopFamilyContinuity.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [hBoundary : I.Boundaryless] [hT2 : T2Space M] [hCompact : CompactSpace M]
  [hNonempty : Nonempty M] [SigmaCompactSpace M]
  {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval} {a b : ℝ}

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] hBoundary hT2 hCompact
  hNonempty [SigmaCompactSpace M] in
theorem continuousOn_deriv_embeddedLoopFamily {N : ℕ}
    (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    (γ : ℝ → ContinuousFreeLoop M) {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) J) :
    ContinuousOn
      (fun p : ℝ × ℝ => deriv (fun s : ℝ => e.map (γ p.2 (s : Surgery.Topology.Circle))) p.1)
      (univ ×ˢ J) := by
  have hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞
      (fun p : ℝ × ℝ => e.map (γ p.2 (p.1 : Surgery.Topology.Circle))) (univ ×ˢ J) :=
    (e.smooth.contMDiffOn (s := univ)).comp hγ fun p _ => mem_univ _
  have hG' : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => e.map (γ p.2 (p.1 : Surgery.Topology.Circle))) (univ ×ˢ J) :=
    contMDiffOn_iff_contDiffOn.mp hG
  have huniq : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ J) :=
    UniqueDiffOn.prod uniqueDiffOn_univ hJ
  have hfd : ContinuousOn (fderivWithin ℝ
      (fun p : ℝ × ℝ => e.map (γ p.2 (p.1 : Surgery.Topology.Circle))) (univ ×ˢ J))
      (univ ×ˢ J) :=
    hG'.continuousOn_fderivWithin huniq (by simp)
  refine (hfd.clm_apply (continuousOn_const (c := ContinuousLinearMap.inl ℝ ℝ ℝ 1))).congr
    fun q hq => ?_
  have hqJ : q.2 ∈ J := hq.2
  have hd : HasFDerivWithinAt
      (fun p : ℝ × ℝ => e.map (γ p.2 (p.1 : Surgery.Topology.Circle)))
      (fderivWithin ℝ
        (fun p : ℝ × ℝ => e.map (γ p.2 (p.1 : Surgery.Topology.Circle))) (univ ×ˢ J) q)
      (univ ×ˢ J) q :=
    ((hG'.contDiffWithinAt ⟨mem_univ _, hqJ⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hι : HasDerivWithinAt (fun t : ℝ => (t, q.2))
      ((ContinuousLinearMap.inl ℝ ℝ ℝ) 1) univ q.1 :=
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 q.2).hasDerivAt.hasDerivWithinAt
  have hcomp := hd.comp_hasDerivWithinAt (t := (univ : Set ℝ) ×ˢ J) q.1 hι
    (fun t (_ : t ∈ (univ : Set ℝ)) => ⟨mem_univ _, hqJ⟩)
  exact (hcomp.hasDerivAt univ_mem).deriv

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem exists_continuousOn_contractibleRegularLoop_family
    (γ : ℝ → ContinuousFreeLoop M) {a b : ℝ}
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hctr : ∀ t ∈ Icc a b, IsContractibleLoop (γ t)) :
    ∃ Γ : ℝ → Width.ContractibleRegularLoop (I := I) (Q := M),
      ContinuousOn Γ (Icc a b) ∧ ∀ t ∈ Icc a b, (Γ t).1.toContinuousLoop = γ t := by
  classical
  let Γ : ℝ → Width.ContractibleRegularLoop (I := I) (Q := M) := fun t =>
    if ht : t ∈ Icc a b then ⟨regularLoopSlice γ hγ t ht, hctr t ht⟩
    else Width.constantContractibleRegularLoop (I := I) (Q := M)
      (Classical.choice (inferInstance : Nonempty M))
  refine ⟨Γ, ?_, ?_⟩
  · by_cases hab : a < b
    · obtain ⟨N, ⟨e⟩⟩ := Width.smoothLoopEmbedding_exists (I := I) (Q := M)
      have huniq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
      have hreindex : Continuous (fun p : ↥(Icc a b) × ℝ => (p.2, p.1.1)) := by fun_prop
      have hmem : ∀ p : ↥(Icc a b) × ℝ, (p.2, p.1.1) ∈ (univ : Set ℝ) ×ˢ Icc a b :=
        fun p => ⟨mem_univ _, p.1.2⟩
      have hGc : ContinuousOn
          (fun p : ℝ × ℝ => e.map (γ p.2 (p.1 : Surgery.Topology.Circle)))
          (univ ×ˢ Icc a b) :=
        ((e.smooth.contMDiffOn (s := univ)).comp hγ fun p _ => mem_univ _).continuousOn
      have hvalℝ : Continuous
          (fun p : ↥(Icc a b) × ℝ => e.map (γ p.1.1 (p.2 : Surgery.Topology.Circle))) :=
        hGc.comp_continuous hreindex hmem
      have hval : Continuous
          (fun p : ↥(Icc a b) × Surgery.Topology.Circle => e.map (γ p.1.1 p.2)) :=
        (IsOpenQuotientMap.id.prodMap
          (QuotientAddGroup.isOpenQuotientMap_mk)).continuous_comp_iff.mp hvalℝ
      have hder : Continuous (fun p : ↥(Icc a b) × ℝ =>
          deriv (fun t : ℝ => e.map (γ p.1.1 (t : Surgery.Topology.Circle))) p.2) :=
        (continuousOn_deriv_embeddedLoopFamily (I := I) (M := M) e γ huniq hγ).comp_continuous
          hreindex hmem
      have hslice : Continuous (fun τ : ↥(Icc a b) => regularLoopSlice γ hγ τ.1 τ.2) :=
        (Width.continuous_regularLoop_iff (I := I) (Q := M) e _).mpr ⟨hval, hder⟩
      rw [continuousOn_iff_continuous_domRestrict]
      exact (hslice.subtype_mk (fun τ => hctr τ.1 τ.2)).congr fun τ => by
        simp only [Γ, Set.domRestrict_apply, dite_eq_left τ.2]
    · rw [not_lt] at hab
      refine (continuousOn_singleton Γ a).mono fun x hx => ?_
      simp only [mem_singleton_iff]
      linarith [hx.1, hx.2, hab]
  · intro t ht
    simp only [Γ, dite_eq_left ht]
    rfl

omit [SigmaCompactSpace M] in
theorem continuousOn_loopFamilyLeastArea_of_contractible
    (B : RicciBackground (I := I) (M := M) D a b)
    (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hctr : ∀ t ∈ Icc a b, IsContractibleLoop (γ t)) :
    ContinuousOn (loopFamilyLeastArea B.family.metric γ) (Icc a b) := by
  obtain ⟨Γ, hΓ, hagree⟩ := exists_continuousOn_contractibleRegularLoop_family γ hγ hctr
  exact continuousOn_loopFamilyLeastArea_of_continuousRegularFamily B γ Γ hΓ hagree

omit [SigmaCompactSpace M] in
theorem rfs_csf_immersed_area_of_slope
    (B : RicciBackground (I := I) (M := M) D a b)
    (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b))
    (hctr : ∀ t ∈ Icc a b, IsContractibleLoop (γ t))
    (hslope : ∀ t ∈ Ico a b, ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
      (loopFamilyLeastArea B.family.metric γ (t + h) -
          loopFamilyLeastArea B.family.metric γ t) / h ≤
        -2 * Real.pi - scalarMinimum B.family t * loopFamilyLeastArea B.family.metric γ t / 2 +
          (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) t + ε) :
    ContinuousOn (loopFamilyLeastArea B.family.metric γ) (Icc a b) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
        areaIntegratingFactor B.family s t * loopFamilyLeastArea B.family.metric γ t ≤
          loopFamilyLeastArea B.family.metric γ s +
            ∫ v in s..t, areaIntegratingFactor B.family s v *
              (-2 * Real.pi + (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) v)) ∧
      (∀ t ∈ Ico a b, ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
        (loopFamilyLeastArea B.family.metric γ (t + h) -
            loopFamilyLeastArea B.family.metric γ t) / h ≤
          -2 * Real.pi - scalarMinimum B.family t * loopFamilyLeastArea B.family.metric γ t / 2 +
            (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) t + ε) :=
  rfs_csf_immersed_area_of_continuousOn_leastArea_of_slope B γ hγ hi
    (continuousOn_loopFamilyLeastArea_of_contractible B γ hγ hctr) hslope

omit [SigmaCompactSpace M] in
theorem rfs_csf_immersed_area_of_minimalDiskAreaVariation
    (B : RicciBackground (I := I) (M := M) D a b)
    (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b))
    (hctr : ∀ t ∈ Icc a b, IsContractibleLoop (γ t))
    (hvar : MinimalDiskAreaVariation (I := I) (M := M) B γ) :
    ContinuousOn (loopFamilyLeastArea B.family.metric γ) (Icc a b) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
        areaIntegratingFactor B.family s t * loopFamilyLeastArea B.family.metric γ t ≤
          loopFamilyLeastArea B.family.metric γ s +
            ∫ v in s..t, areaIntegratingFactor B.family s v *
              (-2 * Real.pi + (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) v)) ∧
      (∀ t ∈ Ico a b, ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
        (loopFamilyLeastArea B.family.metric γ (t + h) -
            loopFamilyLeastArea B.family.metric γ t) / h ≤
          -2 * Real.pi - scalarMinimum B.family t * loopFamilyLeastArea B.family.metric γ t / 2 +
            (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) t + ε) :=
  rfs_csf_immersed_area_of_continuousOn_leastArea_of_minimalDiskAreaVariation B γ hγ hi
    (continuousOn_loopFamilyLeastArea_of_contractible B γ hγ hctr) hvar

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/LoopFamilyContinuity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/LeastAreaConvergence.lean ======
section


noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
private theorem deriv_embeddedLoopFamily_eq_fderivWithin {N : ℕ}
    (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    (γ : ℝ → ContinuousFreeLoop M) {J : Set ℝ}
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) J)
    (x t : ℝ) (ht : t ∈ J) :
    deriv (fun s : ℝ => e.map (γ t (s : Surgery.Topology.Circle))) x =
      fderivWithin ℝ (fun p : ℝ × ℝ => e.map (γ p.2 (p.1 : Surgery.Topology.Circle)))
        (univ ×ˢ J) (x, t) (1, 0) := by
  have hG : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => e.map (γ p.2 (p.1 : Surgery.Topology.Circle))) (univ ×ˢ J) :=
    contMDiffOn_iff_contDiffOn.mp
      ((e.smooth.contMDiffOn (s := univ)).comp hγ fun p _ => mem_univ _)
  have hd := ((hG.contDiffWithinAt (x := (x, t)) ⟨mem_univ x, ht⟩).differentiableWithinAt
    (by simp)).hasFDerivWithinAt
  have hι : HasDerivWithinAt (fun s : ℝ => (s, t)) (1, 0) univ x :=
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t).hasDerivAt.hasDerivWithinAt
  exact (hd.comp_hasDerivWithinAt (t := (univ : Set ℝ) ×ˢ J) x hι
    (fun s (_ : s ∈ (univ : Set ℝ)) => ⟨mem_univ _, ht⟩)).hasDerivAt univ_mem |>.deriv

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [CompactSpace M]

theorem uniform_loopFamilyLeastArea_of_uniform_c1
    (D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hg : DifferentialGeometry.Geometry.Curvature.MetricFamilySmoothOn D g)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.carrier) {N : ℕ}
    (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    (γ : ℝ → ContinuousFreeLoop M) (γseq : ℕ → ℝ → ContinuousFreeLoop M)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hγseq : ∀ j, (curveOfLoopFamily (γseq j)).SmoothOn (I := I) (Icc a b))
    (hctr : ∀ t ∈ Icc a b, IsContractibleLoop (γ t))
    (hctrseq : ∀ j t, t ∈ Icc a b → IsContractibleLoop (γseq j t))
    (hconv : ∀ ε > 0, ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ m : ℕ, m ≤ 1 →
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b,
        ‖iteratedFDerivWithin ℝ m
            (fun q : ℝ × ℝ => e.map (γseq j q.2 (q.1 : Surgery.Topology.Circle)))
            (univ ×ˢ Icc a b) p -
          iteratedFDerivWithin ℝ m
            (fun q : ℝ × ℝ => e.map (γ q.2 (q.1 : Surgery.Topology.Circle)))
            (univ ×ˢ Icc a b) p‖ < ε) :
    ∀ ε > 0, ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ t ∈ Icc a b,
      |loopFamilyLeastArea g (γseq j) t - loopFamilyLeastArea g γ t| < ε := by
  classical
  let _ : Nonempty M := ⟨γ a 0⟩
  obtain ⟨Γ, hΓ, hΓeq⟩ := exists_continuousOn_contractibleRegularLoop_family γ hγ hctr
  choose Γseq hΓseq hΓseqeq using fun j =>
    exists_continuousOn_contractibleRegularLoop_family (γseq j) (hγseq j) (hctrseq j)
  have hjets : ∀ ε > 0, ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ t ∈ Icc a b,
      dist (Width.embeddingFirstJet e (Γseq j t).1)
        (Width.embeddingFirstJet e (Γ t).1) < ε := by
    intro ε hε
    obtain ⟨j₀, hj₀⟩ := hconv ε hε
    refine ⟨j₀, fun j hj t ht => (ContinuousMap.dist_lt_iff hε).mpr ?_⟩
    intro x
    change dist
      (e.map ((Γseq j t).1.toContinuousLoop (x.1 : Surgery.Topology.Circle)),
        deriv (e.map ∘ Width.loopLift (Γseq j t).1.toContinuousLoop) x.1)
      (e.map ((Γ t).1.toContinuousLoop (x.1 : Surgery.Topology.Circle)),
        deriv (e.map ∘ Width.loopLift (Γ t).1.toContinuousLoop) x.1) < ε
    rw [hΓseqeq j t ht, hΓeq t ht, Prod.dist_eq, max_lt_iff]
    constructor
    · have hv := hj₀ j hj 0 (by omega) (x.1, t) ⟨x.2, ht⟩
      simpa only [← dist_eq_norm, dist_iteratedFDerivWithin_zero] using hv
    · change dist (deriv (fun s : ℝ => e.map (γseq j t (s : Surgery.Topology.Circle))) x.1)
        (deriv (fun s : ℝ => e.map (γ t (s : Surgery.Topology.Circle))) x.1) < ε
      rw [deriv_embeddedLoopFamily_eq_fderivWithin e (γseq j) (hγseq j) x.1 t ht,
        deriv_embeddedLoopFamily_eq_fderivWithin e γ hγ x.1 t ht]
      have hu : UniqueDiffWithinAt ℝ ((univ : Set ℝ) ×ˢ Icc a b) (x.1, t) :=
        (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hab)) (x.1, t) ⟨mem_univ _, ht⟩
      have hd := hj₀ j hj 1 le_rfl (x.1, t) ⟨x.2, ht⟩
      rw [← dist_eq_norm, dist_iteratedFDerivWithin_one _ _ hu hu, dist_eq_norm] at hd
      refine lt_of_le_of_lt ?_ hd
      rw [dist_eq_norm, ← sub_apply]
      simpa using (ContinuousLinearMap.le_opNorm
        (fderivWithin ℝ
          (fun q : ℝ × ℝ => e.map (γseq j q.2 (q.1 : Surgery.Topology.Circle)))
          (univ ×ˢ Icc a b) (x.1, t) -
        fderivWithin ℝ
          (fun q : ℝ × ℝ => e.map (γ q.2 (q.1 : Surgery.Topology.Circle)))
          (univ ×ˢ Icc a b) (x.1, t)) (1, 0))
  obtain harea := Width.uniform_regularLeastArea_of_uniform_embeddingFirstJet
    D g hg hreg e Γ Γseq hΓ hjets
  intro ε hε
  obtain ⟨j₀, hj₀⟩ := harea ε hε
  refine ⟨j₀, fun j hj t ht => ?_⟩
  simpa only [Width.regularLeastArea, Width.leastArea, hΓseqeq j t ht, hΓeq t ht,
    loopFamilyLeastArea] using hj₀ j hj t ht

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/LeastAreaConvergence.lean ======
