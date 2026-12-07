-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/BoundaryCollar/CurveUniqueness.lean, DifferentialGeometry/Topology/Manifold/BoundaryCollar/EuclideanFlow.lean, DifferentialGeometry/Topology/Manifold/BoundaryCollar/Extension.lean, DifferentialGeometry/Topology/Manifold/BoundaryCollar/NormalCoordinates.lean, DifferentialGeometry/Topology/Manifold/PartialDiffeomorph/SmoothInverse.lean, DifferentialGeometry/Topology/Manifold/BoundaryCollar/FlowBox.lean, DifferentialGeometry/Topology/Manifold/BoundaryCollar/PositiveFlowBox.lean, DifferentialGeometry/Topology/Manifold/BoundaryCollar/HalfSpaceFlowBox.lean, DifferentialGeometry/Topology/Manifold/BoundaryCollar/FlowInverse.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Submission.DG.Topology.Manifold.BoundaryCollar.ChartField
import Submission.DG.Analysis.ODE.Flow.CompactSupport
import Submission.DG.Analysis.Calculus.SmoothExtension.BorelHalfLine.Parametric
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Submission.DG.Topology.Manifold.InverseFunction
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/BoundaryCollar/CurveUniqueness.lean ======
section


open Set Function Filter Manifold
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Manifold.BoundaryCollar

private theorem hasDerivWithinAt_chartField
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]
    (p : M) {V : (y : M) → TangentSpace I y} {γ : ℝ → M} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ V s) {t : ℝ} (ht : t ∈ s)
    (hsrc : γ t ∈ (extChartAt I p).source) :
    HasDerivWithinAt ((extChartAt I p) ∘ γ)
      (chartField I p V (extChartAt I p (γ t))) s t := by
  have hsrc' : γ t ∈ (chartAt H p).source := by simpa only [extChartAt_source] using hsrc
  have he : chartField I p V (extChartAt I p (γ t)) =
      (show E →L[ℝ] E from mfderiv I 𝓘(ℝ, E) (extChartAt I p) (γ t)) (V (γ t)) := by
    let Q : M → E := fun y => (mfderiv I 𝓘(ℝ, E) (extChartAt I p) y) (V y)
    have hh : chartField I p V (extChartAt I p (γ t)) =
        Q ((extChartAt I p).symm (extChartAt I p (γ t))) :=
      chartField_eq_mfderiv I p V ((extChartAt I p).map_source hsrc)
    rw [(extChartAt I p).left_inv hsrc] at hh
    exact hh
  apply hasDerivWithinAt_iff_hasFDerivWithinAt.mpr
  apply HasMFDerivWithinAt.hasFDerivWithinAt
  apply (HasMFDerivWithinAt.comp t ((mdifferentiableAt_extChartAt (I := I) hsrc').hasMFDerivAt.hasMFDerivWithinAt)
    (hγ t ht) (Set.subset_preimage_image _ _)).congr_mfderiv
  apply ContinuousLinearMap.ext
  intro a
  change ℝ at a
  let L : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) (extChartAt I p) (γ t)
  let v : E := V (γ t)
  change L (a • v) = a • chartField I p V (extChartAt I p (γ t))
  rw [map_smul]
  exact congrArg (fun w : E => a • w) he.symm

theorem isMIntegralCurveOn_Icc_local_unique
    {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    {V : (y : M) → TangentSpace (𝓡∂ n) y}
    (hV : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle (𝓡∂ n) M)))
    {b : ℝ} (hb : 0 < b) {γ η : ℝ → M}
    (hγ : IsMIntegralCurveOn γ V (Icc (0 : ℝ) b))
    (hη : IsMIntegralCurveOn η V (Icc (0 : ℝ) b)) (he : γ 0 = η 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ b ∧ EqOn γ η (Icc (0 : ℝ) δ) := by
  let I := 𝓡∂ n
  let p := γ 0
  let e := extChartAt I p
  let X := e ∘ γ
  let Y := e ∘ η
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) b := ⟨le_rfl, hb.le⟩
  have hdiff : ContDiffWithinAt ℝ 1 (chartField I p V) (range I) (e p) :=
    (((contDiffOn_chartField I p hV) (e p) (mem_extChartAt_target p)).mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin p)).of_le (by norm_num)
  obtain ⟨K, S, hS, hLip⟩ := hdiff.exists_lipschitzOnWith I.convex_range
  have hγsrc : ∀ᶠ t in 𝓝[Icc (0 : ℝ) b] 0, γ t ∈ e.source :=
    (hγ.continuousWithinAt hzero) (extChartAt_source_mem_nhds p)
  have hηsrc : ∀ᶠ t in 𝓝[Icc (0 : ℝ) b] 0, η t ∈ e.source := by
    apply (hη.continuousWithinAt hzero)
    rw [← he]
    exact extChartAt_source_mem_nhds p
  have hX : ContinuousWithinAt X (Icc (0 : ℝ) b) 0 :=
    (continuousAt_extChartAt p).comp_continuousWithinAt (hγ.continuousWithinAt hzero)
  have hY : ContinuousWithinAt Y (Icc (0 : ℝ) b) 0 := by
    apply ContinuousAt.comp_continuousWithinAt _ (hη.continuousWithinAt hzero)
    rw [← he]
    exact continuousAt_extChartAt p
  have hXmem : ∀ᶠ t in 𝓝[Icc (0 : ℝ) b] 0, X t ∈ S :=
    (hX.tendsto_nhdsWithin (t := range I) (fun t _ => ⟨chartAt _ p (γ t), rfl⟩)) hS
  have hYmem : ∀ᶠ t in 𝓝[Icc (0 : ℝ) b] 0, Y t ∈ S := by
    apply (hY.tendsto_nhdsWithin (t := range I) (fun t _ => ⟨chartAt _ p (η t), rfl⟩))
    simpa only [Y, comp_apply, ← he] using hS
  obtain ⟨r, hr, hgood⟩ := Metric.mem_nhdsWithin_iff.mp
    (hγsrc.and (hηsrc.and (hXmem.and hYmem)))
  let δ := min (b / 2) (r / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδb : δ ≤ b := (min_le_left _ _).trans (by linarith)
  have hδr : δ < r := (min_le_right _ _).trans_lt (by linarith)
  have hsub : Icc (0 : ℝ) δ ⊆ Icc (0 : ℝ) b := Icc_subset_Icc le_rfl hδb
  have hsmall : ∀ t ∈ Icc (0 : ℝ) δ,
      γ t ∈ e.source ∧ η t ∈ e.source ∧ X t ∈ S ∧ Y t ∈ S := by
    intro t ht
    apply hgood
    refine ⟨?_, hsub ht⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have htime : ∀ t ∈ Ico (0 : ℝ) δ, Icc (0 : ℝ) b ∈ 𝓝[Ici t] t := by
    intro t ht
    exact mem_of_superset (Icc_mem_nhdsGE (ht.2.trans_le hδb))
      (Icc_subset_Icc ht.1 le_rfl)
  have hXd : ∀ t ∈ Ico (0 : ℝ) δ,
      HasDerivWithinAt X (chartField I p V (X t)) (Ici t) t := by
    intro t ht
    exact (hasDerivWithinAt_chartField I p hγ (hsub ⟨ht.1, ht.2.le⟩)
      (hsmall t ⟨ht.1, ht.2.le⟩).1).mono_of_mem_nhdsWithin (htime t ht)
  have hYd : ∀ t ∈ Ico (0 : ℝ) δ,
      HasDerivWithinAt Y (chartField I p V (Y t)) (Ici t) t := by
    intro t ht
    exact (hasDerivWithinAt_chartField I p hη (hsub ⟨ht.1, ht.2.le⟩)
      (hsmall t ⟨ht.1, ht.2.le⟩).2.1).mono_of_mem_nhdsWithin (htime t ht)
  have hXY : EqOn X Y (Icc (0 : ℝ) δ) :=
    ODE_solution_unique_of_mem_Icc_right (fun _ _ => hLip)
      ((continuousOn_extChartAt p).comp (hγ.continuousOn.mono hsub)
        (fun t ht => (hsmall t ht).1)) hXd
      (fun t ht => (hsmall t ⟨ht.1, ht.2.le⟩).2.2.1)
      ((continuousOn_extChartAt p).comp (hη.continuousOn.mono hsub)
        (fun t ht => (hsmall t ht).2.1)) hYd
      (fun t ht => (hsmall t ⟨ht.1, ht.2.le⟩).2.2.2) (congrArg e he)
  refine ⟨δ, hδ, hδb, ?_⟩
  intro t ht
  exact e.injOn (hsmall t ht).1 (hsmall t ht).2.1 (hXY ht)

theorem isMIntegralCurveOn_Icc_unique_of_interior
    {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [T2Space M]
    {V : (y : M) → TangentSpace (𝓡∂ n) y}
    (hV : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle (𝓡∂ n) M)))
    {b : ℝ} (hb : 0 < b) {γ η : ℝ → M}
    (hγ : IsMIntegralCurveOn γ V (Icc (0 : ℝ) b))
    (hη : IsMIntegralCurveOn η V (Icc (0 : ℝ) b))
    (hi : ∀ t ∈ Ioo (0 : ℝ) b, (𝓡∂ n).IsInteriorPoint (γ t))
    (he : γ 0 = η 0) : EqOn γ η (Icc (0 : ℝ) b) := by
  obtain ⟨δ, hδ, hδb, hlocal⟩ := isMIntegralCurveOn_Icc_local_unique hV hb hγ hη he
  have htime : δ / 2 ∈ Ioo (0 : ℝ) b := ⟨by positivity, by linarith⟩
  have hsame : γ (δ / 2) = η (δ / 2) := hlocal ⟨by positivity, by linarith⟩
  have hopen : EqOn γ η (Ioo (0 : ℝ) b) :=
    isMIntegralCurveOn_Ioo_eqOn_of_contMDiff htime hi (hV.of_le (by norm_num))
      (hγ.mono Ioo_subset_Icc_self) (hη.mono Ioo_subset_Icc_self) hsame
  apply hopen.of_subset_closure hγ.continuousOn hη.continuousOn Ioo_subset_Icc_self
  rw [closure_Ioo hb.ne]

private theorem isMIntegralCurveOn_reverse
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H)
    {V : (y : M) → TangentSpace I y} {γ : ℝ → M} {b : ℝ}
    (hγ : IsMIntegralCurveOn γ V (Icc (0 : ℝ) b)) :
    IsMIntegralCurveOn (fun t => γ (b - t)) (-V) (Icc (0 : ℝ) b) := by
  have hh := ((hγ.comp_mul (-1)).comp_add (-b)).mono
    (show Icc (0 : ℝ) b ⊆ {t | (t + -b) * -1 ∈ Icc (0 : ℝ) b} from by
      intro t ht
      change 0 ≤ (t + -b) * -1 ∧ (t + -b) * -1 ≤ b
      constructor <;> linarith [ht.1, ht.2])
  simpa only [comp_def, mul_neg_one, neg_add, neg_neg, neg_add_eq_sub, neg_one_smul] using hh

theorem isMIntegralCurveOn_Icc_unique_of_interior_of_eq_right
    {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [T2Space M]
    {V : (y : M) → TangentSpace (𝓡∂ n) y}
    (hV : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle (𝓡∂ n) M)))
    {b : ℝ} (hb : 0 < b) {γ η : ℝ → M}
    (hγ : IsMIntegralCurveOn γ V (Icc (0 : ℝ) b))
    (hη : IsMIntegralCurveOn η V (Icc (0 : ℝ) b))
    (hi : ∀ t ∈ Ioo (0 : ℝ) b, (𝓡∂ n).IsInteriorPoint (γ t))
    (he : γ b = η b) : EqOn γ η (Icc (0 : ℝ) b) := by
  obtain ⟨δ, hδ, hδb, hlocal⟩ := isMIntegralCurveOn_Icc_local_unique hV.neg_section hb
    (isMIntegralCurveOn_reverse (𝓡∂ n) hγ) (isMIntegralCurveOn_reverse (𝓡∂ n) hη)
    (by simpa only [sub_zero] using he)
  have htime : b - δ / 2 ∈ Ioo (0 : ℝ) b := ⟨by linarith, by linarith⟩
  have hsame : γ (b - δ / 2) = η (b - δ / 2) := hlocal ⟨by positivity, by linarith⟩
  have hopen : EqOn γ η (Ioo (0 : ℝ) b) :=
    isMIntegralCurveOn_Ioo_eqOn_of_contMDiff htime hi (hV.of_le (by norm_num))
      (hγ.mono Ioo_subset_Icc_self) (hη.mono Ioo_subset_Icc_self) hsame
  apply hopen.of_subset_closure hγ.continuousOn hη.continuousOn Ioo_subset_Icc_self
  rw [closure_Ioo hb.ne]

end DifferentialGeometry.Manifold.BoundaryCollar
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BoundaryCollar/CurveUniqueness.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/BoundaryCollar/EuclideanFlow.lean ======
section


open Set Function Manifold Filter
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Manifold.BoundaryCollar

theorem exists_complete_smooth_flow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (g : E → E) (hg : ContDiff ℝ ∞ g) (hgK : HasCompactSupport g) :
    ∃ Φ : E × ℝ → E, ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (x, 0) = x) ∧
      (∀ x s t, Φ (Φ (x, s), t) = Φ (x, s + t)) ∧
      (∀ t, Injective (fun x => Φ (x, t))) ∧
      ∀ x t, HasDerivAt (fun s => Φ (x, s)) (g (Φ (x, t))) t := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let V : (x : E) → TangentSpace 𝓘(ℝ, E) x := g
  have hV : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hg
  let hc := DifferentialGeometry.Analysis.ODE.exists_globalIntegralCurve_of_compactSupport V hV hgK
  let Φ : E × ℝ → E := fun p => DifferentialGeometry.Analysis.ODE.curveAt V hc p.1 p.2
  have hΦ : ContDiff ℝ ∞ Φ := by
    have hh := (DifferentialGeometry.Analysis.ODE.contMDiff_globalFlow_joint_of_compactSupport
      V hV hgK).comp (contMDiff_snd.prodMk contMDiff_fst)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hh
    exact contMDiff_iff_contDiff.mp hh
  refine ⟨Φ, hΦ, DifferentialGeometry.Analysis.ODE.curveAt_zero V hc, ?_, ?_, ?_⟩
  · intro x s t
    exact (DifferentialGeometry.Analysis.ODE.curveAt_add V
      (hV.of_le (by norm_num)) hc x s t).symm
  · exact DifferentialGeometry.Analysis.ODE.curveAt_injective V (hV.of_le (by norm_num)) hc
  · intro x t
    have hd : HasFDerivAt (fun s => Φ (x, s))
        ((1 : ℝ →L[ℝ] ℝ).smulRight (g (Φ (x, t)))) t := by
      exact (DifferentialGeometry.Analysis.ODE.curveAt_integralCurve V hc x t).hasFDerivAt
    simpa using hd.hasDerivAt

end DifferentialGeometry.Manifold.BoundaryCollar
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BoundaryCollar/EuclideanFlow.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/BoundaryCollar/Extension.lean ======
section


open Set Function Topology Filter
open scoped ContDiff
set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Manifold.BoundaryCollar

private theorem exists_cutoff_smul_contDiffOn
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f (s ∩ U)) :
    ∃ g : E → F, ContDiffOn ℝ ∞ g s ∧ HasCompactSupport g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let φ : ContDiffBump x :=
    ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hφU : tsupport φ ⊆ U := by
    rw [φ.tsupport_eq]
    intro y hy
    apply hball
    rw [Metric.mem_ball]
    have hh : dist y x ≤ r / 2 := hy
    linarith
  let g : E → F := fun y => φ y • f y
  have hg : ContDiffOn ℝ ∞ g s := by
    intro y hy
    by_cases hyU : y ∈ U
    · exact φ.contDiff.contDiffWithinAt.smul
        ((contDiffWithinAt_inter (hU.mem_nhds hyU)).mp (hf y ⟨hy, hyU⟩))
    · have hyφ : y ∉ tsupport φ := fun hh => hyU (hφU hh)
      have heq : g =ᶠ[𝓝 y] (fun _ => 0) := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hyφ] with z hz
        change φ z • f z = 0
        rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
      exact (contDiffAt_const.congr_of_eventuallyEq heq).contDiffWithinAt
  refine ⟨g, hg, φ.hasCompactSupport.smul_right, ?_⟩
  filter_upwards [φ.eventuallyEq_one] with y hy
  change φ y • f y = f y
  rw [hy]
  exact one_smul ℝ _

theorem exists_contDiff_halfSpace_extension
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set (ℝ × E)} (hU : IsOpen U) {z : E} (hz : (0, z) ∈ U)
    {f : ℝ × E → F}
    (hf : ContDiffOn ℝ ∞ f ((Ici (0 : ℝ) ×ˢ (univ : Set E)) ∩ U)) :
    ∃ g : ℝ × E → F, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      g =ᶠ[𝓝[Ici (0 : ℝ) ×ˢ (univ : Set E)] (0, z)] f := by
  obtain ⟨f₀, hf₀, _, he₀⟩ := exists_cutoff_smul_contDiffOn hU hz hf
  obtain ⟨G, V, hV, hG, heG⟩ := DifferentialGeometry.Analysis.borel_halfLine_extend_param
    (fun t x => f₀ (t, x)) univ z (by simp) hf₀
  obtain ⟨W, hWV, hW, hzW⟩ := mem_nhds_iff.mp hV
  have hGW : ContDiffOn ℝ ∞ (uncurry G) ((univ : Set ℝ) ×ˢ W) :=
    hG.mono (prod_mono_right hWV)
  obtain ⟨g, hg, hgK, heg⟩ := exists_cutoff_smul_contDiffOn (s := univ) (f := uncurry G)
    (isOpen_univ.prod hW) (show (0, z) ∈ (univ : Set ℝ) ×ˢ W from ⟨mem_univ _, hzW⟩)
    (by simpa only [univ_inter] using hGW)
  refine ⟨g, contDiffOn_univ.mp hg, hgK, ?_⟩
  have hWVnhds : (univ : Set ℝ) ×ˢ W ∈ 𝓝 ((0 : ℝ), z) :=
    (isOpen_univ.prod hW).mem_nhds ⟨mem_univ _, hzW⟩
  filter_upwards [heg.filter_mono nhdsWithin_le_nhds, he₀.filter_mono nhdsWithin_le_nhds,
    Filter.Eventually.filter_mono nhdsWithin_le_nhds hWVnhds, self_mem_nhdsWithin]
    with p hpg hp₀ hpW hpH
  exact hpg.trans ((heG p.1 hpH.1 p.2 (hWV hpW.2)).trans hp₀)

end DifferentialGeometry.Manifold.BoundaryCollar
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BoundaryCollar/Extension.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/BoundaryCollar/NormalCoordinates.lean ======
section


open Set Function Topology Filter Manifold WithLp
open scoped ContDiff
set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Manifold.BoundaryCollar


def normalSplit (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ]
    (ℝ × EuclideanSpace ℝ (Fin n)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (v 0, toLp 2 (fun i => v i.succ))
      invFun := fun p => toLp 2 (Fin.cons p.1 (ofLp p.2))
      left_inv := by
        intro v
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      right_inv := by intro p; rfl
      map_add' := by intro v w; rfl
      map_smul' := by intro c v; rfl }


@[simp] theorem normalSplit_fst (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    (normalSplit n v).1 = v 0 := rfl


@[simp] theorem normalSplit_symm_zero (n : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    (normalSplit n).symm p 0 = p.1 := rfl


theorem normalSplit_symm_mem_range_iff (n : ℕ) (q : ℝ × EuclideanSpace ℝ (Fin n)) :
    (normalSplit n).symm q ∈ range (𝓡∂ (n + 1)) ↔ 0 ≤ q.1 := by
  rw [range_modelWithCornersEuclideanHalfSpace]
  rfl

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]


def normalChartField (p : M) (V : (y : M) → TangentSpace (𝓡∂ (n + 1)) y) :
    (ℝ × EuclideanSpace ℝ (Fin n)) → ℝ × EuclideanSpace ℝ (Fin n) :=
  fun q => normalSplit n (chartField (𝓡∂ (n + 1)) p V ((normalSplit n).symm q))


theorem normalSplit_extChartAt_boundary [IsManifold (𝓡∂ (n + 1)) 1 M]
    {p : M} (hp : (𝓡∂ (n + 1)).IsBoundaryPoint p) :
    normalSplit n (extChartAt (𝓡∂ (n + 1)) p p) =
      (0, (normalSplit n (extChartAt (𝓡∂ (n + 1)) p p)).2) := by
  apply Prod.ext
  · exact (chartHeight_eq_zero_iff p (mem_chart_source _ p)).mpr hp
  · rfl

theorem exists_normalChartField_neighborhood [IsManifold (𝓡∂ (n + 1)) ∞ M]
    {p : M} (hp : (𝓡∂ (n + 1)).IsBoundaryPoint p)
    {V : (y : M) → TangentSpace (𝓡∂ (n + 1)) y}
    (hV : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle (𝓡∂ (n + 1)) M)))
    (hpos : 0 < (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))) (V p)) :
    ∃ U : Set (ℝ × EuclideanSpace ℝ (Fin n)), IsOpen U ∧
      (0, (normalSplit n (extChartAt (𝓡∂ (n + 1)) p p)).2) ∈ U ∧
      ContDiffOn ℝ ∞ (normalChartField p V)
        ((Ici (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) ∩ U) ∧
      (∀ q ∈ (Ici (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) ∩ U,
        (normalSplit n).symm q ∈ (extChartAt (𝓡∂ (n + 1)) p).target) ∧
      0 < (normalChartField p V
        (0, (normalSplit n (extChartAt (𝓡∂ (n + 1)) p p)).2)).1 := by
  let I := 𝓡∂ (n + 1)
  let a := extChartAt I p p
  have ha := normalSplit_extChartAt_boundary hp
  obtain ⟨B, hB, hBT⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (extChartAt_target_mem_nhdsWithin (I := I) p)
  obtain ⟨O, hOB, hO, haO⟩ := mem_nhds_iff.mp hB
  let U := (normalSplit n).symm ⁻¹' O
  have hU : IsOpen U := hO.preimage (normalSplit n).symm.continuous
  have h0U : (0, (normalSplit n a).2) ∈ U := by
    rw [← ha]
    change (normalSplit n).symm (normalSplit n a) ∈ O
    simpa only [(normalSplit n).symm_apply_apply] using haO
  have hmaps : MapsTo (normalSplit n).symm
      ((Ici (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) ∩ U)
      (extChartAt I p).target := by
    intro q hq
    exact hBT ⟨hOB hq.2, (normalSplit_symm_mem_range_iff n q).mpr hq.1.1⟩
  refine ⟨U, hU, h0U, ?_, hmaps, ?_⟩
  · exact (normalSplit n).contDiff.comp_contDiffOn
      ((contDiffOn_chartField I p hV).comp (normalSplit n).symm.contDiff.contDiffOn hmaps)
  · rw [← ha]
    change 0 < (normalSplit n (chartField I p V ((normalSplit n).symm (normalSplit n a)))).1
    rw [(normalSplit n).symm_apply_apply, normalSplit_fst, chartField_self]
    exact hpos

end DifferentialGeometry.Manifold.BoundaryCollar
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BoundaryCollar/NormalCoordinates.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/PartialDiffeomorph/SmoothInverse.lean ======
section


open Set Manifold
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Manifold.PartialDiffeomorph

theorem contDiffOn_symm_of_partialDiffeomorph
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F 1) {k : ℕ∞ω}
    (he : ContDiffOn ℝ k e e.source) : ContDiffOn ℝ k e.symm e.target := by
  intro y hy
  have hx : e.symm y ∈ e.source := e.toPartialEquiv.map_target hy
  let A : E ≃L[ℝ] F := (e.isLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) 1 hx).mfderivToContinuousLinearEquiv (by norm_num)
  have hA : A.toContinuousLinearMap = fderiv ℝ e (e.symm y) := by
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) e (e.symm y) = fderiv ℝ e (e.symm y)
    exact mfderiv_eq_fderiv
  have hd : HasFDerivAt e A.toContinuousLinearMap (e.symm y) := by
    rw [hA]
    exact ((contMDiffAt_iff_contDiffAt.mp
      (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hx))).differentiableAt
        (by norm_num)).hasFDerivAt
  exact (e.toOpenPartialHomeomorph.contDiffAt_symm hy hd
    (he.contDiffAt (e.open_source.mem_nhds hx))).contDiffWithinAt

end DifferentialGeometry.Manifold.PartialDiffeomorph
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/PartialDiffeomorph/SmoothInverse.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/BoundaryCollar/FlowBox.lean ======
section


open Set Function Manifold Filter
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Manifold.BoundaryCollar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


def flowBoxLinear (v : ℝ × E) (hv : v.1 ≠ 0) : (ℝ × E) ≃L[ℝ] (ℝ × E) where
  toFun p := (p.1 * v.1, p.1 • v.2 + p.2)
  invFun q := (q.1 / v.1, q.2 - (q.1 / v.1) • v.2)
  left_inv p := by simp [hv]
  right_inv p := by simp [hv]
  map_add' p q := by
    apply Prod.ext
    · exact add_mul _ _ _
    · simp only [Prod.snd_add, Prod.fst_add, add_smul]
      abel
  map_smul' a p := by
    apply Prod.ext
    · change (a * p.1) * v.1 = a * (p.1 * v.1)
      ring
    · change (a * p.1) • v.2 + a • p.2 = a • (p.1 • v.2 + p.2)
      rw [smul_add, mul_smul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem flowBoxLinear_apply (v : ℝ × E) (hv : v.1 ≠ 0) (p : ℝ × E) :
    flowBoxLinear v hv p = (p.1 * v.1, p.1 • v.2 + p.2) := rfl

@[simp]
theorem flowBoxLinear_symm_apply (v : ℝ × E) (hv : v.1 ≠ 0) (p : ℝ × E) :
    (flowBoxLinear v hv).symm p = (p.1 / v.1, p.2 - (p.1 / v.1) • v.2) := rfl

theorem hasFDerivAt_flowBox {Φ : (ℝ × E) × ℝ → ℝ × E}
    (hΦ : ContDiff ℝ ∞ Φ) (hzero : ∀ y, Φ (y, 0) = y)
    {g : ℝ × E → ℝ × E} {z : E}
    (hder : HasDerivAt (fun t => Φ ((0, z), t)) (g (0, z)) 0)
    (hg : (g (0, z)).1 ≠ 0) :
    HasFDerivAt (fun p : ℝ × E => Φ ((0, p.2), p.1))
      (flowBoxLinear (g (0, z)) hg).toContinuousLinearMap (0, z) := by
  let Ψ : ℝ × E → ℝ × E := fun p => Φ ((0, p.2), p.1)
  have hΨ : ContDiff ℝ ∞ Ψ := hΦ.comp ((contDiff_const.prodMk contDiff_snd).prodMk contDiff_fst)
  have hd : HasFDerivAt Ψ (fderiv ℝ Ψ (0, z)) (0, z) :=
    (hΨ.differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have htime := hd.comp (f := fun t : ℝ => (t, z)) (0 : ℝ)
    ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).prodMk (hasFDerivAt_const (𝕜 := ℝ) z (0 : ℝ)))
  have hspace := hd.comp (f := fun w : E => ((0 : ℝ), w)) z
    ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z))
  have ht : (fderiv ℝ Ψ (0, z)).comp
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E)) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (g (0, z)) := htime.unique hder.hasFDerivAt
  have hs : (fderiv ℝ Ψ (0, z)).comp
      ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) =
      (0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E) := by
    have he : Ψ ∘ (fun w : E => ((0 : ℝ), w)) =
        ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E) : E → ℝ × E) := by
      funext w
      exact hzero (0, w)
    rw [he] at hspace
    exact hspace.unique ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)).hasFDerivAt
  convert hd using 1
  apply ContinuousLinearMap.ext
  intro p
  have ht' := congrArg (fun L : ℝ →L[ℝ] (ℝ × E) => L p.1) ht
  have hs' := congrArg (fun L : E →L[ℝ] (ℝ × E) => L p.2) hs
  change (fderiv ℝ Ψ (0, z)) (p.1, 0) = p.1 • g (0, z) at ht'
  change (fderiv ℝ Ψ (0, z)) (0, p.2) = (0, p.2) at hs'
  change (p.1 * (g (0, z)).1, p.1 • (g (0, z)).2 + p.2) = (fderiv ℝ Ψ (0, z)) p
  rw [show p = (p.1, 0) + (0, p.2) by ext <;> simp, map_add, ht', hs']
  ext <;> simp [smul_eq_mul]

theorem exists_flowBox_of_flow [CompleteSpace E]
    {Φ : (ℝ × E) × ℝ → ℝ × E} (hΦ : ContDiff ℝ ∞ Φ)
    (hzero : ∀ y, Φ (y, 0) = y) {g : ℝ × E → ℝ × E} {z : E}
    (hder : HasDerivAt (fun t => Φ ((0, z), t)) (g (0, z)) 0)
    (hg : (g (0, z)).1 ≠ 0) :
    ∃ e : PartialDiffeomorph 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E) (ℝ × E) (ℝ × E) 1,
      (0, z) ∈ e.source ∧ (e : ℝ × E → ℝ × E) = fun p => Φ ((0, p.2), p.1) := by
  apply exists_partialDiffeomorph_of_contDiffAt (flowBoxLinear (g (0, z)) hg)
  · exact (hΦ.comp ((contDiff_const.prodMk contDiff_snd).prodMk contDiff_fst)).contDiffAt.of_le
      (by norm_num)
  · exact hasFDerivAt_flowBox hΦ hzero hder hg

end DifferentialGeometry.Manifold.BoundaryCollar
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BoundaryCollar/FlowBox.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/BoundaryCollar/PositiveFlowBox.lean ======
section


open Set Function Manifold Filter
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Manifold.BoundaryCollar

theorem exists_positive_flowBox_of_flow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Φ : (ℝ × E) × ℝ → ℝ × E} (hΦ : ContDiff ℝ ∞ Φ)
    (hzero : ∀ y, Φ (y, 0) = y) {g : ℝ × E → ℝ × E}
    (hg : Continuous g)
    (hder : ∀ x t, HasDerivAt (fun s => Φ (x, s)) (g (Φ (x, t))) t)
    {z : E} (hpos : 0 < (g (0, z)).1)
    {N : Set (ℝ × E)} (hN : N ∈ 𝓝 ((0 : ℝ), z)) :
    ∃ e : PartialDiffeomorph 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E) (ℝ × E) (ℝ × E) 1,
      (0, z) ∈ e.source ∧ (e : ℝ × E → ℝ × E) = (fun p => Φ ((0, p.2), p.1)) ∧
      e.target ⊆ N ∧
      (∀ p ∈ e.source, 0 ≤ (e p).1 ↔ 0 ≤ p.1) ∧
      (∀ p ∈ e.source, (e p).1 = 0 ↔ p.1 = 0) ∧
      ∀ p ∈ e.source, ∀ t ∈ Icc (0 : ℝ) p.1,
        Φ ((0, p.2), t) ∈ N ∧ 0 ≤ (Φ ((0, p.2), t)).1 := by
  let Ψ : ℝ × E → ℝ × E := fun p => Φ ((0, p.2), p.1)
  have hΨ : ContDiff ℝ ∞ Ψ := hΦ.comp ((contDiff_const.prodMk contDiff_snd).prodMk contDiff_fst)
  have hspeed : {x | 0 < (g x).1} ∈ 𝓝 ((0 : ℝ), z) :=
    (isOpen_lt continuous_const hg.fst).mem_nhds hpos
  have hstay : Ψ ⁻¹' (N ∩ {x | 0 < (g x).1}) ∈ 𝓝 ((0 : ℝ), z) := by
    apply hΨ.continuous.continuousAt.preimage_mem_nhds
    change N ∩ {x | 0 < (g x).1} ∈ 𝓝 (Φ ((0, z), 0))
    rw [hzero]
    exact inter_mem hN hspeed
  obtain ⟨T, hT, B, hB, hTB⟩ := mem_nhds_prod_iff.mp hstay
  obtain ⟨W, hWB, hW, hzW⟩ := mem_nhds_iff.mp hB
  obtain ⟨r, hr, hrT⟩ := Metric.mem_nhds_iff.mp hT
  let ε := r / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : ∀ w ∈ W, ∀ t ∈ Icc (-ε) ε,
      Ψ (t, w) ∈ N ∩ {x | 0 < (g x).1} := by
    intro w hw t ht
    apply hTB ⟨hrT ?_, hWB hw⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    dsimp [ε] at ht
    constructor <;> linarith [ht.1, ht.2]
  have h0 : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, hε.le⟩
  have hmono : ∀ w ∈ W, StrictMonoOn (fun t => (Ψ (t, w)).1) (Icc (-ε) ε) := by
    intro w hw
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((hΨ.continuous.comp (continuous_id.prodMk continuous_const)).fst.continuousOn)
    intro t ht
    have hd := (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt t (hder (0, w) t)
    change HasDerivAt (fun t => (Ψ (t, w)).1) (g (Ψ (t, w))).1 t at hd
    change 0 < deriv (fun t => (Ψ (t, w)).1) t
    rw [hd.deriv]
    exact (hsmall w hw t (interior_subset ht)).2
  obtain ⟨e, he, heq⟩ := exists_flowBox_of_flow hΦ hzero
    (by simpa only [hzero] using hder (0, z) 0) hpos.ne'
  let S : Set (ℝ × E) := Ioo (-ε) ε ×ˢ W
  have hS : IsOpen S := isOpen_Ioo.prod hW
  let e' := e.toOpenPartialHomeomorph.restrOpen S hS
  let e'' : PartialDiffeomorph 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E) (ℝ × E) (ℝ × E) 1 := {
    toPartialEquiv := e'.toPartialEquiv
    open_source := e'.open_source
    open_target := e'.open_target
    contMDiffOn_toFun := e.contMDiffOn_toFun.mono inter_subset_left
    contMDiffOn_invFun := e.contMDiffOn_invFun.mono inter_subset_left }
  have hsource (p : ℝ × E) (hp : p ∈ e''.source) : p.1 ∈ Icc (-ε) ε ∧ p.2 ∈ W :=
    ⟨⟨hp.2.1.1.le, hp.2.1.2.le⟩, hp.2.2⟩
  have heq' : (e'' : ℝ × E → ℝ × E) = Ψ := heq
  refine ⟨e'', ⟨he, ⟨by linarith, hε⟩, hzW⟩, heq', ?_, ?_, ?_, ?_⟩
  · intro y hy
    have hp := e''.toPartialEquiv.map_target hy
    have hh := hsmall (e''.symm y).2 (hsource _ hp).2 (e''.symm y).1 (hsource _ hp).1
    have hh' : e'' (e''.symm y) ∈ N := by rw [heq']; exact hh.1
    have hright : e'' (e''.symm y) = y := e''.toPartialEquiv.right_inv hy
    rwa [hright] at hh'
  · intro p hp
    have hh := (hmono p.2 (hsource p hp).2).le_iff_le h0 (hsource p hp).1
    simpa only [Ψ, hzero, heq'] using hh
  · intro p hp
    have hh := (hmono p.2 (hsource p hp).2).eq_iff_eq (hsource p hp).1 h0
    simpa only [Ψ, hzero, heq'] using hh
  · intro p hp t ht
    have htp : t ∈ Icc (-ε) ε := ⟨h0.1.trans ht.1, ht.2.trans (hsource p hp).1.2⟩
    refine ⟨(hsmall p.2 (hsource p hp).2 t htp).1, ?_⟩
    have hh := (hmono p.2 (hsource p hp).2).monotoneOn h0 htp ht.1
    simpa only [Ψ, hzero] using hh

end DifferentialGeometry.Manifold.BoundaryCollar
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BoundaryCollar/PositiveFlowBox.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/BoundaryCollar/HalfSpaceFlowBox.lean ======
section


open Set Function Manifold Filter
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Manifold.BoundaryCollar

theorem exists_inward_halfSpace_flowBox
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} (hU : IsOpen U) {z : E} (hz : (0, z) ∈ U)
    {f : ℝ × E → ℝ × E}
    (hf : ContDiffOn ℝ ∞ f ((Ici (0 : ℝ) ×ˢ (univ : Set E)) ∩ U))
    (hpos : 0 < (f (0, z)).1) :
    ∃ Φ : (ℝ × E) × ℝ → ℝ × E, ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (x, 0) = x) ∧
      (∀ x s t, Φ (Φ (x, s), t) = Φ (x, s + t)) ∧
      (∀ t, Injective (fun x => Φ (x, t))) ∧
      ∃ e : PartialDiffeomorph 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E) (ℝ × E) (ℝ × E) 1,
        (0, z) ∈ e.source ∧ (e : ℝ × E → ℝ × E) = (fun p => Φ ((0, p.2), p.1)) ∧
        e.target ⊆ U ∧
        (∀ p ∈ e.source, 0 ≤ (e p).1 ↔ 0 ≤ p.1) ∧
        (∀ p ∈ e.source, (e p).1 = 0 ↔ p.1 = 0) ∧
        ∀ p ∈ e.source, ∀ t ∈ Icc (0 : ℝ) p.1,
          Φ ((0, p.2), t) ∈ U ∧ 0 ≤ (Φ ((0, p.2), t)).1 ∧
          HasDerivAt (fun s => Φ ((0, p.2), s)) (f (Φ ((0, p.2), t))) t := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨g, hg, hgK, hgf⟩ := exists_contDiff_halfSpace_extension hU hz hf
  obtain ⟨Φ, hΦ, hzero, hadd, hinj, hder⟩ := exists_complete_smooth_flow g hg hgK
  have hgpos : 0 < (g (0, z)).1 := by
    rw [hgf.eq_of_nhdsWithin (by simp)]
    exact hpos
  obtain ⟨A, hA, hAgf⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hgf
  obtain ⟨e, he, heq, htarget, hhalf, hboundary, hpath⟩ :=
    exists_positive_flowBox_of_flow hΦ hzero hg.continuous hder hgpos
      (inter_mem (hU.mem_nhds hz) hA)
  refine ⟨Φ, hΦ, hzero, hadd, hinj, e, he, heq,
    fun y hy => (htarget hy).1, hhalf, hboundary, ?_⟩
  intro p hp t ht
  have hh := hpath p hp t ht
  refine ⟨hh.1.1, hh.2, ?_⟩
  rw [← hAgf ⟨hh.1.2, hh.2, mem_univ _⟩]
  exact hder (0, p.2) t

end DifferentialGeometry.Manifold.BoundaryCollar
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BoundaryCollar/HalfSpaceFlowBox.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/BoundaryCollar/FlowInverse.lean ======
section


open Set Function Topology Filter Manifold
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Manifold.BoundaryCollar

theorem exists_smooth_boundary_flow_rightInverse
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [T2Space M]
    {p : M} (hp : (𝓡∂ (n + 1)).IsBoundaryPoint p)
    {V : (y : M) → TangentSpace (𝓡∂ (n + 1)) y}
    (hV : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle (𝓡∂ (n + 1)) M)))
    (hpos : 0 < (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))) (V p))
    {U : Set M} (hU : IsOpen U) (hpU : p ∈ U) {ε : ℝ} (hε : 0 < ε)
    {F : M × ℝ → M}
    (hzero : ∀ q ∈ U, F (q, 0) = q)
    (hcurve : ∀ q ∈ U, IsMIntegralCurveOn (fun t => F (q, t)) V (Icc (0 : ℝ) ε))
    (hi : ∀ q ∈ U, ∀ t ∈ Ioc (0 : ℝ) ε, (𝓡∂ (n + 1)).IsInteriorPoint (F (q, t))) :
    ∃ O : TopologicalSpace.Opens M, p ∈ O ∧ ∃ R : M → M × ℝ,
      ContMDiffOn (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod 𝓘(ℝ, ℝ)) ∞ R O ∧
      ∀ y ∈ O, (R y).1 ∈ U ∧ (𝓡∂ (n + 1)).IsBoundaryPoint (R y).1 ∧
        (R y).2 ∈ Ico (0 : ℝ) ε ∧ F (R y) = y := by
  let I := 𝓡∂ (n + 1)
  let c := extChartAt I p
  let A := normalSplit n
  let C : M → ℝ × EuclideanSpace ℝ (Fin n) := fun y => A (c y)
  let z := (C p).2
  have hCp : C p = (0, z) := normalSplit_extChartAt_boundary hp
  obtain ⟨N, hN, h0N, hf, htarget, hnormal⟩ := exists_normalChartField_neighborhood hp hV hpos
  obtain ⟨Φ, hΦ, hΦzero, _, _, e, he, heq, _, hhalf, _, hpath⟩ :=
    exists_inward_halfSpace_flowBox hN h0N hf hnormal
  have hezero : e (0, z) = (0, z) := by rw [heq]; exact hΦzero (0, z)
  have hztarget : (0, z) ∈ e.target := by
    have hh := e.toPartialEquiv.map_source he
    rwa [hezero] at hh
  have hinvzero : e.symm (0, z) = (0, z) := by
    have hh : e.symm (e (0, z)) = (0, z) := e.toPartialEquiv.left_inv he
    rwa [hezero] at hh
  let D : M → ℝ × EuclideanSpace ℝ (Fin n) := fun y => e.symm (C y)
  have hDp : D p = (0, z) := by change e.symm (C p) = _; rw [hCp, hinvzero]
  have hC : ContinuousAt C p := A.continuous.continuousAt.comp (continuousAt_extChartAt p)
  have hD : ContinuousAt D p := by
    apply (e.symm.toOpenPartialHomeomorph.continuousAt ?_).comp hC
    rwa [hCp]
  let Q : EuclideanSpace ℝ (Fin n) → M := fun w => c.symm (A.symm (0, w))
  have hbase : A.symm (0, z) = c p := by rw [← hCp]; exact A.symm_apply_apply _
  have hQz : Q z = p := by
    change c.symm (A.symm (0, z)) = p
    rw [hbase]
    exact c.left_inv (mem_extChartAt_source p)
  have hQ : ContinuousAt Q z := by
    have hc : ContinuousAt c.symm (A.symm (0, z)) := by
      rw [hbase]
      exact continuousAt_extChartAt_symm p
    exact hc.comp (f := fun w : EuclideanSpace ℝ (Fin n) => A.symm (0, w)) (by fun_prop)
  have hQDp : Q (D p).2 = p := by rw [hDp]; exact hQz
  have hQD : ContinuousAt (fun y => Q (D y).2) p := by
    have hQ' : ContinuousAt Q (D p).2 := by simpa only [hDp] using hQ
    exact hQ'.comp (f := fun y : M => (D y).2) hD.snd
  have hUevent : ∀ᶠ y in 𝓝 p, Q (D y).2 ∈ U := by
    apply hQD.preimage_mem_nhds
    rw [hQDp]
    exact hU.mem_nhds hpU
  have htimeevent : ∀ᶠ y in 𝓝 p, (D y).1 < ε := by
    change (fun y => (D y).1) ⁻¹' Iio ε ∈ 𝓝 p
    apply hD.fst.preimage_mem_nhds
    rw [hDp]
    exact isOpen_Iio.mem_nhds hε
  have htargetevent : ∀ᶠ y in 𝓝 p, C y ∈ e.target := by
    apply hC.preimage_mem_nhds
    rw [hCp]
    exact e.open_target.mem_nhds hztarget
  have hgood : {y | y ∈ c.source ∧ Q (D y).2 ∈ U ∧ (D y).1 < ε ∧ C y ∈ e.target} ∈ 𝓝 p := by
    filter_upwards [extChartAt_source_mem_nhds (I := I) p,
      hUevent, htimeevent, htargetevent] with y hyc hyU hyt hyT
    exact ⟨hyc, hyU, hyt, hyT⟩
  obtain ⟨O, hOg, hO, hpO⟩ := mem_nhds_iff.mp hgood
  have hDsource (y : M) (hy : y ∈ O) : D y ∈ e.source :=
    e.toPartialEquiv.map_target (hOg hy).2.2.2
  have hDcoord (y : M) (hy : y ∈ O) : e (D y) = C y :=
    e.toPartialEquiv.right_inv (hOg hy).2.2.2
  have hDnonneg (y : M) (hy : y ∈ O) : 0 ≤ (D y).1 := by
    apply (hhalf (D y) (hDsource y hy)).mp
    rw [hDcoord y hy]
    exact chartHeight_nonneg (n := n + 1) p y
  have hstart (y : M) (hy : y ∈ O) : A.symm (0, (D y).2) ∈ c.target := by
    have hh := hpath (D y) (hDsource y hy) 0 ⟨le_rfl, hDnonneg y hy⟩
    rw [hΦzero] at hh
    exact htarget _ ⟨⟨hh.2.1, mem_univ _⟩, hh.1⟩
  have hCon : ContMDiffOn I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ∞ C O :=
    A.contDiff.contMDiff.comp_contMDiffOn
      ((contMDiffOn_extChartAt (I := I) (x := p) (n := ∞)).mono
        (fun y hy => by simpa only [c, extChartAt_source] using (hOg hy).1))
  have heforward : ContDiffOn ℝ ∞ e e.source := by
    rw [heq]
    exact (hΦ.comp ((contDiff_const.prodMk contDiff_snd).prodMk contDiff_fst)).contDiffOn
  have hDon : ContMDiffOn I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ∞ D O :=
    (DifferentialGeometry.Manifold.PartialDiffeomorph.contDiffOn_symm_of_partialDiffeomorph e heforward).contMDiffOn.comp hCon
      (fun y hy => (hOg hy).2.2.2)
  have hDon' : ContMDiffOn I (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ D O := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hDon
  have hDsnd : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (fun y => (D y).2) O :=
    fun y hy => (hDon' y hy).snd
  have hDfst : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => (D y).1) O :=
    fun y hy => (hDon' y hy).fst
  have hsplit := (contMDiffOn_const (I := I) (I' := 𝓘(ℝ, ℝ)) (c := (0 : ℝ)) (s := O)).prodMk hDsnd
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hsplit
  have hQon : ContMDiffOn I I ∞ (fun y => Q (D y).2) O :=
    (contMDiffOn_extChartAt_symm p).comp
      (A.symm.contDiff.contMDiff.comp_contMDiffOn hsplit) hstart
  let R : M → M × ℝ := fun y => (Q (D y).2, (D y).1)
  refine ⟨⟨O, hO⟩, hpO, R, hQon.prodMk hDfst, ?_⟩
  intro y hy
  obtain ⟨hyc, hyU, hyt, hyT⟩ := hOg hy
  have hyD := hDsource y hy
  have heDy := hDcoord y hy
  have ht := hDnonneg y hy
  let t := (D y).1
  let w := (D y).2
  have h0t : (0 : ℝ) ∈ Icc (0 : ℝ) t := ⟨le_rfl, ht⟩
  have htraj : ∀ s ∈ Icc (0 : ℝ) t,
      A.symm (Φ ((0, w), s)) ∈ c.target := by
    intro s hs
    have hh := hpath (D y) hyD s hs
    exact htarget _ ⟨⟨hh.2.1, mem_univ _⟩, hh.1⟩
  have hstarttarget : A.symm (0, w) ∈ c.target := by
    simpa only [hΦzero] using htraj 0 h0t
  have hQsource : Q w ∈ c.source := c.map_target hstarttarget
  have hQcoord : c (Q w) = A.symm (0, w) := c.right_inv hstarttarget
  have hQboundary : I.IsBoundaryPoint (Q w) := by
    apply (chartHeight_eq_zero_iff p (by simpa only [c, extChartAt_source] using hQsource)).mp
    change c (Q w) 0 = 0
    rw [hQcoord]
    rfl
  let γ : ℝ → M := fun s => c.symm (A.symm (Φ ((0, w), s)))
  have hγ : IsMIntegralCurveOn γ V (Icc (0 : ℝ) t) := by
    apply isMIntegralCurveOn_of_chartField I p V htraj
    intro s hs
    have hd := A.symm.hasFDerivAt.comp_hasDerivAt s (hpath (D y) hyD s hs).2.2
    have hefield : A.symm (normalChartField p V (Φ ((0, w), s))) =
        chartField I p V (A.symm (Φ ((0, w), s))) := A.symm_apply_apply _
    change HasDerivAt (fun r => A.symm (Φ ((0, w), r)))
      (A.symm (normalChartField p V (Φ ((0, w), s)))) s at hd
    rw [hefield] at hd
    exact hd.hasDerivWithinAt
  have hγzero : γ 0 = Q w := by change c.symm (A.symm (Φ ((0, w), 0))) = _; rw [hΦzero]
  have hγt : γ t = y := by
    change c.symm (A.symm (Φ ((0, w), t))) = y
    have hh : Φ ((0, w), t) = C y := by
      have hh := heDy
      rw [heq] at hh
      exact hh
    rw [hh, A.symm_apply_apply]
    exact c.left_inv hyc
  refine ⟨hyU, hQboundary, ⟨ht, hyt⟩, ?_⟩
  change F (Q w, t) = y
  by_cases ht0 : t = 0
  · rw [ht0, hzero _ hyU]
    exact hγzero.symm.trans (ht0 ▸ hγt)
  · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have heflow := isMIntegralCurveOn_Icc_unique_of_interior hV htp
      ((hcurve (Q w) hyU).mono (Icc_subset_Icc le_rfl hyt.le)) hγ
      (fun s hs => hi (Q w) hyU s ⟨hs.1, hs.2.le.trans hyt.le⟩)
      ((hzero _ hyU).trans hγzero.symm)
    exact (heflow ⟨ht, le_rfl⟩).trans hγt

end DifferentialGeometry.Manifold.BoundaryCollar
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BoundaryCollar/FlowInverse.lean ======
