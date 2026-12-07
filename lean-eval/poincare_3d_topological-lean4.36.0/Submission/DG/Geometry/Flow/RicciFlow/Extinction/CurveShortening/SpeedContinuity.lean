-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Bundle/VelocityLift/Continuity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/SpeedContinuity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Basic
import Submission.DG.Geometry.Metric.Family.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Bundle/VelocityLift/Continuity.lean ======
section


section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F E : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {P : Type*} [TopologicalSpace P]

theorem continuousOn_velocityLift_slice_of_leftInverse
    (f : 𝕜 → P → M) (e : M → F) (r : F → M) {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(𝕜, F) I 1 r U) {J : Set P}
    (hmem : ∀ x t, t ∈ J → e (f x t) ∈ U)
    (hleft : ∀ x t, t ∈ J → r (e (f x t)) = f x t)
    (hslice : ∀ t ∈ J, Differentiable 𝕜 (fun x => e (f x t)))
    (hval : ContinuousOn (fun p : 𝕜 × P => e (f p.1 p.2)) (univ ×ˢ J))
    (hder : ContinuousOn (fun p : 𝕜 × P => deriv (fun x => e (f x p.2)) p.1)
      (univ ×ˢ J)) :
    ContinuousOn (fun p : 𝕜 × P => velocityLift (I := I) (fun x => f x p.2) p.1)
      (univ ×ˢ J) := by
  let L : 𝕜 × P → TangentBundle 𝓘(𝕜, F) F := fun p =>
    ⟨e (f p.1 p.2), deriv (fun x => e (f x p.2)) p.1⟩
  have hL : ContinuousOn L (univ ×ˢ J) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(𝕜, F)).symm.continuous.comp_continuousOn
      (hval.prodMk hder)
  have hcomp := (hr.continuousOn_tangentMapWithin le_rfl hU.uniqueMDiffOn).comp hL
    (fun p hp => hmem p.1 p.2 hp.2)
  apply hcomp.congr
  intro p hp
  have hrp : MDifferentiableAt 𝓘(𝕜, F) I r (e (f p.1 p.2)) :=
    ((hr _ (hmem p.1 p.2 hp.2)).contMDiffAt (hU.mem_nhds (hmem p.1 p.2 hp.2))).mdifferentiableAt (by norm_num)
  have hs : MDifferentiableAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, F) (fun x => e (f x p.2)) p.1 :=
    (hslice p.2 hp.2 p.1).mdifferentiableAt
  have heq : (fun x => r (e (f x p.2))) = (fun x => f x p.2) :=
    funext (fun x => hleft x p.2 hp.2)
  have ht := tangentMap_comp_at (I := 𝓘(𝕜, 𝕜)) (I' := 𝓘(𝕜, F)) (I'' := I)
    (f := fun x => e (f x p.2)) (g := r) ⟨p.1, (1 : 𝕜)⟩ hrp hs
  have hte : tangentMap 𝓘(𝕜, 𝕜) 𝓘(𝕜, F)
      (fun x => e (f x p.2)) ⟨p.1, (1 : 𝕜)⟩ = L p := by
    change (⟨e (f p.1 p.2),
      mfderiv 𝓘(𝕜, 𝕜) 𝓘(𝕜, F) (fun x => e (f x p.2)) p.1 (1 : 𝕜)⟩ :
      TangentBundle 𝓘(𝕜, F) F) = L p
    rw [mfderiv_eq_fderiv]
    exact congrArg (fun v : F => (⟨e (f p.1 p.2), v⟩ : TangentBundle 𝓘(𝕜, F) F))
      (fderiv_apply_one_eq_deriv (f := fun x => e (f x p.2)) (x := p.1))
  have htr : tangentMapWithin 𝓘(𝕜, F) I r U (L p) =
      tangentMap 𝓘(𝕜, F) I r (L p) :=
    tangentMapWithin_eq_tangentMap (hU.uniqueMDiffOn _ (hmem p.1 p.2 hp.2)) hrp
  have ht' : tangentMap 𝓘(𝕜, 𝕜) I (fun x => r (e (f x p.2)))
      ⟨p.1, (1 : 𝕜)⟩ = tangentMap 𝓘(𝕜, F) I r (L p) := by
    rw [← hte]
    exact ht
  rw [heq] at ht'
  exact ht'.trans htr.symm


end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Bundle/VelocityLift/Continuity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/SpeedContinuity.lean ======
section


open Set Bundle
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]

theorem immersedOn_closure_of_speed_lower_bound
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {c : CurveMap M} {m : ℝ → ℝ}
    (hspeed : ∀ x, ContinuousOn (fun t => c.speed g x t) (closure J))
    (hm : ∀ x, 0 < m x) (hbound : ∀ x t, t ∈ J → m x ≤ c.speed g x t) :
    c.ImmersedOn (I := I) (closure J) := by
  intro x t ht
  have hs : ContinuousOn (fun t => c.speed g x t) (closure J) := hspeed x
  have hclosed : m x ≤ c.speed g x t :=
    le_on_closure (fun s hs => hbound x s hs) continuousOn_const hs ht
  intro hzero
  have hzero' : c.speed g x t = 0 := by simp [speed, hzero]
  exact (hm x).not_ge (hzero' ▸ hclosed)

variable [FiniteDimensional ℝ E]

theorem continuousOn_speed_of_leftInverse
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g)
    {J : Set ℝ} (hJ : J ⊆ D.carrier) {c : CurveMap M}
    (e : M → F) (r : F → M) {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) I 1 r U)
    (hmem : ∀ x t, t ∈ J → e (c.lift x t) ∈ U)
    (hleft : ∀ x t, t ∈ J → r (e (c.lift x t)) = c.lift x t)
    (hslice : ∀ t ∈ J, Differentiable ℝ (fun x => e (c.lift x t)))
    (hval : ContinuousOn (fun p : ℝ × ℝ => e (c.lift p.1 p.2)) (univ ×ˢ J))
    (hder : ContinuousOn (fun p : ℝ × ℝ => deriv (fun x => e (c.lift x p.2)) p.1)
      (univ ×ˢ J)) :
    ContinuousOn (fun p : ℝ × ℝ => c.speed g p.1 p.2) (univ ×ˢ J) := by
  have hX := continuousOn_velocityLift_slice_of_leftInverse c.lift e r hU hr
    hmem hleft hslice hval hder
  rw [continuousOn_iff_continuous_domRestrict]
  have hXs := continuousOn_iff_continuous_domRestrict.mp hX
  have ht : Continuous (fun p : ↥(univ ×ˢ J) => (⟨p.1.2, p.2.2⟩ : J)) :=
    (show Continuous (fun p : ↥((univ : Set ℝ) ×ˢ J) => p.1.2) from
      continuous_snd.comp continuous_subtype_val).subtype_mk _
  have hq := (metricTimeBundleQuad_cont_of_metricFamilySmoothOn g hG hJ).comp
    (ht.prodMk hXs)
  exact Real.continuous_sqrt.comp hq

theorem immersedOn_Icc_of_leftInverse_of_speed_lower_bound
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g)
    {a T m : ℝ} (haT : a < T) (hJ : Icc a T ⊆ D.carrier)
    {c : CurveMap M} (e : M → F) (r : F → M) {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) I 1 r U)
    (hmem : ∀ x t, t ∈ Icc a T → e (c.lift x t) ∈ U)
    (hleft : ∀ x t, t ∈ Icc a T → r (e (c.lift x t)) = c.lift x t)
    (hslice : ∀ t ∈ Icc a T, Differentiable ℝ (fun x => e (c.lift x t)))
    (hval : ContinuousOn (fun p : ℝ × ℝ => e (c.lift p.1 p.2)) (univ ×ˢ Icc a T))
    (hder : ContinuousOn (fun p : ℝ × ℝ => deriv (fun x => e (c.lift x p.2)) p.1)
      (univ ×ˢ Icc a T))
    (hm : 0 < m) (hbound : ∀ x t, t ∈ Ico a T → m ≤ c.speed g x t) :
    c.ImmersedOn (I := I) (Icc a T) := by
  have hspeed := continuousOn_speed_of_leftInverse hG hJ e r hU hr
    hmem hleft hslice hval hder
  have hclosure : closure (Ico a T) = Icc a T := closure_Ico haT.ne
  rw [← hclosure] at hspeed ⊢
  apply immersedOn_closure_of_speed_lower_bound (m := fun _ => m) ?_ (fun _ => hm) hbound
  intro x
  exact (hspeed.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun s hs => ⟨mem_univ x, hs⟩) :)

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/SpeedContinuity.lean ======
