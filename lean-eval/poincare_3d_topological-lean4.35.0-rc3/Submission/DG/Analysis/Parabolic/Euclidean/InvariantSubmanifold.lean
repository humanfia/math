-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/Euclidean/PeriodicJet.lean, DifferentialGeometry/Topology/Manifold/OpenEuclideanChart.lean, DifferentialGeometry/Geometry/Metric/Family/ChartCurvature/ChristoffelContraction.lean, DifferentialGeometry/Geometry/Submanifold/SecondFundamentalForm/RetractionResidual.lean, DifferentialGeometry/Analysis/Parabolic/Euclidean/InvariantSubmanifold.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Algebra.Field.Periodic
import Mathlib.Topology.Order.Compact
import Mathlib.Geometry.Manifold.Instances.Real
import Submission.DG.Geometry.Metric.Family.ChartCurvature.MetricFamilySmoothOn
import Submission.DG.Geometry.Geodesic.Chart.OpenSubtype
import Submission.DG.Topology.Manifold.CurveExtension
import Submission.DG.Geometry.Submanifold.SecondFundamentalForm.Pointwise
import Submission.DG.Topology.Manifold.OpenSubtype
import Submission.DG.Analysis.Parabolic.Euclidean.InvariantImage

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Euclidean/PeriodicJet.lean ======
section


open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Function.Periodic.deriv {f : ℝ → E} {c : ℝ} (hf : Function.Periodic f c) :
    Function.Periodic (deriv f) c := by
  intro x
  rw [← deriv_comp_add_const]
  exact congrArg (fun g : ℝ → E => _root_.deriv g x) (funext hf)

namespace DifferentialGeometry.Analysis.Parabolic

theorem isCompact_image_firstJet_of_periodic
    {u : ℝ → ℝ → E} {s v : ℝ}
    (hper : ∀ x t, u (x + 1) t = u x t)
    (hu : ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc s v))
    (hDu : ContinuousOn (fun p : ℝ × ℝ => deriv (fun y => u y p.2) p.1)
      (Icc 0 1 ×ˢ Icc s v)) :
    IsCompact ((fun p : ℝ × ℝ => (p.2, u p.1 p.2, deriv (fun y => u y p.2) p.1)) ''
      (univ ×ˢ Icc s v)) := by
  let Φ : ℝ × ℝ → ℝ × E × E :=
    fun p => (p.2, u p.1 p.2, deriv (fun y => u y p.2) p.1)
  have hΦ : ContinuousOn Φ (Icc 0 1 ×ˢ Icc s v) :=
    continuousOn_snd.prodMk (hu.prodMk hDu)
  have heq : Φ '' (univ ×ˢ Icc s v) = Φ '' (Icc 0 1 ×ˢ Icc s v) := by
    apply Subset.antisymm
    · rintro _ ⟨⟨x, t⟩, hxt, rfl⟩
      have hp : Function.Periodic (fun y => Φ (y, t)) 1 := by
        intro y
        dsimp only [Φ]
        rw [hper, (show Function.Periodic (fun z => u z t) 1 from fun z => hper z t).deriv y]
      obtain ⟨y, hy, hxy⟩ := hp.exists_mem_Ico₀ (by norm_num : (0 : ℝ) < 1) x
      exact ⟨(y, t), ⟨⟨hy.1, hy.2.le⟩, hxt.2⟩, hxy.symm⟩
    · exact image_mono (prod_mono (subset_univ _) Subset.rfl)
  change IsCompact (Φ '' (univ ×ˢ Icc s v))
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hΦ

end DifferentialGeometry.Analysis.Parabolic
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Euclidean/PeriodicJet.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/OpenEuclideanChart.lean ======
section


noncomputable section

open scoped ContDiff Manifold Topology

namespace DifferentialGeometry

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem extChartAt_opens_target (U : TopologicalSpace.Opens F) (α : U) :
    (extChartAt 𝓘(ℝ, F) α).target = (U : Set F) := by
  change Set.univ ∩ ((OpenPartialHomeomorph.refl F).subtypeRestr (s := U) ⟨α⟩).target = U
  rw [Set.univ_inter]
  rw [OpenPartialHomeomorph.subtypeRestr_def, OpenPartialHomeomorph.trans_refl,
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]

theorem interior_extChartAt_opens_target (U : TopologicalSpace.Opens F) (α : U) :
    interior (extChartAt 𝓘(ℝ, F) α).target = (U : Set F) := by
  rw [extChartAt_opens_target, U.isOpen.interior_eq]

end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/OpenEuclideanChart.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Family/ChartCurvature/ChristoffelContraction.lean ======
section


noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature.MetricFamilySmoothOn

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Riemannian.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem chartChristoffelContraction_contDiffOn
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g)
    (α : M) {s : Set X} {t : X → ℝ} {x v w : X → E}
    (ht : ContDiffOn ℝ ∞ t s) (hx : ContDiffOn ℝ ∞ x s)
    (hv : ContDiffOn ℝ ∞ v s) (hw : ContDiffOn ℝ ∞ w s)
    (htD : MapsTo t s D.regular)
    (hxα : MapsTo x s (interior (extChartAt I α).target)) :
    ContDiffOn ℝ ∞
      (fun p => chartChristoffelContraction (g (t p)) α (v p) (w p) (x p)) s := by
  classical
  unfold chartChristoffelContraction
  refine ContDiffOn.sum fun k _ => ContDiffOn.smul ?_ contDiffOn_const
  refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
  have hΓ := (chartChristoffelOnE_contDiffOn hg Subset.rfl D.regular_isOpen.uniqueDiffOn α i j k).comp
    (ht.prodMk hx) (fun p hp => ⟨htD hp, hxα hp⟩)
  have hvi : ContDiffOn ℝ ∞ (fun p => chartCoord (E := E) i (v p)) s :=
    ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap.contDiff.comp_contDiffOn hv
  have hwj : ContDiffOn ℝ ∞ (fun p => chartCoord (E := E) j (w p)) s :=
    ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord j).toContinuousLinearMap.contDiff.comp_contDiffOn hw
  exact (hΓ.mul hvi).mul hwj

theorem chartChristoffelContraction_euclidean_contDiffOn
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) E}
    (hg : MetricFamilySmoothOn D g)
    {s : Set X} {t : X → ℝ} {x v w : X → E}
    (ht : ContDiffOn ℝ ∞ t s) (hx : ContDiffOn ℝ ∞ x s)
    (hv : ContDiffOn ℝ ∞ v s) (hw : ContDiffOn ℝ ∞ w s)
    (htD : MapsTo t s D.regular) :
    ContDiffOn ℝ ∞
      (fun p => chartChristoffelContraction (g (t p)) (x p) (v p) (w p) (x p)) s := by
  exact chartChristoffelContraction_contDiffOn hg (0 : E) ht hx hv hw htD
    (by intro p hp; simp [chartAt_self_eq])

theorem chartChristoffelContraction_euclidean_joint_contDiffOn
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) E}
    (hg : MetricFamilySmoothOn D g)
    {J : Set ℝ} (hJ : J ⊆ D.regular) (V : Set E) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E × E => chartChristoffelContraction (g p.1) p.2.1 p.2.2 p.2.2 p.2.1)
      (J ×ˢ V ×ˢ (Set.univ : Set E)) := by
  apply chartChristoffelContraction_euclidean_contDiffOn hg
  · fun_prop
  · fun_prop
  · fun_prop
  · fun_prop
  · intro p hp
    exact hJ hp.1

theorem chartChristoffelContraction_opens_contDiffOn
    {U : TopologicalSpace.Opens E} {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) U}
    (hg : MetricFamilySmoothOn D g) (α : U)
    {s : Set X} {t : X → ℝ} {x v w : X → E}
    (ht : ContDiffOn ℝ ∞ t s) (hx : ContDiffOn ℝ ∞ x s)
    (hv : ContDiffOn ℝ ∞ v s) (hw : ContDiffOn ℝ ∞ w s)
    (htD : MapsTo t s D.regular) (hxU : MapsTo x s U) :
    ContDiffOn ℝ ∞
      (fun p => chartChristoffelContraction (g (t p)) α (v p) (w p) (x p)) s := by
  apply chartChristoffelContraction_contDiffOn hg α ht hx hv hw htD
  rwa [interior_extChartAt_opens_target]

theorem chartChristoffelContraction_opens_joint_contDiffOn
    {U : TopologicalSpace.Opens E} {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) U}
    (hg : MetricFamilySmoothOn D g) (α : U)
    {J : Set ℝ} (hJ : J ⊆ D.regular) {V : Set E} (hV : V ⊆ U) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E × E => chartChristoffelContraction (g p.1) α p.2.2 p.2.2 p.2.1)
      (J ×ˢ V ×ˢ (Set.univ : Set E)) := by
  apply chartChristoffelContraction_opens_contDiffOn hg α
  · fun_prop
  · fun_prop
  · fun_prop
  · fun_prop
  · intro p hp
    exact hJ hp.1
  · intro p hp
    exact hV hp.2.1

end DifferentialGeometry.Geometry.Curvature.MetricFamilySmoothOn
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Family/ChartCurvature/ChristoffelContraction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Submanifold/SecondFundamentalForm/RetractionResidual.lean ======
section


noncomputable section

open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry

open Connection Riemannian.Geodesic Riemannian.CovariantDerivativeAlong

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

private theorem covariantAcceleration_opens_eq_deriv_deriv_add
    (U : TopologicalSpace.Opens F) (G : SmoothRiemannianMetric 𝓘(ℝ, F) U)
    {c : ℝ → U} (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ c) (t : ℝ) :
    (covariantAcceleration G c t : F) =
      deriv (deriv (fun s => (c s : F))) t +
        chartChristoffelContraction G (c t)
          (deriv (fun s => (c s : F)) t)
          (deriv (fun s => (c s : F)) t) (c t) := by
  have h := covariantAcceleration_modelCoord G c t hc
  have heq : Riemannian.AlongCurve.chartCurve (I := 𝓘(ℝ, F)) (c t) c =
      fun s => (c s : F) := by
    funext s
    change extChartAt 𝓘(ℝ, F) (c t) (c s) = (c s : F)
    rfl
  have hpoint : extChartAt 𝓘(ℝ, F) (c t) (c t) = (c t : F) := rfl
  rw [heq, hpoint] at h
  change @Eq F (covariantAcceleration G c t)
    (deriv (deriv (fun s => (c s : F))) t +
      chartChristoffelContraction G (c t)
        (deriv (fun s => (c s : F)) t)
        (deriv (fun s => (c s : F)) t) (c t))
  simpa only [tangentSpaceModelContinuousLinearEquiv_apply] using h


variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [I.Boundaryless]
    [IsManifold I ∞ M] in
private theorem fderiv_comp_embedding_apply
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {P : F → F} {x : M} (hP : DifferentiableAt ℝ P (e x))
    (hPe : P ∘ e = e) (v : TangentSpace I x) :
    fderiv ℝ P (e x) (mfderiv I 𝓘(ℝ, F) e x v) =
      mfderiv I 𝓘(ℝ, F) e x v := by
  have hd := mfderiv_comp x hP.mdifferentiableAt (he.mdifferentiable (by simp) x)
  rw [hPe, mfderiv_eq_fderiv] at hd
  exact (congrArg (fun L : E →L[ℝ] F => L v) hd).symm

theorem retraction_christoffel_residual_eq_zero_open
    (g : SmoothRiemannianMetric I M) {U : TopologicalSpace.Opens F}
    (G : SmoothRiemannianMetric 𝓘(ℝ, F) U)
    {e : M → U} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    (hgeo : hasVanishingSecondFundamentalFormAlongCurves g G e)
    {P : F → F} (hPe : P ∘ (fun x => (e x : F)) = (fun x => (e x : F)))
    (x : M) (hP : ContDiffAt ℝ 2 P (e x : F)) (v : TangentSpace I x) :
    let w : F := mfderiv I 𝓘(ℝ, F) e x v
    let Γ := chartChristoffelContraction G (e x) w w (e x)
    Γ - fderiv ℝ P (e x : F) Γ + fderiv ℝ (fderiv ℝ P) (e x : F) w w = 0 := by
  let eVal : M → F := fun y => (e y : F)
  have heVal : ContMDiff I 𝓘(ℝ, F) ∞ eVal := contMDiff_subtype_val.comp he
  obtain ⟨γ, hγ, _, hv⟩ := exists_contMDiff_curve_with_velocity_range_subset
    (I := I) BoundarylessManifold.isInteriorPoint v (Filter.univ_mem : Set.univ ∈ 𝓝 x)
  let c : ℝ → U := e ∘ γ
  let cVal : ℝ → F := fun t => (c t : F)
  have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ c := he.comp hγ
  have hcVal : ContDiff ℝ ∞ cVal := (contMDiff_subtype_val.comp hc).contDiff
  have hxU : c 0 = e x := congrArg e (congrArg Bundle.TotalSpace.proj hv)
  have hx : cVal 0 = (e x : F) := congrArg (fun y : U => (y : F)) hxU
  have hvel : deriv cVal 0 = mfderiv I 𝓘(ℝ, F) e x v := by
    have hd := mfderiv_comp 0 (heVal.mdifferentiable (by simp) (γ 0))
      (hγ.mdifferentiable (by simp) 0)
    have htotal := congrArg
      (fun q : TangentBundle I M => (mfderiv I 𝓘(ℝ, F) eVal q.1 q.2 : F)) hv
    rw [mfderiv_eq_fderiv] at hd
    have hdv := congrArg (fun D => NormedSpace.fromTangentSpace (𝕜 := ℝ) (eVal (γ 0))
      (D ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm (1 : ℝ)))) hd
    have hder : deriv cVal 0 = mfderiv I 𝓘(ℝ, F) eVal (γ 0)
        (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, fderiv_apply_one_eq_deriv] using! hdv
    rw [hder]
    rw [mfderiv_subtypeVal_comp (I := I) (J := 𝓘(ℝ, F)) e x] at htotal
    exact htotal
  have hPc : P ∘ cVal = cVal := by
    funext t
    exact congrFun hPe (γ t)
  have hsecond := iteratedDeriv_vcomp_two
    (show ContDiffAt ℝ 2 P (cVal 0) by simpa only [hx] using hP)
    (hcVal.contDiffAt.of_le (by decide : (2 : ℕ∞ω) ≤ ∞))
  simp only [iteratedDeriv_eq_iterate, Function.iterate_succ_apply,
    Function.iterate_zero_apply, iteratedFDeriv_two_apply, hPc] at hsecond
  have hacc : (covariantAcceleration G c 0 : F) =
      (mfderiv I 𝓘(ℝ, F) e (γ 0) (covariantAcceleration g γ 0) : F) :=
    hgeo.covariantAcceleration_comp γ 0 hγ
  have hfix : fderiv ℝ P (cVal 0) (covariantAcceleration G c 0) =
      covariantAcceleration G c 0 := by
    rw [hacc]
    have hh := fderiv_comp_embedding_apply heVal
      (show DifferentiableAt ℝ P (eVal (γ 0)) by
        simpa only [show eVal (γ 0) = cVal 0 from rfl, hx] using
          hP.differentiableAt (by norm_num)) hPe (covariantAcceleration g γ 0)
    rw [show mfderiv I 𝓘(ℝ, F) eVal (γ 0) = mfderiv I 𝓘(ℝ, F) e (γ 0) from
      mfderiv_subtypeVal_comp e (γ 0)] at hh
    exact hh
  rw [covariantAcceleration_opens_eq_deriv_deriv_add U G hc, map_add] at hfix
  have hH := eq_sub_iff_add_eq.mpr hsecond.symm
  have hres : chartChristoffelContraction G (c 0) (deriv cVal 0) (deriv cVal 0) (c 0) -
      fderiv ℝ P (cVal 0)
        (chartChristoffelContraction G (c 0) (deriv cVal 0) (deriv cVal 0) (c 0)) +
      fderiv ℝ (fderiv ℝ P) (cVal 0) (deriv cVal 0) (deriv cVal 0) = 0 := by
    rw [hH]
    calc
      _ = (deriv (deriv cVal) 0 +
          chartChristoffelContraction G (c 0) (deriv cVal 0) (deriv cVal 0) (c 0)) -
        (fderiv ℝ P (cVal 0) (deriv (deriv cVal) 0) +
          fderiv ℝ P (cVal 0)
            (chartChristoffelContraction G (c 0) (deriv cVal 0) (deriv cVal 0) (c 0))) := by abel
      _ = 0 := sub_eq_zero.mpr hfix.symm
  rw [hxU, hx, hvel] at hres
  exact hres

theorem retraction_christoffel_residual_fderiv_eq_zero_open
    (g : SmoothRiemannianMetric I M) {U : TopologicalSpace.Opens F}
    (G : SmoothRiemannianMetric 𝓘(ℝ, F) U)
    {e : M → U} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    (hgeo : hasVanishingSecondFundamentalFormAlongCurves g G e)
    {r : F → M} (hleft : ∀ x, r ((e x : F)) = x) {z : F}
    (hr : MDifferentiableAt 𝓘(ℝ, F) I r z)
    (hP : ContDiffAt ℝ 2 (fun y => (e (r y) : F)) (e (r z) : F)) (v : F) :
    let P := fun y => (e (r y) : F)
    let w := fderiv ℝ P z v
    let Γ := chartChristoffelContraction G (e (r z)) w w (e (r z))
    Γ - fderiv ℝ P (e (r z) : F) Γ + fderiv ℝ (fderiv ℝ P) (e (r z) : F) w w = 0 := by
  let P : F → F := fun y => (e (r y) : F)
  have hPe : P ∘ (fun x => (e x : F)) = (fun x => (e x : F)) := by
    funext x
    dsimp [P]
    rw [hleft]
  have hvel : fderiv ℝ P z v =
      (mfderiv I 𝓘(ℝ, F) e (r z) (mfderiv 𝓘(ℝ, F) I r z v) : F) := by
    have heVal : ContMDiff I 𝓘(ℝ, F) ∞ (fun x => (e x : F)) :=
      contMDiff_subtype_val.comp he
    have h := mfderiv_comp z (heVal.mdifferentiable (by simp) (r z)) hr
    rw [mfderiv_eq_fderiv, mfderiv_subtypeVal_comp e (r z)] at h
    have hv := congrArg (fun D => NormedSpace.fromTangentSpace (𝕜 := ℝ) (e (r z) : F)
      (D ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v))) h
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] using! hv
  have h := retraction_christoffel_residual_eq_zero_open g G he hgeo hPe (r z) hP
    (mfderiv 𝓘(ℝ, F) I r z v)
  dsimp [P] at h ⊢
  rw [hvel]
  exact h


theorem retraction_christoffel_residual_eq_zero_of_extension
    (g : SmoothRiemannianMetric I M) {U : TopologicalSpace.Opens F}
    (G : SmoothRiemannianMetric 𝓘(ℝ, F) U)
    {e : M → U} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    (hgeo : hasVanishingSecondFundamentalFormAlongCurves g G e)
    {r : U → M} (hleft : ∀ x, r (e x) = x) {z : U}
    (hr : MDifferentiableAt 𝓘(ℝ, F) I r z)
    {P : F → F} (hPext : ∀ y : U, P y = (e (r y) : F))
    (hP : ContDiffAt ℝ 2 P (e (r z) : F)) (v : F) :
    let w := fderiv ℝ P (z : F) v
    let Γ := chartChristoffelContraction G (e (r z)) w w (e (r z))
    Γ - fderiv ℝ P (e (r z) : F) Γ + fderiv ℝ (fderiv ℝ P) (e (r z) : F) w w = 0 := by
  have hPe : P ∘ (fun x => (e x : F)) = (fun x => (e x : F)) := by
    funext x
    simp only [Function.comp_apply, hPext, hleft]
  have hvel : fderiv ℝ P (z : F) v =
      (mfderiv I 𝓘(ℝ, F) e (r z) (mfderiv 𝓘(ℝ, F) I r z v) : F) := by
    have heVal : ContMDiff I 𝓘(ℝ, F) ∞ (fun x => (e x : F)) :=
      contMDiff_subtype_val.comp he
    have hrestrict : (fun y : U => P y) = (fun x => (e x : F)) ∘ r := funext hPext
    have hd := mfderiv_comp z (heVal.mdifferentiable (by simp) (r z)) hr
    rw [← hrestrict, mfderiv_restrict_open P U z, mfderiv_eq_fderiv,
      mfderiv_subtypeVal_comp e (r z)] at hd
    exact congrArg (fun L : F →L[ℝ] F => L v) hd
  have h := retraction_christoffel_residual_eq_zero_open g G he hgeo hPe (r z) hP
    (mfderiv 𝓘(ℝ, F) I r z v)
  dsimp only at h ⊢
  rw [hvel]
  exact h

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Submanifold/SecondFundamentalForm/RetractionResidual.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Euclidean/InvariantSubmanifold.lean ======
section


noncomputable section
open Set
open scoped ContDiff Manifold NNReal

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Curvature

section

variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem retractionParabolicResidual_christoffel_eq_zero
    (g : SmoothRiemannianMetric I M) {O : TopologicalSpace.Opens F}
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) O) (α : O) (t : ℝ)
    {e : M → O} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    (hgeo : hasVanishingSecondFundamentalFormAlongCurves g (G t) e)
    {r : F → M} (hleft : ∀ x, r (e x) = x) {z : F}
    (hr : MDifferentiableAt 𝓘(ℝ, F) I r z)
    (hP : ContDiffAt ℝ 2 (fun y => (e (r y) : F)) (e (r z) : F)) (v : F)
    (a : ℝ × F × F → ℝ) :
    retractionParabolicResidual (fun y => (e (r y) : F))
      (fun q => a q • chartChristoffelContraction (G q.1) α q.2.2 q.2.2 q.2.1) a
      (t, (e (r z) : F), fderiv ℝ (fun y => (e (r y) : F)) z v) = 0 := by
  have h := retraction_christoffel_residual_fderiv_eq_zero_open g (G t) he hgeo
    hleft hr hP v
  dsimp only at h
  rw [chartChristoffelContraction_opens_basepoint_eq O (G t) (e (r z)) α] at h
  unfold retractionParabolicResidual
  simp only [map_smul]
  rw [← smul_sub, ← smul_add, h, smul_zero]

theorem exists_retractionParabolicResidual_christoffel_bound_on_open_set
    (g : ℝ → SmoothRiemannianMetric I M) {O : TopologicalSpace.Opens F}
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) O) (α : O)
    {e : M → O} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {J : Set ℝ} (hgeo : ∀ t ∈ J, hasVanishingSecondFundamentalFormAlongCurves (g t) (G t) e)
    {r : F → M} (hleft : ∀ x, r (e x) = x)
    {V : Set F} {U K : Set (ℝ × F × F)}
    (hU : IsOpen U) (hV : IsOpen V)
    (hK : IsCompact K) (hKU : K ⊆ U) (hUJV : U ⊆ J ×ˢ V ×ˢ univ)
    (hr : ∀ z ∈ V, MDifferentiableAt 𝓘(ℝ, F) I r z)
    (hP : ContDiffOn ℝ 3 (fun y => (e (r y) : F)) V)
    (hΓ : ContDiffOn ℝ 1
      (fun q : ℝ × F × F => chartChristoffelContraction (G q.1) α q.2.2 q.2.2 q.2.1) U)
    {a : ℝ × F × F → ℝ} (ha : ContDiffOn ℝ 1 a U)
    (hPU : ∀ q ∈ K,
      (q.1, (e (r q.2.1) : F), fderiv ℝ (fun y => (e (r y) : F)) q.2.1 q.2.2) ∈ U) :
    ∃ L : ℝ≥0, ∀ q ∈ K,
      ‖retractionParabolicResidual (fun y => (e (r y) : F))
        (fun q => a q • chartChristoffelContraction (G q.1) α q.2.2 q.2.2 q.2.1) a q‖ ≤
        L * (‖q.2.1 - (e (r q.2.1) : F)‖ +
          ‖q.2.2 - fderiv ℝ (fun y => (e (r y) : F)) q.2.1 q.2.2‖) := by
  have hzero : ∀ q ∈ K,
      retractionParabolicResidual (fun y => (e (r y) : F))
        (fun q => a q • chartChristoffelContraction (G q.1) α q.2.2 q.2.2 q.2.1) a
        (q.1, (e (r q.2.1) : F), fderiv ℝ (fun y => (e (r y) : F)) q.2.1 q.2.2) = 0 := by
    intro q hq
    exact retractionParabolicResidual_christoffel_eq_zero (g q.1) G α q.1 he
      (hgeo q.1 (hUJV (hKU hq)).1) hleft (hr _ (hUJV (hKU hq)).2.1)
      ((hP.contDiffAt (hV.mem_nhds (hUJV (hPU q hq)).2.1)).of_le (by norm_num)) q.2.2 a
  exact exists_retractionParabolicResidual_bound hU hV hK hKU hP (ha.smul hΓ) ha
    (fun q hq => (hUJV hq).2.1) hPU hzero

theorem exists_retractionParabolicResidual_christoffel_bound
    (g : ℝ → SmoothRiemannianMetric I M) {O : TopologicalSpace.Opens F}
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) O) (α : O)
    {e : M → O} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {J : Set ℝ} (hgeo : ∀ t ∈ J, hasVanishingSecondFundamentalFormAlongCurves (g t) (G t) e)
    {r : F → M} (hleft : ∀ x, r (e x) = x)
    {V : Set F} {K : Set (ℝ × F × F)}
    (hJ : IsOpen J) (hV : IsOpen V)
    (hK : IsCompact K) (hKU : K ⊆ J ×ˢ V ×ˢ univ)
    (hr : ∀ z ∈ V, MDifferentiableAt 𝓘(ℝ, F) I r z)
    (hP : ContDiffOn ℝ 3 (fun y => (e (r y) : F)) V)
    (hΓ : ContDiffOn ℝ 1
      (fun q : ℝ × F × F => chartChristoffelContraction (G q.1) α q.2.2 q.2.2 q.2.1)
      (J ×ˢ V ×ˢ univ))
    {a : ℝ × F × F → ℝ} (ha : ContDiffOn ℝ 1 a (J ×ˢ V ×ˢ univ))
    (heV : range (fun x => (e x : F)) ⊆ V) :
    ∃ L : ℝ≥0, ∀ q ∈ K,
      ‖retractionParabolicResidual (fun y => (e (r y) : F))
        (fun q => a q • chartChristoffelContraction (G q.1) α q.2.2 q.2.2 q.2.1) a q‖ ≤
        L * (‖q.2.1 - (e (r q.2.1) : F)‖ +
          ‖q.2.2 - fderiv ℝ (fun y => (e (r y) : F)) q.2.1 q.2.2‖) := by
  exact exists_retractionParabolicResidual_christoffel_bound_on_open_set g G α he hgeo hleft
    (hJ.prod (hV.prod isOpen_univ)) hV hK hKU Subset.rfl hr hP hΓ ha
    (fun q hq => ⟨(hKU hq).1, heV (mem_range_self _), mem_univ _⟩)


theorem exists_retractionParabolicResidual_christoffel_bound_on_open_set_of_metricFamilySmoothOn
    (g : ℝ → SmoothRiemannianMetric I M) {O : TopologicalSpace.Opens F}
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) O) (α : O)
    {D : RealTimeInterval} (hG : MetricFamilySmoothOn D G)
    {e : M → O} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {J : Set ℝ} (hgeo : ∀ t ∈ J, hasVanishingSecondFundamentalFormAlongCurves (g t) (G t) e)
    {r : F → M} (hleft : ∀ x, r (e x) = x)
    {V : Set F} {U K : Set (ℝ × F × F)}
    (hU : IsOpen U) (hJD : J ⊆ D.regular) (hV : IsOpen V) (hVO : V ⊆ O)
    (hK : IsCompact K) (hKU : K ⊆ U) (hUJV : U ⊆ J ×ˢ V ×ˢ univ)
    (hr : ContMDiffOn 𝓘(ℝ, F) I 3 r V)
    {a : ℝ × F × F → ℝ} (ha : ContDiffOn ℝ 1 a U)
    (hPU : ∀ q ∈ K,
      (q.1, (e (r q.2.1) : F), fderiv ℝ (fun y => (e (r y) : F)) q.2.1 q.2.2) ∈ U) :
    ∃ L : ℝ≥0, ∀ q ∈ K,
      ‖retractionParabolicResidual (fun y => (e (r y) : F))
        (fun q => a q • chartChristoffelContraction (G q.1) α q.2.2 q.2.2 q.2.1) a q‖ ≤
        L * (‖q.2.1 - (e (r q.2.1) : F)‖ +
          ‖q.2.2 - fderiv ℝ (fun y => (e (r y) : F)) q.2.1 q.2.2‖) := by
  have hP : ContDiffOn ℝ 3 (fun y => (e (r y) : F)) V :=
    (((contMDiff_subtype_val.comp he).of_le (by decide : (3 : ℕ∞ω) ≤ ∞)).comp_contMDiffOn hr).contDiffOn
  exact exists_retractionParabolicResidual_christoffel_bound_on_open_set g G α he hgeo hleft
    hU hV hK hKU hUJV
    (fun z hz => (hr.contMDiffAt (hV.mem_nhds hz)).mdifferentiableAt (by norm_num)) hP
    (((hG.chartChristoffelContraction_opens_joint_contDiffOn α hJD hVO).of_le (by simp)).mono hUJV)
    ha hPU

theorem exists_retractionParabolicResidual_christoffel_bound_of_metricFamilySmoothOn
    (g : ℝ → SmoothRiemannianMetric I M) {O : TopologicalSpace.Opens F}
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) O) (α : O)
    {D : RealTimeInterval} (hG : MetricFamilySmoothOn D G)
    {e : M → O} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {J : Set ℝ} (hgeo : ∀ t ∈ J, hasVanishingSecondFundamentalFormAlongCurves (g t) (G t) e)
    {r : F → M} (hleft : ∀ x, r (e x) = x)
    {V : Set F} {K : Set (ℝ × F × F)}
    (hJ : IsOpen J) (hJD : J ⊆ D.regular) (hV : IsOpen V) (hVO : V ⊆ O)
    (hK : IsCompact K) (hKU : K ⊆ J ×ˢ V ×ˢ univ)
    (hr : ContMDiffOn 𝓘(ℝ, F) I 3 r V)
    {a : ℝ × F × F → ℝ} (ha : ContDiffOn ℝ 1 a (J ×ˢ V ×ˢ univ))
    (heV : range (fun x => (e x : F)) ⊆ V) :
    ∃ L : ℝ≥0, ∀ q ∈ K,
      ‖retractionParabolicResidual (fun y => (e (r y) : F))
        (fun q => a q • chartChristoffelContraction (G q.1) α q.2.2 q.2.2 q.2.1) a q‖ ≤
        L * (‖q.2.1 - (e (r q.2.1) : F)‖ +
          ‖q.2.2 - fderiv ℝ (fun y => (e (r y) : F)) q.2.1 q.2.2‖) := by
  exact exists_retractionParabolicResidual_christoffel_bound_on_open_set_of_metricFamilySmoothOn
    g G α hG he hgeo hleft (hJ.prod (hV.prod isOpen_univ)) hJD hV hVO hK hKU Subset.rfl
    hr ha (fun q hq => ⟨(hKU hq).1, heV (mem_range_self _), mem_univ _⟩)


end

variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


theorem periodic_mem_range_of_christoffel_parabolic_equation_on_open_set
    (g : ℝ → SmoothRiemannianMetric I M) {O : TopologicalSpace.Opens F}
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) O) (α : O)
    {D : RealTimeInterval} (hG : MetricFamilySmoothOn D G)
    {e : M → O} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {J : Set ℝ} (hgeo : ∀ t ∈ J, hasVanishingSecondFundamentalFormAlongCurves (g t) (G t) e)
    {r : F → M} (hleft : ∀ x, r (e x) = x)
    {V : Set F} {U K : Set (ℝ × F × F)}
    (hU : IsOpen U) (hJD : J ⊆ D.regular) (hV : IsOpen V) (hVO : V ⊆ O)
    (hK : IsCompact K) (hKU : K ⊆ U) (hUJV : U ⊆ J ×ˢ V ×ˢ univ)
    (hr : ContMDiffOn 𝓘(ℝ, F) I 3 r V)
    {a : ℝ × F × F → ℝ} (ha : ContDiffOn ℝ 1 a U)
    (hPU : ∀ q ∈ K,
      (q.1, (e (r q.2.1) : F), fderiv ℝ (fun y => (e (r y) : F)) q.2.1 q.2.2) ∈ U)
    {u : ℝ → ℝ → F} {s v δ : ℝ} (hsv : s < v) (hδ : 0 < δ)
    (hper : ∀ x t, u (x + 1) t = u x t)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc s v))
    (hinit : ∀ x, u x s ∈ range (fun y => (e y : F)))
    (hx : ∀ x t, t ∈ Ioo s v → ContDiffAt ℝ 2 (fun y => u y t) x)
    (ht : ∀ x t, t ∈ Ioo s v → DifferentiableAt ℝ (fun τ => u x τ) t)
    (hjet : ∀ x t, t ∈ Icc s v → (t, u x t, deriv (fun y => u y t) x) ∈ K)
    (hell : ∀ q ∈ K, δ ≤ a q)
    (heq : ∀ x t, t ∈ Ioo s v →
      deriv (fun τ => u x τ) t -
          a (t, u x t, deriv (fun y => u y t) x) • deriv (deriv (fun y => u y t)) x =
        a (t, u x t, deriv (fun y => u y t) x) •
          chartChristoffelContraction (G t) α (deriv (fun y => u y t) x)
            (deriv (fun y => u y t) x) (u x t)) :
    ∀ x t, t ∈ Icc s v → u x t ∈ range (fun y => (e y : F)) := by
  obtain ⟨L, hL⟩ := exists_retractionParabolicResidual_christoffel_bound_on_open_set_of_metricFamilySmoothOn
    g G α hG he hgeo hleft hU hJD hV hVO hK hKU hUJV hr ha hPU
  have hP : ContDiffOn ℝ 3 (fun y => (e (r y) : F)) V :=
    (((contMDiff_subtype_val.comp he).of_le (by decide : (3 : ℕ∞ω) ≤ ∞)).comp_contMDiffOn hr).contDiffOn
  have hfix := periodic_comp_eq_of_parabolic_residual_bound
    (P := fun y => (e (r y) : F))
    (a := fun x t => a (t, u x t, deriv (fun y => u y t) x))
    (L := L) hsv hδ hper hcont
    (hP.continuousOn.mono (by
      rintro _ ⟨⟨x, t⟩, hxt, rfl⟩
      exact (hUJV (hKU (hjet x t hxt.2))).2.1))
    (fun x => by obtain ⟨y, hy⟩ := hinit x; rw [← hy, hleft]) hx ht
    (fun x t ht' => (hP.contDiffAt
      (hV.mem_nhds (hUJV (hKU (hjet x t ⟨ht'.1.le, ht'.2.le⟩))).2.1)).of_le (by norm_num))
    (fun x t ht' => hell _ (hjet x t ⟨ht'.1.le, ht'.2.le⟩)) (by
      intro x t ht'
      rw [heq x t ht']
      exact hL _ (hjet x t ⟨ht'.1.le, ht'.2.le⟩))
  intro x t ht'
  exact ⟨r (u x t), hfix x t ht'⟩

theorem periodic_mem_range_of_christoffel_parabolic_equation
    (g : ℝ → SmoothRiemannianMetric I M) {O : TopologicalSpace.Opens F}
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) O) (α : O)
    {D : RealTimeInterval} (hG : MetricFamilySmoothOn D G)
    {e : M → O} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {J : Set ℝ} (hgeo : ∀ t ∈ J, hasVanishingSecondFundamentalFormAlongCurves (g t) (G t) e)
    {r : F → M} (hleft : ∀ x, r (e x) = x)
    {V : Set F} {K : Set (ℝ × F × F)}
    (hJ : IsOpen J) (hJD : J ⊆ D.regular) (hV : IsOpen V) (hVO : V ⊆ O)
    (hK : IsCompact K) (hKU : K ⊆ J ×ˢ V ×ˢ univ)
    (hr : ContMDiffOn 𝓘(ℝ, F) I 3 r V)
    {a : ℝ × F × F → ℝ} (ha : ContDiffOn ℝ 1 a (J ×ˢ V ×ˢ univ))
    (heV : range (fun x => (e x : F)) ⊆ V)
    {u : ℝ → ℝ → F} {s v δ : ℝ} (hsv : s < v) (hδ : 0 < δ)
    (hper : ∀ x t, u (x + 1) t = u x t)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc s v))
    (hinit : ∀ x, u x s ∈ range (fun y => (e y : F)))
    (hx : ∀ x t, t ∈ Ioo s v → ContDiffAt ℝ 2 (fun y => u y t) x)
    (ht : ∀ x t, t ∈ Ioo s v → DifferentiableAt ℝ (fun τ => u x τ) t)
    (hjet : ∀ x t, t ∈ Icc s v → (t, u x t, deriv (fun y => u y t) x) ∈ K)
    (hell : ∀ q ∈ K, δ ≤ a q)
    (heq : ∀ x t, t ∈ Ioo s v →
      deriv (fun τ => u x τ) t -
          a (t, u x t, deriv (fun y => u y t) x) • deriv (deriv (fun y => u y t)) x =
        a (t, u x t, deriv (fun y => u y t) x) •
          chartChristoffelContraction (G t) α (deriv (fun y => u y t) x)
            (deriv (fun y => u y t) x) (u x t)) :
    ∀ x t, t ∈ Icc s v → u x t ∈ range (fun y => (e y : F)) := by
  exact periodic_mem_range_of_christoffel_parabolic_equation_on_open_set g G α hG he hgeo hleft
    (hJ.prod (hV.prod isOpen_univ)) hJD hV hVO hK hKU Subset.rfl hr ha
    (fun q hq => ⟨(hKU hq).1, heV (mem_range_self _), mem_univ _⟩)
    hsv hδ hper hcont hinit hx ht hjet hell heq


theorem periodic_mem_range_of_christoffel_parabolic_equation_on_open_set_of_continuous_deriv
    (g : ℝ → SmoothRiemannianMetric I M) {O : TopologicalSpace.Opens F}
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) O) (α : O)
    {D : RealTimeInterval} (hG : MetricFamilySmoothOn D G)
    {e : M → O} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {J : Set ℝ} (hgeo : ∀ t ∈ J, hasVanishingSecondFundamentalFormAlongCurves (g t) (G t) e)
    {r : F → M} (hleft : ∀ x, r (e x) = x)
    {V : Set F} {U : Set (ℝ × F × F)}
    (hU : IsOpen U) (hJD : J ⊆ D.regular) (hV : IsOpen V) (hVO : V ⊆ O)
    (hr : ContMDiffOn 𝓘(ℝ, F) I 3 r V)
    {a : ℝ × F × F → ℝ} (ha : ContDiffOn ℝ 1 a U) (hUJV : U ⊆ J ×ˢ V ×ˢ univ)
    {u : ℝ → ℝ → F} {s v δ : ℝ} (hsv : s < v) (hδ : 0 < δ)
    (hper : ∀ x t, u (x + 1) t = u x t)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc s v))
    (hinit : ∀ x, u x s ∈ range (fun y => (e y : F)))
    (hx : ∀ x t, t ∈ Ioo s v → ContDiffAt ℝ 2 (fun y => u y t) x)
    (ht : ∀ x t, t ∈ Ioo s v → DifferentiableAt ℝ (fun τ => u x τ) t)
    (hDu : ContinuousOn (fun p : ℝ × ℝ => deriv (fun y => u y p.2) p.1)
      (Icc 0 1 ×ˢ Icc s v))
    (hjetU : ∀ x t, t ∈ Icc s v → (t, u x t, deriv (fun y => u y t) x) ∈ U)
    (hprojectedJetU : ∀ x t, t ∈ Icc s v →
      (t, (e (r (u x t)) : F),
        fderiv ℝ (fun y => (e (r y) : F)) (u x t) (deriv (fun y => u y t) x)) ∈ U)
    (hell : ∀ x t, t ∈ Icc s v → δ ≤ a (t, u x t, deriv (fun y => u y t) x))
    (heq : ∀ x t, t ∈ Ioo s v →
      deriv (fun τ => u x τ) t -
          a (t, u x t, deriv (fun y => u y t) x) • deriv (deriv (fun y => u y t)) x =
        a (t, u x t, deriv (fun y => u y t) x) •
          chartChristoffelContraction (G t) α (deriv (fun y => u y t) x)
            (deriv (fun y => u y t) x) (u x t)) :
    ∀ x t, t ∈ Icc s v → u x t ∈ range (fun y => (e y : F)) := by
  let K : Set (ℝ × F × F) :=
    (fun p : ℝ × ℝ => (p.2, u p.1 p.2, deriv (fun y => u y p.2) p.1)) ''
      (univ ×ˢ Icc s v)
  have hK : IsCompact K := isCompact_image_firstJet_of_periodic hper hcont hDu
  have hKU : K ⊆ U := by
    rintro q ⟨⟨x, t⟩, hxt, rfl⟩
    exact hjetU x t hxt.2
  have hPU : ∀ q ∈ K,
      (q.1, (e (r q.2.1) : F), fderiv ℝ (fun y => (e (r y) : F)) q.2.1 q.2.2) ∈ U := by
    rintro q ⟨⟨x, t⟩, hxt, rfl⟩
    exact hprojectedJetU x t hxt.2
  apply periodic_mem_range_of_christoffel_parabolic_equation_on_open_set g G α hG he hgeo hleft
    hU hJD hV hVO hK hKU hUJV hr ha hPU hsv hδ hper hcont hinit hx ht
  · intro x t ht'
    exact ⟨(x,t), ⟨mem_univ x, ht'⟩, rfl⟩
  · rintro q ⟨⟨x, t⟩, hxt, rfl⟩
    exact hell x t hxt.2
  · exact heq

theorem periodic_mem_range_of_christoffel_parabolic_equation_of_continuous_deriv
    (g : ℝ → SmoothRiemannianMetric I M) {O : TopologicalSpace.Opens F}
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) O) (α : O)
    {D : RealTimeInterval} (hG : MetricFamilySmoothOn D G)
    {e : M → O} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {J : Set ℝ} (hgeo : ∀ t ∈ J, hasVanishingSecondFundamentalFormAlongCurves (g t) (G t) e)
    {r : F → M} (hleft : ∀ x, r (e x) = x)
    {V : Set F}
    (hJ : IsOpen J) (hJD : J ⊆ D.regular) (hV : IsOpen V) (hVO : V ⊆ O)
    (hr : ContMDiffOn 𝓘(ℝ, F) I 3 r V)
    {a : ℝ × F × F → ℝ} (ha : ContDiffOn ℝ 1 a (J ×ˢ V ×ˢ univ))
    (heV : range (fun x => (e x : F)) ⊆ V)
    {u : ℝ → ℝ → F} {s v δ : ℝ} (hsv : s < v) (hδ : 0 < δ)
    (hper : ∀ x t, u (x + 1) t = u x t)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc s v))
    (hinit : ∀ x, u x s ∈ range (fun y => (e y : F)))
    (hx : ∀ x t, t ∈ Ioo s v → ContDiffAt ℝ 2 (fun y => u y t) x)
    (ht : ∀ x t, t ∈ Ioo s v → DifferentiableAt ℝ (fun τ => u x τ) t)
    (hDu : ContinuousOn (fun p : ℝ × ℝ => deriv (fun y => u y p.2) p.1)
      (Icc 0 1 ×ˢ Icc s v))
    (hwindow : Icc s v ⊆ J) (himage : ∀ x t, t ∈ Icc s v → u x t ∈ V)
    (hell : ∀ x t, t ∈ Icc s v → δ ≤ a (t, u x t, deriv (fun y => u y t) x))
    (heq : ∀ x t, t ∈ Ioo s v →
      deriv (fun τ => u x τ) t -
          a (t, u x t, deriv (fun y => u y t) x) • deriv (deriv (fun y => u y t)) x =
        a (t, u x t, deriv (fun y => u y t) x) •
          chartChristoffelContraction (G t) α (deriv (fun y => u y t) x)
            (deriv (fun y => u y t) x) (u x t)) :
    ∀ x t, t ∈ Icc s v → u x t ∈ range (fun y => (e y : F)) := by
  let K : Set (ℝ × F × F) :=
    (fun p : ℝ × ℝ => (p.2, u p.1 p.2, deriv (fun y => u y p.2) p.1)) ''
      (univ ×ˢ Icc s v)
  have hK : IsCompact K := isCompact_image_firstJet_of_periodic hper hcont hDu
  have hKU : K ⊆ J ×ˢ V ×ˢ univ := by
    rintro q ⟨⟨x, t⟩, hxt, rfl⟩
    exact ⟨hwindow hxt.2, himage x t hxt.2, mem_univ _⟩
  apply periodic_mem_range_of_christoffel_parabolic_equation g G α hG he hgeo hleft
    hJ hJD hV hVO hK hKU hr ha heV hsv hδ hper hcont hinit hx ht
  · intro x t ht'
    exact ⟨(x,t), ⟨mem_univ x, ht'⟩, rfl⟩
  · rintro q ⟨⟨x, t⟩, hxt, rfl⟩
    exact hell x t hxt.2
  · exact heq

end DifferentialGeometry.Analysis.Parabolic

noncomputable section
open Set
open scoped ContDiff Manifold NNReal

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Curvature

variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem periodic_mem_range_of_scaled_christoffel_equation
    (g : ℝ → SmoothRiemannianMetric I M) {O : TopologicalSpace.Opens F}
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) O) (α : O)
    {D : RealTimeInterval} (hG : MetricFamilySmoothOn D G)
    {e : M → O} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {J : Set ℝ} (hgeo : ∀ t ∈ J, hasVanishingSecondFundamentalFormAlongCurves (g t) (G t) e)
    {r : F → M} (hleft : ∀ x, r (e x) = x)
    {V : Set F} (hJ : IsOpen J) (hJD : J ⊆ D.regular) (hV : IsOpen V) (hVO : V ⊆ O)
    (hr : ContMDiffOn 𝓘(ℝ, F) I 3 r V) (heV : range (fun x => (e x : F)) ⊆ V)
    {u : ℝ → ℝ → F} {a : ℝ → ℝ → ℝ} {s v δ : ℝ} (A : ℝ≥0)
    (hsv : s < v) (hδ : 0 < δ)
    (hper : ∀ x t, u (x + 1) t = u x t)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc s v))
    (hinit : ∀ x, u x s ∈ range (fun y => (e y : F)))
    (hx : ∀ x t, t ∈ Ioo s v → ContDiffAt ℝ 2 (fun y => u y t) x)
    (ht : ∀ x t, t ∈ Ioo s v → DifferentiableAt ℝ (fun τ => u x τ) t)
    (hDu : ContinuousOn (fun p : ℝ × ℝ => deriv (fun y => u y p.2) p.1)
      (Icc 0 1 ×ˢ Icc s v))
    (hwindow : Icc s v ⊆ J) (himage : ∀ x t, t ∈ Icc s v → u x t ∈ V)
    (hell : ∀ x t, t ∈ Ioo s v → δ ≤ a x t)
    (hbound : ∀ x t, t ∈ Ioo s v → a x t ≤ A)
    (heq : ∀ x t, t ∈ Ioo s v →
      deriv (fun τ => u x τ) t = a x t •
        (deriv (deriv (fun y => u y t)) x +
          chartChristoffelContraction (G t) α (deriv (fun y => u y t) x)
            (deriv (fun y => u y t) x) (u x t))) :
    ∀ x t, t ∈ Icc s v → u x t ∈ range (fun y => (e y : F)) := by
  let P := fun y => (e (r y) : F)
  let K : Set (ℝ × F × F) :=
    (fun p : ℝ × ℝ => (p.2, u p.1 p.2, deriv (fun y => u y p.2) p.1)) ''
      (univ ×ˢ Icc s v)
  have hK : IsCompact K := isCompact_image_firstJet_of_periodic hper hcont hDu
  have hKU : K ⊆ J ×ˢ V ×ˢ univ := by
    rintro q ⟨⟨x, t⟩, hxt, rfl⟩
    exact ⟨hwindow hxt.2, himage x t hxt.2, mem_univ _⟩
  obtain ⟨L, hL⟩ := exists_retractionParabolicResidual_christoffel_bound_of_metricFamilySmoothOn
    g G α hG he hgeo hleft hJ hJD hV hVO hK hKU hr
    (a := fun _ => (1 : ℝ)) contDiffOn_const heV
  have hP : ContDiffOn ℝ 3 P V :=
    (((contMDiff_subtype_val.comp he).of_le (by decide : (3 : ℕ∞ω) ≤ ∞)).comp_contMDiffOn hr).contDiffOn
  have hfix := periodic_comp_eq_of_parabolic_residual_bound
    (P := P) (a := a) (L := (A : ℝ) * L) hsv hδ hper hcont
    (hP.continuousOn.mono (by
      rintro _ ⟨⟨x, t⟩, hxt, rfl⟩
      exact himage x t hxt.2))
    (fun x => by obtain ⟨y, hy⟩ := hinit x; change (e (r (u x s)) : F) = _; rw [← hy, hleft])
    hx ht (fun x t ht' => (hP.contDiffAt
      (hV.mem_nhds (himage x t ⟨ht'.1.le, ht'.2.le⟩))).of_le (by norm_num)) hell (by
      intro x t ht'
      let p := deriv (fun y => u y t) x
      let Γ := chartChristoffelContraction (G t) α p p (u x t)
      have hres := hL (t, u x t, p) ⟨(x, t), ⟨mem_univ _, ht'.1.le, ht'.2.le⟩, rfl⟩
      simp only [retractionParabolicResidual, one_smul] at hres
      change ‖Γ - fderiv ℝ P (u x t) Γ +
        fderiv ℝ (fderiv ℝ P) (u x t) p p‖ ≤
          (L : ℝ) * (‖u x t - P (u x t)‖ + ‖p - fderiv ℝ P (u x t) p‖) at hres
      rw [heq x t ht', smul_add, add_sub_cancel_left, map_smul]
      rw [← smul_sub, ← smul_add, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (hδ.le.trans (hell x t ht'))]
      calc
        _ ≤ (A : ℝ) * ‖Γ - fderiv ℝ P (u x t) Γ +
            fderiv ℝ (fderiv ℝ P) (u x t) p p‖ :=
          mul_le_mul_of_nonneg_right (hbound x t ht') (norm_nonneg _)
        _ ≤ (A : ℝ) * ((L : ℝ) *
            (‖u x t - P (u x t)‖ + ‖p - fderiv ℝ P (u x t) p‖)) :=
          mul_le_mul_of_nonneg_left hres A.coe_nonneg
        _ = _ := by rw [mul_assoc])
  intro x t ht'
  exact ⟨r (u x t), hfix x t ht'⟩

end DifferentialGeometry.Analysis.Parabolic
end
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Euclidean/InvariantSubmanifold.lean ======
