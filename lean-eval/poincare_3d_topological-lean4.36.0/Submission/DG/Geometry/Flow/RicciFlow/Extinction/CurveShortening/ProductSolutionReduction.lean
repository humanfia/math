-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/CoverCovariantDerivative.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductCoveringMap.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductCoveringDerivative.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductCurveSmoothLift.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductSolutionReduction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Product
import Submission.DG.Geometry.Connection.ProductAlongCurve
import Submission.DG.Geometry.Connection.ParallelTransport.Construction.Existence
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Connection
import Submission.DG.Geometry.Connection.ParallelTransport.Naturality.PullbackLocalIso
import Submission.DG.Topology.Manifold.InverseFunctionTheorem.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/CoverCovariantDerivative.lean ======
section


noncomputable section

open Bundle Manifold Set Filter
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong (covDerivAlong)

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

theorem ProductCurve.cover_covariantDerivative_of_boundaryless {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [BoundarylessManifold I M]
    (c : ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ)
    (hlambda : 0 < lambda) (t : ℝ) (V : c.Field (I := I))
    (hV : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun x => (⟨c.coverLift x t, V x t⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))))
    (x : ℝ) :
    covDerivAlong (coverProductMetric (g t) lambda hlambda) (fun z => c.coverLift z t)
      (fun z => V z t) x = c.Dx g V x t := by
  have hsec : ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun z => (⟨c.coverLift z t, V z t⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))) x :=
    hV.contMDiffAt
  have hprod : ContMDiffAt 𝓘(ℝ, ℝ) (I.tangent.prod 𝓘(ℝ, ℝ).tangent) ∞
      (fun z => (equivTangentBundleProd I M 𝓘(ℝ, ℝ) ℝ)
        (⟨c.coverLift z t, V z t⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))) x :=
    (contMDiff_equivTangentBundleProd (I := I) (I' := 𝓘(ℝ, ℝ)) (M := M) (M' := ℝ)
      (n := ∞)).contMDiffAt.comp x hsec
  have hfirst : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
      (fun z => (⟨c.projection.lift z t, (V z t).1⟩ : TangentBundle I M)) x :=
    ((contMDiff_fst (I := I.tangent) (J := 𝓘(ℝ, ℝ).tangent) (M := TangentBundle I M)
      (N := TangentBundle 𝓘(ℝ, ℝ) ℝ)).contMDiffAt.comp x hprod).mdifferentiableAt (by simp)
  have hsecond : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent
      (fun z => (⟨c.y z t, (V z t).2⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) x :=
    ((contMDiff_snd (I := I.tangent) (J := 𝓘(ℝ, ℝ).tangent) (M := TangentBundle I M)
      (N := TangentBundle 𝓘(ℝ, ℝ) ℝ)).contMDiffAt.comp x hprod).mdifferentiableAt (by simp)
  have hsplit := DifferentialGeometry.Geometry.Connection.covDerivAlong_prod (g := g t)
    (g' := DifferentialGeometry.scaleMetric (I := 𝓘(ℝ, ℝ)) (lambda ^ 2) (pow_pos hlambda 2)
      (DifferentialGeometry.euclideanMetric (E := ℝ)))
    (γ := fun z => c.projection.lift z t) (γ' := fun z => c.y z t)
    (Z := fun z => (V z t).1) (Z' := fun z => (V z t).2) x hfirst hsecond
  have hflat := covDerivAlong_scaleEuclideanLine_eq_deriv (lambda ^ 2) (pow_pos hlambda 2)
    (fun z => c.y z t) (fun z => (V z t).2) x
  have hcongr :=
    DifferentialGeometry.Geometry.Riemannian.Variation.covDerivAlong_congr_of_eventuallyEq
      (g := coverProductMetric (g t) lambda hlambda) (γ := fun z => c.coverLift z t)
    (V := fun z => V z t)
    (W := fun u => ((fun z => (V z t).1) u, (fun z => (V z t).2) u)) (t := x)
    (Filter.Eventually.of_forall fun u => Prod.mk.eta.symm)
  have hcur : (fun z => c.coverLift z t) = fun u => (c.projection.lift u t, c.y u t) := rfl
  rw [hcongr]
  unfold coverProductMetric
  rw [hcur, ProductCurve.Dx]
  exact hsplit.trans (by rw [hflat]; rfl)

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/CoverCovariantDerivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductCoveringMap.lean ======
section


noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace ProductCurve

variable (c : ProductCurve M)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] in
theorem coverLift_space_mdifferentiableAt {J : Set ℝ} (hc : c.SmoothOn (I := I) J)
    (x t : ℝ) (ht : t ∈ J) :
    MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun z => c.coverLift z t) x := by
  have hmem : (x, t) ∈ (univ : Set ℝ) ×ˢ J := ⟨mem_univ x, ht⟩
  have hz' : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : ℝ => (z, t)) univ x := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiffWithinAt_id.prodMk contMDiffWithinAt_const
  have hto : Set.MapsTo (fun z : ℝ => (z, t)) univ ((univ : Set ℝ) ×ˢ J) :=
    fun z _ => ⟨mem_univ z, ht⟩
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun z => c.projection.lift z t) x := by
    have hcomp : ContMDiffWithinAt 𝓘(ℝ, ℝ) I ∞
        ((fun p : ℝ × ℝ => c.projection.lift p.1 p.2) ∘ fun z : ℝ => (z, t)) univ x :=
      (hc.1 (x, t) hmem).comp x hz' hto
    exact (contMDiffWithinAt_univ.mp hcomp).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun z => c.y z t) x := by
    have hcomp : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        ((fun p : ℝ × ℝ => c.y p.1 p.2) ∘ fun z : ℝ => (z, t)) univ x :=
      ((hc.2 (x, t) hmem).contMDiffWithinAt).comp x hz' hto
    exact (contMDiffWithinAt_univ.mp hcomp).mdifferentiableAt (by simp)
  exact h1.prodMk h2

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem map_X_eq (A : QuotientProductAtlas I M) {J : Set ℝ} (hc : c.SmoothOn (I := I) J)
    (x t : ℝ) (ht : t ∈ J) :
    letI := A.charts
    letI := A.smoothManifold
    c.map.X (I := I.prod 𝓘(ℝ, ℝ)) x t =
      mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (productCoverProjection (M := M))
        (c.coverLift x t) (c.X (I := I) x t) := by
  let := A.charts
  let := A.smoothManifold
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun z => c.coverLift z t) x :=
    c.coverLift_space_mdifferentiableAt (I := I) hc x t ht
  have hf : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
      (productCoverProjection (M := M)) (c.coverLift x t) :=
    (A.cover_smooth.mdifferentiable (by simp)).mdifferentiableAt
  have hcongr : (fun y : ℝ => c.map (y : Surgery.Topology.Circle) t)
      = productCoverProjection (M := M) ∘ fun y => c.coverLift y t := by
    funext y
    exact (c.coverProjection_lift y t).symm
  have hcomp : (mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ))
        (fun y : ℝ => c.map (y : Surgery.Topology.Circle) t) x) (1 : ℝ) =
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (productCoverProjection (M := M))
        (c.coverLift x t)) ((mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ))
        (fun y : ℝ => c.coverLift y t) x) (1 : ℝ)) := by
    rw [hcongr, mfderiv_comp x hf hγ]
    rfl
  exact hcomp.trans (congrArg (fun z =>
    (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
      (productCoverProjection (M := M)) (c.coverLift x t)) z)
    (c.cover_spatial_derivative (I := I) J hc x t ht))

omit [CompleteSpace E] in
theorem map_speed_eq [T2Space M] (A : QuotientProductAtlas I M) [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (x t : ℝ) (ht : t ∈ J) :
    letI := A.charts
    letI := A.smoothManifold
    c.map.speed (I := I.prod 𝓘(ℝ, ℝ))
        (fun s => quotientProductMetric A (g s) lambda hlambda) x t =
      c.speed g lambda x t := by
  let := A.charts
  let := A.smoothManifold
  have hstep : (quotientProductMetric A (g t) lambda hlambda).inner
        (productCoverProjection (M := M) (c.coverLift x t))
        (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (productCoverProjection (M := M))
          (c.coverLift x t) (c.X (I := I) x t))
        (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (productCoverProjection (M := M))
          (c.coverLift x t) (c.X (I := I) x t)) =
      c.inner g lambda x t (c.X (I := I) x t) (c.X (I := I) x t) := by
    refine (localPullMetric_inner (quotientProductMetric A (g t) lambda hlambda)
      (productCoverProjection (M := M)) (isLocalDiffeomorph_productCoverProjection A)
      (c.coverLift x t) (c.X (I := I) x t) (c.X (I := I) x t)).symm.trans ?_
    rw [quotientProductMetric_localPull A (g t) lambda hlambda]
    exact coverProductMetric_inner (g t) lambda hlambda (c.coverLift x t)
      (c.X (I := I) x t) (c.X (I := I) x t)
  rw [CurveMap.speed, ProductCurve.speed]
  simp only [CurveMap.lift]
  rw [← c.coverProjection_lift x t, c.map_X_eq A hc x t ht]
  exact congrArg Real.sqrt hstep

omit [CompleteSpace E] in
theorem map_unitTangent_eq [T2Space M] (A : QuotientProductAtlas I M) [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (x t : ℝ) (ht : t ∈ J) :
    letI := A.charts
    letI := A.smoothManifold
    c.map.unitTangent (I := I.prod 𝓘(ℝ, ℝ))
        (fun s => quotientProductMetric A (g s) lambda hlambda) x t =
      mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (productCoverProjection (M := M))
        (c.coverLift x t) (c.unitTangent g lambda x t) := by
  let := A.charts
  let := A.smoothManifold
  rw [CurveMap.unitTangent, ProductCurve.unitTangent,
    c.map_speed_eq A g lambda hlambda hc x t ht, c.map_X_eq A hc x t ht]
  exact (ContinuousLinearMap.map_smul
    (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (productCoverProjection (M := M))
      (c.coverLift x t)) ((c.speed g lambda x t)⁻¹) (c.X (I := I) x t)).symm

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem map_X_eq_zero_iff (A : QuotientProductAtlas I M)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (x t : ℝ) (ht : t ∈ J) :
    letI := A.charts
    letI := A.smoothManifold
    c.map.X (I := I.prod 𝓘(ℝ, ℝ)) x t = 0 ↔ c.X (I := I) x t = 0 := by
  let := A.charts
  let := A.smoothManifold
  constructor
  · intro h
    have h' : (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (productCoverProjection (M := M))
          (c.coverLift x t)) (c.X (I := I) x t) =
        (0 : TangentSpace (I.prod 𝓘(ℝ, ℝ))
          (productCoverProjection (M := M) (c.coverLift x t))) := by
      rw [← c.map_X_eq A hc x t ht]
      exact h
    exact (A.cover_derivative_bijective (c.coverLift x t)).injective
      (h'.trans (map_zero (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
        (productCoverProjection (M := M)) (c.coverLift x t))).symm)
  · intro h
    have h'' : (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (productCoverProjection (M := M))
          (c.coverLift x t)) (c.X (I := I) x t) =
        (0 : TangentSpace (I.prod 𝓘(ℝ, ℝ))
          (productCoverProjection (M := M) (c.coverLift x t))) := by
      rw [h]
      exact map_zero _
    rw [c.map_X_eq A hc x t ht]
    exact h''

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem map_immersedOn_iff (A : QuotientProductAtlas I M)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) :
    letI := A.charts
    letI := A.smoothManifold
    c.map.ImmersedOn (I := I.prod 𝓘(ℝ, ℝ)) J ↔ c.ImmersedOn (I := I) J := by
  let := A.charts
  let := A.smoothManifold
  constructor
  · intro h x t ht
    by_contra hx
    exact h x t ht ((c.map_X_eq_zero_iff A hc x t ht).mpr hx)
  · intro h x t ht
    by_contra hx
    exact h x t ht ((c.map_X_eq_zero_iff A hc x t ht).mp hx)

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem smoothOn_map (A : QuotientProductAtlas I M) {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) :
    letI := A.charts
    letI := A.smoothManifold
    c.map.SmoothOn (I := I.prod 𝓘(ℝ, ℝ)) J := by
  let := A.charts
  let := A.smoothManifold
  have hcover : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ => c.coverLift p.1 p.2) (univ ×ˢ J) := by
    intro p hp
    exact (hc.1 p hp).prodMk (hc.2 p hp).contMDiffWithinAt
  refine (A.cover_smooth.comp_contMDiffOn hcover).congr (fun p _ => ?_)
  exact (c.coverProjection_lift p.1 p.2).symm

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] in
theorem coverLift_time_mdifferentiableWithinAt {J : Set ℝ} (hc : c.SmoothOn (I := I) J)
    (x t : ℝ) (ht : t ∈ J) :
    MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun s => c.coverLift x s) J t := by
  have hz : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun s : ℝ => (x, s)) J t := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiffWithinAt_const.prodMk contMDiffWithinAt_id
  have hto : Set.MapsTo (fun s : ℝ => (x, s)) J ((univ : Set ℝ) ×ˢ J) :=
    fun s hs => ⟨mem_univ x, hs⟩
  have h1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I (fun s => c.projection.lift x s) J t :=
    (c.projection.time_slice_contMDiffWithinAt (I := I) J hc.1 x t ht).mdifferentiableWithinAt
      (by simp)
  have h2 : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => c.y x s) J t := by
    have hcomp : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        ((fun p : ℝ × ℝ => c.y p.1 p.2) ∘ fun s : ℝ => (x, s)) J t :=
      ((hc.2 (x, t) ⟨mem_univ x, ht⟩).contMDiffWithinAt).comp t hz hto
    exact hcomp.mdifferentiableWithinAt (by simp)
  exact h1.prodMk h2

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] in
theorem cover_time_derivative {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (x t : ℝ) (ht : t ∈ J)
    (huniq : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) J t) :
    mfderivWithin 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun s => c.coverLift x s) J t (1 : ℝ) =
      c.velocity (I := I) J x t := by
  have h1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I (fun s => c.projection.lift x s) J t :=
    (c.projection.time_slice_contMDiffWithinAt (I := I) J hc.1 x t ht).mdifferentiableWithinAt
      (by simp)
  have h2 : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => c.y x s) J t := by
    have hz : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun s : ℝ => (x, s)) J t := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact contMDiffWithinAt_const.prodMk contMDiffWithinAt_id
    have hto : Set.MapsTo (fun s : ℝ => (x, s)) J ((univ : Set ℝ) ×ˢ J) :=
      fun s hs => ⟨mem_univ x, hs⟩
    have hcomp : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        ((fun p : ℝ × ℝ => c.y p.1 p.2) ∘ fun s : ℝ => (x, s)) J t :=
      ((hc.2 (x, t) ⟨mem_univ x, ht⟩).contMDiffWithinAt).comp t hz hto
    exact hcomp.mdifferentiableWithinAt (by simp)
  have hpair := mfderivWithin_prodMk h1 h2 huniq
  have hy : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => c.y x s) J t (1 : ℝ) =
      derivWithin (c.y x) J t := by
    rw [mfderivWithin_eq_fderivWithin]
    rfl
  rw [show (fun s => c.coverLift x s) = fun s => (c.projection.lift x s, c.y x s) from rfl,
    hpair]
  exact Prod.ext rfl hy

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem map_velocity_eq (A : QuotientProductAtlas I M)
    (J : Set ℝ) (hc : c.SmoothOn (I := I) J) (x t : ℝ) (ht : t ∈ J)
    (huniq : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) J t) :
    letI := A.charts
    letI := A.smoothManifold
    c.map.velocity (I := I.prod 𝓘(ℝ, ℝ)) J x t =
      mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (productCoverProjection (M := M))
        (c.coverLift x t) (c.velocity (I := I) J x t) := by
  let := A.charts
  let := A.smoothManifold
  have hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ))
      (fun s => c.coverLift x s) J t :=
    c.coverLift_time_mdifferentiableWithinAt (I := I) hc x t ht
  have hf : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
      (productCoverProjection (M := M)) (c.coverLift x t) :=
    (A.cover_smooth.mdifferentiable (by simp)).mdifferentiableAt
  have hcongr : c.map.lift x = productCoverProjection (M := M) ∘ fun s => c.coverLift x s := by
    funext s
    exact (c.coverProjection_lift x s).symm
  have hvel : c.map.velocity (I := I.prod 𝓘(ℝ, ℝ)) J x t =
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (productCoverProjection (M := M))
        (c.coverLift x t)) ((mfderivWithin 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ))
        (fun s => c.coverLift x s) J t) (1 : ℝ)) := by
    rw [CurveMap.velocity, hcongr,
      mfderivWithin_comp t hf hγ (fun s _ => Set.mem_univ (c.coverLift x s)) huniq,
      mfderivWithin_univ]
    rfl
  rw [hvel, c.cover_time_derivative hc x t ht huniq]

def CoverSmoothLift (A : QuotientProductAtlas I M)
    (c : ProductCurve M) (J : Set ℝ) : Prop :=
  letI := A.charts
  letI := A.smoothManifold
  c.map.SmoothOn (I := I.prod 𝓘(ℝ, ℝ)) J → c.SmoothOn (I := I) J

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem CoverSmoothLift_empty (A : QuotientProductAtlas I M)
    (c : ProductCurve M) : CoverSmoothLift A c ∅ := by
  let := A.charts
  let := A.smoothManifold
  intro _
  exact ⟨fun p hp => absurd hp.2 (by simp), fun p hp => absurd hp.2 (by simp)⟩

end ProductCurve

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductCoveringMap.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductCoveringDerivative.lean ======
section


noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace ProductCurve

variable (c : ProductCurve M)

def Field.SmoothOn {c : ProductCurve M} (V : c.Field (I := I)) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)).tangent ∞
    (fun x => (⟨c.coverLift x t, V x t⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × ℝ)))

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] in
theorem coverLift_contMDiffAt {J : Set ℝ} (hc : c.SmoothOn (I := I) J)
    (x t : ℝ) (ht : t ∈ J) :
    ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun z => c.coverLift z t) x := by
  have hmem : (x, t) ∈ (univ : Set ℝ) ×ˢ J := ⟨mem_univ x, ht⟩
  have hcover : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ => c.coverLift p.1 p.2) (univ ×ˢ J) (x, t) :=
    (hc.1 (x, t) hmem).prodMk (hc.2 (x, t) hmem).contMDiffWithinAt
  have hz : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : ℝ => (z, t)) univ x := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiffWithinAt_id.prodMk contMDiffWithinAt_const
  have hto : MapsTo (fun z : ℝ => (z, t)) univ ((univ : Set ℝ) ×ˢ J) :=
    fun z _ => ⟨mem_univ z, ht⟩
  exact contMDiffWithinAt_univ.mp (hcover.comp x hz hto)

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem chartRepAt_differentiableAt_of_field_smooth {J : Set ℝ} (V : c.Field (I := I))
    (hV : V.SmoothOn (I := I) J) (x t : ℝ) (ht : t ∈ J) :
    DifferentiableAt ℝ (chartRepAt (I := I.prod 𝓘(ℝ, ℝ))
      (fun z => c.coverLift z t) (fun z => V z t) x) x := by
  have hsec : ContMDiffWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun z : ℝ => (⟨c.coverLift z t, V z t⟩ :
        TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))) univ x :=
    ((hV t ht).contMDiffAt).contMDiffWithinAt
  have hdiff := chartRepAtBase_differentiableWithinAt (I := I.prod 𝓘(ℝ, ℝ))
    (γ := fun z => c.coverLift z t) (V := fun z => V z t) (J := univ) (t := x) hsec
  rw [differentiableWithinAt_univ] at hdiff
  exact hdiff

end ProductCurve

omit [CompleteSpace E] in
theorem covDerivAlong_productCoverProjection (A : QuotientProductAtlas I M) [T2Space M]
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    (γ : ℝ → M × ℝ) (V : ∀ s, TangentSpace (I.prod 𝓘(ℝ, ℝ)) (γ s)) (x : ℝ)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ γ x)
    (hV : DifferentiableAt ℝ (chartRepAt (I := I.prod 𝓘(ℝ, ℝ)) γ V x) x) :
    letI := A.charts
    letI := A.smoothManifold
    mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) productCoverProjection (γ x)
        (covDerivAlong (I := I.prod 𝓘(ℝ, ℝ)) (coverProductMetric g lambda hlambda) γ V x) =
      covDerivAlong (I := I.prod 𝓘(ℝ, ℝ)) (quotientProductMetric A g lambda hlambda)
        (fun s => productCoverProjection (γ s))
        (fun s => mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) productCoverProjection
          (γ s) (V s)) x := by
  let := A.charts
  let := A.smoothManifold
  let : NeZero (Module.finrank ℝ (E × ℝ)) :=
    ⟨by rw [Module.finrank_prod, Module.finrank_self]; exact Nat.succ_ne_zero _⟩
  exact covDerivAlong_map_of_eq_localPullMetric (I := I.prod 𝓘(ℝ, ℝ))
    (J := I.prod 𝓘(ℝ, ℝ))
    (g := quotientProductMetric A g lambda hlambda)
    (f := productCoverProjection (M := M))
    (isLocalDiffeomorph_productCoverProjection A)
    (k := coverProductMetric g lambda hlambda)
    (quotientProductMetric_localPull A g lambda hlambda) γ V x hγ hV

namespace ProductCurve

variable (c : ProductCurve M)

omit [CompleteSpace E] in
set_option backward.isDefEq.respectTransparency false in
theorem map_curvatureVector_eq (A : QuotientProductAtlas I M) [T2Space M] [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J)
    (hU : (c.unitTangent g lambda).SmoothOn (I := I) J)
    (x t : ℝ) (ht : t ∈ J) :
    letI := A.charts
    letI := A.smoothManifold
    mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) productCoverProjection (c.coverLift x t)
        (c.curvatureVector g lambda x t) =
      c.map.curvatureVector (I := I.prod 𝓘(ℝ, ℝ))
        (fun s => quotientProductMetric A (g s) lambda hlambda) x t := by
  let := A.charts
  let := A.smoothManifold
  have hγ : ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun z => c.coverLift z t) x :=
    c.coverLift_contMDiffAt (I := I) hc x t ht
  have hV : DifferentiableAt ℝ (chartRepAt (I := I.prod 𝓘(ℝ, ℝ))
      (fun z => c.coverLift z t) (fun z => c.unitTangent g lambda z t) x) x :=
    c.chartRepAt_differentiableAt_of_field_smooth (I := I) (c.unitTangent g lambda) hU x t ht
  have hnat := covDerivAlong_productCoverProjection (I := I) (M := M) A (g t) lambda hlambda
    (fun z => c.coverLift z t) (fun z => c.unitTangent g lambda z t) x hγ hV
  have hcover := ProductCurve.cover_covariantDerivative_of_boundaryless (I := I) c g lambda hlambda
    t (c.unitTangent g lambda) (hU t ht) x
  have hcurve : (fun s => c.map.lift s t) =
      fun s => productCoverProjection (c.coverLift s t) := by
    funext s
    exact (c.coverProjection_lift s t).symm
  have hfield : (fun s => c.map.unitTangent (I := I.prod 𝓘(ℝ, ℝ))
        (fun s => quotientProductMetric A (g s) lambda hlambda) s t) =
      fun s => mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) productCoverProjection
        (c.coverLift s t) (c.unitTangent g lambda s t) := by
    funext s
    exact c.map_unitTangent_eq (I := I) A g lambda hlambda hc s t ht
  have hmap : covDerivAlong (I := I.prod 𝓘(ℝ, ℝ))
        (quotientProductMetric A (g t) lambda hlambda)
        (fun s => productCoverProjection (c.coverLift s t))
        (fun s => mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) productCoverProjection
          (c.coverLift s t) (c.unitTangent g lambda s t)) x =
      c.map.Dx (I := I.prod 𝓘(ℝ, ℝ))
        (fun s => quotientProductMetric A (g s) lambda hlambda)
        (c.map.unitTangent (I := I.prod 𝓘(ℝ, ℝ))
          (fun s => quotientProductMetric A (g s) lambda hlambda)) x t := by
    simp only [CurveMap.Dx]
    rw [hcurve, hfield]
  have hcur : c.curvatureVector g lambda x t =
      (c.speed g lambda x t)⁻¹ • c.Dx (I := I) g (c.unitTangent g lambda) x t := rfl
  have hmapcur : c.map.curvatureVector (I := I.prod 𝓘(ℝ, ℝ))
        (fun s => quotientProductMetric A (g s) lambda hlambda) x t =
      (c.map.speed (I := I.prod 𝓘(ℝ, ℝ))
          (fun s => quotientProductMetric A (g s) lambda hlambda) x t)⁻¹ •
        c.map.Dx (I := I.prod 𝓘(ℝ, ℝ))
          (fun s => quotientProductMetric A (g s) lambda hlambda)
          (c.map.unitTangent (I := I.prod 𝓘(ℝ, ℝ))
            (fun s => quotientProductMetric A (g s) lambda hlambda)) x t := rfl
  rw [hcur, hmapcur, map_smul, ← hcover, hnat, hmap,
    c.map_speed_eq (I := I) A g lambda hlambda hc x t ht]

omit [CompleteSpace E] in
theorem map_isSolutionOn_of_isSolutionOn (A : QuotientProductAtlas I M) [T2Space M]
    [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (huniq : ∀ t ∈ J, UniqueMDiffWithinAt 𝓘(ℝ, ℝ) J t)
    (hc : c.IsSolutionOn g lambda J)
    (hU : (c.unitTangent g lambda).SmoothOn (I := I) J) :
    letI := A.charts
    letI := A.smoothManifold
    c.map.IsSolutionOn (I := I.prod 𝓘(ℝ, ℝ))
      (fun s => quotientProductMetric A (g s) lambda hlambda) J := by
  let := A.charts
  let := A.smoothManifold
  refine ⟨c.smoothOn_map (I := I) A hc.smooth,
    (c.map_immersedOn_iff (I := I) A hc.smooth).mpr hc.immersed, ?_⟩
  intro x t ht
  rw [c.map_velocity_eq (I := I) A J hc.smooth x t ht (huniq t ht),
    hc.equation x t ht,
    c.map_curvatureVector_eq (I := I) A g lambda hlambda hc.smooth hU x t ht]

omit [CompleteSpace E] in
theorem map_isSolutionOn_of_isSolutionOn_of_interval (A : QuotientProductAtlas I M)
    [T2Space M] [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    {s u : ℝ} (hsu : s < u) {J : Set ℝ} (hJ : J = Ico s u ∨ J = Icc s u)
    (hc : c.IsSolutionOn g lambda J)
    (hU : (c.unitTangent g lambda).SmoothOn (I := I) J) :
    letI := A.charts
    letI := A.smoothManifold
    c.map.IsSolutionOn (I := I.prod 𝓘(ℝ, ℝ))
      (fun t => quotientProductMetric A (g t) lambda hlambda) J := by
  refine c.map_isSolutionOn_of_isSolutionOn (I := I) A g lambda hlambda ?_ hc hU
  intro t ht
  rcases hJ with hJ | hJ
  · rw [hJ] at ht ⊢
    exact uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr ((uniqueDiffOn_Ico s u) t ht)
  · rw [hJ] at ht ⊢
    exact uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr ((uniqueDiffOn_Icc hsu) t ht)

end ProductCurve

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductCoveringDerivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductCurveSmoothLift.lean ======
section


noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem isInvertible_of_injective_realLine (f : ℝ →L[ℝ] ℝ)
    (hf : Function.Injective f) : f.IsInvertible := by
  have hf1 : f 1 ≠ 0 := by
    intro h
    refine one_ne_zero (hf ?_)
    rw [h, map_zero]
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := (f 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
  · refine ContinuousLinearMap.ext fun x => ?_
    have hx : ∀ y : ℝ, f y = y * f 1 := fun y => by
      simpa [smul_eq_mul] using f.map_smul y (1 : ℝ)
    have hgy : ∀ y : ℝ, ((f 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ) y = (f 1)⁻¹ * y :=
      fun y => rfl
    rw [ContinuousLinearMap.comp_apply, hgy, hx ((f 1)⁻¹ * x),
      ContinuousLinearMap.id_apply]
    field_simp
  · refine ContinuousLinearMap.ext fun x => ?_
    have hx : ∀ y : ℝ, f y = y * f 1 := fun y => by
      simpa [smul_eq_mul] using f.map_smul y (1 : ℝ)
    have hgy : ∀ y : ℝ, ((f 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ) y = (f 1)⁻¹ * y :=
      fun y => rfl
    rw [ContinuousLinearMap.comp_apply, hx x, hgy, ContinuousLinearMap.id_apply]
    field_simp

private theorem isLocalDiffeomorphAt_addCircle_coe (t : ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun s : ℝ => (s : AddCircle (1 : ℝ))) t := by
  have hinv : ∀ y ∈ (univ : Set ℝ),
      (fderiv ℝ
        (writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) y
          (fun s : ℝ => (s : AddCircle (1 : ℝ))))
        (extChartAt 𝓘(ℝ, ℝ) y y)).IsInvertible := by
    intro y _
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (fun s : ℝ => (s : AddCircle (1 : ℝ))) y :=
      AddCircle.contMDiff_coe.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0)
    have hderiv : fderiv ℝ
          (writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) y
            (fun s : ℝ => (s : AddCircle (1 : ℝ))))
          (extChartAt 𝓘(ℝ, ℝ) y y) =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => (s : AddCircle (1 : ℝ))) y := by
      rw [hmd.mfderiv_abuse, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]
    rw [hderiv]
    exact isInvertible_of_injective_realLine _
      (AddCircle.bijective_mfderiv_coe y).1
  obtain ⟨Φ, htΦ, -, hEq⟩ :=
    DifferentialGeometry.Coordinates.exists_partialDiffeomorph_of_contMDiffOn_infty
      (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ)) (M := ℝ) (N := AddCircle (1 : ℝ))
      (x := t) isOpen_univ (mem_univ t) AddCircle.contMDiff_coe.contMDiffOn hinv
  exact ⟨Φ, htΦ, hEq⟩

theorem contDiffOn_of_contMDiffOn_addCircle_lift {U : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → AddCircle (1 : ℝ)} {y : ℝ × ℝ → ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ f U)
    (hy : ∀ p, (y p : AddCircle (1 : ℝ)) = f p)
    (hyc : ContinuousOn y U) : ContDiffOn ℝ ∞ y U := by
  intro q hq
  obtain ⟨Φ, hqΦ, hEqΦ⟩ := isLocalDiffeomorphAt_addCircle_coe (y q)
  have hΦ : Φ (y q) = f q := (hEqΦ hqΦ).symm.trans (hy q)
  have hfq : f q ∈ Φ.target := by
    rw [← hΦ]
    exact Φ.toPartialEquiv.map_source hqΦ
  have hsymm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (Φ.symm : AddCircle (1 : ℝ) → ℝ)
      (f q) :=
    Φ.symm.contMDiffOn_toFun.contMDiffAt (Φ.open_target.mem_nhds hfq)
  have hcomp : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
      ((Φ.symm : AddCircle (1 : ℝ) → ℝ) ∘ f) U q :=
    ContMDiffWithinAt.comp q hsymm.contMDiffWithinAt (hf q hq) (fun _ _ => mem_univ _)
  have hpt : y q = Φ.symm (f q) := by
    rw [← Φ.toPartialEquiv.left_inv hqΦ, hΦ]
    rfl
  have heq : y =ᶠ[𝓝[U] q] (Φ.symm : AddCircle (1 : ℝ) → ℝ) ∘ f := by
    filter_upwards [(hyc q hq).preimage_mem_nhdsWithin (Φ.open_source.mem_nhds hqΦ),
      (hf q hq).continuousWithinAt.preimage_mem_nhdsWithin (Φ.open_target.mem_nhds hfq)]
      with p hyp hfp
    have hp : Φ (y p) = f p := (hEqΦ hyp).symm.trans (hy p)
    rw [← Φ.toPartialEquiv.left_inv hyp, hp]
    rfl
  exact (contMDiffWithinAt_iff_contDiffWithinAt.mp hcomp).congr_of_eventuallyEq heq hpt

omit [CompleteSpace E] in
private theorem contMDiff_fst_quotientProductAtlas (A : QuotientProductAtlas I M) [I.Boundaryless] :
    letI := A.charts
    letI := A.smoothManifold
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) I ∞
      (Prod.fst : M × Surgery.Topology.Circle → M) := by
  let := A.charts
  let := A.smoothManifold
  intro z
  obtain ⟨w, hw⟩ := surjective_productCoverProjection (M := M) z
  obtain ⟨Φ, hwΦ, hEqΦ⟩ := isLocalDiffeomorph_productCoverProjection (I := I) (M := M) A w
  have hzΦ : z ∈ Φ.target := by
    rw [← hw, hEqΦ hwΦ]
    exact Φ.toPartialEquiv.map_source hwΦ
  have hsmooth : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞
      (Prod.fst : M × Surgery.Topology.Circle → M) Φ.target := by
    refine ((contMDiff_fst (I := I) (J := 𝓘(ℝ, ℝ)) (M := M) (N := ℝ)).comp_contMDiffOn
      Φ.symm.contMDiffOn_toFun).congr (fun z' hz' => ?_)
    have h1 : Φ (Φ.symm z') = z' := Φ.toPartialEquiv.right_inv hz'
    have h2 : productCoverProjection (Φ.symm z') = Φ (Φ.symm z') :=
      hEqΦ (Φ.toPartialEquiv.map_target hz')
    change Prod.fst z' = Prod.fst ((Φ.symm : M × Surgery.Topology.Circle → M × ℝ) z')
    calc Prod.fst z' = Prod.fst (Φ (Φ.symm z')) := by rw [h1]
      _ = Prod.fst (productCoverProjection (Φ.symm z')) := by rw [h2]
      _ = Prod.fst (Φ.symm z') := rfl
  exact hsmooth.contMDiffAt (Φ.open_target.mem_nhds hzΦ)

omit [CompleteSpace E] in
private theorem contMDiff_snd_quotientProductAtlas (A : QuotientProductAtlas I M) [I.Boundaryless] :
    letI := A.charts
    letI := A.smoothManifold
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (Prod.snd : M × Surgery.Topology.Circle → Surgery.Topology.Circle) := by
  let := A.charts
  let := A.smoothManifold
  intro z
  obtain ⟨w, hw⟩ := surjective_productCoverProjection (M := M) z
  obtain ⟨Φ, hwΦ, hEqΦ⟩ := isLocalDiffeomorph_productCoverProjection (I := I) (M := M) A w
  have hzΦ : z ∈ Φ.target := by
    rw [← hw, hEqΦ hwΦ]
    exact Φ.toPartialEquiv.map_source hwΦ
  have hsmooth : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (Prod.snd : M × Surgery.Topology.Circle → Surgery.Topology.Circle) Φ.target := by
    refine (AddCircle.contMDiff_coe.comp_contMDiffOn
      ((contMDiff_snd (I := I) (J := 𝓘(ℝ, ℝ)) (M := M) (N := ℝ)).comp_contMDiffOn
        Φ.symm.contMDiffOn_toFun)).congr (fun z' hz' => ?_)
    have h1 : Φ (Φ.symm z') = z' := Φ.toPartialEquiv.right_inv hz'
    have h3 : productCoverProjection (Φ.symm z') = Φ (Φ.symm z') :=
      hEqΦ (Φ.toPartialEquiv.map_target hz')
    calc (Prod.snd : M × Surgery.Topology.Circle → Surgery.Topology.Circle) z'
        = Prod.snd (Φ (Φ.symm z')) := by rw [h1]
      _ = Prod.snd (productCoverProjection (Φ.symm z')) := by rw [h3]
      _ = (((Φ.symm : M × Surgery.Topology.Circle → M × ℝ) z').2 :
          Surgery.Topology.Circle) := rfl
  exact hsmooth.contMDiffAt (Φ.open_target.mem_nhds hzΦ)

namespace ProductCurve

omit [CompleteSpace E] in
theorem projection_smoothOn_of_map_smoothOn (A : QuotientProductAtlas I M) [I.Boundaryless]
    (c : ProductCurve M) (J : Set ℝ)
    (hm : letI := A.charts
      letI := A.smoothManifold
      c.map.SmoothOn (I := I.prod 𝓘(ℝ, ℝ)) J) :
    c.projection.SmoothOn (I := I) J := by
  let := A.charts
  let := A.smoothManifold
  refine ((contMDiff_fst_quotientProductAtlas (I := I) (M := M) A).comp_contMDiffOn hm).congr
    (fun p _ => ?_)
  rfl

omit [CompleteSpace E] in
theorem contDiffOn_height_of_map_smoothOn_of_continuousOn (A : QuotientProductAtlas I M)
    [I.Boundaryless] (c : ProductCurve M) (J : Set ℝ)
    (hyc : ContinuousOn (fun p : ℝ × ℝ => c.y p.1 p.2) (univ ×ˢ J))
    (hm : letI := A.charts
      letI := A.smoothManifold
      c.map.SmoothOn (I := I.prod 𝓘(ℝ, ℝ)) J) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => c.y p.1 p.2) (univ ×ˢ J) := by
  let := A.charts
  let := A.smoothManifold
  refine contDiffOn_of_contMDiffOn_addCircle_lift ?_ (fun p => c.lift_eq p.1 p.2) hyc
  refine ((contMDiff_snd_quotientProductAtlas (I := I) (M := M) A).comp_contMDiffOn hm).congr
    (fun p _ => ?_)
  rfl

omit [CompleteSpace E] in
theorem coverSmoothLift_of_continuousOn_height (A : QuotientProductAtlas I M)
    [I.Boundaryless] (c : ProductCurve M) (J : Set ℝ)
    (hyc : ContinuousOn (fun p : ℝ × ℝ => c.y p.1 p.2) (univ ×ˢ J)) :
    CoverSmoothLift A c J := by
  intro hm
  exact ⟨c.projection_smoothOn_of_map_smoothOn A J hm,
    c.contDiffOn_height_of_map_smoothOn_of_continuousOn A J hyc hm⟩

end ProductCurve

def circleHeightJumpCurve : ProductCurve ℝ where
  map := fun _ t => (0, (t : Surgery.Topology.Circle))
  y := fun _ t => t + (if 0 ≤ t then 1 else 0)
  degree := 0
  lift_eq := by
    intro x t
    have hk : (((if 0 ≤ t then (1 : ℝ) else 0) : ℝ) : Surgery.Topology.Circle) = 0 := by
      by_cases h : 0 ≤ t
      · rw [ite_eq_left h, AddCircle.coe_period]
      · rw [ite_eq_right h, AddCircle.coe_zero]
    rw [AddCircle.coe_add, hk, add_zero]
  increment := by
    intro x t
    simp [Int.cast_zero]

private def circleHeightJump (p : ℝ × ℝ) : ℝ :=
  circleHeightJumpCurve.y p.1 p.2

private theorem circleHeightJump_not_continuousAt_zero :
    ¬ ContinuousAt circleHeightJump ((0 : ℝ), (0 : ℝ)) := by
  intro hca
  have h1 : circleHeightJump ((0 : ℝ), (0 : ℝ)) = 1 := by
    simp [circleHeightJump, circleHeightJumpCurve]
  have htend : Filter.Tendsto circleHeightJump (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 (1 : ℝ)) := by
    have := hca.tendsto
    rwa [h1] at this
  have hct : Filter.Tendsto (fun t : ℝ => circleHeightJump (0, t)) (𝓝 (0 : ℝ))
      (𝓝 (1 : ℝ)) :=
    htend.comp ((continuous_const.prodMk continuous_id).tendsto (0 : ℝ))
  have hA : {t : ℝ | 1 / 2 < circleHeightJump (0, t)} ∈ 𝓝 (0 : ℝ) :=
    hct.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨ε, hεpos, hε⟩ := Metric.mem_nhds_iff.mp hA
  have hhalf : 0 < ε / 2 := by linarith
  have ht : -(ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, show (-(ε / 2) - 0 : ℝ) = -(ε / 2) from by ring]
    rw [abs_neg, abs_of_pos hhalf]
    linarith
  have hgt : (1 : ℝ) / 2 < circleHeightJump (0, -(ε / 2)) := hε ht
  have hval : circleHeightJump (0, -(ε / 2)) = -(ε / 2) := by
    simp only [circleHeightJump, circleHeightJumpCurve]
    rw [ite_eq_right (by linarith : ¬ ((0 : ℝ) ≤ -(ε / 2))), add_zero]
  linarith

theorem not_contDiffOn_height_circleHeightJumpCurve :
    ¬ ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => circleHeightJumpCurve.y p.1 p.2)
      ((univ : Set ℝ) ×ˢ (univ : Set ℝ)) := by
  intro h
  exact circleHeightJump_not_continuousAt_zero (h.continuousOn.continuousAt (by simp))

theorem not_coverSmoothLift_circleHeightJumpCurve (A : QuotientProductAtlas 𝓘(ℝ, ℝ) ℝ) :
    ¬ ProductCurve.CoverSmoothLift A circleHeightJumpCurve Set.univ := by
  let := A.charts
  let := A.smoothManifold
  intro h
  have hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ => ((0 : ℝ), p.2)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact ContMDiff.prodMap contMDiff_const contMDiff_id
  have hm : circleHeightJumpCurve.map.SmoothOn (I := (𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      Set.univ := by
    refine ((A.cover_smooth.comp hg).contMDiffOn).congr (fun p _ => ?_)
    rfl
  exact not_contDiffOn_height_circleHeightJumpCurve (h hm).2

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductCurveSmoothLift.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductSolutionReduction.lean ======
section


noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem uniqueMDiffWithinAt_of_mem_Ico_or_Icc {s u t : ℝ} {J : Set ℝ} (hsu : s < u)
    (hJ : J = Ico s u ∨ J = Icc s u) (ht : t ∈ J) :
    UniqueMDiffWithinAt 𝓘(ℝ, ℝ) J t := by
  have h : UniqueDiffWithinAt ℝ J t := by
    rcases hJ with rfl | rfl
    · exact uniqueDiffOn_Ico s u t ht
    · exact uniqueDiffOn_Icc hsu t ht
  exact h.uniqueMDiffWithinAt

namespace ProductCurve

omit [CompleteSpace E] in
theorem map_isSolutionOn_of_frontiers
    (A : QuotientProductAtlas I M) [T2Space M] [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    (c : ProductCurve M) {J : Set ℝ}
    (hU : (c.unitTangent g lambda).SmoothOn (I := I) J)
    (huniq : ∀ t ∈ J, UniqueMDiffWithinAt 𝓘(ℝ, ℝ) J t)
    (hc : c.IsSolutionOn g lambda J) :
    letI := A.charts
    letI := A.smoothManifold
    c.map.IsSolutionOn (I := I.prod 𝓘(ℝ, ℝ))
      (fun t => quotientProductMetric A (g t) lambda hlambda) J := by
  let := A.charts
  let := A.smoothManifold
  exact c.map_isSolutionOn_of_isSolutionOn A g lambda hlambda huniq hc hU

omit [CompleteSpace E] in
theorem isSolutionOn_of_map_isSolutionOn_of_coverSmoothLift
    (A : QuotientProductAtlas I M) [T2Space M] [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    (c : ProductCurve M) {J : Set ℝ}
    (hyc : ContinuousOn (fun p : ℝ × ℝ => c.y p.1 p.2) (univ ×ˢ J))
    (hU : (c.unitTangent g lambda).SmoothOn (I := I) J)
    (huniq : ∀ t ∈ J, UniqueMDiffWithinAt 𝓘(ℝ, ℝ) J t)
    (hm : letI := A.charts
      letI := A.smoothManifold
      c.map.IsSolutionOn (I := I.prod 𝓘(ℝ, ℝ))
        (fun t => quotientProductMetric A (g t) lambda hlambda) J) :
    c.IsSolutionOn g lambda J := by
  let := A.charts
  let := A.smoothManifold
  have hc : c.SmoothOn (I := I) J := (c.coverSmoothLift_of_continuousOn_height A J hyc) hm.smooth
  refine ⟨hc, (c.map_immersedOn_iff A hc).mp hm.immersed, ?_⟩
  intro x t ht
  have h1 : mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (productCoverProjection (M := M))
      (c.coverLift x t) (c.velocity (I := I) J x t) =
      c.map.velocity (I := I.prod 𝓘(ℝ, ℝ)) J x t :=
    (c.map_velocity_eq A J hc x t ht (huniq t ht)).symm
  have h2 : mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (productCoverProjection (M := M))
      (c.coverLift x t) (c.curvatureVector (I := I) g lambda x t) =
      c.map.velocity (I := I.prod 𝓘(ℝ, ℝ)) J x t :=
    (c.map_curvatureVector_eq A g lambda hlambda hc hU x t ht).trans
      (hm.equation x t ht).symm
  exact (A.cover_derivative_bijective (c.coverLift x t)).injective (h1.trans h2.symm)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem Field.smoothOn_X (c : ProductCurve M) {J : Set ℝ} (hc : c.SmoothOn (I := I) J) :
    (c.X (I := I)).SmoothOn (I := I) J := by
  have hjoint : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ => c.coverLift p.1 p.2) ((univ : Set ℝ) ×ˢ J) := by
    intro p hp
    exact (hc.1 p hp).prodMk (hc.2 p hp).contMDiffWithinAt
  have hcover : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ => c.coverLift p.1 p.2) ((univ : Set ℝ) ×ˢ J) := by
    have h := hjoint
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
    exact h
  have hj := ContMDiffOn.time_mfderivWithin (I := 𝓘(ℝ, ℝ)) (I' := I.prod 𝓘(ℝ, ℝ))
    (N := M × ℝ) (γ := fun x t => c.coverLift x t) (s := (univ : Set ℝ)) (u := J)
    (n := ∞) (m := ∞) hcover uniqueDiffOn_univ le_rfl
  intro t ht
  have hslice : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun x : ℝ => (⟨c.coverLift x t, mfderivWithin 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ))
        (fun y => c.coverLift y t) univ x (1 : ℝ)⟩ :
        TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))) univ :=
    hj.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun x _ => ⟨mem_univ x, ht⟩)
  exact contMDiffOn_univ.mp (hslice.congr (fun x _ => by
    have hx : mfderivWithin 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun y => c.coverLift y t) univ x
        (1 : ℝ) = c.X (I := I) x t := by
      rw [mfderivWithin_univ]
      exact c.cover_spatial_derivative (I := I) J hc x t ht
    rw [hx]))

omit [CompleteSpace E] in
theorem product_solution_iff_of_frontiers
    (A : QuotientProductAtlas I M) [T2Space M] [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    (c : ProductCurve M) {s u : ℝ} (hsu : s < u) {J : Set ℝ}
    (hJ : J = Ico s u ∨ J = Icc s u)
    (hyc : ContinuousOn (fun p : ℝ × ℝ => c.y p.1 p.2) (univ ×ˢ J))
    (hU : (c.unitTangent g lambda).SmoothOn (I := I) J) :
    letI := A.charts
    letI := A.smoothManifold
    c.IsSolutionOn g lambda J ↔
      c.map.IsSolutionOn (I := I.prod 𝓘(ℝ, ℝ))
        (fun t => quotientProductMetric A (g t) lambda hlambda) J := by
  let := A.charts
  let := A.smoothManifold
  have huniq : ∀ t ∈ J, UniqueMDiffWithinAt 𝓘(ℝ, ℝ) J t :=
    fun _ ht => uniqueMDiffWithinAt_of_mem_Ico_or_Icc hsu hJ ht
  exact ⟨c.map_isSolutionOn_of_frontiers A g lambda hlambda hU huniq,
    c.isSolutionOn_of_map_isSolutionOn_of_coverSmoothLift A g lambda hlambda
      hyc hU huniq⟩

end ProductCurve

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductSolutionReduction.lean ======
