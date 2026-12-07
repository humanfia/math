import Submission.Obl.constant_curvature_sphere.ChartParallel
import Submission.Obl.constant_curvature_sphere.SphericalAtlas

open Bundle CovariantDerivative LeanEval.Geometry.SphereTheorem Set Filter ContinuousLinearMap
open scoped Manifold ContDiff Topology

namespace Submission.Obl.constant_curvature_sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]

/-- A local frame of parallel sections for the spherical connection. -/
structure LocalSphericalFrame (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x₀ : M) where
  baseSet : Set M
  open_baseSet : IsOpen baseSet
  mem_baseSet : x₀ ∈ baseSet
  value : ∀ x : M, (ℝ × E) ≃ (ℝ × TangentSpace I x)
  scalar_smooth : ∀ v, ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ (value y v).1) baseSet
  vector_smooth : ∀ v, ContMDiffOn I I.tangent ∞ (T% (fun y ↦ (value y v).2)) baseSet
  scalar_deriv : ∀ v x, x ∈ baseSet → ∀ w : TangentSpace I x,
    mvfderiv I (fun y ↦ (value y v).1) x w = inner ℝ w (value x v).2
  vector_deriv : ∀ v x, x ∈ baseSet → ∀ w : TangentSpace I x,
    cov (fun y ↦ (value y v).2) x w = -(value x v).1 • w

variable [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

open ChartConnection in
/-- Curvature one gives a local parallel frame of the spherical connection at every point. -/
theorem exists_local_sphericalFrame (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hR : ∀ X Y Z : ∀ x : M, TangentSpace I x,
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
      ContMDiff I I.tangent ∞ (T% Z) → ∀ x,
        curv cov X Y Z x = inner ℝ (Y x) (Z x) • X x - inner ℝ (X x) (Z x) • Y x)
    (x₀ : M) : Nonempty (LocalSphericalFrame cov x₀) := by
  classical
  let A := SphericalCoefficient.coefficient (metricInChart (I := I) x₀) (gammaInChart cov x₀)
  have hA : ContDiffOn ℝ ∞ A (extChartAt I x₀).target :=
    SphericalCoefficient.contDiffOn_coefficient (isOpen_extChartAt_target x₀)
      (contDiffOn_metricInChart x₀) (contDiffOn_gammaInChart cov x₀)
  obtain ⟨W, hW, hxW, hWt, T, hT, hTx, hTi, hTd⟩ :=
    LinearFrobenius.exists_parallel_frame_on (isOpen_extChartAt_target x₀) hA
      ((extChartAt I x₀).map_source (mem_extChartAt_source x₀))
      (sphericalCoefficient_flat cov htor hmet hR x₀)
  let U := chartDomain (I := I) x₀ W
  have hU : IsOpen U := open_chartDomain x₀ hW
  have hxU : x₀ ∈ U := ⟨mem_domain x₀, hxW⟩
  let value (y : M) : (ℝ × E) ≃ (ℝ × TangentSpace I y) :=
    if hy : y ∈ U then
      (hTi (extChartAt I x₀ y) hy.2).choose.toEquiv.trans
        ((Equiv.refl ℝ).prodCongr
          (((triv (I := I) x₀).continuousLinearEquivAt ℝ y hy.1).symm.toEquiv))
    else (Equiv.refl ℝ).prodCongr (tangentSpaceCastModel I y).symm.toEquiv
  have hv (p : ℝ × E) (y : M) (hy : y ∈ U) : value y p =
      (chartScalar (I := I) x₀ (fun z ↦ T z p) y,
        chartVector (I := I) x₀ (fun z ↦ T z p) y) := by
    dsimp only [value]
    rw [dite_eq_left hy]
    have ht : (hTi (extChartAt I x₀ y) hy.2).choose p = T (extChartAt I x₀ y) p :=
      DFunLike.congr_fun (hTi (extChartAt I x₀ y) hy.2).choose_spec p
    change (((hTi (extChartAt I x₀ y) hy.2).choose p).1,
      ((triv (I := I) x₀).continuousLinearEquivAt ℝ y hy.1).symm
        ((hTi (extChartAt I x₀ y) hy.2).choose p).2) = _
    rw [ht, (triv (I := I) x₀).symm_continuousLinearEquivAt_eq hy.1]
    rfl
  have hp (p : ℝ × E) : ContDiff ℝ ∞ (fun z ↦ T z p) := hT.clm_apply contDiff_const
  have hsc (p : ℝ × E) : ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ (value y p).1) U := by
    apply (chartScalar_smooth (I := I) x₀ hW (hp p).contDiffOn).congr
    intro y hy
    simpa only using congrArg Prod.fst (hv p y hy)
  have hvc (p : ℝ × E) : ContMDiffOn I I.tangent ∞ (T% (fun y ↦ (value y p).2)) U := by
    apply (chartVector_smooth (I := I) x₀ hW (hp p).contDiffOn).congr
    intro y hy
    congr 1
    exact congrArg Prod.snd (hv p y hy)
  have hlocal (p : ℝ × E) {x : M} (hx : x ∈ U) (w : TangentSpace I x) :=
    chart_solution_parallel cov x₀ hW (hp p).contDiffOn
      (fun z hz h ↦ hTd z hz h p) hx w
  refine ⟨⟨U, hU, hxU, value, hsc, hvc, ?_, ?_⟩⟩
  · intro p x hx w
    have he : (fun y ↦ (value y p).1) =ᶠ[𝓝 x]
        chartScalar (I := I) x₀ (fun z ↦ T z p) :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx) (fun y hy ↦ by simpa only using congrArg Prod.fst (hv p y hy))
    rw [mvfderiv_congr_germ he, (hlocal p hx w).1, hv p x hx]
  · intro p x hx w
    have he : ∀ᶠ y in 𝓝 x, (value y p).2 = chartVector (I := I) x₀ (fun z ↦ T z p) y :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx) (fun y hy ↦ congrArg Prod.snd (hv p y hy))
    have hc := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (((hvc p).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      (((chartVector_smooth (I := I) x₀ hW (hp p).contDiffOn).contMDiffAt
        (hU.mem_nhds hx)).mdifferentiableAt (by simp)) univ_mem he
    rw [hc, (hlocal p hx w).2, hv p x hx]

end Submission.Obl.constant_curvature_sphere
