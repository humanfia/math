import Submission.Obl.SphereFlow__surface_rounding.Complex.EuclidCoefficient
import Submission.Obl.constant_curvature_sphere.LocalSphericalFrame

/-!
# Local parallel frames of a locally flat connection

For a smooth torsion-free metric connection whose curvature vanishes on an open set `U`, the
Euclidean linear system of `EuclidCoefficient` is flat on the chart image of `U`. The accepted
local linear Frobenius theorem (o002) then gives, near every point of `U`, pairs `(a, V)` of a
function and a vector field with `da = ⟨·, V⟩` and `∇V = 0`, with arbitrary initial values.
This is the flat, local analogue of o002's `exists_local_sphericalFrame`.
-/

open Bundle CovariantDerivative VectorField LeanEval.Geometry.SphereTheorem Set Filter
  ContinuousLinearMap
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

open Submission.Obl.constant_curvature_sphere
open Submission.Obl.constant_curvature_sphere.ChartConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]
  [RiemannianBundle (TangentSpace I : M → Type _)]

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- The curvature of `cov` vanishes on `U`, tested on globally smooth fields. -/
def FlatOn (U : Set M) : Prop :=
  ∀ X Y Z : ∀ x : M, TangentSpace I x,
    ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
    ContMDiff I I.tangent ∞ (T% Z) → ∀ x ∈ U, curv cov X Y Z x = 0

variable [ContMDiffCovariantDerivative cov ∞]

/-- Local flatness applies to fields that are smooth only on an open set. -/
theorem curv_eq_zero_on {U : Set M} (hR : FlatOn cov U)
    {X Y Z : ∀ x : M, TangentSpace I x} {V : Set M}
    (hV : IsOpen V) (hX : ContMDiffOn I I.tangent ∞ (T% X) V)
    (hY : ContMDiffOn I I.tangent ∞ (T% Y) V)
    (hZ : ContMDiffOn I I.tangent ∞ (T% Z) V) {x : M} (hxV : x ∈ V) (hxU : x ∈ U) :
    curv cov X Y Z x = 0 := by
  obtain ⟨X', hX', heX⟩ := exists_contMDiff_section_eventuallyEq hV hxV hX
  obtain ⟨Y', hY', heY⟩ := exists_contMDiff_section_eventuallyEq hV hxV hY
  obtain ⟨Z', hZ', heZ⟩ := exists_contMDiff_section_eventuallyEq hV hxV hZ
  rw [← curv_congr_germ_on cov hV hxV hX'.contMDiffOn hX hY'.contMDiffOn hY
    hZ'.contMDiffOn hZ heX heY heZ, hR X' Y' Z' hX' hY' hZ' x hxU]

omit [CompleteSpace E] in
/-- Local flatness becomes the vanishing of the coordinate curvature of the Christoffel
coefficients. -/
theorem gammaInChart_flat {U : Set M} (hR : FlatOn cov U)
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt I x₀).target)
    (hzU : (extChartAt I x₀).symm z ∈ U) (h k v : E) :
    fderiv ℝ (fun y ↦ gammaInChart cov x₀ y k v) z h -
      fderiv ℝ (fun y ↦ gammaInChart cov x₀ y h v) z k +
      gammaInChart cov x₀ z h (gammaInChart cov x₀ z k v) -
      gammaInChart cov x₀ z k (gammaInChart cov x₀ z h v) = 0 := by
  let x := (extChartAt I x₀).symm z
  have hx : x ∈ domain (I := I) x₀ := by
    simpa only [domain_eq, extChartAt_source, x] using (extChartAt I x₀).map_target hz
  have hs (w : E) := contMDiffOn_lift_const (I := I) x₀ w
  have hr := curv_eq_zero_on cov hR (open_domain (I := I) x₀) (hs h) (hs k) (hs v) hx hzU
  have hc := coord_curv_lift cov x₀ hx h k v
  simp only [coord, hr, map_zero] at hc
  rw [show extChartAt I x₀ x = z from (extChartAt I x₀).right_inv hz] at hc
  exact hc.symm

/-- The chart image of the flat region. -/
noncomputable def flatChartSet (x₀ : M) (U : Set M) : Set E :=
  (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' U

omit [CompleteSpace E] [T2Space M] [RiemannianBundle (TangentSpace I : M → Type _)] in
theorem isOpen_flatChartSet (x₀ : M) {U : Set M} (hU : IsOpen U) :
    IsOpen (flatChartSet (I := I) x₀ U) :=
  (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀) hU

variable [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- The Euclidean coefficient in a manifold chart is flat over the flat region. -/
theorem euclidCoefficient_flat (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    {U : Set M} (hU : IsOpen U) (hR : FlatOn cov U) (x₀ : M) :
    LinearFrobenius.IsFlatOn
      (EuclidCoefficient.coefficient (metricInChart (I := I) x₀) (gammaInChart cov x₀))
      (flatChartSet (I := I) x₀ U) := by
  apply EuclidCoefficient.isFlatOn (isOpen_flatChartSet x₀ hU)
    ((contDiffOn_metricInChart x₀).mono inter_subset_left)
    ((contDiffOn_gammaInChart cov x₀).mono inter_subset_left)
  · intro z hz h k
    exact gamma_symmetric cov htor x₀
      (by simpa only [domain_eq, extChartAt_source] using (extChartAt I x₀).map_target hz.1) h k
  · exact fun z hz h k v ↦ metricInChart_compatible cov hmet x₀ hz.1 h k v
  · exact fun z hz h k v ↦ gammaInChart_flat cov hR x₀ hz.1 hz.2 h k v

omit [CompleteSpace E] [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
/-- A coordinate solution of the Euclidean system is a parallel pair. -/
theorem chart_solution_parallel_euclid (x₀ : M) {f : E → ℝ × E} {W : Set E}
    (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W)
    (hsol : ∀ z ∈ W, ∀ h : E, fderiv ℝ f z h =
      EuclidCoefficient.coefficient (metricInChart (I := I) x₀) (gammaInChart cov x₀) z h (f z))
    {x : M} (hx : x ∈ chartDomain (I := I) x₀ W) (w : TangentSpace I x) :
    mvfderiv I (chartScalar (I := I) x₀ f) x w = inner ℝ w (chartVector (I := I) x₀ f x) ∧
      cov (chartVector (I := I) x₀ f) x w = 0 := by
  have hfd := (hf.contDiffAt (hW.mem_nhds hx.2)).differentiableAt (by simp)
  have hd₁ (h : E) : fderiv ℝ (fun z ↦ (f z).1) (extChartAt I x₀ x) h =
      metricInChart (I := I) x₀ (extChartAt I x₀ x) h (f (extChartAt I x₀ x)).2 := by
    rw [hfd.hasFDerivAt.fst.fderiv]
    change (fderiv ℝ f (extChartAt I x₀ x) h).1 = _
    rw [hsol _ hx.2, EuclidCoefficient.coefficient_apply]
  have hd₂ (h : E) : fderiv ℝ (fun z ↦ (f z).2) (extChartAt I x₀ x) h =
      -gammaInChart cov x₀ (extChartAt I x₀ x) h (f (extChartAt I x₀ x)).2 := by
    rw [hfd.hasFDerivAt.snd.fderiv]
    change (fderiv ℝ f (extChartAt I x₀ x) h).2 = _
    rw [hsol _ hx.2, EuclidCoefficient.coefficient_apply]
  constructor
  · change mvfderiv I ((fun z ↦ (f z).1) ∘ extChartAt I x₀) x w = _
    rw [mvfderiv_comp_chart x₀ hx.1 hfd.fst, hd₁, metricInChart_apply x₀ hx.1, metric_apply]
    simp only [lift, (triv (I := I) x₀).symmL_continuousLinearMapAt hx.1]
    rfl
  · have hY := (chartVector_smooth (I := I) x₀ hW hf).contMDiffAt
      ((open_chartDomain x₀ hW).mem_nhds hx)
    have he : coord x₀ (chartVector (I := I) x₀ f) =ᶠ[𝓝 x]
        (fun y ↦ (f (extChartAt I x₀ y)).2) :=
      Filter.eventuallyEq_of_mem ((open_domain (I := I) x₀).mem_nhds hx.1)
        (fun y hy ↦ coord_lift x₀ _ hy)
    have hc := coord_cov cov x₀ hx.1 (hY.mdifferentiableAt (by simp)) w
    rw [mvfderiv_congr_germ he, he.eq_of_nhds] at hc
    change (triv (I := I) x₀).continuousLinearMapAt ℝ x
      (cov (chartVector (I := I) x₀ f) x w) =
      mvfderiv I ((fun z ↦ (f z).2) ∘ extChartAt I x₀) x w + _ at hc
    rw [mvfderiv_comp_chart x₀ hx.1 hfd.snd, hd₂, gammaInChart_apply cov x₀ hx.1] at hc
    have heq : (triv (I := I) x₀).continuousLinearMapAt ℝ x
        (cov (chartVector (I := I) x₀ f) x w) =
        (triv (I := I) x₀).continuousLinearMapAt ℝ x 0 := by
      rw [map_zero, hc]
      abel
    have heq' := congrArg ((triv (I := I) x₀).symmL ℝ x) heq
    simpa only [(triv (I := I) x₀).symmL_continuousLinearMapAt hx.1] using heq'

/-- A local frame of parallel sections for the Euclidean connection. -/
structure LocalEuclidFrame (x₀ : M) where
  baseSet : Set M
  open_baseSet : IsOpen baseSet
  mem_baseSet : x₀ ∈ baseSet
  value : ∀ x : M, (ℝ × E) ≃ₗ[ℝ] (ℝ × TangentSpace I x)
  scalar_smooth : ∀ v, ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ (value y v).1) baseSet
  vector_smooth : ∀ v, ContMDiffOn I I.tangent ∞ (T% (fun y ↦ (value y v).2)) baseSet
  scalar_deriv : ∀ v x, x ∈ baseSet → ∀ w : TangentSpace I x,
    mvfderiv I (fun y ↦ (value y v).1) x w = inner ℝ w (value x v).2
  vector_deriv : ∀ v x, x ∈ baseSet → ∀ w : TangentSpace I x,
    cov (fun y ↦ (value y v).2) x w = 0

/-- Local flatness gives a local Euclidean parallel frame at every point of the flat region. -/
theorem exists_local_euclidFrame (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    {U : Set M} (hU : IsOpen U) (hR : FlatOn cov U) {x₀ : M} (hx₀ : x₀ ∈ U) :
    Nonempty (LocalEuclidFrame cov x₀) := by
  classical
  let A := EuclidCoefficient.coefficient (metricInChart (I := I) x₀) (gammaInChart cov x₀)
  have hA : ContDiffOn ℝ ∞ A (flatChartSet (I := I) x₀ U) :=
    (EuclidCoefficient.contDiffOn_coefficient (isOpen_extChartAt_target x₀)
      (contDiffOn_metricInChart x₀) (contDiffOn_gammaInChart cov x₀)).mono inter_subset_left
  have hz₀ : extChartAt I x₀ x₀ ∈ flatChartSet (I := I) x₀ U :=
    ⟨(extChartAt I x₀).map_source (mem_extChartAt_source x₀), by
      simpa only [mem_preimage, extChartAt_to_inv] using hx₀⟩
  obtain ⟨W, hW, hxW, hWt, T, hT, hTx, hTi, hTd⟩ :=
    LinearFrobenius.exists_parallel_frame_on (isOpen_flatChartSet x₀ hU) hA hz₀
      (euclidCoefficient_flat cov htor hmet hU hR x₀)
  let U' := chartDomain (I := I) x₀ W
  have hU' : IsOpen U' := open_chartDomain x₀ hW
  have hxU' : x₀ ∈ U' := ⟨mem_domain x₀, hxW⟩
  let value (y : M) : (ℝ × E) ≃ₗ[ℝ] (ℝ × TangentSpace I y) :=
    if hy : y ∈ U' then
      (hTi (extChartAt I x₀ y) hy.2).choose.toLinearEquiv.trans
        ((LinearEquiv.refl ℝ ℝ).prodCongr
          (((triv (I := I) x₀).continuousLinearEquivAt ℝ y hy.1).symm.toLinearEquiv))
    else (LinearEquiv.refl ℝ ℝ).prodCongr (tangentSpaceCastModel I y).symm.toLinearEquiv
  have hv (p : ℝ × E) (y : M) (hy : y ∈ U') : value y p =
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
  have hsc (p : ℝ × E) : ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ (value y p).1) U' := by
    apply (chartScalar_smooth (I := I) x₀ hW (hp p).contDiffOn).congr
    intro y hy
    simpa only using congrArg Prod.fst (hv p y hy)
  have hvc (p : ℝ × E) : ContMDiffOn I I.tangent ∞ (T% (fun y ↦ (value y p).2)) U' := by
    apply (chartVector_smooth (I := I) x₀ hW (hp p).contDiffOn).congr
    intro y hy
    congr 1
    exact congrArg Prod.snd (hv p y hy)
  have hlocal (p : ℝ × E) {x : M} (hx : x ∈ U') (w : TangentSpace I x) :=
    chart_solution_parallel_euclid cov x₀ hW (hp p).contDiffOn
      (fun z hz h ↦ hTd z hz h p) hx w
  refine ⟨⟨U', hU', hxU', value, hsc, hvc, ?_, ?_⟩⟩
  · intro p x hx w
    have he : (fun y ↦ (value y p).1) =ᶠ[𝓝 x]
        chartScalar (I := I) x₀ (fun z ↦ T z p) :=
      Filter.eventuallyEq_of_mem (hU'.mem_nhds hx)
        (fun y hy ↦ by simpa only using congrArg Prod.fst (hv p y hy))
    rw [mvfderiv_congr_germ he, (hlocal p hx w).1, hv p x hx]
  · intro p x hx w
    have he : ∀ᶠ y in 𝓝 x, (value y p).2 = chartVector (I := I) x₀ (fun z ↦ T z p) y :=
      Filter.eventuallyEq_of_mem (hU'.mem_nhds hx) (fun y hy ↦ congrArg Prod.snd (hv p y hy))
    have hc := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (((hvc p).contMDiffAt (hU'.mem_nhds hx)).mdifferentiableAt (by simp))
      (((chartVector_smooth (I := I) x₀ hW (hp p).contDiffOn).contMDiffAt
        (hU'.mem_nhds hx)).mdifferentiableAt (by simp)) univ_mem he
    rw [hc, (hlocal p hx w).2]

end Submission.Obl.SphereFlow__surface_rounding.Complex
