import Submission.Obl.SphereFlow__surface_rounding.Complex.ChartLaplacian
import Submission.Vendor.LeanPool.JacobianDiffgeo.GenusSphereHeadline
import LeanPool.JacobianDiffgeo.SphereTopology.GlobalPrimitive
import Submission.Vendor.LeanPool.JacobianDiffgeo.ProperDegree.GenusZeroFinisher
import Submission.Vendor.LeanPool.JacobianDiffgeo.MappingDegree.Degree
import Submission.Vendor.LeanPool.JacobianDiffgeo.LocalMultiplicity.Composition

/-!
# Complex manifolds charted by isothermal charts

An `IsoCover g₀ cov X` is a complex manifold `X` with a map `proj : X → M` such that the chart of
`X` at every point is an isothermal chart of `(M, g₀)` read through `proj`. Two cases are used:
`X = M` itself with an oriented isothermal atlas (`proj = id`), and the orientation double cover
of a non-orientable `M`.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology ComplexConjugate

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A complex manifold whose charts are isothermal charts of `(M, g₀)` read through `proj`. -/
structure IsoCover (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] where
  /-- The projection to the surface. -/
  proj : X → M
  /-- The isothermal chart of `M` underlying the chart of `X` at `q`. -/
  iso : ∀ q : X, IsothermalChart g₀ cov (proj q)
  /-- The chart of `X` at `q` is `iso q` read through `proj`. -/
  chart_apply : ∀ q : X, ∀ r ∈ (chartAt ℂ q).source, chartAt ℂ q r = (iso q).chart (proj r)
  /-- The projection maps the chart source at `q` into the source of `iso q`. -/
  proj_mem : ∀ q : X, ∀ r ∈ (chartAt ℂ q).source, proj r ∈ (iso q).chart.source

variable {g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

namespace IsoCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]


/-- Through the inverse chart, the projection is the inverse isothermal chart. -/
theorem proj_chart_symm (P : IsoCover g₀ cov X) (q : X) {ζ : ℂ}
    (hζ : ζ ∈ (chartAt ℂ q).target) :
    P.proj ((chartAt ℂ q).symm ζ) = (P.iso q).chart.symm ζ := by
  obtain ⟨r, hr, rfl⟩ : ∃ r ∈ (chartAt ℂ q).source, chartAt ℂ q r = ζ :=
    ⟨_, (chartAt ℂ q).map_target hζ, (chartAt ℂ q).right_inv hζ⟩
  rw [(chartAt ℂ q).left_inv hr, P.chart_apply q r hr]
  have h := (P.iso q).chart.toPartialEquiv.left_inv (P.proj_mem q r hr)
  exact h.symm

/-- The target of the chart at `q` lies in the target of `iso q`. -/
theorem chart_target_subset (P : IsoCover g₀ cov X) (q : X) {ζ : ℂ}
    (hζ : ζ ∈ (chartAt ℂ q).target) : ζ ∈ (P.iso q).chart.target := by
  obtain ⟨r, hr, rfl⟩ : ∃ r ∈ (chartAt ℂ q).source, chartAt ℂ q r = ζ :=
    ⟨_, (chartAt ℂ q).map_target hζ, (chartAt ℂ q).right_inv hζ⟩
  rw [P.chart_apply q r hr]
  exact (P.iso q).chart.map_source (P.proj_mem q r hr)

end IsoCover

variable [ModelWithCorners.Boundaryless I] [T2Space M]

/-- The surface itself, charted by a choice of isothermal charts. -/
noncomputable def isoAtlasCover (c : ∀ x : M, IsothermalChart g₀ cov x) :
    letI := isoAtlas c; IsoCover g₀ cov M :=
  letI := isoAtlas c
  { proj := id
    iso := c
    chart_apply := fun _ _ _ ↦ rfl
    proj_mem := fun _ _ hr ↦ hr }


/-- A fixed-point-free involution of a complex manifold which is complex conjugation in charts:
the deck transformation of the orientation double cover of a non-orientable surface. -/
structure AntiInvolution (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] where
  /-- The involution. -/
  toFun : X → X
  continuous_toFun : Continuous toFun
  invol : ∀ p, toFun (toFun p) = p
  ne_self : ∀ p, toFun p ≠ p
  mem_source : ∀ p, ∀ q ∈ (chartAt ℂ p).source, toFun q ∈ (chartAt ℂ (toFun p)).source
  chart_apply : ∀ p, ∀ q ∈ (chartAt ℂ p).source,
    chartAt ℂ (toFun p) (toFun q) = conj (chartAt ℂ p q)

/-- The antipodal map `w ↦ -1/w̄` of the Riemann sphere (`0 ↦ ∞ ↦ 0`). -/
noncomputable def antipode (p : OnePoint ℂ) : OnePoint ℂ :=
  p.elim ((0 : ℂ) : OnePoint ℂ) fun w ↦ if w = 0 then OnePoint.infty else ((-(conj w)⁻¹ : ℂ) : OnePoint ℂ)

@[scoped simp] theorem antipode_infty : antipode OnePoint.infty = ((0 : ℂ) : OnePoint ℂ) := rfl

theorem antipode_coe' (w : ℂ) : antipode (w : OnePoint ℂ) =
    if w = 0 then OnePoint.infty else ((-(conj w)⁻¹ : ℂ) : OnePoint ℂ) := rfl

theorem antipode_coe {w : ℂ} (hw : w ≠ 0) :
    antipode (w : OnePoint ℂ) = ((-(conj w)⁻¹ : ℂ) : OnePoint ℂ) := by
  rw [antipode_coe', if_neg hw]

@[scoped simp] theorem antipode_zero : antipode ((0 : ℂ) : OnePoint ℂ) = OnePoint.infty := by
  rw [antipode_coe', if_pos rfl]

end Submission.Obl.SphereFlow__surface_rounding.Complex
