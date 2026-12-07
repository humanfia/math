import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.Coordinate
import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.JetBounds
import Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.Slice

/-! # Coordinate form of the supplied conformal flow equation -/

open Bundle Set Filter Topology
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- The equation in the original obligation, named only to keep helper statements short. -/
def FlowEquation (g : RiemannianMetric (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (k : ℝ) (w : ℝ → M → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ X Y : (x : M) → TangentSpace I x,
    ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
    ∀ x : M, g.inner x (X x) (X x) = 1 → g.inner x (Y x) (Y x) = 1 →
    g.inner x (X x) (Y x) = 0 →
    HasDerivAt (fun s : ℝ => w s x)
      (k + Real.exp (-2 * w t x) *
        (((mvfderiv I (fun y : M => mvfderiv I (w t) y (X y)) x (X x) -
            mvfderiv I (w t) x (cov X x (X x))) +
          (mvfderiv I (fun y : M => mvfderiv I (w t) y (Y y)) x (Y x) -
            mvfderiv I (w t) x (cov Y x (Y x)))) -
          g.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))) t

/-- A fixed chart near any point has smooth time-independent coefficients for
the scalar equation. No parabolic regularity estimate is used in this reduction. -/
theorem exists_coordinate_equation
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (k : ℝ) (w : ℝ → M → ℝ)
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => w p.1 p.2) {p : ℝ × M | 0 < p.1})
    (hflow : FlowEquation g cov k w) (x₀ : M) :
    ∃ Ω : Set E, IsOpen Ω ∧ extChartAt I x₀ x₀ ∈ Ω ∧ Ω ⊆ (extChartAt I x₀).target ∧
      ∃ A₁ A₂ b : E → E, ∃ K₀ : E → ℝ,
        ContDiffOn ℝ ∞ A₁ Ω ∧ ContDiffOn ℝ ∞ A₂ Ω ∧ ContDiffOn ℝ ∞ b Ω ∧
        ContDiffOn ℝ ∞ K₀ Ω ∧
        (∀ z ∈ Ω, LinearIndependent ℝ ![A₁ z, A₂ z]) ∧
        ∀ t : ℝ, 0 < t → ∀ z ∈ Ω,
          deriv (fun s : ℝ => w s ((extChartAt I x₀).symm z)) t =
            k + Real.exp (-2 * w t ((extChartAt I x₀).symm z)) *
              (fderiv ℝ (fderiv ℝ (fun q : E => w t ((extChartAt I x₀).symm q))) z (A₁ z) (A₁ z) +
                fderiv ℝ (fderiv ℝ (fun q : E => w t ((extChartAt I x₀).symm q))) z (A₂ z) (A₂ z) +
                fderiv ℝ (fun q : E => w t ((extChartAt I x₀).symm q)) z (b z) - K₀ z) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  obtain ⟨X, Y, hX, hY, horth⟩ := exists_smooth_orthonormal_pair_near g hg hdim x₀
  let φ := extChartAt I x₀
  let A₁ := chartField x₀ X
  let A₂ := chartField x₀ Y
  let V₁ : (x : M) → TangentSpace I x := fun x => cov X x (X x)
  let V₂ : (x : M) → TangentSpace I x := fun x => cov Y x (Y x)
  let b : E → E := fun z =>
    (fderiv ℝ A₁ z (A₁ z) - chartField x₀ V₁ z) +
      (fderiv ℝ A₂ z (A₂ z) - chartField x₀ V₂ z)
  let κ : M → ℝ := fun x => g.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x)
  let K₀ : E → ℝ := κ ∘ φ.symm
  have hA₁ : ContDiffOn ℝ ∞ A₁ φ.target := contDiffOn_chartField x₀ hX
  have hA₂ : ContDiffOn ℝ ∞ A₂ φ.target := contDiffOn_chartField x₀ hY
  have hV₁ := Submission.Obl.constant_curvature_sphere.contMDiff_cov_apply cov hX hX
  have hV₂ := Submission.Obl.constant_curvature_sphere.contMDiff_cov_apply cov hY hY
  have htarget : IsOpen φ.target := isOpen_extChartAt_target x₀
  have hb : ContDiffOn ℝ ∞ b φ.target :=
    (((hA₁.fderiv_of_isOpen htarget (m := ∞) (by simp)).clm_apply hA₁).sub
      (contDiffOn_chartField x₀ hV₁)).add
      (((hA₂.fderiv_of_isOpen htarget (m := ∞) (by simp)).clm_apply hA₂).sub
        (contDiffOn_chartField x₀ hV₂))
  have hκ : ContMDiff I 𝓘(ℝ, ℝ) ∞ κ := by
    have hR := Submission.Obl.constant_curvature_sphere.contMDiff_curv cov hX hY hY
    intro x
    exact Submission.Obl.SphereFlow__connection_regularity.contMDiffAt_inner_vectorField
      (hR x) (hX x)
  have hK₀ : ContDiffOn ℝ ∞ K₀ φ.target :=
    Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.contDiffOn_comp_extChartAt_symm x₀ hκ
  have horth' : ∀ᶠ z in 𝓝 (φ x₀),
      g.inner (φ.symm z) (X (φ.symm z)) (X (φ.symm z)) = 1 ∧
      g.inner (φ.symm z) (Y (φ.symm z)) (Y (φ.symm z)) = 1 ∧
      g.inner (φ.symm z) (X (φ.symm z)) (Y (φ.symm z)) = 0 := by
    have ht : Tendsto φ.symm (𝓝 (φ x₀)) (𝓝 x₀) := by
      simpa only [ContinuousAt, φ, extChartAt_to_inv] using (continuousAt_extChartAt_symm (I := I) x₀)
    exact ht.eventually horth
  obtain ⟨Ω, hΩsub, hΩ, hxΩ⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (extChartAt_target_mem_nhds (I := I) x₀) horth')
  have hΩtarget : Ω ⊆ φ.target := fun z hz => (hΩsub hz).1
  refine ⟨Ω, hΩ, hxΩ, hΩtarget, A₁, A₂, b, K₀,
    hA₁.mono hΩtarget, hA₂.mono hΩtarget, hb.mono hΩtarget, hK₀.mono hΩtarget, ?_, ?_⟩
  · intro z hz
    have ho := (hΩsub hz).2
    exact chartField_linearIndependent g x₀ X Y (hΩtarget hz) ho.1 ho.2.1 ho.2.2
  intro t ht z hz
  have ho := (hΩsub hz).2
  have heq := (hflow t ht X Y hX hY (φ.symm z) ho.1 ho.2.1 ho.2.2).deriv
  have hwt : ContMDiff I 𝓘(ℝ, ℝ) ∞ (w t) :=
    Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.contMDiff_slice
      isOpen_Ioi hw (Set.mem_Ioi.mpr ht)
  rw [heq, hessian_chartField x₀ hwt hX V₁ (hΩtarget hz),
    hessian_chartField x₀ hwt hY V₂ (hΩtarget hz)]
  simp only [A₁, A₂, b, K₀, κ, φ, Function.comp_def, map_add]
  ring

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
