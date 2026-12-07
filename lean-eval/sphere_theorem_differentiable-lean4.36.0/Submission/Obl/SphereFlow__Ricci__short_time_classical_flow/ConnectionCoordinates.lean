import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.CoordinateGauge
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.GramCoordinates
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF.Jet
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.LinAlg

/-! Coordinate coefficients of a Levi-Civita connection and its difference. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace RDFCoordinates

open SystemGeometry
open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] {d : ℕ}

noncomputable def metricChart0 (g : RiemannianMetric (TangentSpace I : M → Type _))
    (b : Module.Basis (Fin d) ℝ E) (x₀ : M) (z : E) (i j : Fin d) : ℝ :=
  coordMetric1 g x₀ z (b i) (b j)

noncomputable def metricChart1 (g : RiemannianMetric (TangentSpace I : M → Type _))
    (b : Module.Basis (Fin d) ℝ E) (x₀ : M) (z : E) (r i j : Fin d) : ℝ :=
  fderiv ℝ (fun y => metricChart0 g b x₀ y i j) z (b r)

lemma exists_coordinate_fields (b : Module.Basis (Fin d) ℝ E) (x₀ q : M)
    (hq : q ∈ (chartAt H x₀).source) :
    ∃ X : Fin d → Fields I M, CrlGood b x₀ (fun a => X a) q := by
  classical
  choose X hX hXe using fun a => crl_exists_field (I := I) x₀ q hq (b a)
  refine ⟨fun a => ⟨X a, hX a⟩, ?_⟩
  have hall : ∀ᶠ y in 𝓝 q, ∀ a, X a y = frameMap I x₀ y (b a) :=
    Filter.eventually_all.mpr hXe
  filter_upwards [(chartAt H x₀).open_source.mem_nhds hq, hall] with y hy hxy
  exact ⟨hy, hxy⟩

/-- In a locally constant coordinate frame, the intrinsic connection has the
Christoffel coefficients supplied by the metric first jet. -/
lemma connection_frame_coordinates
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (hg : SmoothMetric g)
    {c : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E} (hG : GeometryWitness g c R)
    (b : Module.Basis (Fin d) ℝ E) (x₀ q : M) (hq : q ∈ (chartAt H x₀).source)
    (X : Fin d → Fields I M) (hX : CrlGood b x₀ (fun a => X a) q)
    (i j k : Fin d) :
    (frameBasis (I := I) b x₀ q hq).repr (c (X j) q (frameMap I x₀ q (b i))) k =
      RDF.chr2 (RDF.inv (metricChart0 g b x₀ (extChartAt I x₀ q)))
        (metricChart1 g b x₀ (extChartAt I x₀ q)) k i j := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  have hK (l : Fin d) :
      g.inner q (c (X j) q (frameMap I x₀ q (b i))) (frameMap I x₀ q (b l)) =
        RDF.chrK (metricChart1 g b x₀ (extChartAt I x₀ q)) i j l := by
    have hh := hX.koszul b c hG.2.1 hG.2.2.1 (fun a => (X a).contMDiff) i j l
    change g.inner q (c (X j) q (X i q)) (X l q) =
      RDF.chrK (metricChart1 g b x₀ (extChartAt I x₀ q)) i j l at hh
    rw [hX.eq b i, hX.eq b l] at hh
    exact hh
  have hGram : (Matrix.of fun a l => (g.inner q).toLinearMap₁₂
      (frameBasis (I := I) b x₀ q hq a) (frameBasis (I := I) b x₀ q hq l)) =
      Matrix.of (metricChart0 g b x₀ (extChartAt I x₀ q)) := by
    ext a l
    simp only [Matrix.of_apply, frameBasis_apply, metricChart0, coordMetric1]
    rw [(extChartAt I x₀).left_inv (by simpa using hq)]
    rfl
  have hpd := gram_posDef (frameBasis (I := I) b x₀ q hq) (g.inner q).toLinearMap₁₂
    (fun v w => g.symm q v w) (fun v hv => g.pos q v hv)
  have hh := basis_coordinates_inverse_gram (frameBasis (I := I) b x₀ q hq)
    (g.inner q).toLinearMap₁₂ (fun v w => g.symm q v w) hpd.det_pos.ne'
    (c (X j) q (frameMap I x₀ q (b i))) k
  erw [hGram] at hh
  simp only [frameBasis_apply] at hh
  change _ = ∑ l, (Matrix.of (metricChart0 g b x₀ (extChartAt I x₀ q)))⁻¹ k l *
    g.inner q (c (X j) q (frameMap I x₀ q (b i))) (frameMap I x₀ q (b l)) at hh
  simp_rw [hK] at hh
  exact hh

/-- The connection-difference tensor has precisely the difference of the two
Christoffel arrays in any fixed chart frame. -/
lemma difference_frame_coordinates
    (g g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : SmoothMetric g) (hg₀ : SmoothMetric g₀)
    {c c₀ : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R R₀ : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
    (hG : GeometryWitness g c R) (hG₀ : GeometryWitness g₀ c₀ R₀)
    (b : Module.Basis (Fin d) ℝ E) (x₀ q : M) (hq : q ∈ (chartAt H x₀).source)
    (i j k : Fin d) :
    (frameBasis (I := I) b x₀ q hq).repr
        (c.difference c₀ q (frameMap I x₀ q (b j)) (frameMap I x₀ q (b i))) k =
      RDF.chr2 (RDF.inv (metricChart0 g b x₀ (extChartAt I x₀ q)))
        (metricChart1 g b x₀ (extChartAt I x₀ q)) k i j -
      RDF.chr2 (RDF.inv (metricChart0 g₀ b x₀ (extChartAt I x₀ q)))
        (metricChart1 g₀ b x₀ (extChartAt I x₀ q)) k i j := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  obtain ⟨X, hX⟩ := exists_coordinate_fields (I := I) b x₀ q hq
  have hdiff : c.difference c₀ q (frameMap I x₀ q (b j)) (frameMap I x₀ q (b i)) =
      c (X j) q (frameMap I x₀ q (b i)) - c₀ (X j) q (frameMap I x₀ q (b i)) := by
    have hh := c.isCovariantDerivativeOnUniv.difference_apply c₀.isCovariantDerivativeOnUniv
      (x := q) (σ := X j) (by trivial) ((X j).contMDiff.mdifferentiable (by simp) q)
    rw [hX.eq b j] at hh
    exact congrArg (fun L : TangentSpace I q →L[ℝ] TangentSpace I q =>
      L (frameMap I x₀ q (b i))) hh
  erw [hdiff, map_sub, Finsupp.sub_apply,
    connection_frame_coordinates g hg hG b x₀ q hq X hX i j k,
    connection_frame_coordinates g₀ hg₀ hG₀ b x₀ q hq X hX i j k]

end RDFCoordinates
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
