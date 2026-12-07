import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.FlowBounds
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.GradientNorm
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.FrameDiffusion
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.TracefreeBianchi
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.HamiltonPinching
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.PinchingNorm
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.NormRegularity
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.MixedGradient
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.OrthonormalFields

/-! Converting the additive intrinsic gradient bound into the closing lemma's input. -/

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

open Bundle Set Filter
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [Nonempty M]
  {T : ℝ} {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}

/-- An additive scalar-gradient bound supplies the relative directional bound used by
`uniformity_of_gradient_closing`. The scalar maximum is forced to diverge by the original
continuation obstruction; no uniform divergence or spatial ratio is assumed. -/
theorem FlowGeometry.relative_gradient_of_additive
    (F : FlowGeometry T g c R) (hT : 0 < T) (hdim : Module.finrank ℝ E = 3)
    (hev : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      HasDerivWithinAt (fun s => (g s).inner x v v)
        (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Ico 0 T) t)
    {κ : ℝ} (hκ : 0 < κ)
    (hpos : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x), v ≠ 0 →
      0 < LinearMap.trace ℝ E (((R t x).flip v).flip v))
    (hpinch : ∀ t ∈ Ico 0 T, ∀ x (v w : TangentSpace I x),
      (g t).inner x v v = 1 → (g t).inner x w w = 1 →
        κ * LinearMap.trace ℝ E (((R t x).flip w).flip w) ≤
          LinearMap.trace ℝ E (((R t x).flip v).flip v))
    (hblow : ¬ ∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      |LinearMap.trace ℝ E (((R t x).flip v).flip v)| ≤ B * (g t).inner x v v)
    (hgradient : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico 0 T, ∀ x,
      scalarGradientSq (I := I) (g t) (scalarTrace (g t) (R t)) x ≤
        ε * scalarTrace (g t) (R t) x ^ 3 + B) :
    ∀ η : ℝ, 0 < η → ∃ a ∈ Ico 0 T, ∀ t ∈ Ico a T, ∀ x₀ : M,
      (∀ y, scalarTrace (g t) (R t) y ≤ scalarTrace (g t) (R t) x₀) →
      ∀ x (v : TangentSpace I x), (g t).inner x v v = 1 →
        (mvfderiv I (scalarTrace (g t) (R t)) x v) ^ 2 ≤
          η ^ 2 * scalarTrace (g t) (R t) x₀ ^ 3 := by
  have hSpos : ∀ t ∈ Ico 0 T, ∀ x, 0 ≤ scalarTrace (g t) (R t) x := fun t ht x =>
    (scalarTrace_pos (g t) (R t) (by omega) (hpos t ht) x).le
  have hlarge := F.scalar_maxima_large hT hdim hev hκ hpos hpinch hblow
  have hrel := hamilton_relative_gradient (fun t x => scalarTrace (g t) (R t) x)
    (fun t x => scalarGradientSq (I := I) (g t) (scalarTrace (g t) (R t)) x)
    hSpos hlarge hgradient
  intro η hη
  obtain ⟨a, ha, hbound⟩ := hrel η hη
  refine ⟨a, ha, ?_⟩
  intro t ht x₀ hx₀ x v hv
  exact (scalar_direction_sq_le_gradientSq (I := I) (g t)
    (scalarTrace (g t) (R t)) x v hv).trans (hbound t ht x₀ hx₀ x)

/-- The same relative estimate is valid for any presentation of the scalar curvature
by orthonormal frame traces, as in the frozen-style gradient proposition. -/
theorem FlowGeometry.relative_gradient_of_frame_trace
    (F : FlowGeometry T g c R) (hT : 0 < T) (hdim : Module.finrank ℝ E = 3)
    (hev : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      HasDerivWithinAt (fun s => (g s).inner x v v)
        (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Ico 0 T) t)
    {κ : ℝ} (hκ : 0 < κ)
    (hpos : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x), v ≠ 0 →
      0 < LinearMap.trace ℝ E (((R t x).flip v).flip v))
    (hpinch : ∀ t ∈ Ico 0 T, ∀ x (v w : TangentSpace I x),
      (g t).inner x v v = 1 → (g t).inner x w w = 1 →
        κ * LinearMap.trace ℝ E (((R t x).flip w).flip w) ≤
          LinearMap.trace ℝ E (((R t x).flip v).flip v))
    (hblow : ¬ ∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      |LinearMap.trace ℝ E (((R t x).flip v).flip v)| ≤ B * (g t).inner x v v)
    (hgradient : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico 0 T, ∀ x,
      scalarGradientSq (I := I) (g t) (scalarTrace (g t) (R t)) x ≤
        ε * scalarTrace (g t) (R t) x ^ 3 + B)
    (S : ℝ → M → ℝ)
    (htrace : ∀ t ∈ Ico 0 T, ∀ x (e : Fin (Module.finrank ℝ E) → TangentSpace I x),
      (∀ i j, (g t).inner x (e i) (e j) = if i = j then 1 else 0) →
        S t x = ∑ i, LinearMap.trace ℝ E (((R t x).flip (e i)).flip (e i))) :
    ∀ η : ℝ, 0 < η → ∃ a ∈ Ico 0 T, ∀ t ∈ Ico a T, ∀ x₀ : M,
      (∀ y, S t y ≤ S t x₀) → ∀ x (v : TangentSpace I x), (g t).inner x v v = 1 →
        (mvfderiv I (S t) x v) ^ 2 ≤ η ^ 2 * S t x₀ ^ 3 := by
  have heq : ∀ t ∈ Ico 0 T, S t = scalarTrace (g t) (R t) := by
    intro t ht
    funext x
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g t⟩
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    have hb : ∀ i j, (g t).inner x (b i) (b j) = if i = j then 1 else 0 := b.inner_eq_ite
    rw [htrace t ht x b hb, scalarTrace_eq_sum (g t) (R t) x b hb]
  intro η hη
  obtain ⟨a, ha, hbound⟩ :=
    F.relative_gradient_of_additive hT hdim hev hκ hpos hpinch hblow hgradient η hη
  refine ⟨a, ha, ?_⟩
  intro t ht x₀ hx₀ x v hv
  have htT : t ∈ Ico 0 T := ⟨ha.1.trans ht.1, ht.2⟩
  rw [heq t htT] at hx₀ ⊢
  exact hbound t ht x₀ hx₀ x v hv

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
