import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.GradFlow
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.Closing

/-!
# Type I roundness from the static closing lemma

`gradient_closing_input` proves the input `hG` of `uniformity_of_gradient_closing` (Hamilton's
gradient estimate, `GradFlow.gradient_additive`, in the relative form of x0241's
`FlowGeometry.relative_gradient_of_frame_trace`). `type_one_roundness_of_closing` derives the
Type I roundness conclusion from the static Myers-type closing lemma `hMy` alone.
-/

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

open Bundle Set Filter
open scoped Manifold ContDiff Topology
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__ThreeD__ricci_pinching

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Hamilton's gradient estimate, as the input `hG` of `uniformity_of_gradient_closing`. -/
theorem gradient_closing_input
    (T : ℝ) (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hdim : Module.finrank ℝ E = 3) (hT : 0 < T)
    (hg : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I)
      (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun p : ℝ × M => @TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Ico 0 T ×ˢ univ))
    (hper : ∀ t ∈ Ico 0 T,
      (c t).ContMDiffCovariantDerivative ∞ ∧ (c t).torsion = 0 ∧
      @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
        (RiemannianBundle.mk (g t)) (c t) ∧
      (∀ X Y Z : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) →
        ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x) ∧
      (∀ x (v : TangentSpace I x), HasDerivWithinAt (fun s => (g s).inner x v v)
        (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Ico 0 T) t))
    (hblow : ¬ ∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      |LinearMap.trace ℝ E (((R t x).flip v).flip v)| ≤ B * (g t).inner x v v)
    (hpinch : ∃ ε δ C : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ t ∈ Ico 0 T, ∀ x (v w : TangentSpace I x),
      (v ≠ 0 → 0 < LinearMap.trace ℝ E (((R t x).flip v).flip v)) ∧
      ((g t).inner x v v = 1 → (g t).inner x w w = 1 →
        ε * LinearMap.trace ℝ E (((R t x).flip w).flip w) ≤
          LinearMap.trace ℝ E (((R t x).flip v).flip v) ∧
        |LinearMap.trace ℝ E (((R t x).flip v).flip v) -
          LinearMap.trace ℝ E (((R t x).flip w).flip w)| ≤
          C * LinearMap.trace ℝ E (((R t x).flip w).flip w) ^ (1 - δ)))
    :
    ∀ S : ℝ → M → ℝ,
      ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) ∞
        (fun p : ℝ × M => S p.1 p.2) (Ico 0 T ×ˢ univ) →
      (∀ t ∈ Ico 0 T, ∀ x (e : Fin (Module.finrank ℝ E) → TangentSpace I x),
        (∀ i j, (g t).inner x (e i) (e j) = if i = j then 1 else 0) →
          S t x = ∑ i, LinearMap.trace ℝ E (((R t x).flip (e i)).flip (e i))) →
      ∀ η : ℝ, 0 < η → ∃ a ∈ Ico 0 T, ∀ t ∈ Ico a T, ∀ x₀ : M, (∀ y, S t y ≤ S t x₀) →
        ∀ x (v : TangentSpace I x), (g t).inner x v v = 1 →
          (mvfderiv I (S t) x v) ^ 2 ≤ η ^ 2 * S t x₀ ^ 3 := by
  intro S _ htrace
  obtain ⟨κ, δ, C, hκ, hδ, hP⟩ := hpinch
  have hpos : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x), v ≠ 0 →
      0 < LinearMap.trace ℝ E (((R t x).flip v).flip v) :=
    fun t ht x v hv => (hP t ht x v v).1 hv
  have hlow : ∀ t ∈ Ico 0 T, ∀ x (v w : TangentSpace I x),
      (g t).inner x v v = 1 → (g t).inner x w w = 1 →
        κ * LinearMap.trace ℝ E (((R t x).flip w).flip w) ≤
          LinearMap.trace ℝ E (((R t x).flip v).flip v) :=
    fun t ht x v w hv hw => ((hP t ht x v w).2 hv hw).1
  have hsub : ∀ t ∈ Ico 0 T, ∀ x (v w : TangentSpace I x),
      (g t).inner x v v = 1 → (g t).inner x w w = 1 →
        |LinearMap.trace ℝ E (((R t x).flip v).flip v) -
          LinearMap.trace ℝ E (((R t x).flip w).flip w)| ≤
            C * LinearMap.trace ℝ E (((R t x).flip w).flip w) ^ (1 - δ) :=
    fun t ht x v w hv hw => ((hP t ht x v w).2 hv hw).2
  have F : FlowGeometry T g c R :=
    ⟨hg, fun t ht => ⟨(hper t ht).1, (hper t ht).2.1, (hper t ht).2.2.1, (hper t ht).2.2.2.1⟩⟩
  have hev := fun t ht => (hper t ht).2.2.2.2
  have hF : FlowHyp T g c R := ⟨hT, hg, hper⟩
  exact F.relative_gradient_of_frame_trace hT hdim hev hκ hpos hlow hblow
    (GradFlow.gradient_additive hF hdim hκ hδ hpos hlow hsub) S htrace

/-- Type I roundness from the static closing lemma alone. -/
theorem type_one_roundness_of_closing
    (T : ℝ) (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hdim : Module.finrank ℝ E = 3) (hT : 0 < T)
    (hg : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I)
      (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun p : ℝ × M => @TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Ico 0 T ×ˢ univ))
    (hper : ∀ t ∈ Ico 0 T,
      (c t).ContMDiffCovariantDerivative ∞ ∧ (c t).torsion = 0 ∧
      @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
        (RiemannianBundle.mk (g t)) (c t) ∧
      (∀ X Y Z : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) →
        ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x) ∧
      (∀ x (v : TangentSpace I x), HasDerivWithinAt (fun s => (g s).inner x v v)
        (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Ico 0 T) t))
    (hblow : ¬ ∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      |LinearMap.trace ℝ E (((R t x).flip v).flip v)| ≤ B * (g t).inner x v v)
    (hpinch : ∃ ε δ C : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ t ∈ Ico 0 T, ∀ x (v w : TangentSpace I x),
      (v ≠ 0 → 0 < LinearMap.trace ℝ E (((R t x).flip v).flip v)) ∧
      ((g t).inner x v v = 1 → (g t).inner x w w = 1 →
        ε * LinearMap.trace ℝ E (((R t x).flip w).flip w) ≤
          LinearMap.trace ℝ E (((R t x).flip v).flip v) ∧
        |LinearMap.trace ℝ E (((R t x).flip v).flip v) -
          LinearMap.trace ℝ E (((R t x).flip w).flip w)| ≤
          C * LinearMap.trace ℝ E (((R t x).flip w).flip w) ^ (1 - δ)))
    (hMy : ∀ κ θ : ℝ, 0 < κ → 0 < θ → ∃ η : ℝ, 0 < η ∧
      ∀ (h : RiemannianMetric (TangentSpace I : M → Type _))
        (D : CovariantDerivative I E (TangentSpace I : M → Type _))
        (Rh : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (S : M → ℝ),
        ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
          (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (h.inner x)) →
        D.ContMDiffCovariantDerivative ∞ → D.torsion = 0 →
        @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
          (RiemannianBundle.mk h) D →
        (∀ X Y Z : (x : M) → TangentSpace I x,
          ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
          ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
          ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) →
          ∀ x, Rh x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv D X Y Z x) →
        ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ S → (∀ x, 0 < S x) →
        (∀ x (e : Fin (Module.finrank ℝ E) → TangentSpace I x),
          (∀ i j, h.inner x (e i) (e j) = if i = j then 1 else 0) →
            S x = ∑ i, LinearMap.trace ℝ E (((Rh x).flip (e i)).flip (e i))) →
        (∀ x (v : TangentSpace I x), h.inner x v v = 1 →
          κ * S x ≤ LinearMap.trace ℝ E (((Rh x).flip v).flip v)) →
        ∀ x₀ : M, (∀ y, S y ≤ S x₀) →
        (∀ x (v : TangentSpace I x), h.inner x v v = 1 →
          (mvfderiv I S x v) ^ 2 ≤ η ^ 2 * S x₀ ^ 3) →
        ∀ x, (1 - θ) * S x₀ ≤ S x)  :
    ∀ ε : ℝ, 0 < ε → ∃ t₀ ∈ Ico 0 T, ∀ t ∈ Ico t₀ T, ∀ x (u v : TangentSpace I x),
      |4 * (T - t) * (g t).inner x (R t x u v v) u -
        ((g t).inner x u u * (g t).inner x v v - (g t).inner x u v ^ 2)| ≤
        ε * ((g t).inner x u u * (g t).inner x v v) :=
  type_one_roundness_of_uniformity T g c R hdim hT hg hper hblow hpinch
    (uniformity_of_gradient_closing T g c R hdim hT hg hper hblow hpinch
      (gradient_closing_input T g c R hdim hT hg hper hblow hpinch) hMy)

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
