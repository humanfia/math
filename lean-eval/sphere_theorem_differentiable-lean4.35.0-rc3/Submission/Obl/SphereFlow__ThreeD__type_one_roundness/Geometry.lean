import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.Algebra
import Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge.Smooth

/-! Apply the algebraic roundness estimate to the metric and tensor of a supplied flow. -/

set_option backward.isDefEq.respectTransparency false

open Bundle Set
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- A normalized Ricci estimate gives the sectional estimate on one smooth metric slice. -/
theorem slice_roundness_of_ricci_bound
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (c : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hc : c.ContMDiffCovariantDerivative ∞) (htor : c.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g) c)
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hR : ∀ X Y Z : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) →
      ∀ x, R x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv c X Y Z x)
    (hdim : Module.finrank ℝ E = 3) (a ε : ℝ) (hε : 0 ≤ ε)
    (hric : ∀ x (v : TangentSpace I x), g.inner x v v = 1 →
      |a * LinearMap.trace ℝ E (((R x).flip v).flip v) - 1| ≤ ε)
    (x : M) (u v : TangentSpace I x) :
    |(2 * a) * g.inner x (R x u v v) u -
      (g.inner x u u * g.inner x v v - g.inner x u v ^ 2)| ≤
      (3 * ε) * (g.inner x u u * g.inner x v v) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  let : c.ContMDiffCovariantDerivative ∞ := hc
  obtain ⟨hf, hl, -⟩ :=
    Submission.Obl.SphereFlow__Ricci__sectional_full_tensor_bound.lowerCurvature_symmetries
      c htor hmet R hR x
  exact roundness_of_unit_ricci_bound (V := TangentSpace I x) (R x) hdim
    hf hl a ε hε (hric x) u v

/-- For a smooth supplied flow, the requested conclusion follows from uniform convergence
of `2 (T-t)` times every unit Ricci value to one. -/
theorem type_one_roundness_of_ricci_rate
    (T : ℝ) (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hdim : Module.finrank ℝ E = 3)
    (hg : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I)
      (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun p : ℝ × M => @TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Ico 0 T ×ˢ univ))
    (hper : ∀ t ∈ Ico 0 T,
      (c t).ContMDiffCovariantDerivative ∞ ∧ (c t).torsion = 0 ∧
      @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
        (RiemannianBundle.mk (g t)) (c t) ∧
      ∀ X Y Z : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) →
        ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x)
    (hrate : ∀ ε : ℝ, 0 < ε → ∃ t₀ ∈ Ico 0 T, ∀ t ∈ Ico t₀ T,
      ∀ x (v : TangentSpace I x), (g t).inner x v v = 1 →
        |(2 * (T - t)) * LinearMap.trace ℝ E (((R t x).flip v).flip v) - 1| ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ t₀ ∈ Ico 0 T, ∀ t ∈ Ico t₀ T,
      ∀ x (u v : TangentSpace I x),
        |4 * (T - t) * (g t).inner x (R t x u v v) u -
          ((g t).inner x u u * (g t).inner x v v - (g t).inner x u v ^ 2)| ≤
          ε * ((g t).inner x u u * (g t).inner x v v) := by
  intro ε hε
  obtain ⟨t₀, ht₀, hrate⟩ := hrate (ε / 3) (by positivity)
  refine ⟨t₀, ht₀, ?_⟩
  intro t ht x u v
  have ht' : t ∈ Ico 0 T := ⟨ht₀.1.trans ht.1, ht.2⟩
  obtain ⟨hc, htor, hmet, hR⟩ := hper t ht'
  have hs := Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge.metric_slice_smooth
    g (Ico 0 T) hg ht'
  have h := slice_roundness_of_ricci_bound (g t) hs (c t) hc htor hmet (R t) hR hdim
    (2 * (T - t)) (ε / 3) (by positivity) (hrate t ht) x u v
  convert h using 1 <;> congr 1 <;> ring

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
