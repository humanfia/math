import ChallengeDeps
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.GeometricClosing

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
open Set Bundle Manifold
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Sectional lower bound at a point, expressed with smooth test fields. -/
def SectionalLowerAt
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (D : CovariantDerivative I E (TangentSpace I : M → Type _)) (r : ℝ) (x : M) : Prop :=
  ∀ X Y : (x : M) → TangentSpace I x,
    ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
    ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
    g.inner x (X x) (X x) = 1 → g.inner x (Y x) (Y x) = 1 →
    g.inner x (X x) (Y x) = 0 →
    r ≤ g.inner x (LeanEval.Geometry.SphereTheorem.curv D X Y Y x) (X x)

/-- Static sectional closing, using only the two indicated geometric inputs. -/
theorem sectional_closing_of_geodesic_facts
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (hmin : ∀ g : RiemannianMetric (TangentSpace I : M → Type _),
      ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
        (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)) →
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
      ∀ x y : M, ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧
        ContMDiffOn (modelWithCornersSelf ℝ ℝ) I n γ (Icc 0 1) ∧
        pathELength I γ 0 1 = riemannianEDist I x y)
    (hmy : ∀ (g : RiemannianMetric (TangentSpace I : M → Type _))
      (D : CovariantDerivative I E (TangentSpace I : M → Type _)),
      ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
        (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)) →
      D.ContMDiffCovariantDerivative ∞ → D.torsion = 0 →
      @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
        (RiemannianBundle.mk g) D →
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
      ∀ (γ : ℝ → M) (a b r : ℝ), a < b → 0 < r →
        ContMDiffOn (modelWithCornersSelf ℝ ℝ) I n γ (Icc a b) →
        pathELength I γ a b = riemannianEDist I (γ a) (γ b) →
        (∀ s ∈ Icc a b, SectionalLowerAt g D r (γ s)) →
        (pathELength I γ a b).toReal ≤ Real.pi / Real.sqrt r) :
    ∀ κ θ : ℝ, 0 < κ → 0 < θ → ∃ η : ℝ, 0 < η ∧
      ∀ (g : RiemannianMetric (TangentSpace I : M → Type _))
        (D : CovariantDerivative I E (TangentSpace I : M → Type _)),
        ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
          (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)) →
        D.ContMDiffCovariantDerivative ∞ → D.torsion = 0 →
        @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
          (RiemannianBundle.mk g) D →
        ∀ S : M → ℝ, ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ S →
        ∀ x₀ : M, 0 < S x₀ →
        (∀ x, (1 - θ) * S x₀ ≤ S x → SectionalLowerAt g D (κ * S x₀) x) →
        (∀ x (v : TangentSpace I x), g.inner x v v = 1 →
          (mvfderiv I S x v) ^ 2 ≤ η ^ 2 * S x₀ ^ 3) →
        ∀ y, (1 - θ) * S x₀ ≤ S y := by
  intro κ θ hκ hθ
  obtain ⟨η, hη, hclose⟩ := scalar_close_of_minimizing_paths_of_regularity (I := I) (M := M) hn hκ hθ
  refine ⟨η, hη, ?_⟩
  intro g D hg hD ht hm S hS x₀ hA hlower hgrad
  exact hclose g hg.continuous S (hS.of_le (by norm_num)) (SectionalLowerAt g D)
    (hmin g hg) (hmy g D hg hD ht hm) x₀ hA hlower hgrad

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
