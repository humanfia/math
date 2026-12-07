import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Geometry

/-!
The exact time-domain and regularity interface for the short-time problem.
-/

open Bundle
open scoped Manifold ContDiff

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- The half-open time domain of a classical solution. -/
def timeDomain (L : WithTop ℝ) : Set ℝ := {t | 0 ≤ t ∧ (t : WithTop ℝ) < L}

@[simp] lemma timeDomain_coe (T : ℝ) : timeDomain (T : WithTop ℝ) = Set.Ico 0 T := by
  ext t
  simp [timeDomain]

lemma zero_mem_timeDomain {L : WithTop ℝ} (hL : 0 < L) : 0 ∈ timeDomain L :=
  ⟨le_rfl, by simpa using hL⟩

/-- Joint smoothness of a metric family on a time set, including its endpoints. -/
def JointlySmooth (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (D : Set ℝ) : Prop :=
  ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I)
    (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
    (fun p : ℝ × M => @TotalSpace.mk' M
      (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (D ×ˢ Set.univ)

/-- Joint smoothness gives spatial smoothness even at a boundary time. -/
lemma JointlySmooth.slice {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
    {D : Set ℝ} (hg : JointlySmooth g D) {t : ℝ} (ht : t ∈ D) : SmoothMetric (g t) := by
  exact hg.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht, Set.mem_univ x⟩)

lemma jointlySmooth_const (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : SmoothMetric g) (D : Set ℝ) : JointlySmooth (fun _ : ℝ => g) D :=
  (hg.comp contMDiff_snd).contMDiffOn

/-- The geometric witnesses at a single time. -/
def GeometryWitness (g : RiemannianMetric (TangentSpace I : M → Type _))
    (c : CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) : Prop :=
  c.ContMDiffCovariantDerivative ∞ ∧ c.torsion = 0 ∧
    @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g) c ∧
    (∀ X Y Z : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) →
      ∀ x, R x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv c X Y Z x)

/-- A named version of the lambda-bound flow predicate in the frozen statement. -/
def ClassicalFlow (L : WithTop ℝ)
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) : Prop :=
  JointlySmooth g (timeDomain L) ∧ ∀ t ∈ timeDomain L,
    (c t).ContMDiffCovariantDerivative ∞ ∧ (c t).torsion = 0 ∧
    @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk (g t)) (c t) ∧
    (∀ X Y Z : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) →
      ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x) ∧
    ∀ x (v : TangentSpace I x),
      HasDerivWithinAt (fun s => (g s).inner x v v)
        (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (timeDomain L) t

lemma classicalFlow_iff (L : WithTop ℝ)
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) :
    ClassicalFlow L g c R ↔ JointlySmooth g (timeDomain L) ∧
      ∀ t ∈ timeDomain L, GeometryWitness (g t) (c t) (R t) ∧
        ∀ x (v : TangentSpace I x), HasDerivWithinAt (fun s => (g s).inner x v v)
          (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (timeDomain L) t := by
  unfold ClassicalFlow GeometryWitness
  simp only [and_assoc]

/-- Vanishing Ricci curvature is exactly what makes the constant family solve the
evolution equation, once geometric witnesses have been supplied. -/
lemma stationary_classicalFlow (L : WithTop ℝ)
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (hg : SmoothMetric g)
    (c : CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (hG : GeometryWitness g c R)
    (hRic : ∀ x (v : TangentSpace I x), LinearMap.trace ℝ E (((R x).flip v).flip v) = 0) :
    ClassicalFlow L (fun _ => g) (fun _ => c) (fun _ => R) := by
  rw [classicalFlow_iff]
  refine ⟨jointlySmooth_const g hg _, fun t _ => ⟨hG, ?_⟩⟩
  intro x v
  simpa only [hRic, mul_zero] using hasDerivWithinAt_const t (timeDomain L) (g.inner x v v)

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
