import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.TimeChange
import Submission.Obl.SphereFlow__normalize_curvature

open Bundle Set
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Submission.Obl.SphereFlow__normalize_curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem metric_ext {g h : RiemannianMetric (TangentSpace I : M → Type _)}
    (heq : g.inner = h.inner) : g = h := by
  cases g
  cases h
  cases heq
  rfl

/-- Rescale a metric by a positive number independent of the spatial point. -/
noncomputable def constantScaleMetric
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (a : ℝ) (ha : 0 < a) :
    RiemannianMetric (TangentSpace I : M → Type _) :=
  rescaleMetric g (fun _ => a) (fun _ => ha)

theorem constantScaleMetric_inner
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (a : ℝ) (ha : 0 < a)
    (x : M) (v w : TangentSpace I x) :
    (constantScaleMetric g a ha).inner x v w = a * g.inner x v w := rfl

theorem constantScaleMetric_one
    (g : RiemannianMetric (TangentSpace I : M → Type _)) :
    constantScaleMetric g 1 zero_lt_one = g := by
  apply metric_ext
  funext x
  exact one_smul ℝ (g.inner x)

/-- The metric normalization preserving the initial metric. -/
noncomputable def extinctionMetric
    (T : ℝ) (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)) (t : ℝ) :
    RiemannianMetric (TangentSpace I : M → Type _) :=
  constantScaleMetric (g (extinctionTime T t)) (extinctionScale T t)
    (extinctionScale_pos T t)

theorem extinctionMetric_inner
    (T : ℝ) (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)) (t : ℝ)
    (x : M) (v w : TangentSpace I x) :
    (extinctionMetric T g t).inner x v w =
      extinctionScale T t * (g (extinctionTime T t)).inner x v w := rfl

theorem extinctionMetric_zero
    (T : ℝ) (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)) :
    extinctionMetric T g 0 = g 0 := by
  simp only [extinctionMetric, extinctionTime_zero, extinctionScale_zero,
    constantScaleMetric_one]

variable [IsManifold I ∞ M]

theorem constantScaleMetric_compatible
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hg : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (fun x => g.inner x (X x) (Y x)))
    (hD : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g) D)
    (a : ℝ) (ha : 0 < a) :
    @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk (constantScaleMetric g a ha)) D := by
  intro X Y hX hY x v
  change mvfderiv I (fun y => a * g.inner y (X y) (Y y)) x v =
    a * g.inner x (D X x v) (Y x) + a * g.inner x (X x) (D Y x v)
  have hd := (hg X Y hX hY x).mdifferentiableAt (by simp)
  rw [mvfderiv_fun_mul mdifferentiableAt_const hd, mvfderiv_const]
  simp only [smul_zero, add_zero, smul_apply, smul_eq_mul]
  have hc : mvfderiv I (fun y => g.inner y (X y) (Y y)) x v =
    g.inner x (D X x v) (Y x) + g.inner x (X x) (D Y x v) := hD X Y hX hY x v
  rw [hc]
  ring

/-- Joint weak smoothness is preserved by extinction normalization. -/
theorem extinctionMetric_pairing_smooth {T : ℝ} (hT : 0 < T)
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (X Y : (x : M) → TangentSpace I x)
    (hg : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I)
      (modelWithCornersSelf ℝ ℝ) ∞
      (fun p : ℝ × M => (g p.1).inner p.2 (X p.2) (Y p.2)) (Ico 0 T ×ˢ univ)) :
    ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) ∞
      (fun p : ℝ × M => (extinctionMetric T g p.1).inner p.2 (X p.2) (Y p.2))
      (Ici 0 ×ˢ univ) := by
  have hs : ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ ℝ) ∞
      (extinctionScale T) := (extinctionScale_smooth T).contMDiff
  have ht : ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ ℝ) ∞
      (extinctionTime T) := (extinctionTime_smooth T).contMDiff
  have hc : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I)
      (modelWithCornersSelf ℝ ℝ) ∞
      (fun p : ℝ × M => (g (extinctionTime T p.1)).inner p.2 (X p.2) (Y p.2))
      (Ici 0 ×ˢ univ) :=
    hg.comp ((ht.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      (fun p hp => ⟨extinctionTime_mem hT hp.1, mem_univ _⟩)
  exact ((hs.comp contMDiff_fst).contMDiffOn).mul hc

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
