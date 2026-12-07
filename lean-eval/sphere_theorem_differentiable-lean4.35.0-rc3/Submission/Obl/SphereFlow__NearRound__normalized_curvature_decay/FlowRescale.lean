import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.MetricRescale
import Submission.Obl.SphereFlow__Ricci__maximalize_classical_flow
import Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge.Algebra
import Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge.Geometry
import Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge.Smooth

open Bundle Set
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Submission.Obl.SphereFlow__Ricci__maximalize_classical_flow
open Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- A finite-time classical Ricci flow becomes an immortal normalized flow.
The spatial normalization is the constant `1/(2T)`. -/
theorem extinctionMetric_flow {T : ℝ} (hT : 0 < T)
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hF : Flow I M (T : WithTop ℝ) g D R) :
    (∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) ∞
        (fun p : ℝ × M => (extinctionMetric T g p.1).inner p.2 (X p.2) (Y p.2))
        (Ici 0 ×ˢ univ)) ∧
    (∀ t ∈ Ici (0 : ℝ),
      CovariantDerivative.ContMDiffCovariantDerivative (D (extinctionTime T t)) ∞ ∧
      (D (extinctionTime T t)).torsion = 0 ∧
      @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
        (RiemannianBundle.mk (extinctionMetric T g t)) (D (extinctionTime T t))) ∧
    (∀ t ∈ Ici (0 : ℝ), ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ e : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x,
      (∀ i, ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (e i x))) →
      ∀ x : M, (∀ i j, (extinctionMetric T g t).inner x (e i x) (e j x) =
        if i = j then 1 else 0) →
      HasDerivWithinAt (fun s => (extinctionMetric T g s).inner x (X x) (Y x))
        (-2 * (∑ i, (extinctionMetric T g t).inner x
          (LeanEval.Geometry.SphereTheorem.curv (D (extinctionTime T t)) (e i) X Y x)
          (e i x)) + 2 * (1 / (2 * T)) *
            (extinctionMetric T g t).inner x (X x) (Y x)) (Ici 0) t) := by
  have hg := hF.1
  have hD := hF.2
  simp only [WithTop.coe_lt_coe] at hg hD
  have hpair (s : ℝ) (hs : s ∈ Ico 0 T) (X Y : (x : M) → TangentSpace I x)
      (hX : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)))
      (hY : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x))) :
      ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞
        (fun x => (g s).inner x (X x) (Y x)) := by
    apply contMDiffOn_univ.mp
    exact (metric_pairing_smooth g (Ico 0 T) hg X Y hX hY).comp
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun x _ => ⟨hs, mem_univ x⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro X Y hX hY
    exact extinctionMetric_pairing_smooth hT g X Y
      (metric_pairing_smooth g (Ico 0 T) hg X Y hX hY)
  · intro t ht
    have hs := extinctionTime_mem hT ht
    exact ⟨(hD _ hs).1, (hD _ hs).2.1,
      constantScaleMetric_compatible _ _ (hpair _ hs) (hD _ hs).2.2.1 _
        (extinctionScale_pos T t)⟩
  · intro t ht X Y hX hY e he x hframe
    have hs := extinctionTime_mem hT ht
    have hsym : ∀ w u v : TangentSpace I x,
        (g (extinctionTime T t)).inner x (R (extinctionTime T t) x w u v) w =
        (g (extinctionTime T t)).inner x (R (extinctionTime T t) x w v u) w := by
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g (extinctionTime T t)⟩
      let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
        ⟨(g (extinctionTime T t)).inner, metric_slice_smooth g (Ico 0 T) hg hs,
          fun _ _ _ => rfl⟩
      let : CovariantDerivative.ContMDiffCovariantDerivative (D (extinctionTime T t)) ∞ :=
        (hD _ hs).1
      exact tensor_inner_mixed_symm _ (hD _ hs).2.1 (hD _ hs).2.2.1
        (R (extinctionTime T t)) (hD _ hs).2.2.2.1 x
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨extinctionMetric T g t⟩
    have hsym' : ∀ i (u v : TangentSpace I x),
        (extinctionMetric T g t).inner x (R (extinctionTime T t) x (e i x) u v) (e i x) =
        (extinctionMetric T g t).inner x (R (extinctionTime T t) x (e i x) v u) (e i x) := by
      intro i u v
      change extinctionScale T t *
          (g (extinctionTime T t)).inner x (R (extinctionTime T t) x (e i x) u v) (e i x) =
        extinctionScale T t *
          (g (extinctionTime T t)).inner x (R (extinctionTime T t) x (e i x) v u) (e i x)
      rw [hsym]
    have hd := mixed_derivative (V := TangentSpace I x) (fun s => (g s).inner x)
      (fun s => (g s).symm x) (R (extinctionTime T t) x) (fun i => e i x)
      hframe hsym' (Ico 0 T) (extinctionTime T t) ((hD _ hs).2.2.2.2 x) (X x) (Y x)
    have hn := extinction_rescale_deriv hT ht hd
    change HasDerivWithinAt (fun s => (extinctionMetric T g s).inner x (X x) (Y x))
      (T⁻¹ * (extinctionMetric T g t).inner x (X x) (Y x) +
        -2 * ∑ i, (extinctionMetric T g t).inner x
          (R (extinctionTime T t) x (e i x) (X x) (Y x)) (e i x)) (Ici 0) t at hn
    apply hn.congr_deriv
    have hsum : (∑ i, (extinctionMetric T g t).inner x
        (R (extinctionTime T t) x (e i x) (X x) (Y x)) (e i x)) =
        ∑ i, (extinctionMetric T g t).inner x
          (LeanEval.Geometry.SphereTheorem.curv (D (extinctionTime T t)) (e i) X Y x)
          (e i x) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [(hD _ hs).2.2.2.1 (e i) X Y (he i) hX hY x]
    rw [hsum]
    field_simp
    ring

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
