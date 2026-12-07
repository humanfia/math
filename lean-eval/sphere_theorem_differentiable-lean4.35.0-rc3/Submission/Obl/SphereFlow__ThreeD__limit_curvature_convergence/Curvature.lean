import Submission.Obl.SphereFlow__ThreeD__limit_curvature_convergence.Coordinates
import Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular.Tensor

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__limit_curvature_convergence

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- Expand a metric curvature pairing in a fixed basis. -/
lemma pairing_basis_expansion {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (G : E →L[ℝ] E →L[ℝ] ℝ) (u v w z : E) :
    G (R u v w) z = ∑ l, ∑ k, ∑ j, ∑ i,
      b.repr z l * b.repr w k * b.repr v j * b.repr u i * G (R (b i) (b j) (b k)) (b l) := by
  conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v, ← b.sum_repr w, ← b.sum_repr z]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  ring

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
lemma coordinate_gram_det (g : RiemannianMetric (TangentSpace I : M → Type _))
    {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (x : M) :
    (Matrix.of fun i j => coordMetric1 g x (extChartAt I x x) (b i) (b j)).det ≠ 0 := by
  let e := frameBasis (I := I) b x x (mem_chart_source H x)
  let G : E →L[ℝ] E →L[ℝ] ℝ := g.inner x
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun v w => G v w)
    (fun v v' w => by simp) (fun c v w => by simp)
    (fun v w w' => by simp) (fun c v w => by simp)
  have h := (gram_posDef e B (fun v w => g.symm x v w) (fun v hv => g.pos x v hv)).det_pos.ne'
  convert h using 1
  congr 1
  ext i j
  simp only [Matrix.of_apply, coordMetric1, e, frameBasis_apply]
  dsimp only [TangentSpace] at *
  rw [extChartAt_to_inv]
  rfl

/-- Curvature is continuous under smooth convergence of all metric test-field pairings. -/
theorem curvature_limit {A : Type*} {L : Filter A} [NeBot L]
    (g : A → RiemannianMetric (TangentSpace I : M → Type _))
    (c : A → CovariantDerivative I E (TangentSpace I : M → Type _))
    (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (c₀ : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hs : ∀ a, MetricSmooth (g a)) (hs₀ : MetricSmooth g₀)
    (hconn : ∀ a, CovariantDerivative.ContMDiffCovariantDerivative (c a) ∞ ∧
      (c a).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
        (RiemannianBundle.mk (g a)) (c a))
    (hconn₀ : CovariantDerivative.ContMDiffCovariantDerivative c₀ ∞ ∧ c₀.torsion = 0 ∧
      @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
        (RiemannianBundle.mk g₀) c₀)
    (hc : ∀ X Y : (x : M) → TangentSpace I x, FieldSmooth X → FieldSmooth Y →
      ∀ x : M, ∃ U ∈ 𝓝 (extChartAt I x x), ∀ k : ℕ, ∃ F,
        TendstoUniformlyOn (fun a => iteratedFDeriv ℝ k (fun z =>
          (g a).inner ((extChartAt I x).symm z) (X ((extChartAt I x).symm z))
            (Y ((extChartAt I x).symm z)))) F L U)
    (hp : ∀ x (u v : TangentSpace I x), Tendsto (fun a => (g a).inner x u v) L
      (𝓝 (g₀.inner x u v)))
    (X Y Z W : (x : M) → TangentSpace I x)
    (hX : FieldSmooth X) (hY : FieldSmooth Y) (hZ : FieldSmooth Z) (_hW : FieldSmooth W) (x : M) :
    Tendsto (fun a => (g a).inner x (LeanEval.Geometry.SphereTheorem.curv (c a) X Y Z x) (W x)) L
      (𝓝 (g₀.inner x (LeanEval.Geometry.SphereTheorem.curv c₀ X Y Z x) (W x))) := by
  classical
  cases subsingleton_or_nontrivial E with
  | inl h =>
      let : Subsingleton (TangentSpace I x) := h
      have hz : ∀ a, (g a).inner x (LeanEval.Geometry.SphereTheorem.curv (c a) X Y Z x) (W x) = 0 := by
        intro a
        rw [Subsingleton.elim (LeanEval.Geometry.SphereTheorem.curv (c a) X Y Z x) 0, map_zero,
          zero_apply]
      have hz₀ : g₀.inner x (LeanEval.Geometry.SphereTheorem.curv c₀ X Y Z x) (W x) = 0 := by
        rw [Subsingleton.elim (LeanEval.Geometry.SphereTheorem.curv c₀ X Y Z x) 0, map_zero, zero_apply]
      simp only [hz, hz₀]
      exact tendsto_const_nhds
  | inr h =>
      obtain ⟨R, hR⟩ : ∃ R : A → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E, ∀ a,
          ∀ X Y Z : (x : M) → TangentSpace I x, FieldSmooth X → FieldSmooth Y → FieldSmooth Z →
          ∀ x, R a x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c a) X Y Z x := by
        choose R hR using fun a =>
          Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular.exists_curvTensor_of_metric
            (g a) (hs a) (c a) (hconn a).2.1 (hconn a).2.2
        exact ⟨R, hR⟩
      obtain ⟨R₀, hR₀⟩ :=
        Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular.exists_curvTensor_of_metric
          g₀ hs₀ c₀ hconn₀.2.1 hconn₀.2.2
      let b := Module.finBasis ℝ E
      let e := frameBasis (I := I) b x x (mem_chart_source H x)
      have hframe (i j k l : Fin (Module.finrank ℝ E)) :
          Tendsto (fun a => (g a).inner x (R a x (e i) (e j) (e k)) (e l)) L
            (𝓝 (g₀.inner x (R₀ x (e i) (e j) (e k)) (e l))) := by
        simp only [e, frameBasis_apply]
        simp_rw [coord_riemLow (g _) (hs _) (c _) (hconn _).1 (hconn _).2.1 (hconn _).2.2
          (R _) (hR _) b x x (mem_chart_source H x),
          coord_riemLow g₀ hs₀ c₀ hconn₀.1 hconn₀.2.1 hconn₀.2.2 R₀ hR₀ b x x (mem_chart_source H x)]
        apply tendsto_riemLow b
        · exact Eventually.of_forall fun a i j => coordinate_smooth (g a) (hs a) x (b i) (b j)
            (mem_extChartAt_target x)
        · exact fun i j => coordinate_smooth g₀ hs₀ x (b i) (b j) (mem_extChartAt_target x)
        · exact fun i j => hp _ _ _
        · exact fun i j => coordinate_jets g g₀ (Eventually.of_forall hs) hc hp x (b i) (b j) 1
        · exact fun i j => coordinate_jets g g₀ (Eventually.of_forall hs) hc hp x (b i) (b j) 2
        · exact coordinate_gram_det g₀ b x
      simp_rw [← hR _ X Y Z hX hY hZ x, ← hR₀ X Y Z hX hY hZ x]
      change Tendsto (fun a => ((g a).inner x : E →L[ℝ] E →L[ℝ] ℝ)
        (R a x (X x) (Y x) (Z x)) (W x)) L
        (𝓝 ((g₀.inner x : E →L[ℝ] E →L[ℝ] ℝ) (R₀ x (X x) (Y x) (Z x)) (W x)))
      have ht := tendsto_finsetSum Finset.univ fun l _ =>
        tendsto_finsetSum Finset.univ fun k _ =>
        tendsto_finsetSum Finset.univ fun j _ =>
        tendsto_finsetSum Finset.univ fun i _ =>
        (hframe i j k l).const_mul (e.repr (W x) l * e.repr (Z x) k * e.repr (Y x) j * e.repr (X x) i)
      convert ht using 1
      · funext a
        exact pairing_basis_expansion e (R a x) ((g a).inner x) (X x) (Y x) (Z x) (W x)
      · congr 1
        exact pairing_basis_expansion e (R₀ x) (g₀.inner x) (X x) (Y x) (Z x) (W x)

end Submission.Obl.SphereFlow__ThreeD__limit_curvature_convergence
