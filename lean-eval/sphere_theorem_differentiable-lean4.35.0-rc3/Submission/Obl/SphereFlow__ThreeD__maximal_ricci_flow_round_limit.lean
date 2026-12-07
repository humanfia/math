import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__ThreeD__ricci_pinching
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
import Submission.Obl.SphereFlow__ThreeD__limit_curvature_convergence
import Submission.Obl.SphereFlow__connection_regularity
import Submission.Obl.SphereFlow__ThreeD__maximal_ricci_flow_round_limit.SmoothMetricLimit
import Submission.Obl.SphereFlow__ThreeD__maximal_ricci_flow_round_limit.LimitRoundness
import Submission.Obl.SphereFlow__ThreeD__maximal_ricci_flow_round_limit.PinchingAlgebra
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.ThreeD.maximal_ricci_flow_round_limit`

Glue of the split of o033 (Hamilton's theorem for a supplied three-dimensional Ricci flow with
positive initial Ricci curvature and the curvature continuation obstruction). The children are
chained through explicit hypotheses:

* `ricci_pinching`: positivity of Ricci and Hamilton's pinching estimates on `[0,T)`;
* `type_one_roundness`: `4 (T - t)` times every sectional curvature tends to one uniformly;
* `normalized_smooth_convergence`: `g t / (4 (T - t))` is bounded below by a multiple of `g 0`
  and converges in `C^∞` in charts;
* `limit_curvature_convergence`: the normalized curvature pairings converge to those of the
  limit metric's Levi-Civita connection.

The limit metric and its connection are built by the proved helper lemmas
`exists_smooth_metric_limit_of_chartwise_convergence` and `connection_for_smooth_metric`
(submodule `SmoothMetricLimit`), the connection is smooth by the accepted o004
(`connection_regularity`), and `gram_identity_of_extinction_roundness` (submodule
`LimitRoundness`) turns the Type I roundness into sectional curvature one at the limit.

The helper submodules `Normalization`, `Convergence`, `LimitMetric`, `PinchingAlgebra`,
`SmoothLimits`, `SmoothMetricLimit` and `LimitRoundness` were written by session x0060; the ones
not used here are imported so that they reach the integration line for the children's provers.
-/

theorem Submission.SphereFlow.ThreeD.maximal_ricci_flow_round_limit : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M] (T : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E), Module.finrank ℝ E = 3 → 0 < T → (∀ x (v : TangentSpace I x), v ≠ 0 → 0 < LinearMap.trace ℝ E (((R 0 x).flip v).flip v)) → ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun p : ℝ × M => @Bundle.TotalSpace.mk' M (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Set.prod (Set.Ico 0 T) Set.univ) → (∀ t ∈ Set.Ico 0 T, CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞) ∧ (c t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (c t) ∧ (∀ X Y Z : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Z x)) → ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x) ∧ (∀ x (v : TangentSpace I x), HasDerivWithinAt (fun s => (g s).inner x v v) (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Set.Ico 0 T) t)) → (¬ ∃ B : ℝ, ∀ t ∈ Set.Ico 0 T, ∀ x (v : TangentSpace I x), |LinearMap.trace ℝ E (((R t x).flip v).flip v)| ≤ B * (g t).inner x v v) → ∃ (gLimit : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (cLimit : CovariantDerivative I E (TangentSpace I : M → Type _)), ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (gLimit.inner x)) ∧ cLimit.torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk gLimit) cLimit ∧ (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ∀ x, gLimit.inner x (X x) (X x) = 1 → gLimit.inner x (Y x) (Y x) = 1 → gLimit.inner x (X x) (Y x) = 0 → gLimit.inner x (LeanEval.Geometry.SphereTheorem.curv cLimit X Y Y x) (X x) = 1) ∧ (∀ x (u v : TangentSpace I x), Filter.Tendsto (fun t => (4 * (T - t))⁻¹ * (g t).inner x u v) (nhdsWithin T (Set.Iio T)) (nhds (gLimit.inner x u v))) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ T g c R hdim hT hric hsmooth hflow hblow
  have hpinch :=
    Submission.SphereFlow.ThreeD.ricci_pinching T g c R hdim hT hric hsmooth hflow
  have hround :=
    Submission.SphereFlow.ThreeD.type_one_roundness T g c R hdim hT hsmooth hflow hblow hpinch
  obtain ⟨hlower, hchart⟩ :=
    Submission.SphereFlow.ThreeD.normalized_smooth_convergence T g c R hdim hT hsmooth hflow
      hpinch hround
  obtain ⟨gLimit, hgLimit, hlim⟩ :=
    Submission.Obl.SphereFlow__ThreeD__maximal_ricci_flow_round_limit.exists_smooth_metric_limit_of_chartwise_convergence T g hT hsmooth
      hlower hchart
  obtain ⟨cLimit, htor, hcompat⟩ :=
    Submission.Obl.SphereFlow__ThreeD__maximal_ricci_flow_round_limit.connection_for_smooth_metric gLimit hgLimit
  have hcsmooth := Submission.SphereFlow.connection_regularity gLimit hgLimit cLimit htor hcompat
  have hcurv :=
    Submission.SphereFlow.ThreeD.limit_curvature_convergence T g c gLimit cLimit hT hsmooth
      (fun t ht => ⟨(hflow t ht).1, (hflow t ht).2.1, (hflow t ht).2.2.1⟩) hchart hgLimit
      hcsmooth htor hcompat hlim
  refine ⟨gLimit, cLimit, hgLimit, htor, hcompat, ?_, hlim⟩
  intro X Y hX hY x hXX hYY hXY
  have key := Submission.Obl.SphereFlow__ThreeD__maximal_ricci_flow_round_limit.gram_identity_of_extinction_roundness
    (a := fun t => (g t).inner x (X x) (X x)) (b := fun t => (g t).inner x (Y x) (Y x))
    (c := fun t => (g t).inner x (X x) (Y x))
    (d := fun t => (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (c t) X Y Y x) (X x))
    (hlim x (X x) (X x)) (hlim x (Y x) (Y x)) (hlim x (X x) (Y x))
    (hcurv X Y Y X hX hY hY hX x) (by
      intro ε hε
      obtain ⟨t₀, ht₀, h⟩ := hround ε hε
      refine ⟨t₀, ht₀, fun t ht => ?_⟩
      have htT : t ∈ Set.Ico 0 T := ⟨ht₀.1.trans ht.1, ht.2⟩
      have hR := (hflow t htT).2.2.2.1 X Y Y hX hY hY x
      have h' := h t ht x (X x) (Y x)
      rw [hR] at h'
      exact h')
  rw [key, hXX, hYY, hXY]
  norm_num
