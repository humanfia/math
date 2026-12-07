import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.RicciChartCalculus
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.RicciChartFlow
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ChartOrthonormal
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.TracefreeNorm
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.TraceEstimates

/-! Bounds for the actual curvature coefficients in a pointwise orthonormal chart. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [ModelWithCorners.Boundaryless I] [T2Space M]
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (T : ℝ)
  (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
  (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
  (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
  (hsm : ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
      (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) (Set.prod (Set.Ico 0 T) Set.univ))
  (hcs : ∀ t ∈ Ico 0 T, CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞))
  (htor : ∀ t ∈ Ico 0 T, (c t).torsion = 0)
  (hmet : ∀ t ∈ Ico 0 T, @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk (g t)) (c t))
  (hR : ∀ t ∈ Ico 0 T, ∀ X Y Z : (x : M) → TangentSpace I x,
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (X x)) →
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (Y x)) →
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (Z x)) →
      ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x)

lemma eval_chartInverseLocal_orthonormal (x : M) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hg0 : ∀ i j, ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
      (chartMetricLocal b T g hsm x i j) = if i = j then 1 else 0) (i j : Fin n) :
    ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
      (chartInverseLocal b T g hsm x i j) = if i = j then 1 else 0 := by
  have hh := congrArg (ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht))
    (chartMetricLocal_mul_inverse b T g hsm x i j)
  classical
  by_cases hij : i = j <;> simpa [hg0, hij] using hh

lemma exists_orthonormal_chartMetricLocal (hn : Module.finrank ℝ E = n)
    (x : M) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ∃ b' : Module.Basis (Fin n) ℝ E, ∀ i j,
      ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht) (chartMetricLocal b' T g hsm x i j) =
        if i = j then 1 else 0 := by
  obtain ⟨b', hb'⟩ := exists_chart_orthonormal_basis hn (g t) x (mem_extChartAt_target x)
  exact ⟨b', hb'⟩

include hcs htor hmet hR in
lemma eval_chartRicciLocal_bound (x : M) {t : ℝ} (ht : t ∈ Ioo 0 T) {D : ℝ}
    (hdiag : ∀ v : TangentSpace I x, |ricInt (R t) x v v| ≤ D * (g t).inner x v v)
    (hg0 : ∀ i j, ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
      (chartMetricLocal b T g hsm x i j) = if i = j then 1 else 0) (i j : Fin n) :
    |ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht) (chartRicciLocal b T g hsm x i j)| ≤ D := by
  rw [eval_chartRicciLocal b T g c R hsm hcs htor hmet hR x ht]
  have he (k : Fin n) : (g t).inner x (frameBasis (I := I) b x x (mem_chart_source H x) k)
      (frameBasis (I := I) b x x (mem_chart_source H x) k) = 1 := by
    rw [← eval_chartMetricLocal b T g hsm x ht, hg0, if_pos rfl]
  have hh := abs_bilinear_le_of_diagonal_bound (E := E) (bil (E := E) ((g t).inner x)) (ricBil (R t) x)
    (fun u v => DFunLike.congr_fun (DFunLike.congr_fun
      (ricBil_symm_Ioo b T g c R hsm hcs htor hmet hR ht x) u) v) hdiag
    (frameBasis (I := I) b x x (mem_chart_source H x) i)
    (frameBasis (I := I) b x x (mem_chart_source H x) j)
  change |ricInt (R t) x _ _| ≤ D *
    ((g t).inner x (frameBasis (I := I) b x x (mem_chart_source H x) i)
      (frameBasis (I := I) b x x (mem_chart_source H x) i) +
     (g t).inner x (frameBasis (I := I) b x x (mem_chart_source H x) j)
      (frameBasis (I := I) b x x (mem_chart_source H x) j)) / 2 at hh
  rw [he, he] at hh
  linarith

lemma eval_chartScalarLocal_bound (x : M) {t : ℝ} (ht : t ∈ Ioo 0 T) {D : ℝ}
    (hg0 : ∀ i j, ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
      (chartMetricLocal b T g hsm x i j) = if i = j then 1 else 0)
    (hRc : ∀ i j, |ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
      (chartRicciLocal b T g hsm x i j)| ≤ D) :
    |ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht) (chartScalarLocal b T g hsm x)| ≤ n*D := by
  have hP0 := eval_chartInverseLocal_orthonormal b T g hsm x ht hg0
  have hs : ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht) (chartScalarLocal b T g hsm x) =
      ∑ i, ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht) (chartRicciLocal b T g hsm x i i) := by
    classical
    simp only [chartScalarLocal, scal, map_sum, map_mul, hP0, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, chartRicciLocal]
  rw [hs]
  calc
    _ ≤ ∑ i, |ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
        (chartRicciLocal b T g hsm x i i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, D := Finset.sum_le_sum fun i _ => hRc i i
    _ = n*D := by simp

lemma eval_chartTracefreeLocal_bound (hn : n = 3) (x : M) {t : ℝ} (ht : t ∈ Ioo 0 T) {D : ℝ}
    (hD : 0 ≤ D)
    (hg0 : ∀ i j, ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
      (chartMetricLocal b T g hsm x i j) = if i = j then 1 else 0)
    (hRc : ∀ i j, |ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
      (chartRicciLocal b T g hsm x i j)| ≤ D) (i j : Fin n) :
    |ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
      (chartTracefreeLocal b T g hsm x i j)| ≤ 2*D := by
  have hS := eval_chartScalarLocal_bound b T g hsm x ht hg0 hRc
  have hnR : (n : ℝ) = 3 := by exact_mod_cast hn
  rw [hnR] at hS
  have he : ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
      (chartTracefreeLocal b T g hsm x i j) =
      ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht) (chartRicciLocal b T g hsm x i j) -
      (1/3:ℝ) * ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht) (chartScalarLocal b T g hsm x) *
      ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht) (chartMetricLocal b T g hsm x i j) := by
    simp only [chartTracefreeLocal, tracefreeTwo, map_sub, map_smul, map_mul, smul_eq_mul,
      chartRicciLocal, chartScalarLocal, mul_assoc]
  rw [he, hg0]
  split_ifs with hij
  · rw [mul_one]
    have hh := abs_sub
      (ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht) (chartRicciLocal b T g hsm x i j))
      ((1/3:ℝ) * ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht) (chartScalarLocal b T g hsm x))
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/3)] at hh
    have hr := hRc i j
    norm_num only [Nat.cast_ofNat] at hS
    linarith
  · simp only [mul_zero, sub_zero]
    exact (hRc i j).trans (by linarith)

lemma eventual_ricci_diagonal_bound (hn : Module.finrank ℝ E = 3)
    (hsec : ∀ ε : ℝ, 0 < ε → ∃ t₀ ∈ Ico 0 T,
      ∀ t ∈ Ico t₀ T, ∀ x (u v : TangentSpace I x),
        |4 * (T - t) * (g t).inner x (R t x u v v) u -
            ((g t).inner x u u * (g t).inner x v v - (g t).inner x u v ^ 2)| ≤
          ε * ((g t).inner x u u * (g t).inner x v v)) :
    ∃ a ∈ Ioo 0 T, ∀ t ∈ Ico a T, ∀ x (v : TangentSpace I x),
      |ricInt (R t) x v v| ≤ (T - t)⁻¹ * (g t).inner x v v := by
  obtain ⟨a₀, ha₀, hh⟩ := ricci_roundness_of_sectional_roundness T g R hn hsec 1 zero_lt_one
  have hT : 0 < T := ha₀.1.trans_lt ha₀.2
  refine ⟨max a₀ (T/2), ⟨(by linarith : 0 < T/2).trans_le (le_max_right _ _),
    max_lt ha₀.2 (by linarith)⟩, ?_⟩
  intro t ht x v
  have h := hh t ⟨(le_max_left _ _).trans ht.1, ht.2⟩ x v
  have hr : 0 < T-t := sub_pos.mpr ht.2
  change |2*(T-t)*ricInt (R t) x v v - (g t).inner x v v| ≤ 1*(g t).inner x v v at h
  obtain ⟨hlo, hup⟩ := abs_le.mp h
  have hq0 : 0 ≤ ricInt (R t) x v v := by
    apply nonneg_of_mul_nonneg_right (a := 2*(T-t))
    · linarith
    · positivity
  rw [abs_of_nonneg hq0, ← div_eq_inv_mul, le_div_iff₀ hr]
  linarith

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
