import Submission.Obl.SphereFlow__ThreeD__limit_curvature_convergence.Curvature
import Submission.Obl.SphereFlow__ThreeD__limit_curvature_convergence.Scaling

open Bundle Set Filter
open scoped Manifold ContDiff Topology
open Submission.Obl.SphereFlow__ThreeD__limit_curvature_convergence
open Submission.Obl.SphereFlow__normalize_curvature

/-!
Curvature convergence follows from the coordinate formula for a Levi-Civita connection.
The helper modules identify the limits of metric jets and pass through that formula.
Here we apply them to the positive normalization on `[0,T)`.
-/

theorem Submission.SphereFlow.ThreeD.limit_curvature_convergence : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] (T : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (gLimit : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (cLimit : CovariantDerivative I E (TangentSpace I : M → Type _)), 0 < T → ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun p : ℝ × M => @Bundle.TotalSpace.mk' M (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Set.prod (Set.Ico 0 T) Set.univ) → (∀ t ∈ Set.Ico 0 T, CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞) ∧ (c t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (c t)) → (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ∀ x₀ : M, ∃ U ∈ nhds (extChartAt I x₀ x₀), ∀ k : ℕ, ∃ F : E → ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ, TendstoUniformlyOn (fun t z => iteratedFDeriv ℝ k (fun y => (4 * (T - t))⁻¹ * (g t).inner ((extChartAt I x₀).symm y) (X ((extChartAt I x₀).symm y)) (Y ((extChartAt I x₀).symm y))) z) F (nhdsWithin T (Set.Iio T)) U) → ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (gLimit.inner x)) → CovariantDerivative.ContMDiffCovariantDerivative cLimit (⊤ : ℕ∞) → cLimit.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk gLimit) cLimit → (∀ x (u v : TangentSpace I x), Filter.Tendsto (fun t => (4 * (T - t))⁻¹ * (g t).inner x u v) (nhdsWithin T (Set.Iio T)) (nhds (gLimit.inner x u v))) → ∀ X Y Z W : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Z x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (W x)) → ∀ x, Filter.Tendsto (fun t => (4 * (T - t))⁻¹ * (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x) (W x)) (nhdsWithin T (Set.Iio T)) (nhds (gLimit.inner x (LeanEval.Geometry.SphereTheorem.curv cLimit X Y Z x) (W x))) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ T g c gLimit cLimit hT hg hc hconv
    hgLimit hcLimit htLimit hmLimit hp X Y Z W hX hY hZ hW x
  classical
  have hpos (t : ℝ) (ht : t ∈ Ico 0 T) : 0 < (4 * (T - t))⁻¹ :=
    inv_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr ht.2))
  let h : ℝ → RiemannianMetric (TangentSpace I : M → Type _) := fun t =>
    if ht : t ∈ Ico 0 T then
      rescaleMetric (g t) (fun _ => (4 * (T - t))⁻¹) (fun _ => hpos t ht)
    else gLimit
  let d : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _) := fun t =>
    if t ∈ Ico 0 T then c t else cLimit
  have hi (t : ℝ) (ht : t ∈ Ico 0 T) (y : M) (u v : TangentSpace I y) :
      (h t).inner y u v = (4 * (T - t))⁻¹ * (g t).inner y u v := by
    simp only [h, dite_eq_left ht, rescaleMetric_inner]
  have hd (t : ℝ) (ht : t ∈ Ico 0 T) : d t = c t := ite_eq_left ht
  have hgSlice (t : ℝ) (ht : t ∈ Ico 0 T) : MetricSmooth (g t) :=
    Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular.metric_slice_smooth g (Ico 0 T) hg ht
  have hs (t : ℝ) : MetricSmooth (h t) := by
    dsimp only [h]
    split_ifs with ht
    · exact rescale_smooth (g t) (hgSlice t ht) _ (hpos t ht)
    · exact hgLimit
  have hconn (t : ℝ) : CovariantDerivative.ContMDiffCovariantDerivative (d t) ∞ ∧
      (d t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
        (RiemannianBundle.mk (h t)) (d t) := by
    by_cases ht : t ∈ Ico 0 T
    · have hh : h t = rescaleMetric (g t) (fun _ => (4 * (T - t))⁻¹)
          (fun _ => hpos t ht) := dite_eq_left ht
      rw [hd t ht, hh]
      exact ⟨(hc t ht).1, (hc t ht).2.1,
        rescale_compatible (g t) (hgSlice t ht) (c t) (hc t ht).2.2 _ (hpos t ht)⟩
    · have hh : h t = gLimit := dite_eq_right ht
      have hdd : d t = cLimit := ite_eq_right ht
      rw [hdd, hh]
      exact ⟨hcLimit, htLimit, hmLimit⟩
  have hev : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hT), self_mem_nhdsWithin]
      with t h0 hT'
    exact ⟨le_of_lt h0, hT'⟩
  have hp' : ∀ y (u v : TangentSpace I y),
      Tendsto (fun t => (h t).inner y u v) (𝓝[<] T) (𝓝 (gLimit.inner y u v)) := by
    intro y u v
    apply (hp y u v).congr'
    filter_upwards [hev] with t ht
    exact (hi t ht y u v).symm
  have hc' : ∀ A B : (y : M) → TangentSpace I y, FieldSmooth A → FieldSmooth B →
      ∀ y : M, ∃ U ∈ 𝓝 (extChartAt I y y), ∀ k : ℕ, ∃ F,
        TendstoUniformlyOn (fun t => iteratedFDeriv ℝ k (fun z =>
          (h t).inner ((extChartAt I y).symm z) (A ((extChartAt I y).symm z))
            (B ((extChartAt I y).symm z)))) F (𝓝[<] T) U := by
    intro A B hA hB y
    obtain ⟨U, hU, hC⟩ := hconv A B hA hB y
    refine ⟨U, hU, fun k => ?_⟩
    obtain ⟨F, hF⟩ := hC k
    refine ⟨F, hF.congr ?_⟩
    filter_upwards [hev] with t ht
    have heq : (fun z => (4 * (T - t))⁻¹ * (g t).inner ((extChartAt I y).symm z)
        (A ((extChartAt I y).symm z)) (B ((extChartAt I y).symm z))) =
        (fun z => (h t).inner ((extChartAt I y).symm z)
          (A ((extChartAt I y).symm z)) (B ((extChartAt I y).symm z))) := by
      funext z
      exact (hi t ht _ _ _).symm
    rw [heq]
    intro z hz
    rfl
  have ht := curvature_limit h d gLimit cLimit hs hgLimit hconn
    ⟨hcLimit, htLimit, hmLimit⟩ hc' hp' X Y Z W hX hY hZ hW x
  apply ht.congr'
  filter_upwards [hev] with t ht
  rw [hi t ht, hd t ht]
