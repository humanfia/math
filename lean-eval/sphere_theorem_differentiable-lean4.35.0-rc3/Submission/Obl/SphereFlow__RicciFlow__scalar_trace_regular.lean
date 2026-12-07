import Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular.Metric
import Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular.Tensor
import Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular.Trace
import Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular.Reparam
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.RicciFlow.scalar_trace_regular`

The scalar curvature `R t x` is the metric trace (`Sint`) of the Ricci form of the pointwise
curvature tensor of `D t`. In a frame orthonormal at `x` it is the double curvature trace
(`traceForm_frame`). For smoothness, the test-field hypothesis gives space-time smoothness of
the metric family (`metric_bundle_smooth`); after the reparametrization `[0, ∞) → [0, T)` the
accepted coordinate formulas of `SphereFlow__ThreeD__positive_ricci_finite_lifetime` (`Sint_eq`,
`Sco_contDiffOn`) express `R` in each chart as a smooth function of `(t, x)`.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

theorem main {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] [Nontrivial E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M]
    (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (T : ℝ) (hT : 0 < T)
    (hflow : ∀ t ∈ Set.Ico (0 : ℝ) T, (D t).torsion = 0 ∧
      @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
        (Bundle.RiemannianBundle.mk (g t)) (D t))
    (hsmooth : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) →
      ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞)
        (fun p : ℝ × M => (g p.1).inner p.2 (X p.2) (Y p.2)) (Set.Ico (0 : ℝ) T ×ˢ Set.univ)) :
    ∃ R : ℝ → M → ℝ,
      ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞)
        (fun p : ℝ × M => R p.1 p.2) (Set.Ico (0 : ℝ) T ×ˢ Set.univ) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ X : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x,
        (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X i x))) →
        ∀ x : M, (∀ i j, (g t).inner x (X i x) (X j x) = if i = j then 1 else 0) →
        R t x = ∑ i, ∑ j, (g t).inner x
          (LeanEval.Geometry.SphereTheorem.curv (D t) (X i) (X j) (X j) x) (X i x)) := by
  -- space-time smoothness of the metric family and smoothness of its time slices
  have hsmT := metric_bundle_smooth g (Ico 0 T) hsmooth
  have hslice : ∀ t ∈ Ico (0 : ℝ) T, ContMDiff I
      (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x ((g t).inner x)) :=
    fun t ht => metric_slice_smooth g (Ico 0 T) hsmT ht
  -- the pointwise curvature tensors
  have hex : ∀ t, ∃ Rt : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E, t ∈ Ico (0 : ℝ) T →
      ∀ X Y Z : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x => TotalSpace.mk' E x (Z x)) →
      ∀ x, Rt x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (D t) X Y Z x := by
    intro t
    by_cases ht : t ∈ Ico (0 : ℝ) T
    · obtain ⟨Rt, hRt⟩ := exists_curvTensor_of_metric (g t) (hslice t ht) (D t) (hflow t ht).1
        (hflow t ht).2
      exact ⟨Rt, fun _ => hRt⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose Rc hRc using hex
  let b := Module.finBasis ℝ E
  refine ⟨fun t x => Sint b g Rc t x, ?_, ?_⟩
  swap
  · intro t ht X hX x hON
    exact traceForm_frame (g t) (D t) (Rc t) (hRc t ht) b X hX x hON
  -- the reparametrized flow on `[0, ∞)`
  let φ := reparam T
  let ψ := unparam T
  let g' : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _) := fun s => g (φ s)
  let D' : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _) := fun s => D (φ s)
  let R' : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E := fun s => Rc (φ s)
  have hφ : ∀ s, 0 ≤ s → φ s ∈ Ico (0 : ℝ) T := fun s hs => reparam_mem hT hs
  have hsm' : ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
      (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2
        ((g' p.1).inner p.2)) (Set.prod (Ici (0 : ℝ)) Set.univ) := by
    have hm : ContMDiff ((modelWithCornersSelf ℝ ℝ).prod I) ((modelWithCornersSelf ℝ ℝ).prod I)
        (⊤ : ℕ∞) (fun p : ℝ × M => (φ p.1, p.2)) :=
      ((reparam_contDiff T).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact hsmT.comp hm.contMDiffOn (fun p hp => ⟨hφ p.1 hp.1, trivial⟩)
  have hcs' : ∀ s, 0 ≤ s → CovariantDerivative.ContMDiffCovariantDerivative (D' s) (⊤ : ℕ∞) :=
    fun s hs => Submission.SphereFlow.connection_regularity (g (φ s)) (hslice _ (hφ s hs))
      (D (φ s)) (hflow _ (hφ s hs)).1 (hflow _ (hφ s hs)).2
  have htor' : ∀ s, 0 ≤ s → (D' s).torsion = 0 := fun s hs => (hflow _ (hφ s hs)).1
  have hmet' : ∀ s, 0 ≤ s → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M
      _ _ _ (Bundle.RiemannianBundle.mk (g' s)) (D' s) := fun s hs => (hflow _ (hφ s hs)).2
  have hR' : ∀ s, 0 ≤ s → ∀ X Y Z : (x : M) → TangentSpace I x,
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => TotalSpace.mk' E x (Z x)) →
      ∀ x, R' s x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (D' s) X Y Z x :=
    fun s hs => hRc _ (hφ s hs)
  -- the scalar curvature in the chart at `x₀`
  rintro ⟨t₀, x₀⟩ ⟨ht₀, -⟩
  have hW : (univ ×ˢ (chartAt H x₀).source : Set (ℝ × M)) ∈ 𝓝 (t₀, x₀) :=
    (isOpen_univ.prod (chartAt H x₀).open_source).mem_nhds ⟨trivial, mem_chart_source H x₀⟩
  rw [← contMDiffWithinAt_inter hW]
  set S := (Ico (0 : ℝ) T ×ˢ univ) ∩ (univ ×ˢ (chartAt H x₀).source) with hS
  have hΦ : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) 𝓘(ℝ, ℝ × E) (⊤ : ℕ∞)
      (fun p : ℝ × M => (ψ p.1, extChartAt I x₀ p.2)) S := by
    apply ContMDiffOn.prodMk_space
    · exact (unparam_contDiffOn hT).contMDiffOn.comp contMDiffOn_fst
        (fun p hp => (hp.1.1.2 : p.1 < T))
    · exact contMDiffOn_extChartAt.comp contMDiffOn_snd (fun p hp => hp.2.2)
  have hmaps : S ⊆ (fun p : ℝ × M => (ψ p.1, extChartAt I x₀ p.2)) ⁻¹' (dom I x₀) :=
    fun p hp => ⟨unparam_nonneg hT hp.1.1, (extChartAt I x₀).map_source (by simpa using hp.2.2)⟩
  have hp₀ : (t₀, x₀) ∈ S := ⟨⟨ht₀, trivial⟩, ⟨trivial, mem_chart_source H x₀⟩⟩
  have hF := Sco_contDiffOn b g' hsm' x₀ _ (hmaps hp₀)
  have hcomp := ContDiffWithinAt.comp_contMDiffWithinAt
    (f := fun p : ℝ × M => (ψ p.1, extChartAt I x₀ p.2)) hF (hΦ _ hp₀) hmaps
  have heq : ∀ p ∈ S, Sint b g Rc p.1 p.2 =
      scal (Dco I b x₀) (gco b g' x₀) (invMat (gco b g' x₀)) (ψ p.1, extChartAt I x₀ p.2) := by
    intro p hp
    have h := Sint_eq b g' hsm' D' R' hcs' htor' hmet' hR' x₀ (unparam_nonneg hT hp.1.1) hp.2.2
    rw [← h]
    have hpp : reparam T (unparam T p.1) = p.1 := reparam_unparam hT hp.1.1.2
    simp only [Sint, g', R', φ, hpp]
  exact hcomp.congr (fun p hp => heq p hp) (heq _ hp₀)

end Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular

theorem Submission.SphereFlow.RicciFlow.scalar_trace_regular : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M] [Nonempty M] (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (T : ℝ), 0 < T → (∀ t ∈ Set.Ico (0 : ℝ) T, (D t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (D t)) → (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun p : ℝ × M => (g p.1).inner p.2 (X p.2) (Y p.2)) (Set.Ico (0 : ℝ) T ×ˢ Set.univ)) → ∃ R : ℝ → M → ℝ, ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun p : ℝ × M => R p.1 p.2) (Set.Ico (0 : ℝ) T ×ˢ Set.univ) ∧ (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ X : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x, (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X i x))) → ∀ x : M, (∀ i j, (g t).inner x (X i x) (X j x) = if i = j then 1 else 0) → R t x = ∑ i, ∑ j, (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) (X i) (X j) (X j) x) (X i x)) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ g D T hT hflow hsmooth
  rcases (Module.finrank ℝ E).eq_zero_or_pos with hn | hn
  · refine ⟨fun _ _ => 0, contMDiffOn_const, ?_⟩
    intro t ht X hX x hON
    have : IsEmpty (Fin (Module.finrank ℝ E)) := by rw [hn]; infer_instance
    simp
  · have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
    exact Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular.main g D T hT hflow hsmooth
