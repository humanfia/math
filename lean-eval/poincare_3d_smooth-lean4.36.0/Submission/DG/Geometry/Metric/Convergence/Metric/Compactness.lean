-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/Convergence/Compactness/Bridge.lean, DifferentialGeometry/Geometry/Metric/Convergence/Compactness/ComponentSubsequence.lean, DifferentialGeometry/Geometry/Metric/Convergence/Metric/Compactness.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.Convergence.DerivativeNorm.Coordinates
import Submission.DG.Geometry.Metric.Convergence.Compactness.Precompactness
import Submission.DG.Geometry.Metric.Convergence.Compactness.Diagonal
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Bounds
import Submission.DG.Geometry.Metric.Convergence.Metric.Evaluation
import Submission.DG.Geometry.Metric.Convergence.Metric.UniformEquivalence

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/Convergence/Compactness/Bridge.lean ======
section



noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open scoped Manifold ContDiff Topology
open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorLieDeriv

open DifferentialGeometry.PDE.RicciFlow

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [VectorBundle Real E (TangentSpace I : M → Type _)]
variable [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] [IsManifold I 1 M] [IsManifold I 2 M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [SigmaCompactSpace M] in
theorem metricCInfConvergenceOnCompacts_of_normConvergence
    [FiniteDimensional Real E]
    (gSeq : ℕ → SmoothRiemannianMetric I M) (gInf gRef : SmoothRiemannianMetric I M)
    (hnorm : ∀ (p : ℕ) (K : Set M), IsCompact K → ∀ ε : Real, 0 < ε →
      ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → ∀ a : ℕ, a ≤ p → ∀ x ∈ K,
        metricDerivNorm (I := I) a (gSeq k) gInf gRef x < ε) :
    MetricCInfConvergenceOnCompacts (I := I) gSeq gInf gRef := by
  intro K hK p ε hε
  obtain ⟨k0, hk0⟩ := hnorm p K hK (ε / 2) (by positivity)
  refine ⟨k0, fun k hk => ?_⟩
  refine lt_of_le_of_lt
    (metricDerivNormSupOn_le_of_forall (I := I) K p (gSeq k) gInf gRef (ε / 2) (by positivity)
      (fun a hap x hxK => (hk0 k hk a hap x hxK).le)) (by linarith)

omit [Module.Finite ℝ E] [I.Boundaryless] [IsManifold I 1 M] [IsManifold I 2 M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [SigmaCompactSpace M] in
theorem exists_subseq_hconv
    [FiniteDimensional Real E]
    (K : Set M) (p : ℕ)
    (gSeq : ℕ → Real → SmoothRiemannianMetric I M)
    (gInf : Real → SmoothRiemannianMetric I M) (gRef : SmoothRiemannianMetric I M)
    (e : ℕ → Real)
    (hstep : ∀ n : ℕ, ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∀ ε : Real, 0 < ε → ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → ∀ a : ℕ, a ≤ p → ∀ x ∈ K,
          metricDerivNorm (I := I) a (gSeq ((φ ∘ ψ) k) (e n)) (gInf (e n)) gRef x < ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ n : ℕ, ∀ ε : Real, 0 < ε → ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → ∀ a : ℕ, a ≤ p → ∀ x ∈ K,
        metricDerivNorm (I := I) a (gSeq (φ k) (e n)) (gInf (e n)) gRef x < ε := by
  refine exists_diag_subseq
    (fun n φ => ∀ ε : Real, 0 < ε → ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → ∀ a : ℕ, a ≤ p → ∀ x ∈ K,
      metricDerivNorm (I := I) a (gSeq (φ k) (e n)) (gInf (e n)) gRef x < ε)
    hstep ?_ ?_
  · intro n φ ψ hψ hP ε hε
    obtain ⟨k0, hk0⟩ := hP ε hε
    exact ⟨k0, fun k hk a hap x hxK => hk0 (ψ k) (le_trans hk hψ.le_apply) a hap x hxK⟩
  · intro n φ m hP ε hε
    obtain ⟨k0, hk0⟩ := hP ε hε
    refine ⟨k0 + m, fun k hk a hap x hxK => ?_⟩
    have hval := hk0 (k - m) (by omega) a hap x hxK
    simp only [Nat.sub_add_cancel (show m ≤ k by omega)] at hval
    exact hval

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] [IsManifold I 1 M] [IsManifold I 2 M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [SigmaCompactSpace M] in
theorem windowPreconv_of_perTime
    [FiniteDimensional Real E]
    (K : Set M) (β ψ : Real) (p : ℕ)
    (gSeq : ℕ → Real → SmoothRiemannianMetric I M)
    (gInf : Real → SmoothRiemannianMetric I M) (gRef : SmoothRiemannianMetric I M)
    (L : Real) (hL : 0 ≤ L)
    (hgLip : ∀ k : ℕ, ∀ s ∈ Set.Icc β ψ, ∀ t ∈ Set.Icc β ψ, ∀ a : ℕ, a ≤ p → ∀ x ∈ K,
      metricDerivNorm (I := I) a (gSeq k s) (gSeq k t) gRef x ≤ L * |s - t|)
    (hInfLip : ∀ s ∈ Set.Icc β ψ, ∀ t ∈ Set.Icc β ψ, ∀ a : ℕ, a ≤ p → ∀ x ∈ K,
      metricDerivNorm (I := I) a (gInf s) (gInf t) gRef x ≤ L * |s - t|)
    (e : ℕ → Real) (he : ∀ n : ℕ, e n ∈ Set.Icc β ψ)
    (hdense : ∀ t ∈ Set.Icc β ψ, ∀ δ : Real, 0 < δ → ∃ n : ℕ, |t - e n| < δ)
    (hstep : ∀ n : ℕ, ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∀ ε : Real, 0 < ε → ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → ∀ a : ℕ, a ≤ p → ∀ x ∈ K,
          metricDerivNorm (I := I) a (gSeq ((φ ∘ ψ) k) (e n)) (gInf (e n)) gRef x < ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ ε : Real, 0 < ε → ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → ∀ t ∈ Set.Icc β ψ,
        metricDerivNormSupOn (I := I) K p (gSeq (φ k) t) (gInf t) gRef < ε := by
  obtain ⟨φ, hφ, hconv⟩ := exists_subseq_hconv (I := I) K p gSeq gInf gRef e hstep
  refine ⟨φ, hφ, ?_⟩
  refine windowPreconv (I := I) K β ψ p (fun k => gSeq (φ k)) gInf gRef L hL
    (fun k => hgLip (φ k)) hInfLip (Set.range e) ?_ ?_
  · intro t ht δ hδ
    obtain ⟨n, hn⟩ := hdense t ht δ hδ
    exact ⟨e n, ⟨n, rfl⟩, he n, hn⟩
  · rintro τ ⟨n, rfl⟩ _ ε hε
    exact hconv n ε hε

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Convergence/Compactness/Bridge.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Convergence/Compactness/ComponentSubsequence.lean ======
section



open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open scoped Manifold ContDiff Topology BigOperators

open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorLieDeriv
open Filter Topology
open DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
variable [IsManifold I 1 M] [IsManifold I 2 M]

omit [CompleteSpace E] in
theorem exists_cInf_subseq_finiteFamily
    {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F] [FiniteDimensional Real F]
    {ι : Type*} (s : Finset ι) (Φ : ι → ℕ → E → F)
    (hΦ : ∀ p ∈ s, ∀ k, ContDiff Real (⊤ : ℕ∞) (Φ p k))
    (hbdd : ∀ p ∈ s, ∀ r : ℕ, ∀ K : Set E, IsCompact K →
        ∃ Mr : Real, ∀ k, ∀ x ∈ K, ‖iteratedFDeriv Real r (Φ p k) x‖ ≤ Mr) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∀ p ∈ s,
      ∃ Φinf : E → F, MapCInfConvergenceOnCompacts (Set.univ : Set E) (fun k => Φ p (φ k)) Φinf := by
  classical
  revert hΦ hbdd
  induction s using Finset.induction with
  | empty =>
    intro _ _
    exact ⟨id, strictMono_id, fun p hp => by simp at hp⟩
  | @insert a s ha IH =>
    intro hΦ hbdd
    obtain ⟨φ, hφ, hconv⟩ := IH (fun p hp => hΦ p (Finset.mem_insert_of_mem hp))
      (fun p hp => hbdd p (Finset.mem_insert_of_mem hp))
    obtain ⟨ψ, Φa, hψ, -, hΦaconv⟩ :=
      exists_cInf_subseq (fun k => Φ a (φ k))
        (fun k => hΦ a (Finset.mem_insert_self a s) (φ k))
        (fun r K hK => by
          obtain ⟨Mr, hMr⟩ := hbdd a (Finset.mem_insert_self a s) r K hK
          exact ⟨Mr, fun k x hx => hMr (φ k) x hx⟩)
    refine ⟨φ ∘ ψ, hφ.comp hψ, fun p hp => ?_⟩
    rcases Finset.mem_insert.mp hp with rfl | hps
    · exact ⟨Φa, hΦaconv⟩
    · obtain ⟨Φinf, hΦinf⟩ := hconv p hps
      exact ⟨Φinf, hΦinf.comp_subseq hψ⟩

theorem exists_framePairs_diag
    (gRef : SmoothRiemannianMetric I M) (gSeq : ℕ → SmoothRiemannianMetric I M)
    (hbdd : ∀ q : ℕ, ∀ K : Set M, IsCompact K → ∃ C : Real, ∀ k : ℕ, ∀ z ∈ K,
      metricCovDerivNorm (I := I) q (gSeq k) gRef z ≤ C)
    (x₀ : M) {K₀ : Set M} (hK₀ : IsCompact K₀) (hK₀chart : K₀ ⊆ (chartAt H x₀).source)
    (frame : Fin (Module.finrank Real E) → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (φ : ℕ → ℕ) :
    ∃ (ψ : ℕ → ℕ) (χ : E → Real),
      StrictMono ψ ∧ ContDiff Real (∞ : WithTop ℕ∞) χ ∧
      tsupport χ ⊆ (extChartAt I x₀).target ∧
      (∀ y ∈ K₀, χ (extChartAt I x₀ y) = 1) ∧
      ∀ (i j : Fin (Module.finrank Real E)), ∃ Φinf : E → Real,
        MapCInfConvergenceOnCompacts (Set.univ : Set E)
          (fun k z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
            (fun w : M => (covDerivOfField (I := I) gRef
              (Tensor0SBundle.metricTensorField (I := I) (gSeq (φ (ψ k)))) 0) w
                (fun a => (Function.update (fun _ : Fin 2 => frame i) 1 (frame j)) a w)) z)
                  Φinf := by
  classical
  set Vfam : (Fin (Module.finrank Real E) × Fin (Module.finrank Real E)) →
      Fin 2 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    fun p => Function.update (fun _ : Fin 2 => frame p.1) 1 (frame p.2) with hVfam
  have hbdd' : ∀ q : ℕ, ∀ K : Set M, IsCompact K → ∃ C : Real, ∀ k : ℕ, ∀ z ∈ K,
      metricCovDerivNorm (I := I) q ((gSeq ∘ φ) k) gRef z ≤ C := by
    intro q K hK; obtain ⟨C, hC⟩ := hbdd q K hK; exact ⟨C, fun k z hz => hC (φ k) z hz⟩
  obtain ⟨χ, hχcd, htsupp, hχ1, hfam⟩ :=
    exists_chart_component_precompactness_family_of_indexed_sections (I := I) gRef (gSeq ∘ φ) hbdd' x₀ Vfam hK₀ hK₀chart
  set Φ : (Fin (Module.finrank Real E) × Fin (Module.finrank Real E)) → ℕ → E → Real :=
    fun p k z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
      (fun w : M => (covDerivOfField (I := I) gRef
        (Tensor0SBundle.metricTensorField (I := I) ((gSeq ∘ φ) k)) 0) w
          (fun a => Vfam p a w)) z with hΦ
  obtain ⟨ψ, hψ, hconv⟩ :=
    exists_cInf_subseq_finiteFamily (Finset.univ : Finset (Fin (Module.finrank Real E) ×
        Fin (Module.finrank Real E))) Φ
      (fun p _ k => (hfam p).1 k)
      (fun p _ r K _ => by
        obtain ⟨Mr, hMr⟩ := (hfam p).2 r
        exact ⟨Mr, fun k x _ => hMr k x⟩)
  refine ⟨ψ, χ, hψ, hχcd, htsupp, hχ1, fun i j => ?_⟩
  obtain ⟨Φinf, hΦinf⟩ := hconv (i, j) (Finset.mem_univ _)
  exact ⟨Φinf, hΦinf⟩

theorem exists_pairs_refs
    (gBase : SmoothRiemannianMetric I M)
    (gRef : ℕ → SmoothRiemannianMetric I M)
    (gSeq : ℕ → SmoothRiemannianMetric I M)
    (hbdd : ∀ r q : ℕ, q ≤ r → ∀ K : Set M, IsCompact K → ∃ C : Real,
      ∀ k : ℕ, ∀ z ∈ K, metricCovDerivNorm (I := I) q (gSeq k) (gRef r) z ≤ C)
    (x₀ : M) {K₀ : Set M} (hK₀ : IsCompact K₀) (hK₀chart : K₀ ⊆ (chartAt H x₀).source)
    (frame : Fin (Module.finrank Real E) → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (φ : ℕ → ℕ) :
    ∃ (ψ : ℕ → ℕ) (χ : E → Real),
      StrictMono ψ ∧ ContDiff Real (∞ : WithTop ℕ∞) χ ∧
      tsupport χ ⊆ (extChartAt I x₀).target ∧
      (∀ y ∈ K₀, χ (extChartAt I x₀ y) = 1) ∧
      ∀ (i j : Fin (Module.finrank Real E)), ∃ Φinf : E → Real,
        MapCInfConvergenceOnCompacts (Set.univ : Set E)
          (fun k z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
            (fun w : M => (covDerivOfField (I := I) gBase
              (Tensor0SBundle.metricTensorField (I := I) (gSeq (φ (ψ k)))) 0) w
                (fun a => (Function.update (fun _ : Fin 2 => frame i) 1 (frame j)) a w)) z)
                  Φinf := by
  classical
  set Vfam : (Fin (Module.finrank Real E) × Fin (Module.finrank Real E)) →
      Fin 2 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    fun p => Function.update (fun _ : Fin 2 => frame p.1) 1 (frame p.2) with hVfam
  have hbdd' : ∀ r q : ℕ, q ≤ r → ∀ K : Set M, IsCompact K → ∃ C : Real,
      ∀ k : ℕ, ∀ z ∈ K,
        metricCovDerivNorm (I := I) q ((gSeq ∘ φ) k) (gRef r) z ≤ C := by
    intro r q hqr K hK
    obtain ⟨C, hC⟩ := hbdd r q hqr K hK
    exact ⟨C, fun k z hz => hC (φ k) z hz⟩
  obtain ⟨χ, hχcd, htsupp, hχ1, hfam⟩ :=
    exists_chart_component_precompactness_family_of_reference_sequence (I := I) gBase gRef (gSeq ∘ φ) hbdd' x₀ Vfam hK₀ hK₀chart
  set Φ : (Fin (Module.finrank Real E) × Fin (Module.finrank Real E)) → ℕ → E → Real :=
    fun p k z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
      (fun w : M => (covDerivOfField (I := I) gBase
        (Tensor0SBundle.metricTensorField (I := I) ((gSeq ∘ φ) k)) 0) w
          (fun a => Vfam p a w)) z with hΦ
  obtain ⟨ψ, hψ, hconv⟩ :=
    exists_cInf_subseq_finiteFamily (Finset.univ : Finset (Fin (Module.finrank Real E) ×
        Fin (Module.finrank Real E))) Φ
      (fun p _ k => (hfam p).1 k)
      (fun p _ r K _ => by
        obtain ⟨Mr, hMr⟩ := (hfam p).2 r
        exact ⟨Mr, fun k x _ => hMr k x⟩)
  refine ⟨ψ, χ, hψ, hχcd, htsupp, hχ1, fun i j => ?_⟩
  obtain ⟨Φinf, hΦinf⟩ := hconv (i, j) (Finset.mem_univ _)
  exact ⟨Φinf, hΦinf⟩

theorem framePairs_pinned
    (gRef : SmoothRiemannianMetric I M) (gSeq : ℕ → SmoothRiemannianMetric I M)
    (hbdd : ∀ q : ℕ, ∀ K : Set M, IsCompact K → ∃ C : Real, ∀ k : ℕ, ∀ z ∈ K,
      metricCovDerivNorm (I := I) q (gSeq k) gRef z ≤ C)
    (x₀ : M) {K₀ : Set M} (hK₀ : IsCompact K₀) (hK₀chart : K₀ ⊆ (chartAt H x₀).source)
    (frame : Fin (Module.finrank Real E) → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (φ : ℕ → ℕ) (gInf : SmoothRiemannianMetric I M)
    (hconv : ∀ x : M, Filter.Tendsto (fun m => (gSeq (φ m)).inner x) Filter.atTop
      (nhds (gInf.inner x))) :
    ∃ (ψ : ℕ → ℕ) (χ : E → Real),
      StrictMono ψ ∧ ContDiff Real (∞ : WithTop ℕ∞) χ ∧
      tsupport χ ⊆ (extChartAt I x₀).target ∧
      (∀ y ∈ K₀, χ (extChartAt I x₀ y) = 1) ∧
      ∀ (i j : Fin (Module.finrank Real E)),
        MapCInfConvergenceOnCompacts (Set.univ : Set E)
          (fun k z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
            (fun w : M => (covDerivOfField (I := I) gRef
              (Tensor0SBundle.metricTensorField (I := I) (gSeq (φ (ψ k)))) 0) w
                (fun a => (Function.update (fun _ : Fin 2 => frame i) 1 (frame j)) a w)) z)
          (fun z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
            (fun w : M => (covDerivOfField (I := I) gRef
              (Tensor0SBundle.metricTensorField (I := I) gInf) 0) w
                (fun a => (Function.update (fun _ : Fin 2 => frame i) 1 (frame j)) a w)) z) := by
  classical
  obtain ⟨ψ, χ, hψ, hχcd, htsupp, hχ1, hpairs0⟩ :=
    exists_framePairs_diag (I := I) gRef gSeq hbdd x₀ hK₀ hK₀chart frame φ
  refine ⟨ψ, χ, hψ, hχcd, htsupp, hχ1, fun i j => ?_⟩
  obtain ⟨Φinf, hΦinf⟩ := hpairs0 i j
  have hinner : ∀ (g : SmoothRiemannianMetric I M) (w : M),
      (covDerivOfField (I := I) gRef (Tensor0SBundle.metricTensorField (I := I) g) 0) w
          (fun a => (Function.update (fun _ : Fin 2 => frame i) 1 (frame j)) a w)
        = g.inner w (frame i w) (frame j w) := by
    intro g w
    change (Tensor0SBundle.metricTensorField (I := I) g) w
        (fun a => (Function.update (fun _ : Fin 2 => frame i) 1 (frame j)) a w)
      = g.inner w (frame i w) (frame j w)
    rw [Tensor0SBundle.metricTensorField_apply]
    simp [Function.update_of_ne, Function.update_self]
  have hval : ∀ (g : SmoothRiemannianMetric I M) (z : E),
      χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
          (fun w : M => (covDerivOfField (I := I) gRef
            (Tensor0SBundle.metricTensorField (I := I) g) 0) w
              (fun a => (Function.update (fun _ : Fin 2 => frame i) 1 (frame j)) a w)) z
        = χ z * g.inner ((extChartAt I x₀).symm z)
            (frame i ((extChartAt I x₀).symm z)) (frame j ((extChartAt I x₀).symm z)) := by
    intro g z
    rw [writtenInExtChartAt_real_apply, hinner g ((extChartAt I x₀).symm z)]
  have hpin : Φinf = (fun z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
      (fun w : M => (covDerivOfField (I := I) gRef
        (Tensor0SBundle.metricTensorField (I := I) gInf) 0) w
          (fun a => (Function.update (fun _ : Fin 2 => frame i) 1 (frame j)) a w)) z) := by
    funext z
    have hseq := tendsto_of_cInf hΦinf (Set.mem_univ z)
    have hlim : Filter.Tendsto
        (fun k => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
          (fun w : M => (covDerivOfField (I := I) gRef
            (Tensor0SBundle.metricTensorField (I := I) (gSeq (φ (ψ k)))) 0) w
              (fun a => (Function.update (fun _ : Fin 2 => frame i) 1 (frame j)) a w)) z)
        Filter.atTop (nhds (χ z * (gInf.inner ((extChartAt I x₀).symm z)
          (frame i ((extChartAt I x₀).symm z)) (frame j ((extChartAt I x₀).symm z))))) := by
      have hcont : Continuous
          (fun η : TangentSpace I ((extChartAt I x₀).symm z) →L[Real]
              TangentSpace I ((extChartAt I x₀).symm z) →L[Real] Real =>
            η (frame i ((extChartAt I x₀).symm z)) (frame j ((extChartAt I x₀).symm z))) :=
        ((ContinuousLinearMap.apply Real Real
            (frame j ((extChartAt I x₀).symm z))).comp
          (ContinuousLinearMap.apply Real (TangentSpace I ((extChartAt I x₀).symm z) →L[Real] Real)
            (frame i ((extChartAt I x₀).symm z)))).continuous
      have hbase := ((hcont.tendsto _).comp
        ((hconv ((extChartAt I x₀).symm z)).comp hψ.tendsto_atTop)).const_mul (χ z)
      refine hbase.congr (fun k => ?_)
      rw [hval (gSeq (φ (ψ k))) z]
      simp only [Function.comp_apply]
    rw [hval gInf z]
    exact tendsto_nhds_unique hseq hlim
  rw [hpin] at hΦinf
  exact hΦinf

theorem pairs_pinned_refs
    (gBase : SmoothRiemannianMetric I M)
    (gRef : ℕ → SmoothRiemannianMetric I M)
    (gSeq : ℕ → SmoothRiemannianMetric I M)
    (hbdd : ∀ r q : ℕ, q ≤ r → ∀ K : Set M, IsCompact K → ∃ C : Real,
      ∀ k : ℕ, ∀ z ∈ K, metricCovDerivNorm (I := I) q (gSeq k) (gRef r) z ≤ C)
    (x₀ : M) {K₀ : Set M} (hK₀ : IsCompact K₀) (hK₀chart : K₀ ⊆ (chartAt H x₀).source)
    (frame : Fin (Module.finrank Real E) → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (φ : ℕ → ℕ) (gInf : SmoothRiemannianMetric I M)
    (hconv : ∀ x : M, Filter.Tendsto (fun m => (gSeq (φ m)).inner x) Filter.atTop
      (nhds (gInf.inner x))) :
    ∃ (ψ : ℕ → ℕ) (χ : E → Real),
      StrictMono ψ ∧ ContDiff Real (∞ : WithTop ℕ∞) χ ∧
      tsupport χ ⊆ (extChartAt I x₀).target ∧
      (∀ y ∈ K₀, χ (extChartAt I x₀ y) = 1) ∧
      ∀ (i j : Fin (Module.finrank Real E)),
        MapCInfConvergenceOnCompacts (Set.univ : Set E)
          (fun k z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
            (fun w : M => (covDerivOfField (I := I) gBase
              (Tensor0SBundle.metricTensorField (I := I) (gSeq (φ (ψ k)))) 0) w
                (fun a => (Function.update (fun _ : Fin 2 => frame i) 1 (frame j)) a w)) z)
          (fun z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
            (fun w : M => (covDerivOfField (I := I) gBase
              (Tensor0SBundle.metricTensorField (I := I) gInf) 0) w
                (fun a => (Function.update (fun _ : Fin 2 => frame i) 1 (frame j)) a w)) z) := by
  classical
  obtain ⟨ψ, χ, hψ, hχcd, htsupp, hχ1, hpairs0⟩ :=
    exists_pairs_refs (I := I) gBase gRef gSeq hbdd x₀ hK₀ hK₀chart frame φ
  refine ⟨ψ, χ, hψ, hχcd, htsupp, hχ1, fun i j => ?_⟩
  obtain ⟨Φinf, hΦinf⟩ := hpairs0 i j
  have hinner : ∀ (g : SmoothRiemannianMetric I M) (w : M),
      (covDerivOfField (I := I) gBase (Tensor0SBundle.metricTensorField (I := I) g) 0) w
          (fun a => (Function.update (fun _ : Fin 2 => frame i) 1 (frame j)) a w)
        = g.inner w (frame i w) (frame j w) := by
    intro g w
    change (Tensor0SBundle.metricTensorField (I := I) g) w
        (fun a => (Function.update (fun _ : Fin 2 => frame i) 1 (frame j)) a w)
      = g.inner w (frame i w) (frame j w)
    rw [Tensor0SBundle.metricTensorField_apply]
    simp [Function.update_of_ne, Function.update_self]
  have hval : ∀ (g : SmoothRiemannianMetric I M) (z : E),
      χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
          (fun w : M => (covDerivOfField (I := I) gBase
            (Tensor0SBundle.metricTensorField (I := I) g) 0) w
              (fun a => (Function.update (fun _ : Fin 2 => frame i) 1 (frame j)) a w)) z
        = χ z * g.inner ((extChartAt I x₀).symm z)
            (frame i ((extChartAt I x₀).symm z)) (frame j ((extChartAt I x₀).symm z)) := by
    intro g z
    rw [writtenInExtChartAt_real_apply, hinner g ((extChartAt I x₀).symm z)]
  have hpin : Φinf = (fun z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
      (fun w : M => (covDerivOfField (I := I) gBase
        (Tensor0SBundle.metricTensorField (I := I) gInf) 0) w
          (fun a => (Function.update (fun _ : Fin 2 => frame i) 1 (frame j)) a w)) z) := by
    funext z
    have hseq := tendsto_of_cInf hΦinf (Set.mem_univ z)
    have hlim : Filter.Tendsto
        (fun k => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
          (fun w : M => (covDerivOfField (I := I) gBase
            (Tensor0SBundle.metricTensorField (I := I) (gSeq (φ (ψ k)))) 0) w
              (fun a => (Function.update (fun _ : Fin 2 => frame i) 1 (frame j)) a w)) z)
        Filter.atTop (nhds (χ z * (gInf.inner ((extChartAt I x₀).symm z)
          (frame i ((extChartAt I x₀).symm z)) (frame j ((extChartAt I x₀).symm z))))) := by
      have hcont : Continuous
          (fun η : TangentSpace I ((extChartAt I x₀).symm z) →L[Real]
              TangentSpace I ((extChartAt I x₀).symm z) →L[Real] Real =>
            η (frame i ((extChartAt I x₀).symm z)) (frame j ((extChartAt I x₀).symm z))) :=
        ((ContinuousLinearMap.apply Real Real
            (frame j ((extChartAt I x₀).symm z))).comp
          (ContinuousLinearMap.apply Real (TangentSpace I ((extChartAt I x₀).symm z) →L[Real] Real)
            (frame i ((extChartAt I x₀).symm z)))).continuous
      have hbase := ((hcont.tendsto _).comp
        ((hconv ((extChartAt I x₀).symm z)).comp hψ.tendsto_atTop)).const_mul (χ z)
      refine hbase.congr (fun k => ?_)
      rw [hval (gSeq (φ (ψ k))) z]
      simp only [Function.comp_apply]
    rw [hval gInf z]
    exact tendsto_nhds_unique hseq hlim
  rw [hpin] at hΦinf
  exact hΦinf

theorem exists_tower_convergence
    (gRef : SmoothRiemannianMetric I M) (gSeq : ℕ → SmoothRiemannianMetric I M)
    (hbdd : ∀ q : ℕ, ∀ K : Set M, IsCompact K → ∃ C : Real, ∀ k : ℕ, ∀ z ∈ K,
      metricCovDerivNorm (I := I) q (gSeq k) gRef z ≤ C)
    (x₀ : M) {K₀ : Set M} (hK₀ : IsCompact K₀) (hK₀chart : K₀ ⊆ (chartAt H x₀).source)
    (φ : ℕ → ℕ) (gInf : SmoothRiemannianMetric I M)
    (hconv : ∀ x : M, Filter.Tendsto (fun m => (gSeq (φ m)).inner x) Filter.atTop
      (nhds (gInf.inner x))) :
    ∃ (ψ : ℕ → ℕ) (χ : E → Real) (U : Set E),
      StrictMono ψ ∧ IsOpen U ∧
      (extChartAt I x₀ '' interior K₀ ⊆ U) ∧ Set.EqOn χ 1 U ∧
      ∀ (a : ℕ) (V : Fin (a + 2) → ContMDiffSection I E (∞ : WithTop ℕ∞)
          (TangentSpace I : M → Type _)),
        MapCInfConvergenceOnCompacts U
          (fun k z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
            (fun w : M => (covDerivOfField (I := I) gRef
              (Tensor0SBundle.metricTensorField (I := I) (gSeq (φ (ψ k)))) a) w
                (fun a => V a w)) z)
          (fun z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
            (fun w : M => (covDerivOfField (I := I) gRef
              (Tensor0SBundle.metricTensorField (I := I) gInf) a) w
                (fun a => V a w)) z) := by
  classical
  obtain ⟨frame, vbasis, hframeσ, hspan⟩ := exists_local_smooth_frame_spanning_on_compact (I := I) x₀ hK₀ hK₀chart
  obtain ⟨ψ, χ, hψ, hχcd, htsupp, hχ1, hpairs⟩ :=
    framePairs_pinned (I := I) gRef gSeq hbdd x₀ hK₀ hK₀chart frame φ gInf hconv
  set U : Set E := (extChartAt I x₀).target ∩
    (extChartAt I x₀).symm ⁻¹' interior K₀ with hUdef
  have hUopen : IsOpen U :=
    (continuousOn_extChartAt_symm (I := I) x₀).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := I) x₀) isOpen_interior
  have hUtarget : U ⊆ (extChartAt I x₀).target := fun z hz => hz.1
  have hUKc : ∀ z ∈ U, (extChartAt I x₀).symm z ∈ K₀ := fun z hz => interior_subset hz.2
  have hχU : Set.EqOn χ 1 U := by
    intro z hz
    have hzK₀ : (extChartAt I x₀).symm z ∈ K₀ := hUKc z hz
    have := hχ1 ((extChartAt I x₀).symm z) hzK₀
    rwa [(extChartAt I x₀).right_inv hz.1] at this
  have hImage : extChartAt I x₀ '' interior K₀ ⊆ U := by
    rintro z ⟨y, hy, rfl⟩
    have hysrc : y ∈ (extChartAt I x₀).source := by
      rw [extChartAt_source]; exact hK₀chart (interior_subset hy)
    exact ⟨(extChartAt I x₀).map_source hysrc, by
      rw [Set.mem_preimage, (extChartAt I x₀).left_inv hysrc]; exact hy⟩
  refine ⟨ψ, χ, U, hψ, hUopen, hImage, hχU, fun a V => ?_⟩
  have hpairsU : ∀ (i j : Fin (Module.finrank Real E)),
      MapCInfConvergenceOnCompacts U
        (fun k z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
          (fun w : M => (covDerivOfField (I := I) gRef
            (Tensor0SBundle.metricTensorField (I := I) (gSeq (φ (ψ k)))) 0) w
              (fun a => (Function.update (fun _ : Fin 2 => frame i) 1 (frame j)) a w)) z)
        (fun z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
          (fun w : M => (covDerivOfField (I := I) gRef
            (Tensor0SBundle.metricTensorField (I := I) gInf) 0) w
              (fun a => (Function.update (fun _ : Fin 2 => frame i) 1 (frame j)) a w)) z) :=
    fun i j K hK hKU p => (hpairs i j) K hK (Set.subset_univ K) p
  exact bumpTowerCarrier_all (I := I) gRef
    (fun k => Tensor0SBundle.metricTensorField (I := I) (gSeq (φ (ψ k))))
    (Tensor0SBundle.metricTensorField (I := I) gInf) x₀ hχcd htsupp hUopen hχU hUtarget
    hK₀chart hUKc Finset.univ frame vbasis hframeσ hspan
    (fun V => hbase_of_framePairs (I := I) gRef
      (fun k => Tensor0SBundle.metricTensorField (I := I) (gSeq (φ (ψ k))))
      (Tensor0SBundle.metricTensorField (I := I) gInf) x₀ hχcd htsupp hUopen hχU
      hUKc Finset.univ frame hspan hpairsU V) a V

theorem exists_tower_refs
    (gBase : SmoothRiemannianMetric I M)
    (gRef : ℕ → SmoothRiemannianMetric I M)
    (gSeq : ℕ → SmoothRiemannianMetric I M)
    (hbdd : ∀ r q : ℕ, q ≤ r → ∀ K : Set M, IsCompact K → ∃ C : Real,
      ∀ k : ℕ, ∀ z ∈ K, metricCovDerivNorm (I := I) q (gSeq k) (gRef r) z ≤ C)
    (x₀ : M) {K₀ : Set M} (hK₀ : IsCompact K₀) (hK₀chart : K₀ ⊆ (chartAt H x₀).source)
    (φ : ℕ → ℕ) (gInf : SmoothRiemannianMetric I M)
    (hconv : ∀ x : M, Filter.Tendsto (fun m => (gSeq (φ m)).inner x) Filter.atTop
      (nhds (gInf.inner x))) :
    ∃ (ψ : ℕ → ℕ) (χ : E → Real) (U : Set E),
      StrictMono ψ ∧ IsOpen U ∧
      (extChartAt I x₀ '' interior K₀ ⊆ U) ∧ Set.EqOn χ 1 U ∧
      ∀ (a : ℕ) (V : Fin (a + 2) → ContMDiffSection I E (∞ : WithTop ℕ∞)
          (TangentSpace I : M → Type _)),
        MapCInfConvergenceOnCompacts U
          (fun k z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
            (fun w : M => (covDerivOfField (I := I) gBase
              (Tensor0SBundle.metricTensorField (I := I) (gSeq (φ (ψ k)))) a) w
                (fun a => V a w)) z)
          (fun z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
            (fun w : M => (covDerivOfField (I := I) gBase
              (Tensor0SBundle.metricTensorField (I := I) gInf) a) w
                (fun a => V a w)) z) := by
  classical
  obtain ⟨frame, vbasis, hframeσ, hspan⟩ := exists_local_smooth_frame_spanning_on_compact (I := I) x₀ hK₀ hK₀chart
  obtain ⟨ψ, χ, hψ, hχcd, htsupp, hχ1, hpairs⟩ :=
    pairs_pinned_refs (I := I) gBase gRef gSeq hbdd
      x₀ hK₀ hK₀chart frame φ gInf hconv
  set U : Set E := (extChartAt I x₀).target ∩
    (extChartAt I x₀).symm ⁻¹' interior K₀ with hUdef
  have hUopen : IsOpen U :=
    (continuousOn_extChartAt_symm (I := I) x₀).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := I) x₀) isOpen_interior
  have hUtarget : U ⊆ (extChartAt I x₀).target := fun z hz => hz.1
  have hUKc : ∀ z ∈ U, (extChartAt I x₀).symm z ∈ K₀ :=
    fun z hz => interior_subset hz.2
  have hχU : Set.EqOn χ 1 U := by
    intro z hz
    have hzK₀ : (extChartAt I x₀).symm z ∈ K₀ := hUKc z hz
    have := hχ1 ((extChartAt I x₀).symm z) hzK₀
    rwa [(extChartAt I x₀).right_inv hz.1] at this
  have hImage : extChartAt I x₀ '' interior K₀ ⊆ U := by
    rintro z ⟨y, hy, rfl⟩
    have hysrc : y ∈ (extChartAt I x₀).source := by
      rw [extChartAt_source]
      exact hK₀chart (interior_subset hy)
    exact ⟨(extChartAt I x₀).map_source hysrc, by
      rw [Set.mem_preimage, (extChartAt I x₀).left_inv hysrc]
      exact hy⟩
  refine ⟨ψ, χ, U, hψ, hUopen, hImage, hχU, fun a V => ?_⟩
  have hpairsU : ∀ (i j : Fin (Module.finrank Real E)),
      MapCInfConvergenceOnCompacts U
        (fun k z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
          (fun w : M => (covDerivOfField (I := I) gBase
            (Tensor0SBundle.metricTensorField (I := I) (gSeq (φ (ψ k)))) 0) w
              (fun a => (Function.update (fun _ : Fin 2 => frame i) 1 (frame j)) a w)) z)
        (fun z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
          (fun w : M => (covDerivOfField (I := I) gBase
            (Tensor0SBundle.metricTensorField (I := I) gInf) 0) w
              (fun a => (Function.update (fun _ : Fin 2 => frame i) 1 (frame j)) a w)) z) :=
    fun i j K hK hKU p => (hpairs i j) K hK (Set.subset_univ K) p
  exact bumpTowerCarrier_all (I := I) gBase
    (fun k => Tensor0SBundle.metricTensorField (I := I) (gSeq (φ (ψ k))))
    (Tensor0SBundle.metricTensorField (I := I) gInf) x₀ hχcd htsupp hUopen hχU hUtarget
    hK₀chart hUKc Finset.univ frame vbasis hframeσ hspan
    (fun V => hbase_of_framePairs (I := I) gBase
      (fun k => Tensor0SBundle.metricTensorField (I := I) (gSeq (φ (ψ k))))
      (Tensor0SBundle.metricTensorField (I := I) gInf) x₀ hχcd htsupp hUopen hχU
      hUKc Finset.univ frame hspan hpairsU V) a V

theorem componentConvergence_covDeriv_of_chartCInf
    (gRef : SmoothRiemannianMetric I M) (gSeq : ℕ → SmoothRiemannianMetric I M)
    (hbdd : ∀ q : ℕ, ∀ K : Set M, IsCompact K → ∃ C : Real, ∀ k : ℕ, ∀ z ∈ K,
      metricCovDerivNorm (I := I) q (gSeq k) gRef z ≤ C)
    (φ : ℕ → ℕ) (gInf : SmoothRiemannianMetric I M)
    (hconv : ∀ x : M, Filter.Tendsto (fun m => (gSeq (φ m)).inner x) Filter.atTop
      (nhds (gInf.inner x)))
    (a : ℕ) (x : M)
    (b : Module.Basis (Fin (Module.finrank Real E)) Real (TangentSpace I x))
    (I0 : Fin (a + 2) → Fin (Module.finrank Real E)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Filter.Tendsto (fun m => Tensor0SBundle.component0S (I := I) b
          (metricCovDeriv (I := I) (gSeq (φ (ψ m))) gRef a x) I0) Filter.atTop
        (nhds (Tensor0SBundle.component0S (I := I) b
          (metricCovDeriv (I := I) gInf gRef a x) I0)) := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨K₀, hK₀compact, hxint, hK₀source⟩ :=
    exists_compact_subset (chartAt H x).open_source (mem_chart_source H x)
  obtain ⟨ψ, χ, U, hψ, hUopen, hImage, hχU, htower⟩ :=
    exists_tower_convergence (I := I) gRef gSeq hbdd x hK₀compact hK₀source φ gInf hconv
  refine ⟨ψ, hψ, ?_⟩
  have hxU : extChartAt I x x ∈ U := hImage ⟨x, hxint, rfl⟩
  set V : Fin (a + 2) → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    fun q => (ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞)) x (b (I0 q))).choose
    with hVdef
  have hVval : ∀ q, V q x = b (I0 q) := fun q =>
    (ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞)) x (b (I0 q))).choose_spec
  have hcar : ∀ (g : SmoothRiemannianMetric I M),
      χ (extChartAt I x x) * writtenInExtChartAt I 𝓘(Real, Real) x
          (fun w : M => (covDerivOfField (I := I) gRef
            (Tensor0SBundle.metricTensorField (I := I) g) a) w (fun q => V q w)) (extChartAt I x x)
        = Tensor0SBundle.component0S (I := I) b (metricCovDeriv (I := I) g gRef a x) I0 := by
    intro g
    rw [hχU hxU, Pi.one_apply, one_mul, writtenInExtChartAt_real_apply,
      (extChartAt I x).left_inv (mem_extChartAt_source x)]
    simp only [hVval]
    rfl
  have htend := tendsto_of_cInf (htower a V) hxU
  rw [hcar gInf] at htend
  exact htend.congr (fun k => hcar (gSeq (φ (ψ k))))

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
    [IsManifold I 2 M] in
theorem tangentConst_basis_expand (x₀ : M)
    (basisE : Module.Basis (Fin (Module.finrank Real E)) Real E)
    (i : Fin (Module.finrank Real E)) (p : M) :
    tangentConstInChart (𝕜 := Real) (I := I) x₀ (basisE i) p
      = ∑ j : Fin (Module.finrank Real E),
          (Module.finBasis Real E).repr (basisE i) j •
            tangentConstInChart (𝕜 := Real) (I := I) x₀ (Module.finBasis Real E j) p := by
  simp only [tangentConstInChart_apply]
  conv_lhs => rw [← (Module.finBasis Real E).sum_repr (basisE i)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] in
theorem bz_eq_tangentConst (x : M)
    (basisE : Module.Basis (Fin (Module.finrank Real E)) Real E)
    (i : Fin (Module.finrank Real E)) {z : M}
    (hz : z ∈ (trivializationAt E (TangentSpace I : M → Type _) x).baseSet) :
    (((trivializationAt E (TangentSpace I : M → Type _) x).isLocalFrameOn_localFrame_baseSet
        I 1 basisE).toBasisAt hz) i
      = tangentConstInChart (𝕜 := Real) (I := I) x (basisE i) z := by
  set e := trivializationAt E (TangentSpace I : M → Type _) x with he
  rw [IsLocalFrameOn.toBasisAt_coe, e.localFrame_apply_of_mem_baseSet basisE hz]
  simp only [Bundle.Trivialization.basisAt, tangentConstInChart_apply, he,
    Module.Basis.map_apply, Bundle.Trivialization.linearEquivAt_symm_apply]
  exact ((trivializationAt E (TangentSpace I : M → Type _) x).symmL_apply hz
    (basisE i)).symm

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem componentBz_eq_covDeriv
    (gRef : SmoothRiemannianMetric I M) (x : M)
    (basisE : Module.Basis (Fin (Module.finrank Real E)) Real E)
    (frame : Fin (Module.finrank Real E) → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    {Kc : Set M}
    (hframeσ : ∀ i, ∀ᶠ y in 𝓝ˢ Kc, frame i y
       = tangentConstInChart (𝕜 := Real) (I := I) x (Module.finBasis Real E i) y)
    (a : ℕ) (I0 : Fin (a + 2) → Fin (Module.finrank Real E))
    (g : SmoothRiemannianMetric I M)
    {z : M} (hzbase : z ∈ (trivializationAt E (TangentSpace I : M → Type _) x).baseSet)
    (hzKc : z ∈ Kc) :
    Tensor0SBundle.component0S (I := I)
        (((trivializationAt E (TangentSpace I : M → Type _) x).isLocalFrameOn_localFrame_baseSet
            I 1 basisE).toBasisAt hzbase)
        (metricCovDeriv (I := I) g gRef a z) I0
      = (covDerivOfField (I := I) gRef (Tensor0SBundle.metricTensorField (I := I) g) a) z
          (fun q => (∑ j : Fin (Module.finrank Real E),
            (Module.finBasis Real E).repr (basisE (I0 q)) j • frame j) z) := by
  rw [Tensor0SBundle.component0S_apply]
  change (covDerivOfField (I := I) gRef (Tensor0SBundle.metricTensorField (I := I) g) a) z
      (fun q => (((trivializationAt E (TangentSpace I : M → Type _)
        x).isLocalFrameOn_localFrame_baseSet
          I 1 basisE).toBasisAt hzbase) (I0 q))
    = (covDerivOfField (I := I) gRef (Tensor0SBundle.metricTensorField (I := I) g) a) z
      (fun q => (∑ j : Fin (Module.finrank Real E),
        (Module.finBasis Real E).repr (basisE (I0 q)) j • frame j) z)
  congr 1
  funext q
  rw [bz_eq_tangentConst, tangentConst_basis_expand, ContMDiffSection.finset_sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ContMDiffSection.coe_smul, Pi.smul_apply]
  rw [(hframeσ j).self_of_nhdsSet z hzKc]

private def TowerExtractor
    (gRef : SmoothRiemannianMetric I M)
    (gSeq : ℕ → SmoothRiemannianMetric I M) : Prop :=
  ∀ (x₀ : M) (K₀ : Set M), IsCompact K₀ → K₀ ⊆ (chartAt H x₀).source →
    ∀ (φ : ℕ → ℕ) (gInf : SmoothRiemannianMetric I M),
      (∀ x : M, Filter.Tendsto (fun m => (gSeq (φ m)).inner x) Filter.atTop
        (nhds (gInf.inner x))) →
      ∃ (ψ : ℕ → ℕ) (χ : E → Real) (U : Set E),
        StrictMono ψ ∧ IsOpen U ∧
        (extChartAt I x₀ '' interior K₀ ⊆ U) ∧ Set.EqOn χ 1 U ∧
        ∀ (a : ℕ) (V : Fin (a + 2) → ContMDiffSection I E (∞ : WithTop ℕ∞)
            (TangentSpace I : M → Type _)),
          MapCInfConvergenceOnCompacts U
            (fun k z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
              (fun w : M => (covDerivOfField (I := I) gRef
                (Tensor0SBundle.metricTensorField (I := I) (gSeq (φ (ψ k)))) a) w
                  (fun a => V a w)) z)
            (fun z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
              (fun w : M => (covDerivOfField (I := I) gRef
                (Tensor0SBundle.metricTensorField (I := I) gInf) a) w
                  (fun a => V a w)) z)

omit [I.Boundaryless] in
private theorem exists_patch_core
    (gRef : SmoothRiemannianMetric I M) (gSeq : ℕ → SmoothRiemannianMetric I M)
    (hTower : TowerExtractor (I := I) gRef gSeq)
    (φ₀ : ℕ → ℕ) (gInf : SmoothRiemannianMetric I M)
    (hconv : ∀ x : M, Filter.Tendsto (fun m => (gSeq (φ₀ m)).inner x) Filter.atTop
      (nhds (gInf.inner x)))
    (x : M) :
    ∃ (W C : Set M), IsOpen W ∧ x ∈ W ∧ IsCompact C ∧ W ⊆ C ∧
      ∀ ρ : ℕ → ℕ, StrictMono ρ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∀ (p : ℕ) (ε : Real), 0 < ε → ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → ∀ a : ℕ, a ≤ p →
          ∀ z ∈ C, metricDerivNorm (I := I) a (gSeq (φ₀ (ρ (ψ k)))) gInf gRef z < ε := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨K₀, hK₀compact, hxK₀int, hK₀source⟩ :=
    exists_compact_subset (chartAt H x).open_source (mem_chart_source H x)
  choose frame hframeσ using
    (fun i => exists_section_eqOn_compact (I := I) x (Module.finBasis Real E i) hK₀compact hK₀source)
  obtain ⟨basisE, u', εgf, hu'open, hxu', hu'sub, -, -, -, -, -, hrev⟩ :=
    exists_goodFrame_compBound (I := I) gRef x
  obtain ⟨C, hCcpt, hxCint, hCsub⟩ :=
    exists_compact_subset (hu'open.inter isOpen_interior) ⟨hxu', hxK₀int⟩
  refine ⟨interior C, C, isOpen_interior, hxCint, hCcpt, interior_subset, fun ρ hρ => ?_⟩
  have hconv' : ∀ y : M, Filter.Tendsto (fun m => (gSeq ((φ₀ ∘ ρ) m)).inner y) Filter.atTop
      (nhds (gInf.inner y)) := fun y => (hconv y).comp hρ.tendsto_atTop
  obtain ⟨ψ, χ, U, hψ, hUopen, hImage, hχU, htower⟩ :=
    hTower x K₀ hK₀compact hK₀source (φ₀ ∘ ρ) gInf hconv'
  refine ⟨ψ, hψ, fun p ε hε => ?_⟩
  have hCu' : C ⊆ u' := fun z hz => (hCsub hz).1
  have hCK₀ : C ⊆ interior K₀ := fun z hz => (hCsub hz).2
  have hCbase : C ⊆ (trivializationAt E (TangentSpace I : M → Type _) x).baseSet :=
    fun z hz => hu'sub (hCu' hz)
  have hCsrc : C ⊆ (extChartAt I x).source := by
    rw [extChartAt_source]; exact fun z hz => hK₀source (interior_subset (hCK₀ hz))
  have hEcC : IsCompact (extChartAt I x '' C) :=
    hCcpt.image_of_continuousOn ((continuousOn_extChartAt (I := I) x).mono hCsrc)
  have hEcCU : extChartAt I x '' C ⊆ U := by
    rintro w ⟨z, hz, rfl⟩; exact hImage ⟨z, hCK₀ hz, rfl⟩
  set Vfun : (a : ℕ) → (Fin (a + 2) → Fin (Module.finrank Real E)) →
      Fin (a + 2) → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    fun a I0 q => ∑ j : Fin (Module.finrank Real E),
      (Module.finBasis Real E).repr (basisE (I0 q)) j • frame j with hVfun
  have hcarval : ∀ (a : ℕ) (I0 : Fin (a + 2) → Fin (Module.finrank Real E))
      (g : SmoothRiemannianMetric I M) {z : M} (hz : z ∈ C),
      χ (extChartAt I x z) * writtenInExtChartAt I 𝓘(Real, Real) x
          (fun w : M => (covDerivOfField (I := I) gRef
            (Tensor0SBundle.metricTensorField (I := I) g) a) w (fun q => Vfun a I0 q w))
          (extChartAt I x z)
        = Tensor0SBundle.component0S (I := I)
            (((trivializationAt E (TangentSpace I : M → Type _) x).isLocalFrameOn_localFrame_baseSet
                I 1 basisE).toBasisAt (hCbase hz)) (metricCovDeriv (I := I) g gRef a z) I0 := by
    intro a I0 g z hz
    rw [hχU (hEcCU ⟨z, hz, rfl⟩), Pi.one_apply, one_mul, writtenInExtChartAt_real_apply,
      (extChartAt I x).left_inv (hCsrc hz)]
    exact (componentBz_eq_covDeriv (I := I) gRef x basisE frame hframeσ a I0 g
      (hCbase hz) (interior_subset (hCK₀ hz))).symm
  have key : ∀ a : ℕ, ∃ k0a : ℕ, a ≤ p → ∀ k : ℕ, k0a ≤ k → ∀ z ∈ C,
      metricDerivNorm (I := I) a (gSeq (φ₀ (ρ (ψ k)))) gInf gRef z < ε := by
    intro a
    by_cases ha : a ≤ p
    · set cardI : ℕ := Fintype.card (Fin (a + 2) → Fin (Module.finrank Real E)) with hcardI
      set Cgf : Real :=
        ((3 / 2) * ((Fintype.card (Fin (Module.finrank Real E)) : Real) + 1)) ^ (a + 2) with hCgf
      have hcard0 : (0 : Real) ≤ (Fintype.card (Fin (Module.finrank Real E)) : Real) :=
        Nat.cast_nonneg _
      have hCgf1 : (1 : Real) ≤ Cgf := one_le_pow₀ (by nlinarith)
      have hCgf0 : (0 : Real) < Cgf := lt_of_lt_of_le one_pos hCgf1
      have hsqc : (0 : Real) ≤ Real.sqrt (cardI : Real) := Real.sqrt_nonneg _
      have hden0 : (0 : Real) < 2 * Cgf * (Real.sqrt (cardI : Real) + 1) := by positivity
      set ε' : Real := ε / (2 * Cgf * (Real.sqrt (cardI : Real) + 1)) with hε'
      have hε'0 : 0 < ε' := div_pos hε hden0
      have perI0 : ∀ I0 : Fin (a + 2) → Fin (Module.finrank Real E),
          ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → ∀ z : M, ∀ hz : z ∈ C,
            |Tensor0SBundle.component0S (I := I)
                (((trivializationAt E (TangentSpace I : M → Type _)
                  x).isLocalFrameOn_localFrame_baseSet
                    I 1 basisE).toBasisAt (hCbase hz))
                (metricDiffCovDerivAt (I := I) a (gSeq (φ₀ (ρ (ψ k)))) gInf gRef z) I0| ≤ ε' := by
        intro I0
        obtain ⟨k0, hk0⟩ := htower a (Vfun a I0) (extChartAt I x '' C) hEcC hEcCU 0 ε' hε'0
        refine ⟨k0, fun k hk z hz => ?_⟩
        have hb := hk0 k hk 0 le_rfl (extChartAt I x z) ⟨z, hz, rfl⟩
        simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Function.comp_apply,
          Real.norm_eq_abs] at hb
        rw [hcarval a I0 (gSeq (φ₀ (ρ (ψ k)))) hz, hcarval a I0 gInf hz] at hb
        exact hb
      choose k0fn hk0fn using perI0
      refine ⟨Finset.univ.sup k0fn, fun _ k hk z hz => ?_⟩
      rw [metricDerivNorm]
      have hsumle : (∑ I0 : Fin (a + 2) → Fin (Module.finrank Real E),
            Tensor0SBundle.component0S (I := I)
              (((trivializationAt E (TangentSpace I : M → Type _)
                x).isLocalFrameOn_localFrame_baseSet
                  I 1 basisE).toBasisAt (hCbase hz))
              (metricDiffCovDerivAt (I := I) a (gSeq (φ₀ (ρ (ψ k)))) gInf gRef z) I0 ^ 2)
          ≤ (cardI : Real) * ε' ^ 2 := by
        calc (∑ I0 : Fin (a + 2) → Fin (Module.finrank Real E),
              Tensor0SBundle.component0S (I := I)
                (((trivializationAt E (TangentSpace I : M → Type _)
                  x).isLocalFrameOn_localFrame_baseSet
                    I 1 basisE).toBasisAt (hCbase hz))
                (metricDiffCovDerivAt (I := I) a (gSeq (φ₀ (ρ (ψ k)))) gInf gRef z) I0 ^ 2)
            ≤ ∑ _I0 : Fin (a + 2) → Fin (Module.finrank Real E), ε' ^ 2 :=
              Finset.sum_le_sum (fun I0 _ => by
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _)
                  (hk0fn I0 k (le_trans (Finset.le_sup (Finset.mem_univ I0)) hk) z hz) 2)
          _ = (cardI : Real) * ε' ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardI]
      have hnormle : Tensor0SBundle.normSq0S (I := I) gRef z (a + 2)
          (metricDiffCovDerivAt (I := I) a (gSeq (φ₀ (ρ (ψ k)))) gInf gRef z) ≤ Cgf *
            ((cardI : Real) * ε' ^ 2) :=
        le_trans (hrev z (hCbase hz) (hCu' hz) (a + 2) _) (by gcongr)
      have hCgfsq : Cgf ≤ Cgf ^ 2 := le_self_pow₀ hCgf1 (by norm_num)
      have hsqCgf : Real.sqrt Cgf ≤ Cgf :=
        (Real.sqrt_le_sqrt hCgfsq).trans_eq (Real.sqrt_sq hCgf0.le)
      calc Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef z (a + 2) _)
          ≤ Real.sqrt (Cgf * ((cardI : Real) * ε' ^ 2)) := Real.sqrt_le_sqrt hnormle
        _ = Real.sqrt (Cgf * (cardI : Real)) * ε' := by
            rw [show Cgf * ((cardI : Real) * ε' ^ 2) = Cgf * (cardI : Real) * ε' ^ 2 by ring,
              Real.sqrt_mul (by positivity), Real.sqrt_sq hε'0.le]
        _ ≤ Cgf * (Real.sqrt (cardI : Real) + 1) * ε' := by
            gcongr ?_ * ε'
            rw [Real.sqrt_mul hCgf0.le]
            nlinarith [mul_le_mul_of_nonneg_right hsqCgf hsqc, hCgf0.le, hsqc]
        _ = ε / 2 := by rw [hε']; field_simp
        _ < ε := by linarith
    · exact ⟨0, fun h => absurd h ha⟩
  choose k0fn hk0fn using key
  refine ⟨(Finset.range (p + 1)).sup k0fn, fun k hk a ha z hz => ?_⟩
  exact hk0fn a ha k (le_trans (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le ha))) hk) z hz

theorem exists_uniform_patch
    (gRef : SmoothRiemannianMetric I M) (gSeq : ℕ → SmoothRiemannianMetric I M)
    (hbdd : ∀ q : ℕ, ∀ K : Set M, IsCompact K → ∃ C : Real, ∀ k : ℕ, ∀ z ∈ K,
      metricCovDerivNorm (I := I) q (gSeq k) gRef z ≤ C)
    (φ₀ : ℕ → ℕ) (gInf : SmoothRiemannianMetric I M)
    (hconv : ∀ x : M, Filter.Tendsto (fun m => (gSeq (φ₀ m)).inner x) Filter.atTop
      (nhds (gInf.inner x)))
    (x : M) :
    ∃ (W C : Set M), IsOpen W ∧ x ∈ W ∧ IsCompact C ∧ W ⊆ C ∧
      ∀ ρ : ℕ → ℕ, StrictMono ρ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∀ (p : ℕ) (ε : Real), 0 < ε → ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → ∀ a : ℕ, a ≤ p →
          ∀ z ∈ C, metricDerivNorm (I := I) a (gSeq (φ₀ (ρ (ψ k)))) gInf gRef z < ε := by
  apply exists_patch_core (I := I) gRef gSeq ?_ φ₀ gInf hconv x
  intro x₀ K₀ hK₀ hK₀chart φ gLim hLim
  exact exists_tower_convergence (I := I) gRef gSeq hbdd x₀ hK₀ hK₀chart φ gLim hLim

theorem exists_patch_refs
    (gBase : SmoothRiemannianMetric I M)
    (gRef : ℕ → SmoothRiemannianMetric I M)
    (gSeq : ℕ → SmoothRiemannianMetric I M)
    (hbdd : ∀ r q : ℕ, q ≤ r → ∀ K : Set M, IsCompact K → ∃ C : Real,
      ∀ k : ℕ, ∀ z ∈ K, metricCovDerivNorm (I := I) q (gSeq k) (gRef r) z ≤ C)
    (φ₀ : ℕ → ℕ) (gInf : SmoothRiemannianMetric I M)
    (hconv : ∀ x : M, Filter.Tendsto (fun m => (gSeq (φ₀ m)).inner x) Filter.atTop
      (nhds (gInf.inner x)))
    (x : M) :
    ∃ (W C : Set M), IsOpen W ∧ x ∈ W ∧ IsCompact C ∧ W ⊆ C ∧
      ∀ ρ : ℕ → ℕ, StrictMono ρ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∀ (p : ℕ) (ε : Real), 0 < ε → ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → ∀ a : ℕ, a ≤ p →
          ∀ z ∈ C, metricDerivNorm (I := I) a (gSeq (φ₀ (ρ (ψ k)))) gInf gBase z < ε := by
  apply exists_patch_core (I := I) gBase gSeq ?_ φ₀ gInf hconv x
  intro x₀ K₀ hK₀ hK₀chart φ gLim hLim
  exact exists_tower_refs (I := I) gBase gRef gSeq hbdd x₀ hK₀ hK₀chart φ gLim hLim

theorem metricPreconvInf (hne : Nonempty M)
    (gRef : SmoothRiemannianMetric I M) (gSeq : ℕ → SmoothRiemannianMetric I M)
    (hbdd : ∀ q : ℕ, ∀ K : Set M, IsCompact K → ∃ C : Real, ∀ k : ℕ, ∀ z ∈ K,
      metricCovDerivNorm (I := I) q (gSeq k) gRef z ≤ C)
    (hlow : ∃ c : Real, 0 < c ∧ ∀ (k : ℕ) (x : M) (v : TangentSpace I x),
      c * gRef.inner x v v ≤ (gSeq k).inner x v v) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ gInf : SmoothRiemannianMetric I M,
      MetricCInfConvergenceOnCompacts (I := I) (fun k => gSeq (φ k)) gInf gRef := by
  classical
  obtain ⟨φ₀, hφ₀, gInf, hconv⟩ := metricPreconv_gInf (I := I) hne gRef gSeq hbdd hlow
  choose W C hWopen hxW hCcpt hWC hpatch using
    exists_uniform_patch (I := I) gRef gSeq hbdd φ₀ gInf hconv
  obtain ⟨s, hscount, hscov⟩ :=
    (isLindelof_univ (X := M)).elim_countable_subcover W hWopen
      (fun y _ => Set.mem_iUnion.2 ⟨y, hxW y⟩)
  have hsne : s.Nonempty := by
    obtain ⟨y⟩ := hne
    obtain ⟨z, hz, -⟩ := Set.mem_iUnion₂.1 (hscov (Set.mem_univ y))
    exact ⟨z, hz⟩
  obtain ⟨e, hse⟩ := hscount.exists_eq_range hsne
  have hcovN : (Set.univ : Set M) ⊆ ⋃ n : ℕ, W (e n) := fun z hz => by
    obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.1 (hscov hz)
    rw [hse] at hw
    obtain ⟨n, rfl⟩ := hw
    exact Set.mem_iUnion.2 ⟨n, hzw⟩
  obtain ⟨φd, hφd, hPφd⟩ := exists_diag_subseq
    (fun n φ => ∀ (p : ℕ) (ε : Real), 0 < ε → ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → ∀ a : ℕ, a ≤ p →
      ∀ z ∈ C (e n), metricDerivNorm (I := I) a (gSeq (φ₀ (φ k))) gInf gRef z < ε)
    (fun n φ hφ => by
      obtain ⟨ψ, hψ, hu⟩ := hpatch (e n) φ hφ
      refine ⟨ψ, hψ, fun p ε hε => ?_⟩
      obtain ⟨k0, hk0⟩ := hu p ε hε
      refine ⟨k0, fun k hk a ha z hz => ?_⟩
      simpa only [Function.comp_apply] using hk0 k hk a ha z hz)
    (fun n φ ψ hψ hP p ε hε => by
      obtain ⟨k0, hk0⟩ := hP p ε hε
      exact ⟨k0, fun k hk a ha z hz => hk0 (ψ k) (le_trans hk hψ.le_apply) a ha z hz⟩)
    (fun n φ m hP p ε hε => by
      obtain ⟨k0, hk0⟩ := hP p ε hε
      refine ⟨k0 + m, fun k hk a ha z hz => ?_⟩
      have hval := hk0 (k - m) (by omega) a ha z hz
      simp only [Nat.sub_add_cancel (show m ≤ k by omega)] at hval
      exact hval)
  refine ⟨φ₀ ∘ φd, hφ₀.comp hφd, gInf,
    metricCInfConvergenceOnCompacts_of_normConvergence (I := I) (fun k => gSeq ((φ₀ ∘ φd) k)) gInf gRef ?_⟩
  intro p K hK ε hε
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun n => W (e n)) (fun n => hWopen (e n))
    (fun z hz => hcovN (Set.mem_univ z))
  have perN : ∀ n ∈ F, ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → ∀ a : ℕ, a ≤ p →
      ∀ z ∈ C (e n), metricDerivNorm (I := I) a (gSeq (φ₀ (φd k))) gInf gRef z < ε :=
    fun n _ => hPφd n p ε hε
  choose k0fn hk0fn using perN
  refine ⟨F.attach.sup (fun n => k0fn n.1 n.2), fun k hk a ha z hz => ?_⟩
  obtain ⟨n, hn, hzw⟩ := Set.mem_iUnion₂.1 (hF hz)
  simpa only [Function.comp_apply] using
    hk0fn n hn k (le_trans (Finset.le_sup (f := fun n => k0fn n.1 n.2)
      (Finset.mem_attach F ⟨n, hn⟩)) hk) a ha z (hWC (e n) hzw)

theorem metricCInf_refs (hne : Nonempty M)
    (gBase : SmoothRiemannianMetric I M)
    (gRef : ℕ → SmoothRiemannianMetric I M)
    (gSeq : ℕ → SmoothRiemannianMetric I M)
    (hbdd : ∀ r q : ℕ, q ≤ r → ∀ K : Set M, IsCompact K → ∃ C : Real,
      ∀ k : ℕ, ∀ z ∈ K, metricCovDerivNorm (I := I) q (gSeq k) (gRef r) z ≤ C)
    (hlow : ∃ c : Real, 0 < c ∧ ∀ (k : ℕ) (x : M) (v : TangentSpace I x),
      c * gBase.inner x v v ≤ (gSeq k).inner x v v) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ gInf : SmoothRiemannianMetric I M,
      MetricCInfConvergenceOnCompacts (I := I) (fun k => gSeq (φ k)) gInf gBase := by
  classical
  obtain ⟨φ₀, hφ₀, gInf, hconv⟩ :=
    metricPreconv_refs (I := I) hne gBase gRef gSeq hbdd hlow
  choose W C hWopen hxW hCcpt hWC hpatch using
    exists_patch_refs (I := I) gBase gRef gSeq hbdd φ₀ gInf hconv
  obtain ⟨s, hscount, hscov⟩ :=
    (isLindelof_univ (X := M)).elim_countable_subcover W hWopen
      (fun y _ => Set.mem_iUnion.2 ⟨y, hxW y⟩)
  have hsne : s.Nonempty := by
    obtain ⟨y⟩ := hne
    obtain ⟨z, hz, -⟩ := Set.mem_iUnion₂.1 (hscov (Set.mem_univ y))
    exact ⟨z, hz⟩
  obtain ⟨e, hse⟩ := hscount.exists_eq_range hsne
  have hcovN : (Set.univ : Set M) ⊆ ⋃ n : ℕ, W (e n) := fun z hz => by
    obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.1 (hscov hz)
    rw [hse] at hw
    obtain ⟨n, rfl⟩ := hw
    exact Set.mem_iUnion.2 ⟨n, hzw⟩
  obtain ⟨φd, hφd, hPφd⟩ := exists_diag_subseq
    (fun n φ => ∀ (p : ℕ) (ε : Real), 0 < ε → ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k →
      ∀ a : ℕ, a ≤ p → ∀ z ∈ C (e n),
        metricDerivNorm (I := I) a (gSeq (φ₀ (φ k))) gInf gBase z < ε)
    (fun n φ hφ => by
      obtain ⟨ψ, hψ, hu⟩ := hpatch (e n) φ hφ
      refine ⟨ψ, hψ, fun p ε hε => ?_⟩
      obtain ⟨k0, hk0⟩ := hu p ε hε
      refine ⟨k0, fun k hk a ha z hz => ?_⟩
      simpa only [Function.comp_apply] using hk0 k hk a ha z hz)
    (fun n φ ψ hψ hP p ε hε => by
      obtain ⟨k0, hk0⟩ := hP p ε hε
      exact ⟨k0, fun k hk a ha z hz =>
        hk0 (ψ k) (le_trans hk hψ.le_apply) a ha z hz⟩)
    (fun n φ m hP p ε hε => by
      obtain ⟨k0, hk0⟩ := hP p ε hε
      refine ⟨k0 + m, fun k hk a ha z hz => ?_⟩
      have hval := hk0 (k - m) (by omega) a ha z hz
      simp only [Nat.sub_add_cancel (show m ≤ k by omega)] at hval
      exact hval)
  refine ⟨φ₀ ∘ φd, hφ₀.comp hφd, gInf,
    metricCInfConvergenceOnCompacts_of_normConvergence (I := I)
      (fun k => gSeq ((φ₀ ∘ φd) k)) gInf gBase ?_⟩
  intro p K hK ε hε
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun n => W (e n)) (fun n => hWopen (e n))
    (fun z hz => hcovN (Set.mem_univ z))
  have perN : ∀ n ∈ F, ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → ∀ a : ℕ, a ≤ p →
      ∀ z ∈ C (e n), metricDerivNorm (I := I) a
        (gSeq (φ₀ (φd k))) gInf gBase z < ε :=
    fun n _ => hPφd n p ε hε
  choose k0fn hk0fn using perN
  refine ⟨F.attach.sup (fun n => k0fn n.1 n.2), fun k hk a ha z hz => ?_⟩
  obtain ⟨n, hn, hzw⟩ := Set.mem_iUnion₂.1 (hF hz)
  simpa only [Function.comp_apply] using
    hk0fn n hn k (le_trans (Finset.le_sup (f := fun n => k0fn n.1 n.2)
      (Finset.mem_attach F ⟨n, hn⟩)) hk) a ha z (hWC (e n) hzw)

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Convergence/Compactness/ComponentSubsequence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Convergence/Metric/Compactness.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open scoped Manifold ContDiff Topology BigOperators

open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorLieDeriv
open Filter Topology
open DifferentialGeometry.PDE.RicciFlow

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [VectorBundle Real E (TangentSpace I : M -> Type _)]
variable [ContMDiffVectorBundle 1 E (TangentSpace I : M -> Type _) I]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [IsManifold I 1 M] [IsManifold I 2 M] [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
theorem metric_ext_inner
    (g₁ g₂ : SmoothRiemannianMetric I M)
    (h : forall x : M, g₁.inner x = g₂.inner x) :
    g₁ = g₂ := by
  cases g₁; cases g₂
  simp only [Bundle.ContMDiffRiemannianMetric.mk.injEq]
  funext x; exact h x

omit [I.Boundaryless] [IsManifold I 1 M] [IsManifold I 2 M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [SigmaCompactSpace M] in
theorem metricInnerApply_diff_le
    (A B gRef : SmoothRiemannianMetric I M) (x : M) (v w : TangentSpace I x) :
    |A.inner x v w - B.inner x v w|
      <= (Module.finrank Real (TangentSpace I x) : Real)
          * metricDerivNorm (I := I) 0 A B gRef x
          * (gRef.inner x (v + w) (v + w) + gRef.inner x v v + gRef.inner x w w) := by
  classical
  set n : Real := (Module.finrank Real (TangentSpace I x) : Real) with hn
  set D := metricDiffCovDerivAt (I := I) 0 A B gRef x with hD
  have hsymmA : A.inner x v w = A.inner x w v := A.symm x v w
  have hsymmB : B.inner x v w = B.inner x w v := B.symm x v w
  have hpol : A.inner x v w - B.inner x v w
      = ((A.inner x (v + w) (v + w) - B.inner x (v + w) (v + w))
         - (A.inner x v v - B.inner x v v)
         - (A.inner x w w - B.inner x w w)) / 2 := by
    rw [metric_add_self A x v w, metric_add_self B x v w]; rw [hsymmA, hsymmB]; ring
  have hqf : forall u : TangentSpace I x,
      |A.inner x u u - B.inner x u u|
        <= n * metricDerivNorm (I := I) 0 A B gRef x * gRef.inner x u u := fun u =>
    metricQuadFormDiff_le_metricDerivNorm (I := I) A B gRef x u
  have hvw := hqf (v + w)
  have hv := hqf v
  have hw := hqf w
  have hmn : 0 <= n := by rw [hn]; positivity
  have hmd : 0 <= metricDerivNorm (I := I) 0 A B gRef x := Real.sqrt_nonneg _
  have hgnn : forall u : TangentSpace I x, 0 <= gRef.inner x u u := by
    intro u
    by_cases hu : u = 0
    · subst hu; simp
    · exact (gRef.pos x u hu).le
  rw [hpol, abs_div, abs_of_pos (by norm_num : (0:Real) < 2)]
  rw [div_le_iff₀ (by norm_num : (0:Real) < 2)]
  set p1 := A.inner x (v + w) (v + w) - B.inner x (v + w) (v + w) with hp1
  set p2 := A.inner x v v - B.inner x v v with hp2
  set p3 := A.inner x w w - B.inner x w w with hp3
  have htri : |p1 - p2 - p3| <= |p1| + |p2| + |p3| := by
    have h1 := abs_add_le (p1 - p2) (-p3)
    have h2 := abs_add_le p1 (-p2)
    simp only [abs_neg, sub_eq_add_neg] at h1 h2 ⊢
    linarith [h1, h2]
  nlinarith [htri, hvw, hv, hw, hmn, hmd, hgnn (v + w), hgnn v, hgnn w,
    mul_nonneg (mul_nonneg hmn hmd) (hgnn v),
    mul_nonneg (mul_nonneg hmn hmd) (hgnn w),
    mul_nonneg (mul_nonneg hmn hmd) (hgnn (v + w))]

omit [I.Boundaryless] [IsManifold I 1 M] [IsManifold I 2 M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [SigmaCompactSpace M] in
theorem metricCInf_inner
    (gSeq : ℕ → SmoothRiemannianMetric I M) (gInf gRef : SmoothRiemannianMetric I M)
    (hconv : MetricCInfConvergenceOnCompacts (I := I) gSeq gInf gRef)
    (x : M) (v w : TangentSpace I x) :
    Tendsto (fun k => (gSeq k).inner x v w) atTop (nhds (gInf.inner x v w)) :=
  (hconv {x} isCompact_singleton 0).tendsto_inner isCompact_singleton (Set.mem_singleton x) v w

omit [I.Boundaryless] [IsManifold I 1 M] [IsManifold I 2 M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [SigmaCompactSpace M] in
theorem metricCInf_unique
    (gSeq : ℕ → SmoothRiemannianMetric I M)
    (A B gRefA gRefB : SmoothRiemannianMetric I M)
    (hA : MetricCInfConvergenceOnCompacts (I := I) gSeq A gRefA)
    (hB : MetricCInfConvergenceOnCompacts (I := I) gSeq B gRefB) : A = B := by
  refine metric_ext_inner A B fun x => ?_
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  exact tendsto_nhds_unique
    (metricCInf_inner (I := I) gSeq A gRefA hA x v w)
    (metricCInf_inner (I := I) gSeq B gRefB hB x v w)

omit [I.Boundaryless] [IsManifold I 1 M] [IsManifold I 2 M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [SigmaCompactSpace M] in
theorem metricInner_cauchy
    (gk : Nat -> SmoothRiemannianMetric I M) (gRef : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x)
    (hcauchy : forall eps : Real, 0 < eps -> exists k0 : Nat,
      forall m : Nat, k0 <= m -> forall l : Nat, k0 <= l ->
        metricDerivNorm (I := I) 0 (gk m) (gk l) gRef x < eps) :
    CauchySeq (fun k => (gk k).inner x v w) := by
  set n : Real := (Module.finrank Real (TangentSpace I x) : Real) with hn
  set S : Real := gRef.inner x (v + w) (v + w) + gRef.inner x v v + gRef.inner x w w with hS
  have hSnn : 0 <= S := by
    rw [hS]
    have hgnn : forall u : TangentSpace I x, 0 <= gRef.inner x u u := by
      intro u
      by_cases hu : u = 0
      · subst hu; simp
      · exact (gRef.pos x u hu).le
    have := hgnn (v + w); have := hgnn v; have := hgnn w; linarith
  have hnnn : 0 <= n := by rw [hn]; positivity
  rw [Metric.cauchySeq_iff]
  intro eps heps
  obtain ⟨k0, hk0⟩ := hcauchy (eps / (n * S + 1)) (by positivity)
  refine ⟨k0, fun m hm l hl => ?_⟩
  rw [Real.dist_eq]
  have hbound : |(gk m).inner x v w - (gk l).inner x v w|
      <= n * metricDerivNorm (I := I) 0 (gk m) (gk l) gRef x * S := by
    have h := metricInnerApply_diff_le (I := I) (gk m) (gk l) gRef x v w
    rw [← hn, ← hS] at h
    exact h
  have hmd : metricDerivNorm (I := I) 0 (gk m) (gk l) gRef x < eps / (n * S + 1) :=
    hk0 m hm l hl
  have hmdnn : 0 <= metricDerivNorm (I := I) 0 (gk m) (gk l) gRef x := Real.sqrt_nonneg _
  have hdenpos : 0 < n * S + 1 := by positivity
  have hkey : n * metricDerivNorm (I := I) 0 (gk m) (gk l) gRef x * S <
      eps := by
    have hprod : n * metricDerivNorm (I := I) 0 (gk m) (gk l) gRef x * S
        <= (n * S) * (eps / (n * S + 1)) := by
      have h1 : metricDerivNorm (I := I) 0 (gk m) (gk l) gRef x
          <= eps / (n * S + 1) := hmd.le
      nlinarith [h1, hnnn, hmdnn, hSnn, mul_nonneg hnnn hSnn]
    have hfrac : (n * S) * (eps / (n * S + 1)) < eps := by
      have hid : (n * S) * (eps / (n * S + 1)) = (n * S) * eps / (n * S + 1) := by
        rw [mul_div_assoc]
      rw [hid, div_lt_iff₀ hdenpos]
      nlinarith [heps, mul_nonneg hnnn hSnn]
    linarith
  calc |(gk m).inner x v w - (gk l).inner x v w|
      <= n * metricDerivNorm (I := I) 0 (gk m) (gk l) gRef x * S := hbound
    _ < eps := hkey

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [IsManifold I 1 M] [IsManifold I 2 M] [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
theorem metricLimit_uniq
    (gk : Nat -> SmoothRiemannianMetric I M) (A B : SmoothRiemannianMetric I M)
    (hcauchy : forall x : M, forall v w : TangentSpace I x,
      CauchySeq (fun k => (gk k).inner x v w))
    (psiA : Nat -> Nat) (hpsiA : StrictMono psiA)
    (psiB : Nat -> Nat) (hpsiB : StrictMono psiB)
    (hA : forall x : M, Filter.Tendsto (fun m => (gk (psiA m)).inner x) Filter.atTop
      (nhds (A.inner x)))
    (hB : forall x : M, Filter.Tendsto (fun m => (gk (psiB m)).inner x) Filter.atTop
      (nhds (B.inner x))) :
    A = B := by
  refine metric_ext_inner A B fun x => ?_
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  have hAvw : Filter.Tendsto (fun m => (gk (psiA m)).inner x v w) Filter.atTop
      (nhds (A.inner x v w)) := by
    have hc : Continuous fun T : TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real =>
        T v w :=
      (ContinuousLinearMap.apply Real Real w).continuous.comp
        (ContinuousLinearMap.apply Real (TangentSpace I x →L[Real] Real) v).continuous
    exact (hc.tendsto _).comp (hA x)
  have hBvw : Filter.Tendsto (fun m => (gk (psiB m)).inner x v w) Filter.atTop
      (nhds (B.inner x v w)) := by
    have hc : Continuous fun T : TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real =>
        T v w :=
      (ContinuousLinearMap.apply Real Real w).continuous.comp
        (ContinuousLinearMap.apply Real (TangentSpace I x →L[Real] Real) v).continuous
    exact (hc.tendsto _).comp (hB x)
  have hfullA : Filter.Tendsto (fun k => (gk k).inner x v w) Filter.atTop
      (nhds (A.inner x v w)) :=
    tendsto_nhds_of_cauchySeq_of_subseq (hcauchy x v w) hpsiA.tendsto_atTop hAvw
  have hfullB : Filter.Tendsto (fun k => (gk k).inner x v w) Filter.atTop
      (nhds (B.inner x v w)) :=
    tendsto_nhds_of_cauchySeq_of_subseq (hcauchy x v w) hpsiB.tendsto_atTop hBvw
  exact tendsto_nhds_unique hfullA hfullB


omit [Module.Finite ℝ E] in
theorem exists_metric_subsequence_tendsto_on_compact_of_eventual_pointwise_lower
    [Module.Finite ℝ E]
    (hne : Nonempty M)
    (K : Set M) (hK : IsCompact K) (p : Nat)
    (gRef : SmoothRiemannianMetric I M) (gSeq : Nat -> SmoothRiemannianMetric I M)
    (hbdd : forall q : Nat, forall K' : Set M, IsCompact K' -> exists C : Real,
      forall k : Nat, forall z, z ∈ K' ->
        metricCovDerivNorm (I := I) q (gSeq k) gRef z <= C)
    (hlow : ∀ x : M, ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
      ∀ v : TangentSpace I x, c * gRef.inner x v v ≤ (gSeq k).inner x v v) :
    exists phi : Nat -> Nat, StrictMono phi /\ exists gInf : SmoothRiemannianMetric I M,
      (forall x : M, Filter.Tendsto (fun m => (gSeq (phi m)).inner x) Filter.atTop
        (nhds (gInf.inner x))) /\
      forall eps : Real, 0 < eps -> exists k0 : Nat, forall k : Nat, k0 <= k ->
        forall a : Nat, a <= p -> forall x, x ∈ K ->
          metricDerivNorm (I := I) a (gSeq (phi k)) gInf gRef x < eps := by
  classical
  obtain ⟨phi0, hphi0, gInf, hconv⟩ :=
    metricPreconv_gInf_of_eventual_pointwise_lower (I := I) hne gRef gSeq hbdd hlow
  choose W C hWopen hxW hCcpt hWC hpatch using
    exists_uniform_patch (I := I) gRef gSeq hbdd phi0 gInf hconv
  obtain ⟨s, hscount, hscov⟩ :=
    (isLindelof_univ (X := M)).elim_countable_subcover W hWopen
      (fun y _ => Set.mem_iUnion.2 ⟨y, hxW y⟩)
  have hsne : s.Nonempty := by
    obtain ⟨y⟩ := hne
    obtain ⟨z, hz, -⟩ := Set.mem_iUnion₂.1 (hscov (Set.mem_univ y))
    exact ⟨z, hz⟩
  obtain ⟨e, hse⟩ := hscount.exists_eq_range hsne
  have hcovN : (Set.univ : Set M) ⊆ ⋃ n : Nat, W (e n) := fun z hz => by
    obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.1 (hscov hz)
    rw [hse] at hw
    obtain ⟨n, rfl⟩ := hw
    exact Set.mem_iUnion.2 ⟨n, hzw⟩
  obtain ⟨phid, hphid, hPphid⟩ := exists_diag_subseq
    (fun n phi => forall eps : Real, 0 < eps -> exists k0 : Nat,
      forall k : Nat, k0 <= k -> forall a : Nat, a <= p ->
        forall z, z ∈ C (e n) ->
          metricDerivNorm (I := I) a (gSeq (phi0 (phi k))) gInf gRef z < eps)
    (fun n phi hphi => by
      obtain ⟨psi, hpsi, hu⟩ := hpatch (e n) phi hphi
      refine ⟨psi, hpsi, fun eps heps => ?_⟩
      obtain ⟨k0, hk0⟩ := hu p eps heps
      refine ⟨k0, fun k hk a ha z hz => ?_⟩
      simpa only [Function.comp_apply] using hk0 k hk a ha z hz)
    (fun n phi psi hpsi hP eps heps => by
      obtain ⟨k0, hk0⟩ := hP eps heps
      exact ⟨k0, fun k hk a ha z hz =>
        hk0 (psi k) (le_trans hk (hpsi.id_le k)) a ha z hz⟩)
    (fun n phi m hP eps heps => by
      obtain ⟨k0, hk0⟩ := hP eps heps
      refine ⟨k0 + m, fun k hk a ha z hz => ?_⟩
      have hval := hk0 (k - m) (by omega) a ha z hz
      simp only [Nat.sub_add_cancel (show m <= k by omega)] at hval
      exact hval)
  refine ⟨phi0 ∘ phid, hphi0.comp hphid, gInf, ?_, fun eps heps => ?_⟩
  · intro x
    have h := (hconv x).comp hphid.tendsto_atTop
    change Tendsto (fun m => (gSeq (phi0 (phid m))).inner x) atTop (𝓝 (gInf.inner x)) at h
    exact h
  · obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun n => W (e n)) (fun n => hWopen (e n))
      (fun z hz => hcovN (Set.mem_univ z))
    have perN : forall n, n ∈ F -> exists k0 : Nat, forall k : Nat, k0 <= k ->
        forall a : Nat, a <= p -> forall z, z ∈ C (e n) ->
          metricDerivNorm (I := I) a (gSeq (phi0 (phid k))) gInf gRef z < eps :=
      fun n _ => hPphid n eps heps
    choose k0fn hk0fn using perN
    refine ⟨F.attach.sup (fun n => k0fn n.1 n.2), fun k hk a ha z hz => ?_⟩
    obtain ⟨n, hn, hzw⟩ := Set.mem_iUnion₂.1 (hF hz)
    simpa only [Function.comp_apply] using
      hk0fn n hn k (le_trans (Finset.le_sup (f := fun n => k0fn n.1 n.2)
        (Finset.mem_attach F ⟨n, hn⟩)) hk) a ha z (hWC (e n) hzw)

omit [Module.Finite ℝ E] in
theorem exists_metric_subsequence_tendsto_on_compact
    [Module.Finite ℝ E]
    (hne : Nonempty M)
    (K : Set M) (hK : IsCompact K) (p : Nat)
    (gRef : SmoothRiemannianMetric I M) (gSeq : Nat -> SmoothRiemannianMetric I M)
    (hbdd : forall q : Nat, forall K' : Set M, IsCompact K' -> exists C : Real,
      forall k : Nat, forall z, z ∈ K' ->
        metricCovDerivNorm (I := I) q (gSeq k) gRef z <= C)
    (hlow : exists c : Real, 0 < c /\ forall (k : Nat) (x : M) (v : TangentSpace I x),
      c * gRef.inner x v v <= (gSeq k).inner x v v) :
    exists phi : Nat -> Nat, StrictMono phi /\ exists gInf : SmoothRiemannianMetric I M,
      (forall x : M, Filter.Tendsto (fun m => (gSeq (phi m)).inner x) Filter.atTop
        (nhds (gInf.inner x))) /\
      forall eps : Real, 0 < eps -> exists k0 : Nat, forall k : Nat, k0 <= k ->
        forall a : Nat, a <= p -> forall x, x ∈ K ->
          metricDerivNorm (I := I) a (gSeq (phi k)) gInf gRef x < eps := by
  apply exists_metric_subsequence_tendsto_on_compact_of_eventual_pointwise_lower
    (I := I) hne K hK p gRef gSeq hbdd
  intro x
  obtain ⟨c, hc, hbound⟩ := hlow
  exact ⟨c, hc, Filter.Eventually.of_forall fun k v => hbound k x v⟩

omit [Module.Finite ℝ E] in
theorem exists_metric_subsequence_tendsto_in_derivative_norm_on_compact
    [Module.Finite ℝ E]
    (hne : Nonempty M)
    (K : Set M) (hK : IsCompact K) (p : Nat)
    (gRef : SmoothRiemannianMetric I M) (gSeq : Nat -> SmoothRiemannianMetric I M)
    (hbdd : forall q : Nat, forall K' : Set M, IsCompact K' -> exists C : Real,
      forall k : Nat, forall z, z ∈ K' ->
        metricCovDerivNorm (I := I) q (gSeq k) gRef z <= C)
    (hlow : exists c : Real, 0 < c /\ forall (k : Nat) (x : M) (v : TangentSpace I x),
      c * gRef.inner x v v <= (gSeq k).inner x v v) :
    exists phi : Nat -> Nat, StrictMono phi /\ exists gInf : SmoothRiemannianMetric I M,
      forall eps : Real, 0 < eps -> exists k0 : Nat, forall k : Nat, k0 <= k ->
        forall a : Nat, a <= p -> forall x, x ∈ K ->
          metricDerivNorm (I := I) a (gSeq (phi k)) gInf gRef x < eps := by
  classical
  obtain ⟨phi0, hphi0, gInf, hconv⟩ := metricPreconv_gInf (I := I) hne gRef gSeq hbdd hlow
  choose W C hWopen hxW hCcpt hWC hpatch using
    exists_uniform_patch (I := I) gRef gSeq hbdd phi0 gInf hconv
  obtain ⟨s, hscount, hscov⟩ :=
    (isLindelof_univ (X := M)).elim_countable_subcover W hWopen
      (fun y _ => Set.mem_iUnion.2 ⟨y, hxW y⟩)
  have hsne : s.Nonempty := by
    obtain ⟨y⟩ := hne
    obtain ⟨z, hz, -⟩ := Set.mem_iUnion₂.1 (hscov (Set.mem_univ y))
    exact ⟨z, hz⟩
  obtain ⟨e, hse⟩ := hscount.exists_eq_range hsne
  have hcovN : (Set.univ : Set M) ⊆ ⋃ n : Nat, W (e n) := fun z hz => by
    obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.1 (hscov hz)
    rw [hse] at hw
    obtain ⟨n, rfl⟩ := hw
    exact Set.mem_iUnion.2 ⟨n, hzw⟩
  obtain ⟨phid, hphid, hPphid⟩ := exists_diag_subseq
    (fun n phi => forall eps : Real, 0 < eps -> exists k0 : Nat,
      forall k : Nat, k0 <= k -> forall a : Nat, a <= p ->
        forall z, z ∈ C (e n) ->
          metricDerivNorm (I := I) a (gSeq (phi0 (phi k))) gInf gRef z < eps)
    (fun n phi hphi => by
      obtain ⟨psi, hpsi, hu⟩ := hpatch (e n) phi hphi
      refine ⟨psi, hpsi, fun eps heps => ?_⟩
      obtain ⟨k0, hk0⟩ := hu p eps heps
      refine ⟨k0, fun k hk a ha z hz => ?_⟩
      simpa only [Function.comp_apply] using hk0 k hk a ha z hz)
    (fun n phi psi hpsi hP eps heps => by
      obtain ⟨k0, hk0⟩ := hP eps heps
      exact ⟨k0, fun k hk a ha z hz =>
        hk0 (psi k) (le_trans hk (hpsi.id_le k)) a ha z hz⟩)
    (fun n phi m hP eps heps => by
      obtain ⟨k0, hk0⟩ := hP eps heps
      refine ⟨k0 + m, fun k hk a ha z hz => ?_⟩
      have hval := hk0 (k - m) (by omega) a ha z hz
      simp only [Nat.sub_add_cancel (show m <= k by omega)] at hval
      exact hval)
  refine ⟨phi0 ∘ phid, hphi0.comp hphid, gInf, fun eps heps => ?_⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun n => W (e n)) (fun n => hWopen (e n))
    (fun z hz => hcovN (Set.mem_univ z))
  have perN : forall n, n ∈ F -> exists k0 : Nat, forall k : Nat, k0 <= k ->
      forall a : Nat, a <= p -> forall z, z ∈ C (e n) ->
        metricDerivNorm (I := I) a (gSeq (phi0 (phid k))) gInf gRef z < eps :=
    fun n _ => hPphid n eps heps
  choose k0fn hk0fn using perN
  refine ⟨F.attach.sup (fun n => k0fn n.1 n.2), fun k hk a ha z hz => ?_⟩
  obtain ⟨n, hn, hzw⟩ := Set.mem_iUnion₂.1 (hF hz)
  simpa only [Function.comp_apply] using
    hk0fn n hn k (le_trans (Finset.le_sup (f := fun n => k0fn n.1 n.2)
      (Finset.mem_attach F ⟨n, hn⟩)) hk) a ha z (hWC (e n) hzw)

omit [Module.Finite ℝ E] in
theorem exists_metric_subsequence_tendsto_in_derivative_norm_at_countable_times
    [Module.Finite ℝ E]
    (hne : Nonempty M)
    (K : Set M) (hK : IsCompact K) (p : Nat)
    (gRef : SmoothRiemannianMetric I M)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M) (e : Nat -> Real)
    (hbdd : forall n : Nat, forall rho : Nat -> Nat, StrictMono rho ->
      forall q : Nat, forall K' : Set M, IsCompact K' -> exists C : Real,
        forall k : Nat, forall z, z ∈ K' ->
          metricCovDerivNorm (I := I) q (gSeq (rho k) (e n)) gRef z <= C)
    (hlow : forall n : Nat, forall rho : Nat -> Nat, StrictMono rho ->
      exists c : Real, 0 < c /\ forall (k : Nat) (x : M) (v : TangentSpace I x),
        c * gRef.inner x v v <= (gSeq (rho k) (e n)).inner x v v) :
    exists phi : Nat -> Nat, StrictMono phi /\
      exists gNet : Nat -> SmoothRiemannianMetric I M,
        forall n : Nat, forall eps : Real, 0 < eps -> exists k0 : Nat,
          forall k : Nat, k0 <= k -> forall a : Nat, a <= p -> forall x, x ∈ K ->
            metricDerivNorm (I := I) a (gSeq (phi k) (e n)) (gNet n) gRef x < eps := by
  classical
  obtain ⟨phi, hphi, hPphi⟩ := exists_diag_subseq
    (fun n rho => exists gLim : SmoothRiemannianMetric I M,
      forall eps : Real, 0 < eps -> exists k0 : Nat,
        forall k : Nat, k0 <= k -> forall a : Nat, a <= p -> forall x, x ∈ K ->
          metricDerivNorm (I := I) a (gSeq (rho k) (e n)) gLim gRef x < eps)
    (fun n rho hrho => by
      obtain ⟨psi, hpsi, gLim, hlim⟩ :=
        exists_metric_subsequence_tendsto_in_derivative_norm_on_compact
          (I := I) hne K hK p gRef (fun k => gSeq (rho k) (e n))
          (hbdd n rho hrho) (hlow n rho hrho)
      refine ⟨psi, hpsi, gLim, ?_⟩
      intro eps heps
      obtain ⟨k0, hk0⟩ := hlim eps heps
      exact ⟨k0, fun k hk a ha x hx => by
        simpa only [Function.comp_apply] using hk0 k hk a ha x hx⟩)
    (fun n rho psi hpsi hP => by
      obtain ⟨gLim, hlim⟩ := hP
      refine ⟨gLim, fun eps heps => ?_⟩
      obtain ⟨k0, hk0⟩ := hlim eps heps
      exact ⟨k0, fun k hk a ha x hx => by
        simpa only [Function.comp_apply] using
          hk0 (psi k) (le_trans hk (hpsi.id_le k)) a ha x hx⟩)
    (fun n rho m hP => by
      obtain ⟨gLim, hlim⟩ := hP
      refine ⟨gLim, fun eps heps => ?_⟩
      obtain ⟨k0, hk0⟩ := hlim eps heps
      refine ⟨k0 + m, fun k hk a ha x hx => ?_⟩
      have hval := hk0 (k - m) (by omega) a ha x hx
      simp only [Nat.sub_add_cancel (show m <= k by omega)] at hval
      exact hval)
  choose gNet hgNet using hPphi
  exact ⟨phi, hphi, gNet, hgNet⟩

omit [Module.Finite ℝ E] in
theorem exists_metric_subsequence_tendsto_on_countable_times_of_eventual_pointwise_lower
    [Module.Finite ℝ E]
    (hne : Nonempty M)
    (K : Set M) (hK : IsCompact K) (p : Nat)
    (gRef : SmoothRiemannianMetric I M)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M) (e : Nat -> Real)
    (hbdd : forall n : Nat, forall rho : Nat -> Nat, StrictMono rho ->
      forall q : Nat, forall K' : Set M, IsCompact K' -> exists C : Real,
        forall k : Nat, forall z, z ∈ K' ->
          metricCovDerivNorm (I := I) q (gSeq (rho k) (e n)) gRef z <= C)
    (hlow : ∀ n : ℕ, ∀ rho : ℕ → ℕ, StrictMono rho →
      ∀ x : M, ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
        ∀ v : TangentSpace I x, c * gRef.inner x v v ≤ (gSeq (rho k) (e n)).inner x v v) :
    exists phi : Nat -> Nat, StrictMono phi /\
      exists gNet : Nat -> SmoothRiemannianMetric I M,
        (forall n : Nat, forall x : M,
          Filter.Tendsto (fun k => (gSeq (phi k) (e n)).inner x) Filter.atTop
            (nhds ((gNet n).inner x))) /\
        forall n : Nat, forall eps : Real, 0 < eps -> exists k0 : Nat,
          forall k : Nat, k0 <= k -> forall a : Nat, a <= p -> forall x, x ∈ K ->
            metricDerivNorm (I := I) a (gSeq (phi k) (e n)) (gNet n) gRef x < eps := by
  classical
  obtain ⟨phi, hphi, hPphi⟩ := exists_diag_subseq
    (fun n rho => exists gLim : SmoothRiemannianMetric I M,
      (forall x : M, Filter.Tendsto (fun k => (gSeq (rho k) (e n)).inner x)
        Filter.atTop (nhds (gLim.inner x))) /\
      forall eps : Real, 0 < eps -> exists k0 : Nat,
        forall k : Nat, k0 <= k -> forall a : Nat, a <= p -> forall x, x ∈ K ->
          metricDerivNorm (I := I) a (gSeq (rho k) (e n)) gLim gRef x < eps)
    (fun n rho hrho => by
      obtain ⟨psi, hpsi, gLim, hinner, hlim⟩ :=
        exists_metric_subsequence_tendsto_on_compact_of_eventual_pointwise_lower
          (I := I) hne K hK p gRef (fun k => gSeq (rho k) (e n))
          (hbdd n rho hrho) (hlow n rho hrho)
      refine ⟨psi, hpsi, gLim, ?_, ?_⟩
      · intro x
        simpa only [Function.comp_apply] using hinner x
      · intro eps heps
        obtain ⟨k0, hk0⟩ := hlim eps heps
        exact ⟨k0, fun k hk a ha x hx => by
          simpa only [Function.comp_apply] using hk0 k hk a ha x hx⟩)
    (fun n rho psi hpsi hP => by
      obtain ⟨gLim, hinner, hlim⟩ := hP
      refine ⟨gLim, ?_, fun eps heps => ?_⟩
      · intro x
        have h := (hinner x).comp hpsi.tendsto_atTop
        change Tendsto (fun k => (gSeq (rho (psi k)) (e n)).inner x) atTop
          (𝓝 (gLim.inner x)) at h
        exact h
      · obtain ⟨k0, hk0⟩ := hlim eps heps
        exact ⟨k0, fun k hk a ha x hx => by
          simpa only [Function.comp_apply] using
            hk0 (psi k) (le_trans hk (hpsi.id_le k)) a ha x hx⟩)
    (fun n rho m hP => by
      obtain ⟨gLim, hinner, hlim⟩ := hP
      refine ⟨gLim, ?_, fun eps heps => ?_⟩
      · intro x
        exact (Filter.tendsto_add_atTop_iff_nat
          (f := fun k => (gSeq (rho k) (e n)).inner x) m).1 (hinner x)
      · obtain ⟨k0, hk0⟩ := hlim eps heps
        refine ⟨k0 + m, fun k hk a ha x hx => ?_⟩
        have hval := hk0 (k - m) (by omega) a ha x hx
        simp only [Nat.sub_add_cancel (show m <= k by omega)] at hval
        exact hval)
  choose gNet hgNet using hPphi
  exact ⟨phi, hphi, gNet, fun n => (hgNet n).1, fun n => (hgNet n).2⟩

omit [Module.Finite ℝ E] in
theorem exists_metric_subsequence_tendsto_on_countable_times
    [Module.Finite ℝ E]
    (hne : Nonempty M)
    (K : Set M) (hK : IsCompact K) (p : Nat)
    (gRef : SmoothRiemannianMetric I M)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M) (e : Nat -> Real)
    (hbdd : forall n : Nat, forall rho : Nat -> Nat, StrictMono rho ->
      forall q : Nat, forall K' : Set M, IsCompact K' -> exists C : Real,
        forall k : Nat, forall z, z ∈ K' ->
          metricCovDerivNorm (I := I) q (gSeq (rho k) (e n)) gRef z <= C)
    (hlow : forall n : Nat, forall rho : Nat -> Nat, StrictMono rho ->
      exists c : Real, 0 < c /\ forall (k : Nat) (x : M) (v : TangentSpace I x),
        c * gRef.inner x v v <= (gSeq (rho k) (e n)).inner x v v) :
    exists phi : Nat -> Nat, StrictMono phi /\
      exists gNet : Nat -> SmoothRiemannianMetric I M,
        (forall n : Nat, forall x : M,
          Filter.Tendsto (fun k => (gSeq (phi k) (e n)).inner x) Filter.atTop
            (nhds ((gNet n).inner x))) /\
        forall n : Nat, forall eps : Real, 0 < eps -> exists k0 : Nat,
          forall k : Nat, k0 <= k -> forall a : Nat, a <= p -> forall x, x ∈ K ->
            metricDerivNorm (I := I) a (gSeq (phi k) (e n)) (gNet n) gRef x < eps := by
  apply exists_metric_subsequence_tendsto_on_countable_times_of_eventual_pointwise_lower
    (I := I) hne K hK p gRef gSeq e hbdd
  intro n rho hrho x
  obtain ⟨c, hc, hbound⟩ := hlow n rho hrho
  exact ⟨c, hc, Filter.Eventually.of_forall fun k v => hbound k x v⟩



omit [Module.Finite ℝ E] [I.Boundaryless] [SigmaCompactSpace M]
    [IsManifold I 1 M] [IsManifold I 2 M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
theorem MetricCInfConvergenceOnCompacts.metric_deriv_norm_le
    [Module.Finite ℝ E]
    (gSeq : ℕ → SmoothRiemannianMetric I M)
    (gInf g₀ gRef : SmoothRiemannianMetric I M)
    (hconv : MetricCInfConvergenceOnCompacts (I := I) gSeq gInf gRef)
    {a : ℕ} {x : M} {δ : ℝ}
    (hbound : ∀ k, metricDerivNorm (I := I) a (gSeq k) g₀ gRef x ≤ δ) :
    metricDerivNorm (I := I) a gInf g₀ gRef x ≤ δ := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨k₀, hk₀⟩ := hconv {x} isCompact_singleton a η hη
  have hpoint : metricDerivNorm (I := I) a (gSeq k₀) gInf gRef x < η :=
    lt_of_le_of_lt
      (derivNorm_le_sup (I := I) isCompact_singleton le_rfl
        (gSeq k₀) gInf gRef (Set.mem_singleton x))
      (hk₀ k₀ le_rfl)
  have hsymm := metricDerivNorm_symm (I := I) a gInf (gSeq k₀) gRef x
  calc
    metricDerivNorm (I := I) a gInf g₀ gRef x ≤
        metricDerivNorm (I := I) a gInf (gSeq k₀) gRef x +
          metricDerivNorm (I := I) a (gSeq k₀) g₀ gRef x :=
      metricDerivNorm_triangle (I := I) a gInf (gSeq k₀) g₀ gRef x
    _ ≤ δ + η := by rw [hsymm]; linarith [hbound k₀]

omit [Module.Finite ℝ E] in
omit [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [I.Boundaryless] [IsManifold I 1 M] [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
theorem metric_subsequence_cauchy_at_time_of_dense_time_convergence
    [Module.Finite ℝ E]
    (K : Set M) (beta psiT : Real) (p : Nat)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (gNet : Nat -> SmoothRiemannianMetric I M) (gRef : SmoothRiemannianMetric I M)
    (phi : Nat -> Nat)
    (L : Real) (hL : 0 <= L)
    (hgLip : forall k : Nat, forall s, s ∈ Set.Icc beta psiT -> forall t, t ∈ Set.Icc beta psiT ->
      forall a : Nat, a <= p -> forall x, x ∈ K ->
        metricDerivNorm (I := I) a (gSeq k s) (gSeq k t) gRef x <= L * |s - t|)
    (e : Nat -> Real) (he : forall n : Nat, e n ∈ Set.Icc beta psiT)
    (hdense : forall t, t ∈ Set.Icc beta psiT -> forall delta : Real, 0 < delta ->
      exists n : Nat, |t - e n| < delta)
    (hnet : forall n : Nat, forall eps : Real, 0 < eps -> exists k0 : Nat,
      forall k : Nat, k0 <= k -> forall a : Nat, a <= p -> forall x, x ∈ K ->
        metricDerivNorm (I := I) a (gSeq (phi k) (e n)) (gNet n) gRef x < eps) :
    forall t, t ∈ Set.Icc beta psiT -> forall eps : Real, 0 < eps -> exists k0 : Nat,
      forall m : Nat, k0 <= m -> forall l : Nat, k0 <= l ->
        forall a : Nat, a <= p -> forall x, x ∈ K ->
          metricDerivNorm (I := I) a (gSeq (phi m) t) (gSeq (phi l) t) gRef x < eps := by
  intro t ht eps heps
  have hLpos : (0 : Real) < L + 1 := by linarith
  set delta : Real := eps / (4 * (L + 1)) with hdelta
  have hdelta_pos : 0 < delta := by rw [hdelta]; positivity
  obtain ⟨n, hn⟩ := hdense t ht delta hdelta_pos
  obtain ⟨k0, hk0⟩ := hnet n (eps / 4) (by positivity)
  refine ⟨k0, fun m hm l hl a ha x hxK => ?_⟩
  have h1 : metricDerivNorm (I := I) a (gSeq (phi m) t) (gSeq (phi m) (e n)) gRef x
      <= L * |t - e n| :=
    hgLip (phi m) t ht (e n) (he n) a ha x hxK
  have h2 : metricDerivNorm (I := I) a (gSeq (phi m) (e n)) (gNet n) gRef x < eps / 4 :=
    hk0 m hm a ha x hxK
  have h3 : metricDerivNorm (I := I) a (gNet n) (gSeq (phi l) (e n)) gRef x < eps / 4 := by
    rw [metricDerivNorm_symm]
    exact hk0 l hl a ha x hxK
  have h4 : metricDerivNorm (I := I) a (gSeq (phi l) (e n)) (gSeq (phi l) t) gRef x
      <= L * |t - e n| := by
    have h := hgLip (phi l) (e n) (he n) t ht a ha x hxK
    rwa [abs_sub_comm] at h
  have htri : metricDerivNorm (I := I) a (gSeq (phi m) t) (gSeq (phi l) t) gRef x <=
      metricDerivNorm (I := I) a (gSeq (phi m) t) (gSeq (phi m) (e n)) gRef x
      + (metricDerivNorm (I := I) a (gSeq (phi m) (e n)) (gNet n) gRef x
        + (metricDerivNorm (I := I) a (gNet n) (gSeq (phi l) (e n)) gRef x
          + metricDerivNorm (I := I) a (gSeq (phi l) (e n)) (gSeq (phi l) t) gRef x)) := by
    refine le_trans
      (metricDerivNorm_triangle (I := I) a (gSeq (phi m) t) (gSeq (phi m) (e n))
        (gSeq (phi l) t) gRef x) ?_
    have htri2 := metricDerivNorm_triangle (I := I) a (gSeq (phi m) (e n)) (gNet n)
      (gSeq (phi l) t) gRef x
    have htri3 := metricDerivNorm_triangle (I := I) a (gNet n) (gSeq (phi l) (e n))
      (gSeq (phi l) t) gRef x
    linarith
  have hdbound : L * |t - e n| <= L * delta :=
    mul_le_mul_of_nonneg_left hn.le hL
  have hsmall : 2 * L * delta < eps / 2 := by
    have hstep : 2 * L * delta < 2 * (L + 1) * delta := by nlinarith
    have heq : 2 * (L + 1) * delta = eps / 2 := by
      rw [hdelta]
      field_simp
      ring
    linarith
  nlinarith [htri, h1, h2, h3, h4, hdbound, hsmall]

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] [IsManifold I 1 M] [IsManifold I 2 M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [SigmaCompactSpace M] in
theorem metric_sequence_tendsto_of_cauchy_and_subsequence_tendsto
    [Module.Finite ℝ E]
    (K : Set M) (p : Nat)
    (gSeq : Nat -> SmoothRiemannianMetric I M)
    (gLim gRef : SmoothRiemannianMetric I M) (psi : Nat -> Nat) (hpsi : StrictMono psi)
    (hcauchy : forall eps : Real, 0 < eps -> exists k0 : Nat,
      forall m : Nat, k0 <= m -> forall l : Nat, k0 <= l ->
        forall a : Nat, a <= p -> forall x, x ∈ K ->
          metricDerivNorm (I := I) a (gSeq m) (gSeq l) gRef x < eps)
    (hsub : forall eps : Real, 0 < eps -> exists k0 : Nat,
      forall k : Nat, k0 <= k -> forall a : Nat, a <= p -> forall x, x ∈ K ->
        metricDerivNorm (I := I) a (gSeq (psi k)) gLim gRef x < eps) :
    forall eps : Real, 0 < eps -> exists k0 : Nat,
      forall k : Nat, k0 <= k -> forall a : Nat, a <= p -> forall x, x ∈ K ->
        metricDerivNorm (I := I) a (gSeq k) gLim gRef x < eps := by
  intro eps heps
  obtain ⟨kC, hkC⟩ := hcauchy (eps / 2) (by positivity)
  obtain ⟨kS, hkS⟩ := hsub (eps / 2) (by positivity)
  let j : Nat := max kC kS
  refine ⟨kC, fun k hk a ha x hxK => ?_⟩
  have hjC : kC <= psi j := le_trans (Nat.le_max_left kC kS) (hpsi.id_le j)
  have hjS : kS <= j := Nat.le_max_right kC kS
  have h1 : metricDerivNorm (I := I) a (gSeq k) (gSeq (psi j)) gRef x < eps / 2 :=
    hkC k hk (psi j) hjC a ha x hxK
  have h2 : metricDerivNorm (I := I) a (gSeq (psi j)) gLim gRef x < eps / 2 :=
    hkS j hjS a ha x hxK
  have htri := metricDerivNorm_triangle (I := I) a (gSeq k) (gSeq (psi j)) gLim gRef x
  linarith

omit [Module.Finite ℝ E] in
omit [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [I.Boundaryless] [IsManifold I 1 M] [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
theorem metric_limit_derivative_norm_lipschitz
    [Module.Finite ℝ E]
    (K : Set M) (beta psiT : Real) (p : Nat)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (gInf : Real -> SmoothRiemannianMetric I M) (gRef : SmoothRiemannianMetric I M)
    (phi : Nat -> Nat)
    (L : Real)
    (hgLip : forall k : Nat, forall s, s ∈ Set.Icc beta psiT -> forall t, t ∈ Set.Icc beta psiT ->
      forall a : Nat, a <= p -> forall x, x ∈ K ->
        metricDerivNorm (I := I) a (gSeq k s) (gSeq k t) gRef x <= L * |s - t|)
    (hconv : forall t, t ∈ Set.Icc beta psiT -> forall eps : Real, 0 < eps ->
      exists k0 : Nat, forall k : Nat, k0 <= k -> forall a : Nat, a <= p ->
        forall x, x ∈ K ->
          metricDerivNorm (I := I) a (gSeq (phi k) t) (gInf t) gRef x < eps) :
    forall s, s ∈ Set.Icc beta psiT -> forall t, t ∈ Set.Icc beta psiT ->
      forall a : Nat, a <= p -> forall x, x ∈ K ->
        metricDerivNorm (I := I) a (gInf s) (gInf t) gRef x <= L * |s - t| := by
  intro s hs t ht a ha x hxK
  refine le_of_forall_pos_le_add fun eps heps => ?_
  obtain ⟨kS, hkS⟩ := hconv s hs (eps / 2) (by positivity)
  obtain ⟨kT, hkT⟩ := hconv t ht (eps / 2) (by positivity)
  let k0 : Nat := max kS kT
  have hkS0 : kS <= k0 := Nat.le_max_left kS kT
  have hkT0 : kT <= k0 := Nat.le_max_right kS kT
  have h1 : metricDerivNorm (I := I) a (gInf s) (gSeq (phi k0) s) gRef x < eps / 2 := by
    rw [metricDerivNorm_symm]
    exact hkS k0 hkS0 a ha x hxK
  have h2 : metricDerivNorm (I := I) a (gSeq (phi k0) s) (gSeq (phi k0) t) gRef x
      <= L * |s - t| :=
    hgLip (phi k0) s hs t ht a ha x hxK
  have h3 : metricDerivNorm (I := I) a (gSeq (phi k0) t) (gInf t) gRef x < eps / 2 :=
    hkT k0 hkT0 a ha x hxK
  have htri : metricDerivNorm (I := I) a (gInf s) (gInf t) gRef x <=
      metricDerivNorm (I := I) a (gInf s) (gSeq (phi k0) s) gRef x
      + (metricDerivNorm (I := I) a (gSeq (phi k0) s) (gSeq (phi k0) t) gRef x
        + metricDerivNorm (I := I) a (gSeq (phi k0) t) (gInf t) gRef x) := by
    refine le_trans
      (metricDerivNorm_triangle (I := I) a (gInf s) (gSeq (phi k0) s) (gInf t) gRef x) ?_
    have htri2 := metricDerivNorm_triangle (I := I) a (gSeq (phi k0) s)
      (gSeq (phi k0) t) (gInf t) gRef x
    linarith
  linarith

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] [IsManifold I 1 M] [IsManifold I 2 M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [SigmaCompactSpace M] in
theorem exists_metric_subsequence_tendsto_uniformly_on_time_interval_of_dense_time_convergence
    [Module.Finite ℝ E]
    (K : Set M) (beta psiT : Real) (p : Nat)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (gInf : Real -> SmoothRiemannianMetric I M) (gRef : SmoothRiemannianMetric I M)
    (phi : Nat -> Nat) (hphi : StrictMono phi)
    (L : Real) (hL : 0 <= L)
    (hgLip : forall k : Nat, forall s, s ∈ Set.Icc beta psiT -> forall t, t ∈ Set.Icc beta psiT ->
      forall a : Nat, a <= p -> forall x, x ∈ K ->
        metricDerivNorm (I := I) a (gSeq k s) (gSeq k t) gRef x <= L * |s - t|)
    (hInfLip : forall s, s ∈ Set.Icc beta psiT -> forall t, t ∈ Set.Icc beta psiT ->
      forall a : Nat, a <= p -> forall x, x ∈ K ->
        metricDerivNorm (I := I) a (gInf s) (gInf t) gRef x <= L * |s - t|)
    (e : Nat -> Real) (he : forall n : Nat, e n ∈ Set.Icc beta psiT)
    (hdense : forall t, t ∈ Set.Icc beta psiT -> forall delta : Real, 0 < delta ->
      exists n : Nat, |t - e n| < delta)
    (hnet : forall n : Nat, forall eps : Real, 0 < eps -> exists k0 : Nat,
      forall k : Nat, k0 <= k -> forall a : Nat, a <= p -> forall x, x ∈ K ->
        metricDerivNorm (I := I) a (gSeq (phi k) (e n)) (gInf (e n)) gRef x < eps) :
    exists phi' : Nat -> Nat, StrictMono phi' /\
      forall eps : Real, 0 < eps -> exists k0 : Nat, forall k : Nat, k0 <= k ->
        forall t, t ∈ Set.Icc beta psiT ->
          metricDerivNormSupOn (I := I) K p (gSeq (phi' k) t) (gInf t) gRef < eps := by
  refine ⟨phi, hphi, ?_⟩
  refine windowPreconv (I := I) K beta psiT p (fun k => gSeq (phi k)) gInf gRef L hL
    (fun k => hgLip (phi k)) hInfLip (Set.range e) ?_ ?_
  · intro t ht delta hdelta
    obtain ⟨n, hn⟩ := hdense t ht delta hdelta
    exact ⟨e n, ⟨n, rfl⟩, he n, hn⟩
  · rintro tau ⟨n, rfl⟩ _ eps heps
    exact hnet n eps heps

structure MetricWindowSubsequence
    (K : Set M) (beta psiT : Real) (p : Nat)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M) : Prop where
  out :
    exists phi : Nat -> Nat, StrictMono phi /\
      exists gInf : Real -> SmoothRiemannianMetric I M,
        forall eps : Real, 0 < eps -> exists k0 : Nat, forall k : Nat, k0 <= k ->
          forall t, t ∈ Set.Icc beta psiT ->
            metricDerivNormSupOn (I := I) K p (gSeq (phi k) t) (gInf t) gRef < eps

omit [Module.Finite ℝ E] in
theorem exists_metric_subsequence_tendsto_uniformly_on_time_interval
    [Module.Finite ℝ E]
    (hne : Nonempty M)
    (K : Set M) (hK : IsCompact K) (beta psiT : Real) (p : Nat)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M)
    (e : Nat -> Real) (he : forall n : Nat, e n ∈ Set.Icc beta psiT)
    (hdense : forall t, t ∈ Set.Icc beta psiT -> forall delta : Real, 0 < delta ->
      exists n : Nat, |t - e n| < delta)
    (L : Real) (hL : 0 <= L)
    (hgLip : forall k : Nat, forall s, s ∈ Set.Icc beta psiT -> forall t, t ∈ Set.Icc beta psiT ->
      forall a : Nat, a <= p -> forall x, x ∈ K ->
        metricDerivNorm (I := I) a (gSeq k s) (gSeq k t) gRef x <= L * |s - t|)
    (hbdd : forall rho : Nat -> Nat, StrictMono rho -> forall t, t ∈ Set.Icc beta psiT ->
      forall q : Nat, forall K' : Set M, IsCompact K' -> exists C : Real,
        forall k : Nat, forall z, z ∈ K' ->
          metricCovDerivNorm (I := I) q (gSeq (rho k) t) gRef z <= C)
    (hlow : forall rho : Nat -> Nat, StrictMono rho -> forall t, t ∈ Set.Icc beta psiT ->
      exists c : Real, 0 < c /\ forall (k : Nat) (x : M) (v : TangentSpace I x),
        c * gRef.inner x v v <= (gSeq (rho k) t).inner x v v) :
    exists phi : Nat -> Nat, StrictMono phi /\
      exists gInf : Real -> SmoothRiemannianMetric I M,
        forall eps : Real, 0 < eps -> exists k0 : Nat, forall k : Nat, k0 <= k ->
          forall t, t ∈ Set.Icc beta psiT ->
            metricDerivNormSupOn (I := I) K p (gSeq (phi k) t) (gInf t) gRef < eps := by
  classical
  obtain ⟨phi, hphi, gNet, _hnetInner, hnetNorm⟩ :=
    exists_metric_subsequence_tendsto_on_countable_times (I := I) hne K hK p gRef gSeq e
      (fun n rho hrho q K' hK' => hbdd rho hrho (e n) (he n) q K' hK')
      (fun n rho hrho => hlow rho hrho (e n) (he n))
  have htime : forall t, t ∈ Set.Icc beta psiT ->
      exists psi : Nat -> Nat, StrictMono psi /\
        exists gT : SmoothRiemannianMetric I M,
          (forall x : M, Filter.Tendsto (fun m => (gSeq (phi (psi m)) t).inner x)
            Filter.atTop (nhds (gT.inner x))) /\
          forall eps : Real, 0 < eps -> exists k0 : Nat, forall k : Nat, k0 <= k ->
            forall a : Nat, a <= p -> forall x, x ∈ K ->
              metricDerivNorm (I := I) a (gSeq (phi (psi k)) t) gT gRef x < eps := by
    intro t ht
    obtain ⟨psi, hpsi, gT, hinner, hnorm⟩ :=
      exists_metric_subsequence_tendsto_on_compact
        (I := I) hne K hK p gRef (fun k => gSeq (phi k) t)
        (hbdd phi hphi t ht) (hlow phi hphi t ht)
    refine ⟨psi, hpsi, gT, ?_, ?_⟩
    · intro x
      simpa only [Function.comp_apply] using hinner x
    · intro eps heps
      obtain ⟨k0, hk0⟩ := hnorm eps heps
      exact ⟨k0, fun k hk a ha x hx => by
        simpa only [Function.comp_apply] using hk0 k hk a ha x hx⟩
  let psiAt : (t : Real) -> t ∈ Set.Icc beta psiT -> Nat -> Nat :=
    fun t ht => Classical.choose (htime t ht)
  have hpsiAt : forall t ht, StrictMono (psiAt t ht) := by
    intro t ht
    exact (Classical.choose_spec (htime t ht)).1
  let gAt : (t : Real) -> t ∈ Set.Icc beta psiT -> SmoothRiemannianMetric I M :=
    fun t ht => Classical.choose (Classical.choose_spec (htime t ht)).2
  have hgAt : forall t ht,
      (forall x : M, Filter.Tendsto (fun m => (gSeq (phi ((psiAt t ht) m)) t).inner x)
        Filter.atTop (nhds ((gAt t ht).inner x))) /\
      forall eps : Real, 0 < eps -> exists k0 : Nat, forall k : Nat, k0 <= k ->
        forall a : Nat, a <= p -> forall x, x ∈ K ->
          metricDerivNorm (I := I) a (gSeq (phi ((psiAt t ht) k)) t) (gAt t ht) gRef x < eps := by
    intro t ht
    exact Classical.choose_spec (Classical.choose_spec (htime t ht)).2
  let gInf : Real -> SmoothRiemannianMetric I M :=
    fun t => if ht : t ∈ Set.Icc beta psiT then gAt t ht else gRef
  have hfull : forall t, t ∈ Set.Icc beta psiT -> forall eps : Real, 0 < eps ->
      exists k0 : Nat, forall k : Nat, k0 <= k -> forall a : Nat, a <= p ->
        forall x, x ∈ K ->
          metricDerivNorm (I := I) a (gSeq (phi k) t) (gInf t) gRef x < eps := by
    intro t ht eps heps
    have hcauchy :=
      metric_subsequence_cauchy_at_time_of_dense_time_convergence
        (I := I) K beta psiT p gSeq gNet gRef phi L hL hgLip e he hdense hnetNorm
        t ht
    have hsub : forall eps : Real, 0 < eps -> exists k0 : Nat,
        forall k : Nat, k0 <= k -> forall a : Nat, a <= p -> forall x, x ∈ K ->
          metricDerivNorm (I := I) a ((fun k => gSeq (phi k) t) ((psiAt t ht) k))
            (gAt t ht) gRef x < eps := by
      intro eps heps
      exact (hgAt t ht).2 eps heps
    obtain ⟨k0, hk0⟩ :=
      metric_sequence_tendsto_of_cauchy_and_subsequence_tendsto
        (I := I) K p (fun k => gSeq (phi k) t) (gAt t ht) gRef
        (psiAt t ht) (hpsiAt t ht) hcauchy hsub eps heps
    refine ⟨k0, fun k hk a ha x hx => ?_⟩
    have hgInf_t : gInf t = gAt t ht := by
      dsimp [gInf]
      exact dite_eq_left ht
    rw [hgInf_t]
    exact hk0 k hk a ha x hx
  have hInfLip :
      forall s, s ∈ Set.Icc beta psiT -> forall t, t ∈ Set.Icc beta psiT ->
        forall a : Nat, a <= p -> forall x, x ∈ K ->
          metricDerivNorm (I := I) a (gInf s) (gInf t) gRef x <= L * |s - t| :=
    metric_limit_derivative_norm_lipschitz (I := I) K beta psiT p gSeq gInf gRef phi L hgLip hfull
  obtain ⟨phi', hphi', hwin⟩ :=
    exists_metric_subsequence_tendsto_uniformly_on_time_interval_of_dense_time_convergence
      (I := I) K beta psiT p gSeq gInf gRef phi hphi L hL hgLip hInfLip e he
      hdense (fun n eps heps => hfull (e n) (he n) eps heps)
  exact ⟨phi', hphi', gInf, hwin⟩

omit [Module.Finite ℝ E] in
theorem metricWindowSubsequence_of_bounds
    [Module.Finite ℝ E]
    (hne : Nonempty M)
    (K : Set M) (hK : IsCompact K) (beta psiT : Real) (p : Nat)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M)
    (e : Nat -> Real) (he : forall n : Nat, e n ∈ Set.Icc beta psiT)
    (hdense : forall t, t ∈ Set.Icc beta psiT -> forall delta : Real, 0 < delta ->
      exists n : Nat, |t - e n| < delta)
    (L : Real) (hL : 0 <= L)
    (hgLip : forall k : Nat, forall s, s ∈ Set.Icc beta psiT -> forall t, t ∈ Set.Icc beta psiT ->
      forall a : Nat, a <= p -> forall x, x ∈ K ->
        metricDerivNorm (I := I) a (gSeq k s) (gSeq k t) gRef x <= L * |s - t|)
    (hbdd : forall rho : Nat -> Nat, StrictMono rho -> forall t, t ∈ Set.Icc beta psiT ->
      forall q : Nat, forall K' : Set M, IsCompact K' -> exists C : Real,
        forall k : Nat, forall z, z ∈ K' ->
          metricCovDerivNorm (I := I) q (gSeq (rho k) t) gRef z <= C)
    (hlow : forall rho : Nat -> Nat, StrictMono rho -> forall t, t ∈ Set.Icc beta psiT ->
      exists c : Real, 0 < c /\ forall (k : Nat) (x : M) (v : TangentSpace I x),
        c * gRef.inner x v v <= (gSeq (rho k) t).inner x v v) :
    MetricWindowSubsequence (I := I) K beta psiT p gSeq gRef := by
  exact
    ⟨exists_metric_subsequence_tendsto_uniformly_on_time_interval
      (I := I) hne K hK beta psiT p gSeq gRef e he hdense L hL hgLip hbdd hlow⟩

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Convergence/Metric/Compactness.lean ======
