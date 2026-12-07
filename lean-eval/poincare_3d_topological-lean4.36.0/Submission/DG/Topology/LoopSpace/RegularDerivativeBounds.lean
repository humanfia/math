-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/LoopSpace/RegularTopology.lean, DifferentialGeometry/Topology/LoopSpace/RegularBounds.lean, DifferentialGeometry/Topology/LoopSpace/RegularDerivativeBounds.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.LoopSpace.Regular
import Submission.DG.Geometry.Metric.NeighborhoodRetraction
import Submission.DG.Analysis.Calculus.IteratedDerivative.Families
import Mathlib.Analysis.Calculus.MeanValue
import Submission.DG.Topology.LoopSpace.Lipschitz
import Submission.DG.Geometry.Metric.CurveSpeedCalculus
import Submission.DG.Geometry.Metric.CurveLength

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/LoopSpace/RegularTopology.lean ======
section










noncomputable section

open Set Function ContinuousMap Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Topology

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [Nonempty M]



theorem continuous_regularLoopTopology_change (e : M → F)
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ e) (hemb : _root_.Topology.IsEmbedding e)
    (hi : ∀ p, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) e p))
    (a : M → G) (ha : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, G) 1 a) :
    Continuous[regularLoopTopology e (he.of_le (by exact_mod_cast le_top)),
      regularLoopTopology a ha] id := by
  let he₁ := he.of_le (show (1 : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
  let : TopologicalSpace (regularLoop E M) := regularLoopTopology e he₁
  obtain ⟨r, U, hU, heU, hr, hleft⟩ :=
    DifferentialGeometry.Geometry.exists_smooth_neighborhood_retraction he hemb hi
  obtain ⟨hv, hd⟩ := (continuous_regularLoop_iff e he₁ id).mp continuous_id
  have hreal : Continuous (fun p : regularLoop E M × ℝ => e (p.1.val (p.2 : loopCircle))) :=
    hv.comp (continuous_fst.prodMk ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd))
  have har : ContDiffOn ℝ 1 (a ∘ r) U :=
    (ha.comp_contMDiffOn (hr.of_le (by exact_mod_cast le_top))).contDiffOn
  have heq (γ : regularLoop E M) (θ : loopCircle) :
      a (γ.val θ) = (a ∘ r) (e (γ.val θ)) := by rw [comp_apply, hleft]
  apply (continuous_regularLoop_iff a ha id).mpr
  constructor
  · simp only [id_eq]
    simp_rw [heq]
    exact har.continuousOn.comp_continuous hv (fun p => heU (mem_range_self _))
  · simp only [id_eq]
    simp_rw [heq]
    exact DifferentialGeometry.Analysis.continuous_deriv_family_comp hU har
      (fun γ => (regularLoop_embedded_contDiff e he₁ γ).differentiable one_ne_zero)
      hreal hd (fun p => heU (mem_range_self _))



theorem regularLoopTopology_eq [FiniteDimensional ℝ G]
    (e : M → F) (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ e)
    (hemb : _root_.Topology.IsEmbedding e)
    (hi : ∀ p, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) e p))
    (a : M → G) (ha : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, G) ∞ a)
    (hamb : _root_.Topology.IsEmbedding a)
    (hai : ∀ p, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) a p)) :
    regularLoopTopology e (he.of_le (by exact_mod_cast le_top)) =
      regularLoopTopology a (ha.of_le (by exact_mod_cast le_top)) := by
  apply le_antisymm
  · exact continuous_id_iff_le.mp
      (continuous_regularLoopTopology_change e he hemb hi a (ha.of_le (by exact_mod_cast le_top)))
  · exact continuous_id_iff_le.mp
      (continuous_regularLoopTopology_change a ha hamb hai e (he.of_le (by exact_mod_cast le_top)))

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/RegularTopology.lean ======

-- ====== begin DifferentialGeometry/Topology/LoopSpace/RegularBounds.lean ======
section




noncomputable section

open Set Function ContinuousMap Manifold Bundle DifferentialGeometry
open scoped Topology ContDiff Manifold Bundle ENNReal NNReal

namespace DifferentialGeometry.Topology

variable {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T3Space M] [Nonempty M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_regular_family_lipschitz_bound (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (e : M → F) (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ e)
    (hemb : _root_.Topology.IsEmbedding e)
    (hi : ∀ p, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) e p))
    (Γ : K → regularLoop E M)
    (hΓ : Continuous[inferInstance, regularLoopTopology e (he.of_le (by exact_mod_cast le_top))] Γ) :
    ∃ V : ℝ≥0, ∀ k θ η,
      riemannianEDistOf g ((Γ k).val θ) ((Γ k).val η) ≤ (V : ℝ≥0∞) * edist θ η := by
  let he₁ := he.of_le (show (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) by exact_mod_cast le_top)
  have hjet : Continuous (fun k => regularLoopJet e he₁ (Γ k)) := continuous_induced_rng.mp hΓ
  have hD : Continuous (fun p : K × loopCircle => regularLoopDerivative e he₁ (Γ p.1) p.2) :=
    (FreeLoop.continuous_family_iff _).mp hjet.snd
  obtain ⟨B, hB⟩ := (isCompact_range hD).isBounded.exists_norm_le
  let D : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
  have hDbound (k : K) (t : ℝ) : ‖deriv (fun s : ℝ => e ((Γ k).val (s : loopCircle))) t‖ ≤ D :=
    (hB _ (mem_range_self (k, (t : loopCircle)))).trans (le_max_left _ _)
  have hLip (k : K) : LipschitzWith D (fun t : ℝ => e ((Γ k).val (t : loopCircle))) := by
    apply lipschitzWith_of_nnnorm_deriv_le
      ((regularLoop_embedded_contDiff e he₁ (Γ k)).differentiable one_ne_zero)
    intro t
    exact_mod_cast hDbound k t
  obtain ⟨r, U, hU, heU, hr, hleft⟩ :=
    DifferentialGeometry.Geometry.exists_smooth_neighborhood_retraction he hemb hi
  obtain ⟨Cr, hCr⟩ := DifferentialGeometry.Geometry.exists_compact_source_curve_lipschitz g hU
    (hr.of_le (by exact_mod_cast le_top)) (isCompact_range he.continuous) heU
  let cg := g.toContinuousRiemannianMetric
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨cg.toRiemannianMetric⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
  refine ⟨Cr * D, fun k θ η => ?_⟩
  have hLift : LipschitzWith (Cr * D) (fun t : ℝ => (Γ k).val (t : loopCircle)) := by
    intro x y
    have h := hCr D (fun t : ℝ => e ((Γ k).val (t : loopCircle)))
      (regularLoop_embedded_contDiff e he₁ (Γ k)) (hLip k) (fun t => mem_range_self _) x y
    simpa only [hleft] using! h
  exact (loop_lipschitz_of_lift (γ := (Γ k).val) hLift).edist_le_mul θ η

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/RegularBounds.lean ======

-- ====== begin DifferentialGeometry/Topology/LoopSpace/RegularDerivativeBounds.lean ======
section




noncomputable section

open Set Function ContinuousMap Manifold Bundle DifferentialGeometry
open DifferentialGeometry.Geometry
open scoped Topology ContDiff Manifold Bundle ENNReal NNReal

namespace DifferentialGeometry.Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T3Space M] [Nonempty M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_regular_loop_lipschitz_factor (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (e : M → F) (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ e)
    (hemb : _root_.Topology.IsEmbedding e)
    (hi : ∀ p, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) e p)) :
    ∃ C : ℝ≥0, ∀ (γ : regularLoop E M) (θ η : loopCircle),
      riemannianEDistOf g (γ.val θ) (γ.val η) ≤
        ((C * ‖regularLoopDerivative e (he.of_le (by exact_mod_cast le_top)) γ‖₊ : ℝ≥0) : ℝ≥0∞) *
          edist θ η := by
  let he₁ := he.of_le (show (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) by exact_mod_cast le_top)
  obtain ⟨r, U, hU, heU, hr, hleft⟩ := exists_smooth_neighborhood_retraction he hemb hi
  obtain ⟨C, hC⟩ := exists_compact_source_curve_lipschitz g hU
    (hr.of_le (by exact_mod_cast le_top)) (isCompact_range he.continuous) heU
  let cg := g.toContinuousRiemannianMetric
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨cg.toRiemannianMetric⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
  refine ⟨C, fun γ θ η => ?_⟩
  let D := ‖regularLoopDerivative e he₁ γ‖₊
  have hLip : LipschitzWith D (fun t : ℝ => e (γ.val (t : loopCircle))) := by
    apply lipschitzWith_of_nnnorm_deriv_le ((regularLoop_embedded_contDiff e he₁ γ).differentiable one_ne_zero)
    intro t
    exact_mod_cast (regularLoopDerivative e he₁ γ).norm_coe_le_norm (t : loopCircle)
  have hlift : LipschitzWith (C * D) (fun t : ℝ => γ.val (t : loopCircle)) := by
    intro x y
    have h := hC D (fun t : ℝ => e (γ.val (t : loopCircle)))
      (regularLoop_embedded_contDiff e he₁ γ) hLip (fun _ => mem_range_self _) x y
    simpa only [hleft] using! h
  exact loop_lipschitz_of_lift hlift θ η



theorem regularLoop_riemannian_lipschitz (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : regularLoop E M) :
    ∃ L : ℝ≥0, ∀ θ η, riemannianEDistOf g (γ.val θ) (γ.val η) ≤ (L : ℝ≥0∞) * edist θ η := by
  obtain ⟨n, e, _, _, he, hemb, hi, _⟩ := exists_compact_embedding_and_retraction (E := E) (M := M)
  obtain ⟨C, hC⟩ := exists_regular_loop_lipschitz_factor g e he hemb.isEmbedding hi
  exact ⟨_, hC γ⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompactSpace M] [Nonempty M] in
theorem loop_arclength_le_of_riemannian_lipschitz
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : loopCircle → M} {L : ℝ≥0}
    (hγ : ∀ θ η, riemannianEDistOf g (γ θ) (γ η) ≤ (L : ℝ≥0∞) * edist θ η) :
    riemannianCurveLength g (fun t : ℝ => γ (t : loopCircle)) 0 1 ≤ L := by
  let cg := g.toContinuousRiemannianMetric
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨cg.toRiemannianMetric⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
  have hγ' : LipschitzWith L γ := hγ
  have hlift : LipschitzWith L (fun t : ℝ => γ (t : loopCircle)) := by
    simpa only [mul_one, Function.comp_def] using! hγ'.comp loopCircle_projection_lipschitz
  have h := riemannianCurveELength_le_of_lipschitz g hlift 0 1
  simp only [sub_zero, ENNReal.ofReal_one, mul_one] at h
  exact (ENNReal.toReal_mono ENNReal.coe_ne_top h).trans_eq (ENNReal.coe_toReal L)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/RegularDerivativeBounds.lean ======
