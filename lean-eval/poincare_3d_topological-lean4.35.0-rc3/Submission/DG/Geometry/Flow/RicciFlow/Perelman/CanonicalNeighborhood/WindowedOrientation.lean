-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalOrientation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedOrientation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BlowupConvergence
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Subsequence
import Submission.DG.Topology.Manifold.OrientationExhaustion
import Submission.DG.Topology.Manifold.SmoothOrientationCompatible
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedArmCapture
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Exhaustion

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalOrientation.lean ======
section


noncomputable section

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Topology.Manifold

universe u

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_subsequence_preserves_tangentOrientation
    {X : PointedRiemannianSeq.{u, 0, 0} I3}
    {P : PointedRiemannianManifold.{u, 0, 0} I3} {f : ℕ → ℕ}
    (F : PointedRiemannianConvergenceMaps X P f)
    (hconn : ∀ i, IsPreconnected (F.partialDiffeomorph i).source)
    (o : ∀ i, TangentOrientationSection (X.obj i).M) :
    ∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ, ∃ O : TangentOrientationSection P.M,
      ∀ i y, y ∈ ((F.compSubseq σ hσ).partialDiffeomorph i).source →
        ∃ hf : Function.Bijective
            (mfderiv I3 I3 ((F.compSubseq σ hσ).partialDiffeomorph i) y),
          PreservesTangentOrientationAt O (o ((f ∘ σ) i))
            ((F.compSubseq σ hσ).partialDiffeomorph i) y hf := by
  let U : ℕ → TopologicalSpace.Opens P.M := fun i =>
    ⟨(F.partialDiffeomorph i).source, (F.partialDiffeomorph i).open_source⟩
  have hU : Monotone U := F.source_exhausts.monotone
  have hcover : ∀ x : P.M, ∃ i, x ∈ U i := by
    intro x
    obtain ⟨i, hi⟩ := F.source_exhausts.subset {x} isCompact_singleton
    exact ⟨i, hi i le_rfl (Set.mem_singleton x)⟩
  have hmain (n : ℕ) (hn : Module.finrank ℝ ThreeSpace = n)
      (oN : ∀ i, ManifoldOrientation I3 (X.obj (f i)).M n) :
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ O : ManifoldOrientation I3 P.M n,
        ∀ i y, y ∈ (F.partialDiffeomorph (σ i)).source →
          ∃ hf : Function.Bijective (mfderiv I3 I3 (F.partialDiffeomorph (σ i)) y),
            Orientation.map (Fin n)
              (LinearEquiv.ofBijective
                (mfderiv I3 I3 (F.partialDiffeomorph (σ i)) y).toLinearMap hf)
              (O.orientation y) = (oN (σ i)).orientation (F.partialDiffeomorph (σ i) y) := by
    cases hn
    let oS := fun i => smoothOrientationOfManifoldOrientation I3 (oN i)
    obtain ⟨σ, hσ, O, hO⟩ :=
      exists_subsequence_preserves_smoothOrientation_on_monotone_open_cover I3
        U hU hcover hconn P.basepoint F.base_mem F.partialDiffeomorph
        (fun _ => Set.Subset.rfl) oS
    obtain ⟨O', hO'⟩ := exists_manifoldOrientation_eq_of_smoothOrientation I3 O
    refine ⟨σ, hσ, O', fun i y hy => ?_⟩
    rw [hO']
    exact hO i y hy
  let oN : ∀ i, ManifoldOrientation I3 (X.obj (f i)).M 3 := fun i =>
    { dimension_eq := by simp [ThreeSpace]
      orientation := (o (f i)).orientation
      locally_constant := (o (f i)).locally_constant }
  obtain ⟨σ, hσ, O, hO⟩ := hmain 3 (by simp [ThreeSpace]) oN
  exact ⟨σ, hσ, ⟨O.orientation, O.locally_constant⟩, hO⟩

theorem exists_oriented_subsequence_with_canonical_domains
    {X : PointedRiemannianSeq.{u, 0, 0} I3}
    {P : PointedRiemannianManifold.{u, 0, 0} I3} {f : ℕ → ℕ}
    (hf : StrictMono f) (F : PointedRiemannianConvergenceMaps X P f)
    (C : MetricConvergenceData F)
    (hC : ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData F k)
    (hcapture : MetricSourceCapture F)
    (hcompact : ∀ i, IsCompact (closure (F.partialDiffeomorph i).source))
    (hconn : ∀ i, IsConnected (F.partialDiffeomorph i).source)
    (hnested : ∀ i,
      closure (F.partialDiffeomorph i).source ⊆ (F.partialDiffeomorph (i + 1)).source)
    (o : ∀ i, TangentOrientationSection (X.obj i).M) :
    ∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ, ∃ O : TangentOrientationSection P.M,
      StrictMono (f ∘ σ) ∧
      (∀ k, (C.compSubseq σ hσ).domain k =
        CanonicalMetricCompactness.canonicalSourceData (F.compSubseq σ hσ) k) ∧
      MetricSourceCapture (F.compSubseq σ hσ) ∧
      (∀ i, IsCompact (closure ((F.compSubseq σ hσ).partialDiffeomorph i).source)) ∧
      (∀ i, IsConnected ((F.compSubseq σ hσ).partialDiffeomorph i).source) ∧
      (∀ i, closure ((F.compSubseq σ hσ).partialDiffeomorph i).source ⊆
        ((F.compSubseq σ hσ).partialDiffeomorph (i + 1)).source) ∧
      ∀ i y, y ∈ ((F.compSubseq σ hσ).partialDiffeomorph i).source →
        ∃ hg : Function.Bijective
            (mfderiv I3 I3 ((F.compSubseq σ hσ).partialDiffeomorph i) y),
          PreservesTangentOrientationAt O (o ((f ∘ σ) i))
            ((F.compSubseq σ hσ).partialDiffeomorph i) y hg := by
  obtain ⟨σ, hσ, O, hO⟩ :=
    exists_subsequence_preserves_tangentOrientation F (fun i => (hconn i).isPreconnected) o
  refine ⟨σ, hσ, O, hf.comp hσ, ?_, ?_, fun i => hcompact (σ i),
    fun i => hconn (σ i), ?_, hO⟩
  · intro k
    change MetricSourceData.compSubseq σ hσ k (C.domain (σ k)) = _
    rw [hC (σ k)]
    rfl
  · intro r hr
    exact hσ.tendsto_atTop.eventually (hcapture r hr)
  · intro i
    exact (hnested (σ i)).trans
      (F.source_exhausts.subset_of_le (hσ (Nat.lt_succ_self i)))

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalOrientation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedOrientation.lean ======
section


noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace ThreeSpace (M i)] [∀ i, IsManifold I3 ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

theorem WindowedModelWitness.orientable_limit_of_orientable_sources
    {D : ℕ → RealTimeInterval} {S : ∀ i, SolutionOn (I := I3) (M := M i) (D i)}
    (hS : ∀ i, IsSolutionOn (S i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i s, s ∈ Ioo (-modelDepth (delta i)) 0 →
      parabolicTime (t i) ((S i).scalar (t i) (x i)) s ∈ (D i).regular)
    (L : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval)
    (hL : IsAncientKappaSolution kappa L)
    (o : ∀ i, TangentOrientationSection (M i))
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ B : ℝ, 0 < B → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (MetricComparisonOn L.S.base.metric (W (phi i)).model.S.base.metric
          (F.map i) K (Icc (-B) 0) order eta)) :
    Nonempty (TangentOrientationSection L.M) := by
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let _ : ConnectedSpace L.M := hL.connected
  have hcomplete : MetricComplete (L.atTime 0) :=
    hL.complete 0 (by change (0 : ℝ) ≤ 0; exact le_rfl)
  let Psi : ∀ i, PartialDiffeomorph I3 I3 L.M (M (phi i)) ∞ := fun i =>
    partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding
  let X : PointedRiemannianSeq.{u, 0, 0} I3 := ⟨fun i => {
    M := M i
    basepoint := x i
    metric := rescaledMetric (S i) (t i) ((S i).scalar (t i) (x i)) (W i).scalar_pos 0 }⟩
  have hbasePsi (i : ℕ) : Psi i L.basepoint = x (phi i) := by
    change (W (phi i)).embedding (F.map i L.basepoint) = x (phi i)
    rw [show F.map i L.basepoint = (W (phi i)).model.basepoint from F.basepoint_map i]
    exact (W (phi i)).base_map
  have hsource : ∀ K : Set L.M, IsCompact K → ∀ᶠ i in atTop, K ⊆ (Psi i).source := by
    intro K hK
    exact (WindowedModelWitness.eventually_composed_comparison hS W hdelta hreg L hcomplete
      hphi F hcmp hK zero_lt_one 0 zero_lt_one).mono fun _ hi => hi.1
  let _ : PreconnectedSpace (L.atTime 0).M := inferInstanceAs (PreconnectedSpace L.M)
  obtain ⟨sigma, hsigma, G, _, _, hconn⟩ :=
    PointedRiemannianConvergenceMaps.exists_subsequence_of_eventually_contains_compacts
      (X := X) (P := L.atTime 0) (f := phi) Psi hbasePsi hsource
  obtain ⟨_, _, O, _⟩ := exists_subsequence_preserves_tangentOrientation G
    (fun i => (hconn i).isPreconnected) o
  exact ⟨O⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedOrientation.lean ======
