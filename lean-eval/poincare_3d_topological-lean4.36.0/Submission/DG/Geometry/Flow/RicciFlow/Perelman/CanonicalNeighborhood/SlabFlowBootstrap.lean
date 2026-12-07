-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SlabMetricTensorLimit.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SlabRicciTensorLimit.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SlabScalarLimit.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SlabRm04Limit.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SlabLimitMetricEquation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SlabClosedMetricEquation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SlabFlowBootstrap.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SlabRicciCoefficientLimit
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Tangent
import Submission.DG.Geometry.Metric.Family.Continuity
import Submission.DG.Geometry.Connection.ChartBridge.Metric.InverseGram
import Submission.DG.Geometry.Flow.RicciFlow.Preservation.Pinching.Evolution.Solution
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Limits.Equation
import Submission.DG.Analysis.Calculus.IteratedDerivative.SpaceJets
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Metric.ClosedRegularity
import Submission.DG.Geometry.Flow.RicciFlow.Extension.Regularity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SlabMetricTensorLimit.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open Bundle Filter Set DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology (ThreeSpace)
open DifferentialGeometry.Integral.Measure
open scoped _root_.Manifold ContDiff

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {X : FlowSequence.{u}} {depthBound : ℝ}

private def mappedMetricQuadraticField (L : StaticTerminalLimit X depthBound) (k : ℕ → ℕ)
    (V : ∀ x : L.space.M, TangentSpace I3 x) (i : ℕ) (p : ℝ × L.space.M) : ℝ :=
  ((X.term (L.subseq (k i))).S.base.metric p.1).inner
    (L.maps.partialDiffeomorph (k i) p.2)
    (mfderiv I3 I3 (L.maps.partialDiffeomorph (k i)) p.2 (V p.2))
    (mfderiv I3 I3 (L.maps.partialDiffeomorph (k i)) p.2 (V p.2))

private theorem mappedMetricQuadraticField_continuousOn
    (L : StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0)
    (k : ℕ → ℕ) (i : ℕ) {K : Set L.space.M}
    (hsource : K ⊆ (L.maps.partialDiffeomorph (k i)).source)
    (V : ∀ x : L.space.M, TangentSpace I3 x)
    (hV : ContinuousOn (fun x => (TotalSpace.mk' ThreeSpace x (V x) : TangentBundle I3 L.space.M)) K) :
    ContinuousOn (mappedMetricQuadraticField L k V i) (Set.Icc a b ×ˢ K) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let P := ↥(Set.Icc a b ×ˢ K)
  let F := L.maps.partialDiffeomorph (k i)
  have ht : Continuous (fun q : P => (q : ℝ × L.space.M).1) :=
    continuous_fst.comp continuous_subtype_val
  have hx : Continuous (fun q : P => (q : ℝ × L.space.M).2) :=
    continuous_snd.comp continuous_subtype_val
  have hb : Continuous (fun q : P => F (q : ℝ × L.space.M).2) :=
    F.contMDiffOn_toFun.continuousOn.comp_continuous hx (fun q => hsource q.2.2)
  have hv := DifferentialGeometry.PartialDiffeomorph.continuous_mfderiv_apply F (by simp)
    (fun q : P => (TotalSpace.mk' ThreeSpace (q : ℝ × L.space.M).2
      (V (q : ℝ × L.space.M).2) : TangentBundle I3 L.space.M))
    (hV.comp_continuous hx (fun q => q.2.2)) (fun q => hsource q.2.2)
  have hev := (X.term (L.subseq (k i))).isSolution.smoothMetric.metricTensor_cont.eval_continuous
    (P := P) (τ := fun q => (q : ℝ × L.space.M).1)
    (b := fun q => F (q : ℝ × L.space.M).2) ht
    (fun q => L.window_subset_carrier hle _ (hsub q.2.1)) hb
    (v := fun _ q => mfderiv I3 I3 F (q : ℝ × L.space.M).2 (V (q : ℝ × L.space.M).2))
    (fun _ => hv)
  refine hev.congr (fun q => ?_)
  exact metricTensorField_apply (I := I3)
    ((X.term (L.subseq (k i))).S.base.metric (q : ℝ × L.space.M).1)
    (F (q : ℝ × L.space.M).2)
    (fun _ => mfderiv I3 I3 F (q : ℝ × L.space.M).2 (V (q : ℝ × L.space.M).2))

private theorem slabComparison_quadraticField_uniform
    (L : StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ} (hk : StrictMono k)
    {g : ℝ → SmoothRiemannianMetric I3 L.space.M}
    (hcomp : SlabComparison L delta k g) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0)
    {K : Set L.space.M} (hK : IsCompact K)
    (V : ∀ x : L.space.M, TangentSpace I3 x)
    (hV : ContinuousOn (fun x => (TotalSpace.mk' ThreeSpace x (V x) : TangentBundle I3 L.space.M)) K) :
    TendstoUniformlyOn (mappedMetricQuadraticField L k V)
      (fun p => (g p.1).inner p.2 (V p.2) (V p.2)) atTop (Set.Icc a b ×ˢ K) := by
  obtain ⟨m, hm⟩ := L.maps.source_subset hK
  have hsrc : ∀ᶠ i in atTop, K ⊆ (L.maps.partialDiffeomorph (k i)).source := by
    filter_upwards [Filter.eventually_ge_atTop m] with i hi
    exact hm (k i) (hi.trans (StrictMono.le_apply hk))
  obtain ⟨i, ⟨hi, ⟨P⟩⟩⟩ :=
    (hsrc.and (hcomp K hK a b hab hsub 0 (1 / 2) (by norm_num))).exists
  obtain ⟨C0, hC0⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (mappedMetricQuadraticField_continuousOn L hle hsub k i hi V hV)
  let C : ℝ := 2 * (|C0| + 1)
  have hCpos : 0 < C := by dsimp only [C]; positivity
  have hC (p : ℝ × L.space.M) (hp : p ∈ Set.Icc a b ×ˢ K) :
      (g p.1).inner p.2 (V p.2) (V p.2) ≤ C := by
    have heq := P.pullback_eq p.1 p.2 hp.2 (fun _ => V p.2)
    change P.pullback p.1 p.2 (fun _ => V p.2) = mappedMetricQuadraticField L k V i p at heq
    have hlo := (P.equivalence p.1 hp.1 p.2 hp.2 (V p.2)).1
    rw [heq] at hlo
    have hupper : mappedMetricQuadraticField L k V i p ≤ C0 :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC0 p hp)
    dsimp only [C]
    nlinarith [le_abs_self C0]
  rw [Metric.tendstoUniformlyOn_iff]
  intro eta heta
  let eps : ℝ := eta / (2 * C)
  have heps : 0 < eps := by dsimp only [eps]; positivity
  have hmul : eps * (2 * C) = eta := div_mul_cancel₀ _ (by positivity)
  filter_upwards [hcomp K hK a b hab hsub 0 eps heps] with j hj
  obtain ⟨Q⟩ := hj
  intro p hp
  have heq := Q.pullback_eq p.1 p.2 hp.2 (fun _ => V p.2)
  change Q.pullback p.1 p.2 (fun _ => V p.2) = mappedMetricQuadraticField L k V j p at heq
  obtain ⟨hlo, hhi⟩ := Q.equivalence p.1 hp.1 p.2 hp.2 (V p.2)
  rw [heq] at hlo hhi
  have hbound := mul_le_mul_of_nonneg_left (hC p hp) heps.le
  rw [Real.dist_eq]
  apply abs_lt.mpr
  constructor <;> nlinarith

private theorem slabMetricTensor_polarization
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : ∀ v w, B v w = B w v) (v w : V) :
    B v w = (B (v + w) (v + w) - B v v - B w w) / 2 := by
  simp only [map_add, add_apply, hB w v]
  ring

theorem slabComparison_metricPair_continuousOn
    (L : StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ} (hk : StrictMono k)
    {g : ℝ → SmoothRiemannianMetric I3 L.space.M}
    (hcomp : SlabComparison L delta k g) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0)
    {K : Set L.space.M} (hK : IsCompact K)
    (V W : ∀ x : L.space.M, TangentSpace I3 x)
    (hV : ContMDiffOn I3 (I3.prod 𝓘(ℝ, ThreeSpace)) ∞
      (fun x => (TotalSpace.mk' ThreeSpace x (V x) : TangentBundle I3 L.space.M)) K)
    (hW : ContMDiffOn I3 (I3.prod 𝓘(ℝ, ThreeSpace)) ∞
      (fun x => (TotalSpace.mk' ThreeSpace x (W x) : TangentBundle I3 L.space.M)) K) :
    ContinuousOn (fun p : ℝ × L.space.M => (g p.1).inner p.2 (V p.2) (W p.2))
      (Set.Icc a b ×ˢ K) := by
  obtain ⟨m, hm⟩ := L.maps.source_subset hK
  have hquad (Y : ∀ x : L.space.M, TangentSpace I3 x)
      (hY : ContinuousOn
        (fun x => (TotalSpace.mk' ThreeSpace x (Y x) : TangentBundle I3 L.space.M)) K) :
      ContinuousOn (fun p : ℝ × L.space.M => (g p.1).inner p.2 (Y p.2) (Y p.2))
        (Set.Icc a b ×ˢ K) := by
    have hcont : ∀ᶠ i in atTop,
        ContinuousOn (mappedMetricQuadraticField L k Y i) (Set.Icc a b ×ˢ K) := by
      filter_upwards [Filter.eventually_ge_atTop m] with i hi
      exact mappedMetricQuadraticField_continuousOn L hle hsub k i
        (hm (k i) (hi.trans (StrictMono.le_apply hk))) Y hY
    exact (slabComparison_quadraticField_uniform L hle hk hcomp hab hsub hK Y hY).continuousOn
      hcont.frequently
  have hsum := hquad (fun x => V x + W x) (hV.add_section hW).continuousOn
  exact ((hsum.sub (hquad V hV.continuousOn)).sub (hquad W hW.continuousOn)).div_const 2 |>.congr
    (fun p _ => slabMetricTensor_polarization ((g p.1).inner p.2) ((g p.1).symm p.2)
      (V p.2) (W p.2))

theorem slabComparison_metricTensor_cont
    (L : StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ} (hk : StrictMono k)
    {g : ℝ → SmoothRiemannianMetric I3 L.space.M}
    (hcomp : SlabComparison L delta k g) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0) :
    tensor0SFamilyContinuousOnSet (I := I3) 2 (Set.Icc a b)
      (fun t x => metricTensorField (I := I3) (g t) x) := by
  let : LocallyCompactSpace L.space.M := Manifold.locallyCompact_of_finiteDimensional I3
  apply metricTensorCont_of_chartGram (I := I3) g
  intro x0 i j
  let B := (trivializationAt ThreeSpace (TangentSpace I3) x0).baseSet
  have hB : IsOpen B := (trivializationAt ThreeSpace (TangentSpace I3) x0).open_baseSet
  have hgram : ContinuousOn
      (fun p : ℝ × L.space.M => chartGramMatrix (I := I3) (g p.1) x0 p.2 i j)
      (Set.Icc a b ×ˢ B) := by
    intro p hp
    obtain ⟨K, hK, hpK, hKB⟩ := exists_compact_subset hB hp.2
    have hi := (chartBasisVec_contMDiffOn (I := I3) x0 i).mono hKB
    have hj := (chartBasisVec_contMDiffOn (I := I3) x0 j).mono hKB
    have hc := slabComparison_metricPair_continuousOn L hle hk hcomp hab hsub hK
      (chartBasisVecFiber (I := I3) x0 i) (chartBasisVecFiber (I := I3) x0 j) hi hj
    have hcGram : ContinuousOn
        (fun q : ℝ × L.space.M => chartGramMatrix (I := I3) (g q.1) x0 q.2 i j)
        (Set.Icc a b ×ˢ K) := by
      exact hc
    have hmem : Set.Icc a b ×ˢ K ∈ 𝓝[Set.Icc a b ×ˢ B] p := by
      have hn : (Set.univ ×ˢ interior K : Set (ℝ × L.space.M)) ∈ 𝓝 p :=
        prod_mem_nhds Filter.univ_mem (isOpen_interior.mem_nhds hpK)
      refine Filter.mem_of_superset (inter_mem_nhdsWithin _ hn) ?_
      rintro ⟨t, x⟩ ⟨⟨ht, _⟩, _, hx⟩
      exact ⟨ht, interior_subset hx⟩
    exact (hcGram.continuousWithinAt ⟨hp.1, interior_subset hpK⟩).mono_of_mem_nhdsWithin hmem
  let restrictTime : ↥(Set.Icc a b) × L.space.M → ℝ × L.space.M := fun q => (q.1, q.2)
  have hrestrict : Continuous restrictTime :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hrestrictOn : ContinuousOn restrictTime
      {q : ↥(Set.Icc a b) × L.space.M | q.2 ∈ B} := hrestrict.continuousOn
  have hmap : MapsTo restrictTime
      {q : ↥(Set.Icc a b) × L.space.M | q.2 ∈ B} (Set.Icc a b ×ˢ B) :=
    fun q hq => ⟨q.1.2, hq⟩
  have hfinal := hgram.comp hrestrictOn hmap
  exact hfinal

theorem IsSlabLimit.metricTensor_cont
    (L : StaticTerminalLimit X depthBound) {delta : ℝ} {hd : 0 < delta}
    (hle : delta ≤ depthBound) {g : ℝ → SmoothRiemannianMetric I3 L.space.M}
    (hlim : IsSlabLimit L delta hd g) :
    tensor0SFamilyContinuousOnSet (I := I3) 2 (Set.Icc (-delta) 0)
      (fun t x => metricTensorField (I := I3) (g t) x) := by
  obtain ⟨_, k, hk, hconv⟩ := hlim
  have hcomp : SlabComparison L delta k g := by
    intro K hK a b hab hsub order eps heps
    filter_upwards [hconv K hK a b hab hsub order eps heps] with i hi
    exact hi.2.2
  exact slabComparison_metricTensor_cont L hle hk hcomp (by linarith) Set.Subset.rfl

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SlabMetricTensorLimit.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SlabRicciTensorLimit.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open Bundle Filter Set DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology (ThreeSpace)
open DifferentialGeometry.Integral.Measure
open scoped _root_.Manifold ContDiff

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {X : FlowSequence.{u}} {depthBound : ℝ}

private def mappedRicciQuadraticField (L : StaticTerminalLimit X depthBound) (k : ℕ → ℕ)
    (V : ∀ x : L.space.M, TangentSpace I3 x) (i : ℕ) (p : ℝ × L.space.M) : ℝ :=
  mappedRicciCoefficient L k p.2 (V p.2) (V p.2) i p.1

private theorem slabRicciTensor_eval_slots
    {N : Type*} [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold I3 ∞ N]
    [T2Space N] (g : SmoothRiemannianMetric I3 N) (x : N)
    (slots : Fin 2 → TangentSpace I3 x) :
    metricRicciAt (I := I3) g x slots = ricciTensor (I := I3) g x (slots 0) (slots 1) := by
  have hv : slots = vec2 (slots 0) (slots 1) := by funext i; fin_cases i <;> rfl
  rw [hv, metricRicciAt_apply_eq_ricciTensor]
  rfl

private theorem mappedRicciQuadraticField_continuousOn
    (L : StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0)
    (k : ℕ → ℕ) (i : ℕ) {K : Set L.space.M}
    (hsource : K ⊆ (L.maps.partialDiffeomorph (k i)).source)
    (V : ∀ x : L.space.M, TangentSpace I3 x)
    (hV : ContinuousOn (fun x => (TotalSpace.mk' ThreeSpace x (V x) : TangentBundle I3 L.space.M)) K) :
    ContinuousOn (mappedRicciQuadraticField L k V i) (Set.Icc a b ×ˢ K) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let P := ↥(Set.Icc a b ×ˢ K)
  let F := L.maps.partialDiffeomorph (k i)
  have ht : Continuous (fun q : P => (q : ℝ × L.space.M).1) :=
    continuous_fst.comp continuous_subtype_val
  have hx : Continuous (fun q : P => (q : ℝ × L.space.M).2) :=
    continuous_snd.comp continuous_subtype_val
  have hb : Continuous (fun q : P => F (q : ℝ × L.space.M).2) :=
    F.contMDiffOn_toFun.continuousOn.comp_continuous hx (fun q => hsource q.2.2)
  have hv := DifferentialGeometry.PartialDiffeomorph.continuous_mfderiv_apply F (by simp)
    (fun q : P => (TotalSpace.mk' ThreeSpace (q : ℝ × L.space.M).2
      (V (q : ℝ × L.space.M).2) : TangentBundle I3 L.space.M))
    (hV.comp_continuous hx (fun q => q.2.2)) (fun q => hsource q.2.2)
  have hev := (X.term (L.subseq (k i))).isSolution.ricciCont.eval_continuous
    (P := P) (τ := fun q => (q : ℝ × L.space.M).1)
    (b := fun q => F (q : ℝ × L.space.M).2) ht
    (fun q => L.window_subset_carrier hle _ (hsub q.2.1)) hb
    (v := fun _ q => mfderiv I3 I3 F (q : ℝ × L.space.M).2 (V (q : ℝ × L.space.M).2))
    (fun _ => hv)
  refine hev.congr (fun q => ?_)
  simp only [SolutionOn.ricci]
  exact slabRicciTensor_eval_slots _ _ _

private theorem slabComparison_ricciQuadraticField_uniform
    (L : StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ} (hk : StrictMono k)
    {g : ℝ → SmoothRiemannianMetric I3 L.space.M}
    (hcomp : SlabComparison L delta k g) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0)
    {K : Set L.space.M} (hK : IsCompact K)
    (V : ∀ x : L.space.M, TangentSpace I3 x)
    (hV : ContMDiffOn I3 (I3.prod 𝓘(ℝ, ThreeSpace)) ∞
      (fun x => (TotalSpace.mk' ThreeSpace x (V x) : TangentBundle I3 L.space.M)) K) :
    TendstoUniformlyOn (mappedRicciQuadraticField L k V)
      (fun p => ricciTensor (I := I3) (g p.1) p.2 (V p.2) (V p.2))
      atTop (Set.Icc a b ×ˢ K) := by
  obtain ⟨C0, hC0⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (slabComparison_metricPair_continuousOn L hle hk hcomp hab hsub hK V V hV hV)
  let C : ℝ := |C0| + 1
  have hCpos : 0 < C := by dsimp only [C]; positivity
  have hC (p : ℝ × L.space.M) (hp : p ∈ Set.Icc a b ×ˢ K) :
      (g p.1).inner p.2 (V p.2) (V p.2) ≤ C := by
    have hc := hC0 p hp
    rw [Real.norm_eq_abs] at hc
    exact (le_abs_self _).trans (hc.trans (by dsimp only [C]; linarith [le_abs_self C0]))
  obtain ⟨n, hn⟩ := L.maps.source_subset hK
  let U := sourceOpen (L.maps.partialDiffeomorph n)
  have hKU : K ⊆ (U : Set L.space.M) := hn n le_rfl
  let K0 : Set L.space.M := closure (L.maps.partialDiffeomorph n).source
  have hK0 : IsCompact K0 := L.precompact n
  have hUK0 : (U : Set L.space.M) ⊆ K0 := subset_closure
  obtain ⟨m, hm⟩ := L.maps.source_subset hK0
  let d : ℝ := Module.finrank ℝ ThreeSpace
  let A : ℝ := d * 432 * C
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro eta heta
  let eps : ℝ := min 1 (min (1 / (2 * (d + 1))) (eta / (A + 1)))
  have heps : 0 < eps := by dsimp only [eps]; positivity
  have heps1 : eps ≤ 1 := min_le_left _ _
  have hsmall : d * eps ≤ 1 / 2 := by
    have ht : eps ≤ 1 / (2 * (d + 1)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hm := (le_div_iff₀ (by positivity : 0 < 2 * (d + 1))).mp ht
    nlinarith [heps.le]
  have hAe : A * eps < eta := by
    have ht : eps ≤ eta / (A + 1) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hm := (le_div_iff₀ (by positivity : 0 < A + 1)).mp ht
    nlinarith
  filter_upwards [hcomp K0 hK0 a b hab hsub 2 eps heps,
    Filter.eventually_ge_atTop m] with i hi hmi
  obtain ⟨P⟩ := hi
  have hU : (U : Set L.space.M) ⊆ (L.maps.partialDiffeomorph (k i)).source :=
    hUK0.trans (hm (k i) (hmi.trans (StrictMono.le_apply hk)))
  intro p hp
  have hb := P.ricciQuadratic_sub_le U hU hUK0 le_rfl heps.le heps1 hsmall hp.1
    ⟨p.2, hKU hp.2⟩ (V p.2)
  change |mappedRicciQuadraticField L k V i p -
      ricciTensor (I := I3) (g p.1) p.2 (V p.2) (V p.2)| ≤
    d * (432 * eps) * (g p.1).inner p.2 (V p.2) (V p.2) at hb
  have hscale : d * (432 * eps) * (g p.1).inner p.2 (V p.2) (V p.2) ≤ A * eps := by
    calc
      _ ≤ d * (432 * eps) * C := mul_le_mul_of_nonneg_left (hC p hp) (by positivity)
      _ = _ := by dsimp only [A]; ring
  rw [dist_comm, Real.dist_eq]
  exact hb.trans_lt (hscale.trans_lt hAe)

private theorem slabRicciTensor_polarization
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : ∀ v w, B v w = B w v) (v w : V) :
    B v w = (B (v + w) (v + w) - B v v - B w w) / 2 := by
  simp only [map_add, add_apply, hB w v]
  ring

theorem slabComparison_ricciPair_continuousOn
    (L : StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ} (hk : StrictMono k)
    {g : ℝ → SmoothRiemannianMetric I3 L.space.M}
    (hcomp : SlabComparison L delta k g) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0)
    {K : Set L.space.M} (hK : IsCompact K)
    (V W : ∀ x : L.space.M, TangentSpace I3 x)
    (hV : ContMDiffOn I3 (I3.prod 𝓘(ℝ, ThreeSpace)) ∞
      (fun x => (TotalSpace.mk' ThreeSpace x (V x) : TangentBundle I3 L.space.M)) K)
    (hW : ContMDiffOn I3 (I3.prod 𝓘(ℝ, ThreeSpace)) ∞
      (fun x => (TotalSpace.mk' ThreeSpace x (W x) : TangentBundle I3 L.space.M)) K) :
    ContinuousOn (fun p : ℝ × L.space.M => ricciTensor (I := I3) (g p.1) p.2 (V p.2) (W p.2))
      (Set.Icc a b ×ˢ K) := by
  obtain ⟨m, hm⟩ := L.maps.source_subset hK
  have hquad (Y : ∀ x : L.space.M, TangentSpace I3 x)
      (hY : ContMDiffOn I3 (I3.prod 𝓘(ℝ, ThreeSpace)) ∞
        (fun x => (TotalSpace.mk' ThreeSpace x (Y x) : TangentBundle I3 L.space.M)) K) :
      ContinuousOn (fun p : ℝ × L.space.M => ricciTensor (I := I3) (g p.1) p.2 (Y p.2) (Y p.2))
        (Set.Icc a b ×ˢ K) := by
    have hcont : ∀ᶠ i in atTop,
        ContinuousOn (mappedRicciQuadraticField L k Y i) (Set.Icc a b ×ˢ K) := by
      filter_upwards [Filter.eventually_ge_atTop m] with i hi
      exact mappedRicciQuadraticField_continuousOn L hle hsub k i
        (hm (k i) (hi.trans (StrictMono.le_apply hk))) Y hY.continuousOn
    exact (slabComparison_ricciQuadraticField_uniform L hle hk hcomp hab hsub hK Y hY).continuousOn
      hcont.frequently
  have hsum := hquad (fun x => V x + W x) (hV.add_section hW)
  exact ((hsum.sub (hquad V hV)).sub (hquad W hW)).div_const 2 |>.congr
    (fun p _ => slabRicciTensor_polarization (ricciTensor (I := I3) (g p.1) p.2)
      (ricciTensor_symm _ _) (V p.2) (W p.2))

theorem slabComparison_ricciTensor_cont
    (L : StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ} (hk : StrictMono k)
    {g : ℝ → SmoothRiemannianMetric I3 L.space.M}
    (hcomp : SlabComparison L delta k g) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0) :
    tensor0SFamilyContinuousOnSet (I := I3) 2 (Set.Icc a b)
      (fun t x => metricRicciAt (I := I3) (g t) x) := by
  let : LocallyCompactSpace L.space.M := Manifold.locallyCompact_of_finiteDimensional I3
  apply tensor0SFamilyContinuousOnSet_of_chartBasisComp
    (N := fun x0 => (trivializationAt ThreeSpace (TangentSpace I3) x0).baseSet)
    (hN := fun x0 => (Trivialization.open_baseSet _).mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt ThreeSpace (TangentSpace I3) x0))
  intro x0 idx
  let B := (trivializationAt ThreeSpace (TangentSpace I3) x0).baseSet
  have hB : IsOpen B := (trivializationAt ThreeSpace (TangentSpace I3) x0).open_baseSet
  let f : ℝ × L.space.M → ℝ := fun p => metricRicciAt (I := I3) (g p.1) p.2
    (fun q => chartBasisVecFiber (I := I3) x0 (idx q) p.2)
  have hcompOn : ContinuousOn f (Set.Icc a b ×ˢ B) := by
    intro p hp
    obtain ⟨K, hK, hpK, hKB⟩ := exists_compact_subset hB hp.2
    have hi := (chartBasisVec_contMDiffOn (I := I3) x0 (idx 0)).mono hKB
    have hj := (chartBasisVec_contMDiffOn (I := I3) x0 (idx 1)).mono hKB
    have hc := slabComparison_ricciPair_continuousOn L hle hk hcomp hab hsub hK
      (chartBasisVecFiber (I := I3) x0 (idx 0)) (chartBasisVecFiber (I := I3) x0 (idx 1)) hi hj
    have hcRic : ContinuousOn f (Set.Icc a b ×ˢ K) := by
      refine hc.congr (fun q _ => ?_)
      exact slabRicciTensor_eval_slots _ _ _
    have hmem : Set.Icc a b ×ˢ K ∈ 𝓝[Set.Icc a b ×ˢ B] p := by
      have hn : (Set.univ ×ˢ interior K : Set (ℝ × L.space.M)) ∈ 𝓝 p :=
        prod_mem_nhds Filter.univ_mem (isOpen_interior.mem_nhds hpK)
      refine Filter.mem_of_superset (inter_mem_nhdsWithin _ hn) ?_
      rintro ⟨t, x⟩ ⟨⟨ht, _⟩, _, hx⟩
      exact ⟨ht, interior_subset hx⟩
    exact (hcRic.continuousWithinAt ⟨hp.1, interior_subset hpK⟩).mono_of_mem_nhdsWithin hmem
  let restrictTime : ↥(Set.Icc a b) × L.space.M → ℝ × L.space.M := fun q => (q.1, q.2)
  have hrestrict : Continuous restrictTime :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hrestrictOn : ContinuousOn restrictTime
      {q : ↥(Set.Icc a b) × L.space.M | q.2 ∈ B} := hrestrict.continuousOn
  have hmap : MapsTo restrictTime
      {q : ↥(Set.Icc a b) × L.space.M | q.2 ∈ B} (Set.Icc a b ×ˢ B) :=
    fun q hq => ⟨q.1.2, hq⟩
  have hfinal := hcompOn.comp hrestrictOn hmap
  exact hfinal

theorem IsSlabLimit.ricciTensor_cont
    (L : StaticTerminalLimit X depthBound) {delta : ℝ} {hd : 0 < delta}
    (hle : delta ≤ depthBound) {g : ℝ → SmoothRiemannianMetric I3 L.space.M}
    (hlim : IsSlabLimit L delta hd g) :
    tensor0SFamilyContinuousOnSet (I := I3) 2 (Set.Icc (-delta) 0)
      (fun t x => metricRicciAt (I := I3) (g t) x) := by
  obtain ⟨_, k, hk, hconv⟩ := hlim
  have hcomp : SlabComparison L delta k g := by
    intro K hK a b hab hsub order eps heps
    filter_upwards [hconv K hK a b hab hsub order eps heps] with i hi
    exact hi.2.2
  exact slabComparison_ricciTensor_cont L hle hk hcomp (by linarith) Set.Subset.rfl

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SlabRicciTensorLimit.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SlabScalarLimit.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open Bundle Filter Set DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology (ThreeSpace)
open DifferentialGeometry.Integral.Measure
open scoped _root_.Manifold ContDiff BigOperators

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {X : FlowSequence.{u}} {depthBound : ℝ}

theorem slabComparison_scalar_continuousOn
    (L : StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ} (hk : StrictMono k)
    {g : ℝ → SmoothRiemannianMetric I3 L.space.M}
    (hcomp : SlabComparison L delta k g) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0) :
    ContinuousOn (fun p : ℝ × L.space.M => metricScalarAt (I := I3) (g p.1) p.2)
      (Set.Icc a b ×ˢ Set.univ) := by
  classical
  let : LocallyCompactSpace L.space.M := Manifold.locallyCompact_of_finiteDimensional I3
  intro p hp
  let B := (trivializationAt ThreeSpace (TangentSpace I3) p.2).baseSet
  have hB : IsOpen B := (trivializationAt ThreeSpace (TangentSpace I3) p.2).open_baseSet
  have hpB : p.2 ∈ B := mem_baseSet_trivializationAt ThreeSpace (TangentSpace I3) p.2
  obtain ⟨K, hK, hpK, hKB⟩ := exists_compact_subset hB hpB
  let G (q : ℝ × L.space.M) := chartGramMatrix (I := I3) (g q.1) p.2 q.2
  have hGij (i j : Fin (Module.finrank ℝ ThreeSpace)) :
      ContinuousOn (fun q => G q i j) (Set.Icc a b ×ˢ K) := by
    exact slabComparison_metricPair_continuousOn L hle hk hcomp hab hsub hK
      (chartBasisVecFiber (I := I3) p.2 i) (chartBasisVecFiber (I := I3) p.2 j)
      ((chartBasisVec_contMDiffOn (I := I3) p.2 i).mono hKB)
      ((chartBasisVec_contMDiffOn (I := I3) p.2 j).mono hKB)
  have hG : ContinuousOn G (Set.Icc a b ×ˢ K) :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => hGij i j
  have hGinv : ContinuousOn (fun q => (G q)⁻¹) (Set.Icc a b ×ˢ K) := by
    intro q hq
    have hdet : (G q).det ≠ 0 :=
      (chartGramMatrix_det_pos (I := I3) (g q.1) p.2 (hKB hq.2)).ne'
    have hRinv : ContinuousAt (Ring.inverse : ℝ → ℝ) (G q).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet
    exact Filter.Tendsto.comp (continuousAt_matrix_inv _ hRinv) (hG q hq)
  have hGinvij (i j : Fin (Module.finrank ℝ ThreeSpace)) :
      ContinuousOn (fun q => (G q)⁻¹ i j) (Set.Icc a b ×ˢ K) :=
    continuousOn_pi.mp (continuousOn_pi.mp hGinv i) j
  have hRicij (i j : Fin (Module.finrank ℝ ThreeSpace)) :
      ContinuousOn (fun q : ℝ × L.space.M => ricciTensor (I := I3) (g q.1) q.2
        (chartBasisVecFiber (I := I3) p.2 i q.2)
        (chartBasisVecFiber (I := I3) p.2 j q.2)) (Set.Icc a b ×ˢ K) :=
    slabComparison_ricciPair_continuousOn L hle hk hcomp hab hsub hK
      (chartBasisVecFiber (I := I3) p.2 i) (chartBasisVecFiber (I := I3) p.2 j)
      ((chartBasisVec_contMDiffOn (I := I3) p.2 i).mono hKB)
      ((chartBasisVec_contMDiffOn (I := I3) p.2 j).mono hKB)
  have hscalar : ContinuousOn
      (fun q : ℝ × L.space.M => metricScalarAt (I := I3) (g q.1) q.2)
      (Set.Icc a b ×ˢ K) := by
    have hsum : ContinuousOn
        (fun q : ℝ × L.space.M =>
          ∑ i : Fin (Module.finrank ℝ ThreeSpace),
            ∑ j : Fin (Module.finrank ℝ ThreeSpace),
              (G q)⁻¹ i j * ricciTensor (I := I3) (g q.1) q.2
                (chartBasisVecFiber (I := I3) p.2 i q.2)
                (chartBasisVecFiber (I := I3) p.2 j q.2)) (Set.Icc a b ×ˢ K) :=
      continuousOn_finsetSum Finset.univ fun i _ =>
        continuousOn_finsetSum Finset.univ fun j _ =>
        (hGinvij i j).mul (hRicij i j)
    refine hsum.congr (fun q hq => ?_)
    let β := chartBasisFamily (I := I3) p.2 (hKB hq.2)
    have hinv : MetricInverseInBasis (I := I3) (g q.1) q.2 β
        (fun i j => (G q)⁻¹ i j) := by
      simpa only [G, β, chartInvGramMatrix] using
        DifferentialGeometry.Geometry.Connection.chartInvGram_inverse
          (I := I3) (g q.1) p.2 (hKB hq.2)
    rw [metricScalarAt_def, metricTracePair0SAt_eq_sum_basis (I := I3) (g q.1)
      β (fun i j => (G q)⁻¹ i j) hinv]
    simp only [metricRicciAt_apply_eq_ricciTensor, β, chartBasisFamily_apply]
  have hmem : Set.Icc a b ×ˢ K ∈ 𝓝[Set.Icc a b ×ˢ Set.univ] p := by
    have hn : (Set.univ ×ˢ interior K : Set (ℝ × L.space.M)) ∈ 𝓝 p :=
      prod_mem_nhds Filter.univ_mem (isOpen_interior.mem_nhds hpK)
    refine Filter.mem_of_superset (inter_mem_nhdsWithin _ hn) ?_
    rintro ⟨t, x⟩ ⟨⟨ht, _⟩, _, hx⟩
    exact ⟨ht, interior_subset hx⟩
  exact (hscalar.continuousWithinAt ⟨hp.1, interior_subset hpK⟩).mono_of_mem_nhdsWithin hmem

theorem IsSlabLimit.scalar_continuousOn
    (L : StaticTerminalLimit X depthBound) {delta : ℝ} {hd : 0 < delta}
    (hle : delta ≤ depthBound) {g : ℝ → SmoothRiemannianMetric I3 L.space.M}
    (hlim : IsSlabLimit L delta hd g) :
    ContinuousOn (fun p : ℝ × L.space.M => metricScalarAt (I := I3) (g p.1) p.2)
      (Set.Icc (-delta) 0 ×ˢ Set.univ) := by
  obtain ⟨_, k, hk, hconv⟩ := hlim
  have hcomp : SlabComparison L delta k g := by
    intro K hK a b hab hsub order eps heps
    filter_upwards [hconv K hK a b hab hsub order eps heps] with i hi
    exact hi.2.2
  exact slabComparison_scalar_continuousOn L hle hk hcomp (by linarith) Set.Subset.rfl

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SlabScalarLimit.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SlabRm04Limit.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open Bundle Filter Set DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology (ThreeSpace)
open DifferentialGeometry.Integral.Measure
open scoped _root_.Manifold ContDiff

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {X : FlowSequence.{u}} {depthBound : ℝ}

private theorem slabRm04_formula
    (L : StaticTerminalLimit X depthBound)
    (g : ℝ → SmoothRiemannianMetric I3 L.space.M) (t : ℝ) (x : L.space.M)
    (V W Y Z : TangentSpace I3 x) :
    metricRm04At (I := I3) (g t) x (vec4 V W Y Z) =
      -ricciTensor (I := I3) (g t) x V Y * (g t).inner x W Z
        + ricciTensor (I := I3) (g t) x W Y * (g t).inner x V Z
        + ricciTensor (I := I3) (g t) x V Z * (g t).inner x W Y
        - ricciTensor (I := I3) (g t) x W Z * (g t).inner x V Y
        + (metricScalarAt (I := I3) (g t) x / 2) *
          ((g t).inner x V Y * (g t).inner x W Z -
            (g t).inner x W Y * (g t).inner x V Z) := by
  classical
  have hdim : Module.finrank ℝ (TangentSpace I3 x) = 3 := by
    change Module.finrank ℝ ThreeSpace = 3
    simp [ThreeSpace]
  have hb := exists_orthonormal_basis (I := I3) (g t) x
  rw [hdim] at hb
  obtain ⟨basis, hON⟩ := hb
  have horth : OrthonormalBasisAt (I := I3) (g t) x basis := hON
  have hdata := riemann_from_ricci_trace (I := I3)
    (flowOn (X.interval 0) g) (t := t) horth
  have h := rm04_kn_gform hdata V W Y Z
  dsimp only [flowOn, SolutionOn.ricciAt, SolutionFamily.ricciAt,
    SolutionOn.scalar, SolutionFamily.scalar, SolutionFamily.rm04] at h
  simp only [neg_apply, metricRm04_apply, metricRicciAt_apply_eq_ricciTensor] at h
  linear_combination h

private theorem slabRm04_slots
    (L : StaticTerminalLimit X depthBound)
    (g : ℝ → SmoothRiemannianMetric I3 L.space.M) (t : ℝ) (x : L.space.M)
    (v : Fin 4 → TangentSpace I3 x) :
    metricRm04At (I := I3) (g t) x v =
      metricRm04At (I := I3) (g t) x (vec4 (v 0) (v 1) (v 2) (v 3)) := by
  congr 1
  funext i
  fin_cases i <;> rfl

theorem slabComparison_rm04Tensor_cont
    (L : StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ} (hk : StrictMono k)
    {g : ℝ → SmoothRiemannianMetric I3 L.space.M}
    (hcomp : SlabComparison L delta k g) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0) :
    tensor0SFamilyContinuousOnSet (I := I3) 4 (Set.Icc a b)
      (fun t x => metricRm04At (I := I3) (g t) x) := by
  let : LocallyCompactSpace L.space.M := Manifold.locallyCompact_of_finiteDimensional I3
  apply tensor0SFamilyContinuousOnSet_of_chartBasisComp
    (N := fun x0 => (trivializationAt ThreeSpace (TangentSpace I3) x0).baseSet)
    (hN := fun x0 => (Trivialization.open_baseSet _).mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt ThreeSpace (TangentSpace I3) x0))
  intro x0 idx
  let B := (trivializationAt ThreeSpace (TangentSpace I3) x0).baseSet
  have hB : IsOpen B := (trivializationAt ThreeSpace (TangentSpace I3) x0).open_baseSet
  let f : ℝ × L.space.M → ℝ := fun p => metricRm04At (I := I3) (g p.1) p.2
    (fun q => chartBasisVecFiber (I := I3) x0 (idx q) p.2)
  have hcompOn : ContinuousOn f (Set.Icc a b ×ˢ B) := by
    intro p hp
    obtain ⟨K, hK, hpK, hKB⟩ := exists_compact_subset hB hp.2
    let V (i : Fin 4) := chartBasisVecFiber (I := I3) x0 (idx i)
    have hV (i : Fin 4) := (chartBasisVec_contMDiffOn (I := I3) x0 (idx i)).mono hKB
    have hm (i j : Fin 4) :=
      slabComparison_metricPair_continuousOn L hle hk hcomp hab hsub hK (V i) (V j) (hV i) (hV j)
    have hr (i j : Fin 4) :=
      slabComparison_ricciPair_continuousOn L hle hk hcomp hab hsub hK (V i) (V j) (hV i) (hV j)
    have hs : ContinuousOn
        (fun q : ℝ × L.space.M => metricScalarAt (I := I3) (g q.1) q.2)
        (Set.Icc a b ×ˢ K) :=
      (slabComparison_scalar_continuousOn L hle hk hcomp hab hsub).mono
        (Set.prod_mono Set.Subset.rfl (Set.subset_univ K))
    have hc := (((((hr 0 2).neg.mul (hm 1 3)).add ((hr 1 2).mul (hm 0 3))).add
      ((hr 0 3).mul (hm 1 2))).sub ((hr 1 3).mul (hm 0 2))).add
      ((hs.div_const 2).mul (((hm 0 2).mul (hm 1 3)).sub ((hm 1 2).mul (hm 0 3))))
    have hcRm : ContinuousOn f (Set.Icc a b ×ˢ K) := by
      refine hc.congr (fun q _ => ?_)
      exact (slabRm04_slots L g q.1 q.2 _).trans
        (slabRm04_formula L g q.1 q.2 (V 0 q.2) (V 1 q.2) (V 2 q.2) (V 3 q.2))
    have hmem : Set.Icc a b ×ˢ K ∈ 𝓝[Set.Icc a b ×ˢ B] p := by
      have hn : (Set.univ ×ˢ interior K : Set (ℝ × L.space.M)) ∈ 𝓝 p :=
        prod_mem_nhds Filter.univ_mem (isOpen_interior.mem_nhds hpK)
      refine Filter.mem_of_superset (inter_mem_nhdsWithin _ hn) ?_
      rintro ⟨t, x⟩ ⟨⟨ht, _⟩, _, hx⟩
      exact ⟨ht, interior_subset hx⟩
    exact (hcRm.continuousWithinAt ⟨hp.1, interior_subset hpK⟩).mono_of_mem_nhdsWithin hmem
  let restrictTime : ↥(Set.Icc a b) × L.space.M → ℝ × L.space.M := fun q => (q.1, q.2)
  have hrestrict : Continuous restrictTime :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hrestrictOn : ContinuousOn restrictTime
      {q : ↥(Set.Icc a b) × L.space.M | q.2 ∈ B} := hrestrict.continuousOn
  have hmap : MapsTo restrictTime
      {q : ↥(Set.Icc a b) × L.space.M | q.2 ∈ B} (Set.Icc a b ×ˢ B) :=
    fun q hq => ⟨q.1.2, hq⟩
  have hfinal := hcompOn.comp hrestrictOn hmap
  exact hfinal

theorem IsSlabLimit.rm04Tensor_cont
    (L : StaticTerminalLimit X depthBound) {delta : ℝ} {hd : 0 < delta}
    (hle : delta ≤ depthBound) {g : ℝ → SmoothRiemannianMetric I3 L.space.M}
    (hlim : IsSlabLimit L delta hd g) :
    tensor0SFamilyContinuousOnSet (I := I3) 4 (Set.Icc (-delta) 0)
      (fun t x => metricRm04At (I := I3) (g t) x) := by
  obtain ⟨_, k, hk, hconv⟩ := hlim
  have hcomp : SlabComparison L delta k g := by
    intro K hK a b hab hsub order eps heps
    filter_upwards [hconv K hK a b hab hsub order eps heps] with i hi
    exact hi.2.2
  exact slabComparison_rm04Tensor_cont L hle hk hcomp (by linarith) Set.Subset.rfl

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SlabRm04Limit.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SlabLimitMetricEquation.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open Bundle Filter Set DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {X : FlowSequence.{u}} {depthBound : ℝ}

theorem slabComparison_metric_hasDerivAt
    (L : StaticTerminalLimit X depthBound) {delta : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ} (hk : StrictMono k)
    {g : ℝ → SmoothRiemannianMetric I3 L.space.M}
    (hcomp : SlabComparison L delta k g)
    {t : ℝ} (ht : t ∈ Set.Ioo (-delta) 0)
    (x : L.space.M) (v w : TangentSpace I3 x) :
    HasDerivAt (fun s => (g s).inner x v w)
      (-2 * ricciTensor (I := I3) (g t) x v w) t := by
  let a : ℝ := (-delta + t) / 2
  let b : ℝ := t / 2
  have hat : a < t := by dsimp only [a]; linarith [ht.1]
  have htb : t < b := by dsimp only [b]; linarith [ht.2]
  have hleft : -delta < a := by dsimp only [a]; linarith [ht.1]
  have hright : b < 0 := by dsimp only [b]; linarith [ht.2]
  have hab : a ≤ b := (hat.trans htb).le
  have hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0 := by
    intro s hs
    exact ⟨hleft.le.trans hs.1, hs.2.trans hright.le⟩
  have hregular (i : ℕ) : Set.Icc a b ⊆ (X.interval i).regular := by
    intro s hs
    exact L.open_window_subset_regular hle i
      ⟨hleft.trans_le hs.1, hs.2.trans_lt hright⟩
  let f : ℕ → ℝ → ℝ := fun i s =>
    ((X.term (L.subseq (k i))).S.base.metric s).inner
      (L.maps.partialDiffeomorph (k i) x)
      (mfderiv I3 I3 (L.maps.partialDiffeomorph (k i)) x v)
      (mfderiv I3 I3 (L.maps.partialDiffeomorph (k i)) x w)
  have hderiv : ∃ i0 : ℕ, ∀ i : ℕ, i0 ≤ i → ∀ s ∈ Set.Icc a b,
      HasDerivWithinAt (f i) (-2 * mappedRicciCoefficient L k x v w i s)
        (Set.Icc a b) s := by
    refine ⟨0, fun i _ s hs => ?_⟩
    have hd := metricDerivAt (I := I3)
      (X.term (L.subseq (k i))).S (X.term (L.subseq (k i))).isSolution
      ⟨s, hregular (L.subseq (k i)) hs⟩
      (L.maps.partialDiffeomorph (k i) x)
      (mfderiv I3 I3 (L.maps.partialDiffeomorph (k i)) x v)
      (mfderiv I3 I3 (L.maps.partialDiffeomorph (k i)) x w)
    have hr := metricRicciAt_apply_eq_ricciTensor (I := I3)
      ((X.term (L.subseq (k i))).S.base.metric s)
      (L.maps.partialDiffeomorph (k i) x)
      (mfderiv I3 I3 (L.maps.partialDiffeomorph (k i)) x v)
      (mfderiv I3 I3 (L.maps.partialDiffeomorph (k i)) x w)
    dsimp only [SolutionOn.ricciAt, SolutionFamily.ricciAt] at hd
    erw [hr] at hd
    exact hd.hasDerivWithinAt
  have hvalue : ∀ s ∈ Set.Icc a b,
      Tendsto (fun i => f i s) atTop (𝓝 ((g s).inner x v w)) := by
    intro s hs
    exact slabComparison_metricCoeff_tendsto L hle hcomp hab hsub x v w hs
  have hric := Metric.tendstoUniformlyOn_iff.mp
    (slabComparison_ricciCoeff_tendstoUniformlyOn L hle hk hcomp hab hsub x v w)
  have hunif : ∀ eps : ℝ, 0 < eps → ∃ i0 : ℕ, ∀ i : ℕ, i0 ≤ i →
      ∀ s ∈ Set.Icc a b,
        |-2 * mappedRicciCoefficient L k x v w i s -
          (-2 * ricciTensor (I := I3) (g s) x v w)| < eps := by
    intro eps heps
    obtain ⟨i0, hi0⟩ := Filter.eventually_atTop.mp (hric (eps / 2) (by positivity))
    refine ⟨i0, fun i hi s hs => ?_⟩
    have hbound := hi0 i hi s hs
    rw [dist_comm, Real.dist_eq] at hbound
    have hfactor : -2 * mappedRicciCoefficient L k x v w i s -
        (-2 * ricciTensor (I := I3) (g s) x v w) =
        -2 * (mappedRicciCoefficient L k x v w i s -
          ricciTensor (I := I3) (g s) x v w) := by ring
    rw [hfactor, abs_mul]
    norm_num only [abs_of_neg (by norm_num : (-2 : ℝ) < 0), neg_neg]
    linarith
  have hlimit := hasDeriv_lim_tail (convex_Icc a b) ⟨hat.le, htb.le⟩
    f (fun i s => -2 * mappedRicciCoefficient L k x v w i s)
    (fun s => (g s).inner x v w)
    (fun s => -2 * ricciTensor (I := I3) (g s) x v w) hderiv hvalue hunif
  exact hlimit.hasDerivAt (Icc_mem_nhds hat htb)

theorem IsSlabLimit.metric_hasDerivAt
    (L : StaticTerminalLimit X depthBound) {delta : ℝ} {hd : 0 < delta}
    (hle : delta ≤ depthBound) {g : ℝ → SmoothRiemannianMetric I3 L.space.M}
    (hlim : IsSlabLimit L delta hd g)
    {t : ℝ} (ht : t ∈ Set.Ioo (-delta) 0)
    (x : L.space.M) (v w : TangentSpace I3 x) :
    HasDerivAt (fun s => (g s).inner x v w)
      (-2 * ricciTensor (I := I3) (g t) x v w) t := by
  obtain ⟨_, k, hk, hconv⟩ := hlim
  have hcomp : SlabComparison L delta k g := by
    intro K hK a b hab hsub order eps heps
    filter_upwards [hconv K hK a b hab hsub order eps heps] with i hi
    exact hi.2.2
  exact slabComparison_metric_hasDerivAt L hle hk hcomp ht x v w

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SlabLimitMetricEquation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SlabClosedMetricEquation.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open Bundle Filter Set DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {X : FlowSequence.{u}} {depthBound : ℝ}

private theorem slabClosed_ricciCoeff_continuousOn
    (L : StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ} (hk : StrictMono k)
    {g : ℝ → SmoothRiemannianMetric I3 L.space.M}
    (hcomp : SlabComparison L delta k g) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0)
    (x : L.space.M) (v w : TangentSpace I3 x) :
    ContinuousOn (fun t => ricciTensor (I := I3) (g t) x v w) (Set.Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hev := (slabComparison_ricciTensor_cont L hle hk hcomp hab hsub).eval_continuous
    (P := ↥(Set.Icc a b)) (τ := fun q => (q : ℝ)) (b := fun _ => x)
    continuous_subtype_val (fun q => q.2) continuous_const
    (v := fun j _ => vec2 v w j) (fun _ => continuous_const)
  refine hev.congr (fun q => ?_)
  exact metricRicciAt_apply_eq_ricciTensor (I := I3) (g (q : ℝ)) x v w

theorem slabComparison_metric_hasDerivWithinAt
    (L : StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ} (hk : StrictMono k)
    {g : ℝ → SmoothRiemannianMetric I3 L.space.M}
    (hcomp : SlabComparison L delta k g) (hab : a < b)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0)
    {t : ℝ} (ht : t ∈ Set.Icc a b)
    (x : L.space.M) (v w : TangentSpace I3 x) :
    HasDerivWithinAt (fun s => (g s).inner x v w)
      (-2 * ricciTensor (I := I3) (g t) x v w) (Set.Icc a b) t := by
  have hf := slabComparison_metricCoeff_continuousOn L hle hcomp hab.le hsub x v w
  have hRic := slabClosed_ricciCoeff_continuousOn L hle hk hcomp hab.le hsub x v w
  apply Analysis.hasDerivIcc_of_int hab hf (continuousOn_const.mul hRic) _ ht
  intro s hs
  have ha := (hsub (Set.left_mem_Icc.mpr hab.le)).1
  have hb := (hsub (Set.right_mem_Icc.mpr hab.le)).2
  exact slabComparison_metric_hasDerivAt L hle hk hcomp
    ⟨ha.trans_lt hs.1, hs.2.trans_le hb⟩ x v w

theorem IsSlabLimit.metric_hasDerivWithinAt
    (L : StaticTerminalLimit X depthBound) {delta : ℝ} {hd : 0 < delta}
    (hle : delta ≤ depthBound) {g : ℝ → SmoothRiemannianMetric I3 L.space.M}
    (hlim : IsSlabLimit L delta hd g)
    {t : ℝ} (ht : t ∈ Set.Icc (-delta) 0)
    (x : L.space.M) (v w : TangentSpace I3 x) :
    HasDerivWithinAt (fun s => (g s).inner x v w)
      (-2 * ricciTensor (I := I3) (g t) x v w) (Set.Icc (-delta) 0) t := by
  obtain ⟨_, k, hk, hconv⟩ := hlim
  have hcomp : SlabComparison L delta k g := by
    intro K hK a b hab hsub order eps heps
    filter_upwards [hconv K hK a b hab hsub order eps heps] with i hi
    exact hi.2.2
  exact slabComparison_metric_hasDerivWithinAt L hle hk hcomp
    (by linarith) Set.Subset.rfl ht x v w

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SlabClosedMetricEquation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SlabFlowBootstrap.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Analysis DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates

section ChartReconstruction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local instance slabFlowBootstrapC1 : IsManifold I 1 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
local instance slabFlowBootstrapC2 : IsManifold I 2 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] in
private theorem slabGram_model_to_manifold
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (p : M)
    (i j : Fin (Module.finrank ℝ E))
    (hmodel : ContDiffOn ℝ ∞
      (fun q : ℝ × E => chartGramOnE (I := I) (g q.1) p i j q.2)
      (J ×ˢ (extChartAt I p).target)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M => chartGramMatrix (I := I) (g q.1) p q.2 i j)
      (J ×ˢ (trivializationAt E (TangentSpace I) p).baseSet) := by
  let U := J ×ˢ (trivializationAt E (TangentSpace I) p).baseSet
  have hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞
      (fun q : ℝ × M => (q.1, extChartAt I p q.2)) U := by
    refine ContMDiffOn.prodMk_space contMDiffOn_fst ?_
    refine (contMDiffOn_extChartAt (I := I) (n := ∞) (x := p)).comp
      contMDiffOn_snd ?_
    rintro ⟨t, x⟩ ⟨_, hx⟩
    apply Set.mem_preimage.mpr
    simpa only [trivializationAt_baseSet_eq_chartAt_source] using hx
  have hmaps : MapsTo (fun q : ℝ × M => (q.1, extChartAt I p q.2)) U
      (J ×ˢ (extChartAt I p).target) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    have hxsrc : x ∈ (extChartAt I p).source := by
      rw [extChartAt_source_eq_chartAt_source (I := I)]
      simpa only [trivializationAt_baseSet_eq_chartAt_source] using hx
    exact ⟨ht, (extChartAt I p).map_source hxsrc⟩
  have hcomp := hmodel.contMDiffOn.comp hf hmaps
  refine hcomp.congr ?_
  rintro ⟨t, x⟩ ⟨_, hx⟩
  have hxsrc : x ∈ (extChartAt I p).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]
    simpa only [trivializationAt_baseSet_eq_chartAt_source] using hx
  change chartGramMatrix (I := I) (g t) p x i j =
    chartGramMatrix (I := I) (g t) p ((extChartAt I p).symm (extChartAt I p x)) i j
  rw [(extChartAt I p).left_inv hxsrc]

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] in
private theorem slabMetricCLM_Ioo
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) q.2
        ((g q.1).inner q.2))
      (Set.Ioo a b ×ˢ Set.univ) := by
  set gsh : ℝ → SmoothRiemannianMetric I M := fun s => g (s + a) with hgsh
  have haddC : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × M => (p.1 + a, p.2)) :=
    (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd
  have hsubC : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × M => (p.1 - a, p.2)) :=
    (contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd
  have hgram_sh : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (gsh p.1) x₀ p.2 i j)
        (Set.Ioo (0 : ℝ) (b - a) ×ˢ
          (trivializationAt E (TangentSpace I) x₀).baseSet) := by
    intro x₀ i j
    have hmaps : Set.MapsTo (fun p : ℝ × M => (p.1 + a, p.2))
        (Set.Ioo (0 : ℝ) (b - a) ×ˢ
          (trivializationAt E (TangentSpace I) x₀).baseSet)
        (Set.Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
      rintro ⟨s, m⟩ ⟨hs, hm⟩
      exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hm⟩
    exact (hgram x₀ i j).comp haddC.contMDiffOn hmaps
  have hsh := metricCLMSection_jointContMDiffOn_of_chartGram
    (I := I) gsh (b - a) hgram_sh
  have hmaps2 : Set.MapsTo (fun p : ℝ × M => (p.1 - a, p.2))
      (Set.Ioo a b ×ˢ (Set.univ : Set M))
      (Set.Ioo (0 : ℝ) (b - a) ×ˢ (Set.univ : Set M)) := by
    rintro ⟨t, m⟩ ⟨ht, _⟩
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, Set.mem_univ _⟩
  have hcomp := hsh.comp hsubC.contMDiffOn hmaps2
  refine hcomp.congr ?_
  rintro ⟨t, m⟩ _
  simp only [Function.comp_apply, hgsh, sub_add_cancel]

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] in
private theorem slabMetricFrame_Ioo
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    {Idx : Type*}
    (frame : Idx → (x : M) → TangentSpace I x) {u : Set M}
    (hframe : IsLocalFrameOn I E (∞ : WithTop ℕ∞) frame u) (i j : Idx) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (g p.1).inner p.2 (frame i p.2) (frame j p.2))
      (Set.Ioo a b ×ˢ u) := by
  have hψ : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) q.2
        ((g q.1).inner q.2))
      (Set.Ioo a b ×ˢ u) :=
    (slabMetricCLM_Ioo (I := I) g a b hgram).mono
      (fun q hq => ⟨hq.1, Set.mem_univ _⟩)
  have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => TotalSpace.mk' E p.2 (frame i p.2))
      (Set.Ioo a b ×ˢ u) :=
    (hframe.contMDiffOn i).comp contMDiffOn_snd (fun p hp => hp.2)
  have hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => TotalSpace.mk' E p.2 (frame j p.2))
      (Set.Ioo a b ×ˢ u) :=
    (hframe.contMDiffOn j).comp contMDiffOn_snd (fun p hp => hp.2)
  have happ := ContMDiffOn.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := TangentSpace I (M := M)) (E₂ := TangentSpace I (M := M))
    (E₃ := Bundle.Trivial M ℝ)
    (b := fun p : ℝ × M => p.2) (s := Set.Ioo a b ×ˢ u)
    (ψ := fun p : ℝ × M => (g p.1).inner p.2)
    (v := fun p : ℝ × M => frame i p.2)
    (w := fun p : ℝ × M => frame j p.2) hψ hv hw
  intro p hp
  have hpx := happ p hp
  rw [Bundle.contMDiffWithinAt_totalSpace] at hpx
  exact hpx.2

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] in
private theorem slabMetricFamilySmooth_of_gram
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a ≤ b)
    (hgram : ∀ (p : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun q : ℝ × M => chartGramMatrix (I := I) (g q.1) p q.2 i j)
        (Icc a b ×ˢ (trivializationAt E (TangentSpace I) p).baseSet))
    (hcoeff : ∀ (x : M) (v w : TangentSpace I x),
      ContinuousOn (fun t => (g t).inner x v w) (Icc a b))
    (htensor : tensor0SFamilyContinuousOnSet (I := I) 2 (Icc a b)
      (fun t x => metricTensorField (I := I) (g t) x)) :
    MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g := by
  have hgramOpen : ∀ (p : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun q : ℝ × M => chartGramMatrix (I := I) (g q.1) p q.2 i j)
        (Ioo a b ×ˢ (trivializationAt E (TangentSpace I) p).baseSet) :=
    fun p i j => (hgram p i j).mono fun q hq => ⟨⟨hq.1.1.le, hq.1.2.le⟩, hq.2⟩
  refine ⟨?_, hcoeff, htensor, ?_⟩
  · intro x v w
    have hcurve : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) ∞
        (fun t : ℝ => (t, x)) (Ioo a b) :=
      contMDiffOn_id.prodMk contMDiffOn_const
    have hψ : ContMDiffOn 𝓘(ℝ, ℝ)
        (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun t : ℝ => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
          ((g t).inner x)) (Ioo a b) :=
      (slabMetricCLM_Ioo g a b hgramOpen).comp hcurve (fun t ht => ⟨ht, mem_univ _⟩)
    have hv : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞
        (fun _ : ℝ => TotalSpace.mk' E (E := fun y => TangentSpace I y) x v)
        (Ioo a b) := contMDiffOn_const
    have hw : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞
        (fun _ : ℝ => TotalSpace.mk' E (E := fun y => TangentSpace I y) x w)
        (Ioo a b) := contMDiffOn_const
    have happ := ContMDiffOn.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
      (E₁ := TangentSpace I (M := M)) (E₂ := TangentSpace I (M := M))
      (E₃ := Bundle.Trivial M ℝ) (b := fun _ : ℝ => x)
      (ψ := fun t : ℝ => (g t).inner x)
      (v := fun _ : ℝ => v) (w := fun _ : ℝ => w) hψ hv hw
    have hscalar : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        (fun t : ℝ => (g t).inner x v w) (Ioo a b) := by
      intro t ht
      have hpt := happ t ht
      rw [Bundle.contMDiffWithinAt_totalSpace] at hpt
      exact hpt.2
    exact hscalar.contDiffOn
  · intro Idx _ frame u hframe i j
    exact slabMetricFrame_Ioo g a b hgramOpen frame hframe i j

end ChartReconstruction

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {X : FlowSequence.{u}} {depthBound : ℝ}

theorem IsSlabLimit.isSolutionOn_of_spatialJets
    (L : StaticTerminalLimit X depthBound) {delta : ℝ} {hd : 0 < delta}
    (hle : delta ≤ depthBound) {g : ℝ → SmoothRiemannianMetric I3 L.space.M}
    (hlim : IsSlabLimit L delta hd g)
    (hjets : ∀ (p : L.space.M) (r : ℕ) (i j : Fin (Module.finrank ℝ ThreeSpace)),
      ContinuousOn (fun q : ℝ × ThreeSpace => iteratedFDeriv ℝ r
        (chartGramOnE (I := I3) (g q.1) p i j) q.2)
        (Icc (-delta) 0 ×ˢ (extChartAt I3 p).target)) :
    IsSolutionOn (flowOn (N := L.space.M)
      (RealTimeInterval.closed (-delta) 0 (by linarith)) g) := by
  have hpde : ∀ t ∈ Ioo (-delta) 0, ∀ (x : L.space.M) (v w : TangentSpace I3 x),
      HasDerivAt (fun s => (g s).inner x v w)
        (-2 * ricciTensor (I := I3) (g t) x v w) t :=
    fun t ht => IsSlabLimit.metric_hasDerivAt L hle hlim ht
  have hgram : ∀ (p : L.space.M) (i j : Fin (Module.finrank ℝ ThreeSpace)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I3) 𝓘(ℝ) ∞
        (fun q : ℝ × L.space.M => chartGramMatrix (I := I3) (g q.1) p q.2 i j)
        (Icc (-delta) 0 ×ˢ (trivializationAt ThreeSpace (TangentSpace I3) p).baseSet) := by
    intro p i j
    have hmodel := chartGram_contDiffOn_of_spatialJets g p (by linarith : -delta < 0)
      (isOpen_extChartAt_target (I := I3) p) Subset.rfl (hjets p)
      hpde
    exact slabGram_model_to_manifold g (Icc (-delta) 0) p i j
      ((contDiffOn_pi.mp (contDiffOn_pi.mp hmodel i)) j)
  have hsmooth := slabMetricFamilySmooth_of_gram g (by linarith : -delta ≤ 0) hgram
    (IsSlabLimit.metricCoeff_continuousOn L hle hlim)
    (IsSlabLimit.metricTensor_cont L hle hlim)
  exact isSolutionOn_of_regularity g hsmooth hpde
    (IsSlabLimit.scalar_continuousOn L hle hlim)
    (fun t ht x => scalarTime_of_joint g (Icc (-delta) 0)
      (uniqueDiffOn_Icc (by linarith)) hgram t ht x)
    (IsSlabLimit.ricciTensor_cont L hle hlim)
    (IsSlabLimit.rm04Tensor_cont L hle hlim)

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SlabFlowBootstrap.lean ======
