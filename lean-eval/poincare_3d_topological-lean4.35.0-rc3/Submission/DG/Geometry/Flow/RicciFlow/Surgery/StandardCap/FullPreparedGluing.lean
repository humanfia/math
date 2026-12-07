-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/FinitePreparedMetricOverlap.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/FiniteGluedMetric.lean, DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/FiniteCapFullInsertion.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/FiniteCapFullMetric.lean, DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/FiniteFullWitnessMap.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/FullPreparedGluing.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.FiniteMetricOverlap
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.PreparedCollarCorrespondence
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapSelectedManifolds
import Submission.DG.Geometry.Metric.FamilyGluing
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapLocalInsertion
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.FiniteCapWitnessMetric
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapPatchSelection

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/FinitePreparedMetricOverlap.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric DifferentialGeometry.Topology.ThreeManifold.Surgery
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow.StandardCap
private abbrev PreparedOverlapE3 := EuclideanSpace ℝ (Fin 3)
private abbrev PreparedOverlapIC := (𝓡 2).prod 𝓘(ℝ)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fact (Module.finrank ℝ E = 3)] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph PreparedOverlapIC I ∞ (f i))
local notation "PreparedOverlapQ" => FiniteCapQuotient transitionEnd_pos hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj
variable (U : Opens M) (g : SmoothRiemannianMetric I U)
variable (R : Set (ConnectedComponents (cutCore f)))
variable (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R) U)
variable (b : ι × Bool) (hb : cuttingSphereComponent hδ f hf hdisj b ∈ R)
variable (r : ℝ) (hfit : r ≤ cuttingCollarWidth (precision b.1))

variable {x₀ : U} {k₀ k : ℕ} {δ : ℝ}
variable (d₀ : normalizedDatum g x₀ (precision b.1) k₀)
variable (hOriginal : f b.1 = neckAmbientMap U d₀)
variable (hrec : δ⁻¹ + 1 ≤ (precision b.1)⁻¹)
variable (d : normalizedDatum g (d₀.offsetPoint (cuttingSign_sq b.2)) δ k)
variable (hmap : d.map = d₀.recenteringMap (cuttingSign_sq b.2) hrec) (hside : d.retainedSide = true)
variable {A D ε : ℝ} {hA : 0 < A} {m : ℕ} (w : CanonicalStaticInsertionWitness d A hA D m ε)
variable (hstatic : r ≤ δ⁻¹)
local notation "PreparedOverlapPatch" => finiteCapRestrictedNeighborhood transitionEnd_pos hδ f hf hdisj b r

include hOriginal hmap hside in
theorem finitePreparedMetricOverlap_inner :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    let : ChartedSpace PreparedOverlapE3 PreparedOverlapQ := finiteCapChartedSpace I hdim transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ PreparedOverlapQ := finiteCapQuotient_isManifold hdim transitionEnd_pos hδ f hf hdisj hs
    ∀ (q : PreparedOverlapPatch)
      (hq : q.val ∈ finiteCoreInterior transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj)
      (v z : TangentSpace (𝓡 3) q),
      (finiteOldMetric I hdim transitionEnd_pos hδ f hf hdisj hs U g R hRet).inner
        ⟨q.val, finiteCapRestrictedNeighborhood_subset_retained transitionEnd_pos hδ f hf hdisj R b hb r q.property, hq⟩ v z =
          (finiteCapWitnessMetric I hdim hδ f hf hdisj hs d w b r hfit hstatic).inner q v z := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let : ChartedSpace PreparedOverlapE3 PreparedOverlapQ := finiteCapChartedSpace I hdim transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ PreparedOverlapQ := finiteCapQuotient_isManifold hdim transitionEnd_pos hδ f hf hdisj hs
  apply finiteMetricOverlap_inner I hdim hδ f hf hdisj hs U g R hRet b hb r hfit d w hstatic
  intro p
  have h := preparedDatum_positive_collar d₀ b.2 hrec d hmap hside hfit hstatic p
  have hv := congrArg (fun x : U => x.val) h
  refine hv.trans ?_
  change (neckAmbientMap U d₀) (cuttingCollarCylinderMap (hδ b.1) b.2
    (p.val.1, ⟨p.val.2, p.property.1.le, p.property.2.trans_le hfit⟩)) =
      f b.1 (cuttingCollarCylinderMap (hδ b.1) b.2
        (p.val.1, ⟨p.val.2, p.property.1.le, p.property.2.trans_le hfit⟩))
  rw [hOriginal]
end DifferentialGeometry.PDE.RicciFlow.StandardCap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/FinitePreparedMetricOverlap.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/FiniteGluedMetric.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric DifferentialGeometry.Topology.ThreeManifold.Surgery
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow.StandardCap
private abbrev GluedE3 := EuclideanSpace ℝ (Fin 3)
private abbrev GluedIC := (𝓡 2).prod 𝓘(ℝ)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fact (Module.finrank ℝ E = 3)] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hδ : ∀ i, 0 < precision i) (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph GluedIC I ∞ (f i))
local notation "GluedQ" => FiniteCapQuotient transitionEnd_pos hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj
variable (U : Opens M) (g : SmoothRiemannianMetric I U)
variable (R : Set (ConnectedComponents (cutCore f)))
variable (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R) U)
variable (r : ι × Bool → ℝ) (hr : ∀ b, 0 < r b)
local notation "GluedRet" => finiteCapRetained transitionEnd_pos hδ f hf hdisj R
local notation "GluedOld" => finiteRetainedInteriorOpens transitionEnd_pos hδ f hf hdisj R
local notation "GluedB" => {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
local notation "GluedPatch" b => finiteCapRestrictedNeighborhood transitionEnd_pos hδ f hf hdisj b (r b)

private def gluingDomain (i : Option GluedB) : Opens GluedQ := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  exact match i with
  | none => GluedOld
  | some b => GluedPatch b.val

omit [IsManifold I ∞ M] in
private theorem gluingDomain_subset_retained (i : Option GluedB) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    gluingDomain I hδ f hf hdisj R r i ≤ GluedRet := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  cases i with
  | none => exact inf_le_left
  | some b => exact finiteCapRestrictedNeighborhood_subset_retained transitionEnd_pos hδ f hf hdisj R b.val b.property (r b.val)

include hr in
omit [IsManifold I ∞ M] in
private theorem gluingDomain_cover :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    ∀ x : GluedRet, ∃ i : Option GluedB, x.val ∈ gluingDomain I hδ f hf hdisj R r i := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  dsimp only
  intro x
  have he := Set.ext_iff.mp (finiteCapRetained_restricted_cover transitionEnd_pos hδ f hf hdisj R r hr) x.val
  rcases he.mpr x.property with ho | hc
  · exact ⟨none, ho⟩
  · obtain ⟨b, hb⟩ := mem_iUnion.mp hc
    exact ⟨some b, hb⟩

variable (x₀ : ι → U) (order : ι → ℕ)
variable (d₀ : ∀ i, normalizedDatum g (x₀ i) (precision i) (order i))
variable (hOriginal : ∀ i, f i = neckAmbientMap U (d₀ i))
variable {δ' : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R} → ℝ} {k' : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R} → ℕ}
variable (hrec : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (δ' b)⁻¹ + 1 ≤ (precision b.val.1)⁻¹)
variable (d : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, normalizedDatum g
  ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) (δ' b) (k' b))
variable (hmap : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (d b).map = (d₀ b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b))
variable (hside : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (d b).retainedSide = true)
variable {A D ε : ℝ} {hA : 0 < A} {m : ℕ}
variable (w : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, CanonicalStaticInsertionWitness (d b) A hA D m ε)
variable (hfit : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, r b.val ≤ cuttingCollarWidth (precision b.val.1))
variable (hstatic : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, r b.val ≤ (δ' b)⁻¹)

private def localMetrics :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace GluedE3 GluedQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ GluedQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    ∀ i : Option GluedB, SmoothRiemannianMetric (𝓡 3) (gluingDomain I hδ f hf hdisj R r i) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace GluedE3 GluedQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ GluedQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  dsimp only
  intro i
  cases i with
  | none => exact finiteOldMetric I Fact.out transitionEnd_pos hδ f hf hdisj hs U g R hRet
  | some b => exact finiteCapWitnessMetric I Fact.out hδ f hf hdisj hs (d b) (w b) b.val (r b.val) (hfit b) (hstatic b)

include hOriginal hmap hside in
private theorem localMetrics_compatible :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace GluedE3 GluedQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ GluedQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    ∀ (i j : Option GluedB) (x : GluedQ)
      (hi : x ∈ gluingDomain I hδ f hf hdisj R r i)
      (hj : x ∈ gluingDomain I hδ f hf hdisj R r j) (v z : TangentSpace (𝓡 3) x),
      (localMetrics I hδ f hf hdisj hs U g R hRet r x₀ order d₀ d w hfit hstatic i).inner ⟨x, hi⟩ v z =
        (localMetrics I hδ f hf hdisj hs U g R hRet r x₀ order d₀ d w hfit hstatic j).inner ⟨x, hj⟩ v z := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace GluedE3 GluedQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ GluedQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  dsimp only
  intro i j x hi hj v z
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some b =>
      exact finitePreparedMetricOverlap_inner I Fact.out hδ f hf hdisj hs U g R hRet
        b.val b.property (r b.val) (hfit b) (d₀ b.val.1) (hOriginal b.val.1)
        (hrec b) (d b) (hmap b) (hside b) (w b) (hstatic b) ⟨x, hj⟩ hi.2 v z
  | some b =>
    cases j with
    | none =>
      exact (finitePreparedMetricOverlap_inner I Fact.out hδ f hf hdisj hs U g R hRet
        b.val b.property (r b.val) (hfit b) (d₀ b.val.1) (hOriginal b.val.1)
        (hrec b) (d b) (hmap b) (hside b) (w b) (hstatic b) ⟨x, hi⟩ hj.2 v z).symm
    | some c =>
      by_cases he : b = c
      · subst c
        rfl
      · have hbc : b.val ≠ c.val := fun he' => he (Subtype.ext he')
        exact (Set.disjoint_left.mp (pairwise_disjoint_finiteCapRestrictedNeighborhoods
          transitionEnd_pos hδ f hf hdisj r hbc) hi hj).elim

def finiteGluedMetric :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace GluedE3 GluedQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ GluedQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    SmoothRiemannianMetric (𝓡 3) GluedRet := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace GluedE3 GluedQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ GluedQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  let : T2Space GluedQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  exact glueMetricFamilyOn (gluingDomain I hδ f hf hdisj R r)
    (localMetrics I hδ f hf hdisj hs U g R hRet r x₀ order d₀ d w hfit hstatic)
    GluedRet (gluingDomain_subset_retained I hδ f hf hdisj R r)
    (gluingDomain_cover I hδ f hf hdisj R r hr)
    (localMetrics_compatible I hδ f hf hdisj hs U g R hRet r x₀ order d₀ hOriginal hrec d hmap hside w hfit hstatic)

theorem finiteGluedMetric_inner_old :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace GluedE3 GluedQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ GluedQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    ∀ (q : GluedOld) (v z : TangentSpace (𝓡 3) q),
      (finiteGluedMetric I hδ f hf hdisj hs U g R hRet r hr x₀ order d₀ hOriginal hrec d hmap hside w hfit hstatic).inner
        (Opens.inclusion inf_le_left q) v z =
          (finiteOldMetric I Fact.out transitionEnd_pos hδ f hf hdisj hs U g R hRet).inner q v z := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace GluedE3 GluedQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ GluedQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  let : T2Space GluedQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  dsimp only
  intro q v z
  exact glueMetricFamilyOn_inner (gluingDomain I hδ f hf hdisj R r)
    (localMetrics I hδ f hf hdisj hs U g R hRet r x₀ order d₀ d w hfit hstatic)
    GluedRet (gluingDomain_subset_retained I hδ f hf hdisj R r)
    (gluingDomain_cover I hδ f hf hdisj R r hr)
    (localMetrics_compatible I hδ f hf hdisj hs U g R hRet r x₀ order d₀ hOriginal hrec d hmap hside w hfit hstatic) none q v z

theorem finiteGluedMetric_inner_cap (b : GluedB) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace GluedE3 GluedQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ GluedQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    ∀ (q : GluedPatch b.val) (v z : TangentSpace (𝓡 3) q),
      (finiteGluedMetric I hδ f hf hdisj hs U g R hRet r hr x₀ order d₀ hOriginal hrec d hmap hside w hfit hstatic).inner
        (Opens.inclusion (finiteCapRestrictedNeighborhood_subset_retained transitionEnd_pos
          hδ f hf hdisj R b.val b.property (r b.val)) q) v z =
            (finiteCapWitnessMetric I Fact.out hδ f hf hdisj hs (d b) (w b) b.val (r b.val) (hfit b) (hstatic b)).inner q v z := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace GluedE3 GluedQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ GluedQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  let : T2Space GluedQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  dsimp only
  intro q v z
  exact glueMetricFamilyOn_inner (gluingDomain I hδ f hf hdisj R r)
    (localMetrics I hδ f hf hdisj hs U g R hRet r x₀ order d₀ d w hfit hstatic)
    GluedRet (gluingDomain_subset_retained I hδ f hf hdisj R r)
    (gluingDomain_cover I hδ f hf hdisj R r hr)
    (localMetrics_compatible I hδ f hf hdisj hs U g R hRet r x₀ order d₀ hOriginal hrec d hmap hside w hfit hstatic) (some b) q v z

theorem finiteGluedMetric_original_inner (p : coreInteriorDomain f)
    (hp : (⟨p.val, interior_subset p.property⟩ : cutCore f) ∈ retainedCore f R)
    (v z : TangentSpace I p) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace GluedE3 GluedQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ GluedQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    (finiteGluedMetric I hδ f hf hdisj hs U g R hRet r hr x₀ order d₀ hOriginal hrec d hmap hside w hfit hstatic).inner
      (Opens.inclusion inf_le_left (finiteRetainedInteriorImage transitionEnd_pos hδ f hf hdisj R p hp))
      (mfderiv I (𝓡 3) (finiteCoreInteriorMap transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj) p v)
      (mfderiv I (𝓡 3) (finiteCoreInteriorMap transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj) p z) =
        g.inner ⟨p.val, hRet hp⟩ v z := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace GluedE3 GluedQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ GluedQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  exact (finiteGluedMetric_inner_old I hδ f hf hdisj hs U g R hRet r hr x₀ order d₀ hOriginal hrec d hmap hside w hfit hstatic
    (finiteRetainedInteriorImage transitionEnd_pos hδ f hf hdisj R p hp)
    (mfderiv I (𝓡 3) (finiteCoreInteriorMap transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj) p v)
    (mfderiv I (𝓡 3) (finiteCoreInteriorMap transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj) p z)).trans
      (finiteOldMetric_original_inner I Fact.out transitionEnd_pos hδ f hf hdisj hs U g R hRet p hp v z)

end DifferentialGeometry.PDE.RicciFlow.StandardCap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/FiniteGluedMetric.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/FiniteCapFullInsertion.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold.Attachment
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
private abbrev FullE3 := EuclideanSpace ℝ (Fin 3)
private abbrev FullS2 := Metric.sphere (0 : FullE3) 1
private abbrev FullIC := (𝓡 2).prod 𝓘(ℝ)
private abbrev FullAttachment {L B : ℝ} (hL : 0 < L) (hB : 0 < B) :=
  AdjunctionSpace (radialCapBoundary hL) (retainedBoundary hB)

theorem preparedFullCapWidth_bounds (c δ : ℝ) (hc : 4 ≤ c) (hδ : 0 < δ) :
    0 < (c * δ)⁻¹ ∧ (c * δ)⁻¹ < cuttingCollarWidth δ := by
  have hcpos : 0 < c := lt_of_lt_of_le (by norm_num) hc
  have htwo : 0 < (2 : ℝ) * δ := mul_pos (by norm_num) hδ
  have hlt : 2 * δ < c * δ := mul_lt_mul_of_pos_right (by linarith) hδ
  refine ⟨inv_pos.mpr (mul_pos hcpos hδ), ?_⟩
  have h := (inv_lt_inv₀ (mul_pos hcpos hδ) htwo).mpr hlt
  simpa only [cuttingCollarWidth, mul_inv_rev, div_eq_mul_inv] using h

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ} {L B : ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph FullIC I ∞ (f i))
variable (b : ι × Bool) (hfit : B ≤ cuttingCollarWidth (precision b.1)) (hB : 0 < B)
local notation "FullQ" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj
local notation "FullPatch" => finiteCapRestrictedNeighborhood hL hδ f hf hdisj b B

def finiteCapFullInsertionDiffeomorph :
    let : ChartedSpace FullE3 FullQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    let : ChartedSpace FullE3 (FullAttachment hL hB) := radialCapAttachmentChartedSpace hL hB
    FullPatch ≃ₘ⟮𝓡 3, 𝓡 3⟯ FullAttachment hL hB := by
  let : ChartedSpace FullE3 FullQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let : ChartedSpace FullE3 (FullAttachment hL hB) := radialCapAttachmentChartedSpace hL hB
  exact (finiteCapRestrictedDiffeomorph I hdim hL hδ f hf hdisj hs b B hfit).trans
    (radialCapAttachmentDiffeomorph hL hB).symm

theorem finiteCapFullInsertionDiffeomorph_apply (q : FullPatch) :
    let : ChartedSpace FullE3 FullQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    let : ChartedSpace FullE3 (FullAttachment hL hB) := radialCapAttachmentChartedSpace hL hB
    finiteCapFullInsertionDiffeomorph I hdim hL hδ f hf hdisj hs b hfit hB q =
      finiteCapInsertionMap I hdim hL hδ f hf hdisj hs b B hfit hB le_rfl q := rfl

theorem finiteCapFullInsertionDiffeomorph_symm_cap (x : {v : FullE3 // ‖v‖ ≤ L}) :
    let : ChartedSpace FullE3 FullQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    let : ChartedSpace FullE3 (FullAttachment hL hB) := radialCapAttachmentChartedSpace hL hB
    (finiteCapFullInsertionDiffeomorph I hdim hL hδ f hf hdisj hs b hfit hB).symm
      (adjunctionCell (radialCapBoundary hL) (retainedBoundary hB) x) =
        ⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, x⟩,
          finiteCapInclusion_mem_restrictedNeighborhood hL hδ f hf hdisj b hB x⟩ := by
  let : ChartedSpace FullE3 FullQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let : ChartedSpace FullE3 (FullAttachment hL hB) := radialCapAttachmentChartedSpace hL hB
  let D := finiteCapFullInsertionDiffeomorph I hdim hL hδ f hf hdisj hs b hfit hB
  apply D.injective
  exact (D.apply_symm_apply _).trans
    ((finiteCapFullInsertionDiffeomorph_apply I hdim hL hδ f hf hdisj hs b hfit hB _).trans
      (finiteCapInsertionMap_cap I hdim hL hδ f hf hdisj hs b B hfit hB le_rfl hB x)).symm

theorem finiteCapFullInsertionDiffeomorph_symm_collar (q : FullS2 × Ico (0 : ℝ) B) :
    let : ChartedSpace FullE3 FullQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    let : ChartedSpace FullE3 (FullAttachment hL hB) := radialCapAttachmentChartedSpace hL hB
    (finiteCapFullInsertionDiffeomorph I hdim hL hδ f hf hdisj hs b hfit hB).symm
      (adjunctionLower (i := radialCapBoundary hL) (retainedBoundary hB) q) =
        ⟨finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj
          (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b
            (q.1, ⟨q.2.val, q.2.property.1, q.2.property.2.trans_le hfit⟩)),
          (finiteCapRestrictedNeighborhood_collar_iff hL hδ f hf hdisj b B _).mpr q.2.property.2⟩ := by
  let : ChartedSpace FullE3 FullQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let : ChartedSpace FullE3 (FullAttachment hL hB) := radialCapAttachmentChartedSpace hL hB
  let D := finiteCapFullInsertionDiffeomorph I hdim hL hδ f hf hdisj hs b hfit hB
  apply D.injective
  exact (D.apply_symm_apply _).trans
    ((finiteCapFullInsertionDiffeomorph_apply I hdim hL hδ f hf hdisj hs b hfit hB _).trans
      (finiteCapInsertionMap_collar I hdim hL hδ f hf hdisj hs b B hfit hB le_rfl
        (q.1, ⟨q.2.val, q.2.property.1, q.2.property.2.trans_le hfit⟩) q.2.property.2)).symm
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/FiniteCapFullInsertion.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/FiniteCapFullMetric.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric DifferentialGeometry.Topology.ThreeManifold.Surgery DifferentialGeometry.Topology.Manifold.Attachment
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow.StandardCap
private abbrev FullMetricE3 := EuclideanSpace ℝ (Fin 3)
private abbrev FullMetricIC := (𝓡 2).prod 𝓘(ℝ)

private theorem pullbackCross_inverse_inner {P S : Type*}
    [TopologicalSpace P] [ChartedSpace FullMetricE3 P] [IsManifold (𝓡 3) ∞ P] [T2Space P]
    [TopologicalSpace S] [ChartedSpace FullMetricE3 S] [IsManifold (𝓡 3) ∞ S]
    (g : SmoothRiemannianMetric (𝓡 3) S) (D : P ≃ₘ⟮𝓡 3, 𝓡 3⟯ S)
    (q : S) (v z : TangentSpace (𝓡 3) q) :
    (Diffeomorph.pullbackMetricCross g D).inner (D.symm q)
      (mfderiv (𝓡 3) (𝓡 3) D.symm q v) (mfderiv (𝓡 3) (𝓡 3) D.symm q z) = g.inner q v z := by
  have he : (D : P → S) ∘ D.symm = id :=
    funext D.apply_symm_apply
  have hcomp := mfderiv_comp q (D.contMDiff.mdifferentiable (by simp) (D.symm q))
    (D.symm.contMDiff.mdifferentiable (by simp) q)
  have hd : (mfderiv (𝓡 3) (𝓡 3) D (D.symm q)).comp (mfderiv (𝓡 3) (𝓡 3) D.symm q) =
      ContinuousLinearMap.id ℝ FullMetricE3 :=
    hcomp.symm.trans ((mfderiv_congr he).trans (by rw [mfderiv_id]; rfl))
  have hv := congrArg (fun F => F v) hd
  have hz := congrArg (fun F => F z) hd
  rw [Diffeomorph.pullbackMetricCross_inner]
  change g.inner (D (D.symm q))
    (mfderiv (𝓡 3) (𝓡 3) D (D.symm q) (mfderiv (𝓡 3) (𝓡 3) D.symm q v))
    (mfderiv (𝓡 3) (𝓡 3) D (D.symm q) (mfderiv (𝓡 3) (𝓡 3) D.symm q z)) = _
  dsimp only [TangentSpace] at hv hz ⊢
  erw [hv, hz, D.apply_symm_apply]
  rfl

private local instance fullStaticChartedSpace {B : ℝ} {hB : 0 < B} : ChartedSpace FullMetricE3 (InsertionQuotient hB) :=
  radialCapAttachmentChartedSpace transitionEnd_pos hB
private local instance fullStaticIsManifold {B : ℝ} {hB : 0 < B} : IsManifold (𝓡 3) ∞ (InsertionQuotient hB) :=
  radialCapAttachment_isManifold transitionEnd_pos hB
private local instance fullStaticT2Space {B : ℝ} {hB : 0 < B} : T2Space (InsertionQuotient hB) :=
  radialCapAttachment_t2Space transitionEnd_pos hB
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph FullMetricIC I ∞ (f i))
variable {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable [Fact (Module.finrank ℝ F = 3)] [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
variable [TopologicalSpace N] [ChartedSpace K N] [T2Space N] [IsManifold J ∞ N]
variable {g : SmoothRiemannianMetric J N} {x₀ : N} {δ : ℝ} {k : ℕ}
variable (d : normalizedDatum g x₀ δ k) {A D ε : ℝ} {hA : 0 < A} {m : ℕ}
variable (w : CanonicalStaticInsertionWitness d A hA D m ε)
variable (b : ι × Bool) (hfit : δ⁻¹ ≤ cuttingCollarWidth (precision b.1))
local notation "FullMetricQ" => FiniteCapQuotient transitionEnd_pos hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj
local notation "FullMetricPatch" => finiteCapRestrictedNeighborhood transitionEnd_pos hδ f hf hdisj b δ⁻¹

theorem finiteCapFullWitnessMetric_eq :
    let : ChartedSpace FullMetricE3 FullMetricQ := finiteCapChartedSpace I hdim transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ FullMetricQ := finiteCapQuotient_isManifold hdim transitionEnd_pos hδ f hf hdisj hs
    let : T2Space FullMetricQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
    finiteCapWitnessMetric I hdim hδ f hf hdisj hs d w b δ⁻¹ hfit le_rfl =
      Diffeomorph.pullbackMetricCross w.data.outMetric (finiteCapFullInsertionDiffeomorph I hdim transitionEnd_pos hδ f hf hdisj hs b hfit (inv_pos.mpr d.precision_pos)) := by
  let : ChartedSpace FullMetricE3 FullMetricQ := finiteCapChartedSpace I hdim transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ FullMetricQ := finiteCapQuotient_isManifold hdim transitionEnd_pos hδ f hf hdisj hs
  let : T2Space FullMetricQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  apply SmoothRiemannianMetric.ext_inner
  intro q v z
  rw [Diffeomorph.pullbackMetricCross_inner]
  exact finiteCapWitnessMetric_inner I hdim hδ f hf hdisj hs d w b δ⁻¹ hfit le_rfl q v z

theorem finiteCapFullWitnessMetric_inverse_inner :
    let : ChartedSpace FullMetricE3 FullMetricQ := finiteCapChartedSpace I hdim transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ FullMetricQ := finiteCapQuotient_isManifold hdim transitionEnd_pos hδ f hf hdisj hs
    let : T2Space FullMetricQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
    let D := finiteCapFullInsertionDiffeomorph I hdim transitionEnd_pos hδ f hf hdisj hs b hfit (inv_pos.mpr d.precision_pos)
    ∀ (q : InsertionQuotient (inv_pos.mpr d.precision_pos)) (v z : TangentSpace (𝓡 3) q),
      (finiteCapWitnessMetric I hdim hδ f hf hdisj hs d w b δ⁻¹ hfit le_rfl).inner (D.symm q)
        (mfderiv (𝓡 3) (𝓡 3) D.symm q v) (mfderiv (𝓡 3) (𝓡 3) D.symm q z) =
          w.data.outMetric.inner q v z := by
  let : ChartedSpace FullMetricE3 FullMetricQ := finiteCapChartedSpace I hdim transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ FullMetricQ := finiteCapQuotient_isManifold hdim transitionEnd_pos hδ f hf hdisj hs
  let : T2Space FullMetricQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  let D := finiteCapFullInsertionDiffeomorph I hdim transitionEnd_pos hδ f hf hdisj hs b hfit (inv_pos.mpr d.precision_pos)
  dsimp only
  intro q v z
  rw [finiteCapFullWitnessMetric_eq]
  exact pullbackCross_inverse_inner w.data.outMetric D q v z

end DifferentialGeometry.PDE.RicciFlow.StandardCap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/FiniteCapFullMetric.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/FiniteFullWitnessMap.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold.Attachment
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
private abbrev FullWE3 := EuclideanSpace ℝ (Fin 3)
private abbrev FullWIC := (𝓡 2).prod 𝓘(ℝ)
private abbrev FullWAttachment {L B : ℝ} (hL : 0 < L) (hB : 0 < B) :=
  AdjunctionSpace (radialCapBoundary hL) (retainedBoundary hB)
private local instance {L B : ℝ} {hL : 0 < L} {hB : 0 < B} : ChartedSpace FullWE3 (FullWAttachment hL hB) :=
  radialCapAttachmentChartedSpace hL hB
private local instance {L B : ℝ} {hL : 0 < L} {hB : 0 < B} : IsManifold (𝓡 3) ∞ (FullWAttachment hL hB) :=
  radialCapAttachment_isManifold hL hB
private local instance {L B : ℝ} {hL : 0 < L} {hB : 0 < B} : T2Space (FullWAttachment hL hB) :=
  radialCapAttachment_t2Space hL hB
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ} {L : ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph FullWIC I ∞ (f i))
variable (R : Set (ConnectedComponents (cutCore f))) (c : ℝ) (hc : 4 ≤ c)
local notation "FullWQ" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj
local notation "FullWRet" => finiteCapRetained hL hδ f hf hdisj R
local notation "FullWB" => {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}

def finiteFullWitnessMap (b : FullWB) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    let : ChartedSpace FullWE3 FullWQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    FullWAttachment hL (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).1 → FullWRet := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let : ChartedSpace FullWE3 FullWQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  exact Opens.inclusion (finiteCapRestrictedNeighborhood_subset_retained hL hδ f hf hdisj R b.val b.property ((c * precision b.val.1)⁻¹)) ∘
    (finiteCapFullInsertionDiffeomorph I hdim hL hδ f hf hdisj hs b.val (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).2.le (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).1).symm

theorem contMDiff_finiteFullWitnessMap (b : FullWB) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    let : ChartedSpace FullWE3 FullWQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    ContMDiff (𝓡 3) (𝓡 3) ∞ (finiteFullWitnessMap I hdim hL hδ f hf hdisj hs R c hc b) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let : ChartedSpace FullWE3 FullWQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  exact (contMDiff_inclusion (n := ∞) (finiteCapRestrictedNeighborhood_subset_retained hL hδ f hf hdisj R b.val b.property ((c * precision b.val.1)⁻¹))).comp
    (finiteCapFullInsertionDiffeomorph I hdim hL hδ f hf hdisj hs b.val (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).2.le (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).1).symm.contMDiff

theorem finiteFullWitnessMap_mfderiv (b : FullWB) (q : FullWAttachment hL (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).1) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    let : ChartedSpace FullWE3 FullWQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    mfderiv (𝓡 3) (𝓡 3) (finiteFullWitnessMap I hdim hL hδ f hf hdisj hs R c hc b) q =
      mfderiv (𝓡 3) (𝓡 3) (finiteCapFullInsertionDiffeomorph I hdim hL hδ f hf hdisj hs b.val (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).2.le (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).1).symm q := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let : ChartedSpace FullWE3 FullWQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let D := finiteCapFullInsertionDiffeomorph I hdim hL hδ f hf hdisj hs b.val (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).2.le (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).1
  change mfderiv (𝓡 3) (𝓡 3) (Opens.inclusion (finiteCapRestrictedNeighborhood_subset_retained hL hδ f hf hdisj R b.val b.property ((c * precision b.val.1)⁻¹)) ∘ D.symm) q = _
  rw [mfderiv_comp q ((contMDiff_inclusion (n := ∞) (finiteCapRestrictedNeighborhood_subset_retained hL hδ f hf hdisj R b.val b.property ((c * precision b.val.1)⁻¹))).mdifferentiable (by simp) (D.symm q))
    (D.symm.contMDiff.mdifferentiable (by simp) q), mfderiv_opens_incl]
  rfl

theorem injective_finiteFullWitnessMap (b : FullWB) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    let : ChartedSpace FullWE3 FullWQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    Injective (finiteFullWitnessMap I hdim hL hδ f hf hdisj hs R c hc b) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let : ChartedSpace FullWE3 FullWQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let D := finiteCapFullInsertionDiffeomorph I hdim hL hδ f hf hdisj hs b.val (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).2.le (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).1
  dsimp only
  intro x y he
  apply D.symm.injective
  apply Subtype.ext
  exact congrArg (fun q : FullWRet => q.val) he

theorem isLocalDiffeomorph_finiteFullWitnessMap (b : FullWB) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    let : ChartedSpace FullWE3 FullWQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (finiteFullWitnessMap I hdim hL hδ f hf hdisj hs R c hc b) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let : ChartedSpace FullWE3 FullWQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ FullWQ := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
  let : T2Space FullWQ := finiteCapQuotient_t2Space hL hδ f hf hdisj
  let D := finiteCapFullInsertionDiffeomorph I hdim hL hδ f hf hdisj hs b.val (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).2.le (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).1
  apply DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv _
    (contMDiff_finiteFullWitnessMap I hdim hL hδ f hf hdisj hs R c hc b) _ rfl
  intro q
  rw [finiteFullWitnessMap_mfderiv]
  exact (D.symm.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) q).injective

theorem range_finiteFullWitnessMap (b : FullWB) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    let : ChartedSpace FullWE3 FullWQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    range (finiteFullWitnessMap I hdim hL hδ f hf hdisj hs R c hc b) =
      {q : FullWRet | q.val ∈ finiteCapRestrictedNeighborhood hL hδ f hf hdisj b.val ((c * precision b.val.1)⁻¹)} := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let : ChartedSpace FullWE3 FullWQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let D := finiteCapFullInsertionDiffeomorph I hdim hL hδ f hf hdisj hs b.val (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).2.le (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).1
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    exact (D.symm p).property
  · intro hq
    refine ⟨D ⟨q.val, hq⟩, ?_⟩
    change Opens.inclusion (finiteCapRestrictedNeighborhood_subset_retained hL hδ f hf hdisj R b.val b.property ((c * precision b.val.1)⁻¹)) (D.symm (D ⟨q.val, hq⟩)) = q
    rw [D.symm_apply_apply]
    rfl

theorem pairwise_disjoint_finiteFullWitnessMaps :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    let : ChartedSpace FullWE3 FullWQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    Pairwise (fun b d : FullWB => Disjoint
      (range (finiteFullWitnessMap I hdim hL hδ f hf hdisj hs R c hc b)) (range (finiteFullWitnessMap I hdim hL hδ f hf hdisj hs R c hc d))) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let : ChartedSpace FullWE3 FullWQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  dsimp only
  intro b d hbd
  apply Set.disjoint_left.mpr
  intro q hb hd
  rw [range_finiteFullWitnessMap] at hb hd
  have hval : b.val ≠ d.val := fun he => hbd (Subtype.ext he)
  exact Set.disjoint_left.mp (pairwise_disjoint_finiteCapRestrictedNeighborhoods hL hδ f hf hdisj
    (fun b => (c * precision b.1)⁻¹) hval) hb hd
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/FiniteFullWitnessMap.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/FullPreparedGluing.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric DifferentialGeometry.Topology.ThreeManifold.Surgery DifferentialGeometry.Topology.Manifold.Attachment
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow.StandardCap
private abbrev FullGE3 := EuclideanSpace ℝ (Fin 3)
private abbrev FullGIC := (𝓡 2).prod 𝓘(ℝ)
private local instance {B : ℝ} {hB : 0 < B} : ChartedSpace FullGE3 (InsertionQuotient hB) :=
  radialCapAttachmentChartedSpace transitionEnd_pos hB
private local instance {B : ℝ} {hB : 0 < B} : IsManifold (𝓡 3) ∞ (InsertionQuotient hB) :=
  radialCapAttachment_isManifold transitionEnd_pos hB
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fact (Module.finrank ℝ E = 3)] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hδ : ∀ i, 0 < precision i) (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph FullGIC I ∞ (f i))
local notation "FullGQ" => FiniteCapQuotient transitionEnd_pos hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj
variable (U : Opens M) (g : SmoothRiemannianMetric I U)
variable (R : Set (ConnectedComponents (cutCore f)))
variable (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R) U)
variable (c : ℝ) (hc : 4 ≤ c)
local notation "FullGRet" => finiteCapRetained transitionEnd_pos hδ f hf hdisj R
local notation "FullGOld" => finiteRetainedInteriorOpens transitionEnd_pos hδ f hf hdisj R
local notation "FullGB" => {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
variable (x₀ : ι → U) (order : ι → ℕ)
variable (d₀ : ∀ i, normalizedDatum g (x₀ i) (precision i) (order i))
variable (hOriginal : ∀ i, f i = neckAmbientMap U (d₀ i))
variable {k' : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R} → ℕ}
variable (hrec : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (c * precision b.val.1)⁻¹ + 1 ≤ (precision b.val.1)⁻¹)
variable (d : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, normalizedDatum g
  ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) (c * precision b.val.1) (k' b))
variable (hmap : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (d b).map = (d₀ b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b))
variable (hside : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (d b).retainedSide = true)
variable {A D ε : ℝ} {hA : 0 < A} {m : ℕ}
variable (w : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, CanonicalStaticInsertionWitness (d b) A hA D m ε)

def finiteFullPreparedMetric :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace FullGE3 FullGQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ FullGQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    SmoothRiemannianMetric (𝓡 3) FullGRet := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace FullGE3 FullGQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ FullGQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  exact finiteGluedMetric I hδ f hf hdisj hs U g R hRet
    (fun b => (c * precision b.1)⁻¹) (fun b => (preparedFullCapWidth_bounds c (precision b.1) hc (hδ b.1)).1)
    x₀ order d₀ hOriginal hrec d hmap hside w
    (fun b => (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).2.le) (fun _ => le_rfl)

theorem finiteFullPreparedMetric_witness_inner (b : FullGB) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace FullGE3 FullGQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ FullGQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    ∀ (q : InsertionQuotient (inv_pos.mpr (d b).precision_pos)) (v z : TangentSpace (𝓡 3) q),
      (finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w).inner
        (finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b q)
        (mfderiv (𝓡 3) (𝓡 3) (finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b) q v)
        (mfderiv (𝓡 3) (𝓡 3) (finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b) q z) =
          (w b).data.outMetric.inner q v z := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace FullGE3 FullGQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ FullGQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  let : T2Space FullGQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  dsimp only
  intro q v z
  rw [finiteFullWitnessMap_mfderiv]
  let F := finiteCapFullInsertionDiffeomorph I Fact.out transitionEnd_pos hδ f hf hdisj hs b.val (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).2.le (inv_pos.mpr (d b).precision_pos)
  exact (finiteGluedMetric_inner_cap I hδ f hf hdisj hs U g R hRet
    (fun b => (c * precision b.1)⁻¹) (fun b => (preparedFullCapWidth_bounds c (precision b.1) hc (hδ b.1)).1)
    x₀ order d₀ hOriginal hrec d hmap hside w
    (fun b => (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).2.le) (fun _ => le_rfl) b (F.symm q)
    (mfderiv (𝓡 3) (𝓡 3) F.symm q v) (mfderiv (𝓡 3) (𝓡 3) F.symm q z)).trans
      (finiteCapFullWitnessMetric_inverse_inner I Fact.out hδ f hf hdisj hs (d b) (w b) b.val
        (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).2.le q v z)

theorem finiteFullPreparedMetric_original_inner (p : coreInteriorDomain f)
    (hp : (⟨p.val, interior_subset p.property⟩ : cutCore f) ∈ retainedCore f R)
    (v z : TangentSpace I p) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace FullGE3 FullGQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ FullGQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    (finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w).inner
      (Opens.inclusion inf_le_left (finiteRetainedInteriorImage transitionEnd_pos hδ f hf hdisj R p hp))
      (mfderiv I (𝓡 3) (finiteCoreInteriorMap transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj) p v)
      (mfderiv I (𝓡 3) (finiteCoreInteriorMap transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj) p z) =
        g.inner ⟨p.val, hRet hp⟩ v z := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace FullGE3 FullGQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ FullGQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  exact finiteGluedMetric_original_inner I hδ f hf hdisj hs U g R hRet
    (fun b => (c * precision b.1)⁻¹) (fun b => (preparedFullCapWidth_bounds c (precision b.1) hc (hδ b.1)).1)
    x₀ order d₀ hOriginal hrec d hmap hside w
    (fun b => (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).2.le) (fun _ => le_rfl) p hp v z
end DifferentialGeometry.PDE.RicciFlow.StandardCap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/FullPreparedGluing.lean ======
