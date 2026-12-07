-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PointedZeroComparison.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PointedMixedComparison.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PreliminaryCompactness.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/KLimFixedKappaCompactness.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/KLimThreeDimensionalBounded.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedMetricErrorJets
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedUniformMetricTime
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedIntrinsicTimeJets
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.NormalizedKLimHarnackLimit
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.KLimThreeBounded
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.NoncompactPointedLimit
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RankOneTerminalBounded

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PointedZeroComparison.lean ======
section



set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Filter Set DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

section Quadratic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

private local instance zeroComparisonC1 : IsManifold I 1 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)


theorem metric_error_norm_le_of_quadratic_control
    (g h : SmoothRiemannianMetric I M) (x : M) {δ : ℝ} (hδ : 0 ≤ δ)
    (hquad : ∀ v : TangentSpace I x,
      |g.inner x v v - h.inner x v v| ≤ δ * h.inner x v v) :
    tensor02CovDerivNormWith (I := I) 0 (metricTensorField g - metricTensorField h) h h x ≤
      4 * (Module.finrank ℝ (TangentSpace I x) : ℝ) * δ := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) h x
  have hinv : MetricInverseInBasis (I := I) h x basis
      (identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) := by
    have hi := metricInverseInBasis_of_orthonormal (I := I) h basis hON
    intro i j
    simpa [identityInvMetric, diagonalInvMetric] using hi i j
  let T : Tensor0SSpace 2 I x := metricTensorField g x - metricTensorField h x
  have hcomp (slots : Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x))) :
      |component0S (I := I) basis T slots| ≤ 4 * δ := by
    have h := metricDifference_comp_le g h (C := δ + 1) (by linarith) x basis hON
      (fun v => by simpa only [add_sub_cancel_right] using hquad v) (slots 0) (slots 1)
    simpa only [T, component0S_apply, Tensor0SSpace.sub_apply, metricTensorField_apply,
      add_sub_cancel_right] using h
  have hbound := normSq0S_le_card_of_component_bound (I := I) h x 2 basis hinv T
    (4 * δ) (by positivity) hcomp
  have hcard : (Fintype.card (Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x))) : ℝ) =
      (Module.finrank ℝ (TangentSpace I x) : ℝ) ^ 2 := by simp
  rw [hcard] at hbound
  change Real.sqrt (normSq0S (I := I) h x 2 T) ≤ _
  calc
    Real.sqrt (normSq0S (I := I) h x 2 T) ≤
        Real.sqrt ((Module.finrank ℝ (TangentSpace I x) : ℝ) ^ 2 * (4 * δ) ^ 2) :=
      Real.sqrt_le_sqrt hbound
    _ = 4 * (Module.finrank ℝ (TangentSpace I x) : ℝ) * δ := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _),
        Real.sqrt_sq (by positivity : 0 ≤ 4 * δ)]
      ring

end Quadratic

section Pointed

open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

private local instance zeroComparisonFlowC1 {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} (I := I3) D) : IsManifold I3 1 F.M :=
  IsManifold.of_le (I := I3) (M := F.M) (n := ∞) (by decide)


theorem eventually_pointed_zero_order_comparison
    {X : PointedFlowSeq.{u, 0, 0} (I := I3)}
    {L : PointedFlowData.{u, 0, 0} (I := I3) X.D} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := I3) X (L.atTime (I := I3) 0) phi)
    {kappa : ℝ} (hsource : ∀ i, KLim (I := I3) kappa (X.term i))
    (hlimit : KLim (I := I3) kappa L)
    {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) (K : Set L.M) (hK : IsCompact K)
    (hconv : ∀ t ∈ Icc a 0,
      ∃ C : MetricConvergenceData (I := I3) (Phi.atTime (L := L) t),
        ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData
          (I := I3) (Phi.atTime (L := L) t) k)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, Nonempty (MetricComparisonOn
      (fun s => L.S.base.metric s) (fun s => (X.term (phi i)).S.base.metric s)
      (Phi.map i) K (Icc a b) 0 ε) := by
  classical
  obtain ⟨G, J, hJzero, hJderiv, hG⟩ := exists_pointed_metric_error_time_jets
    Phi hlimit.carrier_eq hlimit.regular_eq
  let δ : ℝ := ε / 13
  have hδ : 0 < δ := div_pos hε (by norm_num)
  have hδε : δ ≤ ε := by dsimp only [δ]; linarith
  have hsmall : 12 * δ ≤ ε := by dsimp only [δ]; linarith
  filter_upwards [pointed_metric_quadratic_uniform_on_closed_time Phi hsource
    (hab.trans hb) K hK hconv δ hδ, hG K hK] with i hi hGi
  obtain ⟨U, _hU, hKU, _hUsource, hpair⟩ := hGi
  have hquadratic (t : ℝ) (ht : t ∈ Icc a b) (x : L.M) (hx : x ∈ K)
      (v : TangentSpace I3 x) :
      |(G i t).inner x v v - (L.S.base.metric t).inner x v v| ≤
        δ * (L.S.base.metric t).inner x v v := by
    rw [hpair t x (hKU hx) v v]
    exact (hi.2 t ⟨ht.1, ht.2.trans hb⟩ x hx v).trans
      (mul_le_mul_of_nonneg_left (hlimit.metric_inner_le (ht.2.trans hb) le_rfl x v) hδ.le)
  have hzeroBound (t : ℝ) (ht : t ∈ Icc a b) (x : L.M) (hx : x ∈ K) :
      tensor02CovDerivNormWith (I := I3) 0 (J i 0 t)
        (L.S.base.metric t) (L.S.base.metric t) x ≤ ε := by
    rw [hJzero i t]
    have h := metric_error_norm_le_of_quadratic_control (G i t) (L.S.base.metric t) x
      hδ.le (hquadratic t ht x hx)
    have hdim : Module.finrank ℝ (TangentSpace I3 x) = 3 := by
      change Module.finrank ℝ ThreeSpace = 3
      simp [ThreeSpace]
    rw [hdim] at h
    norm_num only [Nat.cast_ofNat] at h
    exact h.trans hsmall
  let jet : ℕ → ℝ → Tensor0SField (I := I3) (M := L.M) (n := ∞) 2 :=
    fun q t => if a = b ∧ q ≠ 0 then 0 else J i q t
  have hjzero (t : ℝ) : jet 0 t = J i 0 t := by simp only [jet, ne_eq, not_true_eq_false,
    and_false, ↓reduceIte]
  refine ⟨{
    pullback := fun t => metricTensorField (G i t)
    pullback_eq := ?_
    jet := jet
    jet_zero := ?_
    jet_succ := ?_
    equivalence := ?_
    close := ?_ }⟩
  · intro t x hx v
    exact (metricTensorField_apply (G i t) x v).trans
      (hpair t x (hKU hx) (v 0) (v 1))
  · intro t x v
    rw [hjzero t, hJzero i t]
    rfl
  · intro q t ht x _hx v
    by_cases heq : a = b
    · have htEq : t = a := by rw [← heq] at ht; exact le_antisymm ht.2 ht.1
      subst t
      have hz : jet (q + 1) a x v = 0 := by
        have htest : a = b ∧ q + 1 ≠ 0 := ⟨heq, Nat.add_one_ne_zero q⟩
        simp only [jet, ite_eq_left htest]
        rfl
      rw [hz]
      symm
      apply derivWithin_zero_of_not_accPt
      rw [← heq, Icc_self, accPt_iff_clusterPt, inf_principal]
      simp [ClusterPt]
    · have hab' : a < b := lt_of_le_of_ne hab heq
      have hjet (r : ℕ) (s : ℝ) : jet r s = J i r s := by simp only [jet, heq,
        false_and, ↓reduceIte]
      simp only [hjet]
      exact tensor_time_tower_derivWithin_Icc (J i) (hJderiv i) hab' hb q t ht x v
  · intro t ht x hx v
    have h := abs_le.mp (hquadratic t ht x hx v)
    have hnn : 0 ≤ (L.S.base.metric t).inner x v v := by
      by_cases hv : v = 0
      · subst v; simp
      · exact ((L.S.base.metric t).pos x v hv).le
    change (1 - ε) * (L.S.base.metric t).inner x v v ≤ (G i t).inner x v v ∧
      (G i t).inner x v v ≤ (1 + ε) * (L.S.base.metric t).inner x v v
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right hδε hnn]
  · intro p q hpq t ht x hx
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst p
    subst q
    rw [hjzero t]
    exact hzeroBound t ht x hx

end Pointed

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PointedZeroComparison.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PointedMixedComparison.lean ======
section



set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Filter Set DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

private local instance mixedComparisonC1 {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} (I := I3) D) : IsManifold I3 1 F.M :=
  IsManifold.of_le (I := I3) (M := F.M) (n := ∞) (by decide)

private theorem tensor02_covariant_norm_zero
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold I3 ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric I3 M) (a : ℕ) (x : M) :
    tensor02CovDerivNormWith (I := I3) a 0 g g x = 0 := by
  rw [tensor02CovDerivNormWith, tensor02_cov_deriv_eq_cov_deriv_of_field, covDerivOfField_zero_tensor]
  simp only [ContMDiffSection.coe_zero, Pi.zero_apply, normSq0S, inner0S,
    MetricFiberData.inner, map_zero, Real.sqrt_zero]


theorem eventually_pointed_mixed_comparison
    {X : PointedFlowSeq.{u, 0, 0} (I := I3)}
    {L : PointedFlowData.{u, 0, 0} (I := I3) X.D} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := I3) X (L.atTime (I := I3) 0) phi)
    {κ : ℝ} (hsource : ∀ i, KLim (I := I3) κ (X.term i))
    (hnormalized : ∀ i, (X.term i).S.scalar 0 (X.term i).basepoint = 1)
    (hlimit : KLim (I := I3) κ L)
    (hconv : ∀ t : ℝ, t ≤ 0 →
      ∃ C : MetricConvergenceData (I := I3) (Phi.atTime (L := L) t),
        ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData
          (I := I3) (Phi.atTime (L := L) t) k)
    {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) (K : Set L.M) (hK : IsCompact K)
    (order : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, Nonempty (MetricComparisonOn
      (fun s => L.S.base.metric s) (fun s => (X.term (phi i)).S.base.metric s)
      (Phi.map i) K (Icc a b) order ε) := by
  classical
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  obtain ⟨G, J, hJzero, hJderiv, hG, hbound⟩ :=
    exists_pointed_uniform_error_jets hdim Phi hsource hnormalized hlimit hconv
  let c : ℝ := min a (-1)
  have hc : c < 0 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have htimes : Icc a b ⊆ Icc c 0 := fun _ ht =>
    ⟨(min_le_left _ _).trans ht.1, ht.2.trans hb⟩
  have hclose : ∀ᶠ i in atTop, ∀ p q : Fin (order + 1), ∀ t ∈ Icc c 0, ∀ x ∈ K,
      tensor02CovDerivNormWith (I := I3) (p : ℕ) (J i (q : ℕ) t)
        (L.S.base.metric t) (L.S.base.metric t) x ≤ ε := by
    rw [Filter.eventually_all]
    intro p
    rw [Filter.eventually_all]
    intro q
    exact eventually_atTop.2 (hbound c hc K hK p q ε hε)
  filter_upwards [hclose, pointed_metric_quadratic_uniform_on_closed_time Phi hsource
    (hab.trans hb) K hK (fun t ht => hconv t ht.2) ε hε, hG K hK] with i hi hmetric hGi
  obtain ⟨U, _hU, hKU, _hUsource, hpair⟩ := hGi
  have hquadratic (t : ℝ) (ht : t ∈ Icc a b) (x : L.M) (hx : x ∈ K)
      (v : TangentSpace I3 x) :
      |(G i t).inner x v v - (L.S.base.metric t).inner x v v| ≤
        ε * (L.S.base.metric t).inner x v v := by
    rw [hpair t x (hKU hx) v v]
    exact (hmetric.2 t ⟨ht.1, ht.2.trans hb⟩ x hx v).trans
      (mul_le_mul_of_nonneg_left (hlimit.metric_inner_le (ht.2.trans hb) le_rfl x v) hε.le)
  let jet : ℕ → ℝ → Tensor0SField (I := I3) (M := L.M) (n := ∞) 2 :=
    fun q t => if a = b ∧ q ≠ 0 then 0 else J i q t
  have hjzero (t : ℝ) : jet 0 t = J i 0 t := by
    simp only [jet, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
  refine ⟨{
    pullback := fun t => metricTensorField (G i t)
    pullback_eq := ?_
    jet := jet
    jet_zero := ?_
    jet_succ := ?_
    equivalence := ?_
    close := ?_ }⟩
  · intro t x hx v
    exact (metricTensorField_apply (G i t) x v).trans
      (hpair t x (hKU hx) (v 0) (v 1))
  · intro t x v
    rw [hjzero t, hJzero i t]
    rfl
  · intro q t ht x _hx v
    by_cases heq : a = b
    · have htEq : t = a := by rw [← heq] at ht; exact le_antisymm ht.2 ht.1
      subst t
      have hz : jet (q + 1) a x v = 0 := by
        have htest : a = b ∧ q + 1 ≠ 0 := ⟨heq, Nat.add_one_ne_zero q⟩
        simp only [jet, ite_eq_left htest]
        rfl
      rw [hz]
      symm
      apply derivWithin_zero_of_not_accPt
      rw [← heq, Icc_self, accPt_iff_clusterPt, inf_principal]
      simp [ClusterPt]
    · have hab' : a < b := lt_of_le_of_ne hab heq
      have hjet (r : ℕ) (s : ℝ) : jet r s = J i r s := by
        simp only [jet, heq, false_and, ↓reduceIte]
      simp only [hjet]
      exact tensor_time_tower_derivWithin_Icc (J i) (hJderiv i) hab' hb q t ht x v
  · intro t ht x hx v
    have h := abs_le.mp (hquadratic t ht x hx v)
    change (1 - ε) * (L.S.base.metric t).inner x v v ≤ (G i t).inner x v v ∧
      (G i t).inner x v v ≤ (1 + ε) * (L.S.base.metric t).inner x v v
    constructor <;> nlinarith
  · intro p q hpq t ht x hx
    by_cases htest : a = b ∧ q ≠ 0
    · simp only [jet, ite_eq_left htest, tensor02_covariant_norm_zero]
      exact hε.le
    · simp only [jet, ite_eq_right htest]
      exact hi ⟨p, by omega⟩ ⟨q, by omega⟩ t (htimes ht) x hx

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PointedMixedComparison.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PreliminaryCompactness.lean ======
section



set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Filter Set DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

private local instance preliminaryCompactnessC1 {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} (I := I3) D) : IsManifold I3 1 F.M :=
  IsManifold.of_le (I := I3) (M := F.M) (n := ∞) (by decide)


theorem exists_preliminary_klim_compactness
    (X : PointedFlowSeq.{u, 0, 0} (I := I3))
    (hD : X.D = ancientTimeInterval) {κ : ℝ}
    (hsource : ∀ i, KLim (I := I3) κ (X.term i))
    (hbase : ∀ i, PointedFlowScalarAtBase (I := I3) (X.term i) 1) :
    ∃ (L : PointedFlowData.{u, 0, 0} (I := I3) X.D) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ Phi : PointedCGHMaps (I := I3) X (L.atTime (I := I3) 0) phi,
        KLim (I := I3) κ L ∧ PointedFlowScalarAtBase (I := I3) L 1 ∧
        (∀ t : ℝ, t ≤ 0 →
          ∃ C : MetricConvergenceData (I := I3) (Phi.atTime (L := L) t),
            ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData
              (I := I3) (Phi.atTime (L := L) t) k) ∧
        ∀ a b : ℝ, a ≤ b → b ≤ 0 → ∀ K : Set L.M, IsCompact K →
          ∀ order : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
            Nonempty (MetricComparisonOn
              (fun t => L.S.base.metric t) (fun t => (X.term (phi i)).S.base.metric t)
              (Phi.map i) K (Icc a b) order ε) := by
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  obtain ⟨L, phi, hphi, Phi, hL, hbaseL, hconv⟩ :=
    exists_normalized_klim_canonical_harnack_limit X hD hdim hsource hbase
  have hcanonical (t : ℝ) (ht : t ≤ 0) :=
    hconv t (by rw [hL.carrier_eq]; exact ht)
  refine ⟨L, phi, hphi, Phi, hL, hbaseL, hcanonical, ?_⟩
  intro a b hab hb K hK order ε hε
  exact eventually_pointed_mixed_comparison Phi hsource hbase hL hcanonical
    hab hb K hK order ε hε

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PreliminaryCompactness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/KLimFixedKappaCompactness.lean ======
section



set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Filter Set DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

attribute [local instance] terminalTrichotomyInhabited
  terminalTrichotomyLocallyPathConnected
  terminalTrichotomySemilocallySimplyConnected

private local instance fixedKappaCompactnessC1 {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} (I := I3) D) : IsManifold I3 1 F.M :=
  IsManifold.of_le (I := I3) (M := F.M) (n := ∞) (by decide)


theorem exists_fixed_kappa_compactness_of_rankOne
    (X : PointedFlowSeq.{u, 0, 0} (I := I3))
    (hD : X.D = ancientTimeInterval) {κ : ℝ}
    (hsource : ∀ i, KLim (I := I3) κ (X.term i))
    (hbase : ∀ i, PointedFlowScalarAtBase (I := I3) (X.term i) 1) :
    ∃ (L : PointedFlowData.{u, 0, 0} (I := I3) X.D) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ Phi : PointedCGHMaps (I := I3) X (L.atTime (I := I3) 0) phi,
        KLim (I := I3) κ L ∧ PointedFlowScalarAtBase (I := I3) L 1 ∧
        (∀ t : ℝ, t ≤ 0 →
          ∃ C : MetricConvergenceData (I := I3) (Phi.atTime (L := L) t),
            ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData
              (I := I3) (Phi.atTime (L := L) t) k) ∧
        (∀ a b : ℝ, a ≤ b → b ≤ 0 → ∀ K : Set L.M, IsCompact K →
          ∀ order : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
            Nonempty (MetricComparisonOn
              (fun t => L.S.base.metric t) (fun t => (X.term (phi i)).S.base.metric t)
              (Phi.map i) K (Icc a b) order ε)) ∧
        ((∀ _P : TerminalSurfaceProduct (I := I3) (L.S.base.metric 0),
            BddAbove (Set.range (L.S.scalar 0))) →
          IsAncientKappaSolution (I := I3) κ L) := by
  obtain ⟨L, phi, hphi, Phi, hL, hbaseL, hcanonical, hmixed⟩ :=
    exists_preliminary_klim_compactness X hD hsource hbase
  refine ⟨L, phi, hphi, Phi, hL, hbaseL, hcanonical, hmixed, fun hrankOne => ?_⟩
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  exact hL.isAncientKappaSolution_of_rankOne L hdim hrankOne


theorem klim_pointedLimit_noncompact {X : PointedFlowSeq.{u, 0, 0} (I := I3)}
    {L : PointedFlowData.{u, 0, 0} (I := I3) X.D} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := I3) X (L.atTime (I := I3) 0) phi)
    (hconnected : ∀ i : ℕ, ConnectedSpace (X.term i).M)
    (hnoncompact : ∀ i : ℕ, NoncompactSpace (X.term i).M) :
    NoncompactSpace L.M :=
  pointedLimit_noncompact_of_connected_noncompact_sources
    (Phi.atTime (L := L) 0) (fun k => hconnected (phi k)) (fun k => hnoncompact (phi k))

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/KLimFixedKappaCompactness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/KLimThreeDimensionalBounded.lean ======
section



set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

section General

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

local instance threeDimBoundedTopology : TopologicalSpace F.M := F.topology
local instance threeDimBoundedCharted : ChartedSpace H F.M := F.charted
local instance threeDimBoundedSmooth : IsManifold I ∞ F.M := F.smooth
local instance threeDimBoundedT2 : T2Space F.M := F.t2
local instance threeDimBoundedSigma : SigmaCompactSpace F.M := F.sigmaCompact

attribute [local instance] terminalTrichotomyInhabited
  terminalTrichotomyLocallyPathConnected
  terminalTrichotomySemilocallySimplyConnected


theorem KLim.rankOne_branch {kappa : ℝ} (hK : KLim (I := I) kappa F)
    (hdim : Module.finrank ℝ E = 3) :
    ∀ _P : TerminalSurfaceProduct (I := I) (F.S.base.metric 0),
      BddAbove (Set.range (F.S.scalar 0)) :=
  fun P => hK.rankOne_terminal_scalar_bddAbove hdim P


theorem KLim.three_terminal_scalar_bddAbove {kappa : ℝ}
    (hK : KLim (I := I) kappa F) (hdim : Module.finrank ℝ E = 3) :
    BddAbove (Set.range (F.S.scalar 0)) :=
  KLim.three_terminal_scalar_bddAbove_of_rankOne F hK hdim
    (hK.rankOne_branch F hdim)


theorem KLim.scalar_bounded {kappa : ℝ}
    (hK : KLim (I := I) kappa F) (hdim : Module.finrank ℝ E = 3) :
    ∃ C : ℝ, PointedFlowScalarBounded (I := I) F C :=
  KLim.scalar_bounded_of_rankOne F hK hdim (hK.rankOne_branch F hdim)


theorem KLim.isAncientKappaSolution {kappa : ℝ}
    (hK : KLim (I := I) kappa F) (hdim : Module.finrank ℝ E = 3) :
    IsAncientKappaSolution (I := I) kappa F :=
  KLim.isAncientKappaSolution_of_rankOne F hK hdim (hK.rankOne_branch F hdim)

end General

section FixedKappa

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  terminalTrichotomyInhabited terminalTrichotomyLocallyPathConnected
  terminalTrichotomySemilocallySimplyConnected


theorem exists_fixed_kappa_compactness
    (X : PointedFlowSeq.{u, 0, 0} (I := I3))
    (hD : X.D = ancientTimeInterval) {κ : ℝ}
    (hsource : ∀ i, KLim (I := I3) κ (X.term i))
    (hbase : ∀ i, PointedFlowScalarAtBase (I := I3) (X.term i) 1) :
    ∃ (L : PointedFlowData.{u, 0, 0} (I := I3) X.D) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ Phi : PointedCGHMaps (I := I3) X (L.atTime (I := I3) 0) phi,
        KLim (I := I3) κ L ∧ PointedFlowScalarAtBase (I := I3) L 1 ∧
        (∀ t : ℝ, t ≤ 0 →
          ∃ C : MetricConvergenceData (I := I3) (Phi.atTime (L := L) t),
            ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData
              (I := I3) (Phi.atTime (L := L) t) k) ∧
        (∀ a b : ℝ, a ≤ b → b ≤ 0 → ∀ K : Set L.M, IsCompact K →
          ∀ order : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
            Nonempty (MetricComparisonOn
              (fun t => L.S.base.metric t) (fun t => (X.term (phi i)).S.base.metric t)
              (Phi.map i) K (Icc a b) order ε)) ∧
        IsAncientKappaSolution (I := I3) κ L := by
  obtain ⟨L, phi, hphi, Phi, hKL, hbaseL, hconv, hcmp, himp⟩ :=
    exists_fixed_kappa_compactness_of_rankOne X hD hsource hbase
  refine ⟨L, phi, hphi, Phi, hKL, hbaseL, hconv, hcmp, himp ?_⟩
  intro P
  exact hKL.rankOne_terminal_scalar_bddAbove finrank_euclideanSpace_fin P

end FixedKappa

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/KLimThreeDimensionalBounded.lean ======
