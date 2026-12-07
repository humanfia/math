-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/CenterMap/Construction/ChartSolution.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/Source/CageScale.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/CenterMap/Construction/Extension.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/Construction/Branch.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.ChartFamily
import Submission.DG.Geometry.Compactness.CheegerGromov.CenterOfMass.NormalCoordinates.Hessian
import Submission.DG.Geometry.Compactness.CheegerGromov.Gluing.CenterMap.Indexing
import Submission.DG.Geometry.Compactness.CheegerGromov.Gluing.Partition.Basic
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Bounds
import Submission.DG.Analysis.Calculus.Inverse.MovingImplicit
import Submission.DG.Geometry.Compactness.CheegerGromov.CenterOfMass.Average.TwoParameterConvergence
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.DiagonalInverse.Branch

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/CenterMap/Construction/ChartSolution.lean ======
section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Bundle Manifold Set TopologicalSpace
open scoped ContDiff Manifold NNReal Topology

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

def HasChartCenterOfMassSolution
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (p : Y.M) (c : NormalChartAt (I := I) Y p)
    {q : NNReal} {delta : Real}
    {ι : Type} [Fintype ι]
    (mu : ι → Real) (points : ι → Y.M)
    (join : Y.M → Y.M → Real → Y.M) (x : Y.M) (rad : Real)
    (hcm :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : IsManifold I 1 Y.M := IsManifold.of_le
        (I := I) (M := Y.M) (n := ∞) (by decide)
      letI : SigmaCompactSpace Y.M := Y.sigmaCompact
      letI : T2Space Y.M := Y.t2
      letI : ConnectedSpace Y.M := hconn
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      letI : TopologicalSpace.MetrizableSpace Y.M :=
        Manifold.metrizableSpace I Y.M
      letI : T3Space Y.M := inferInstance
      letI : RiemannianBundle
          (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle (I := I)
      letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
        Y.riemInner (I := I)
      letI : IsContinuousRiemannianBundle E
          (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
      letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
      letI : CompleteSpace Y.M :=
        MetricComplete.complete (I := I) Y hcomplete
      letI : MetricSpace Y.M :=
        HopfRinow.riemMetricSpace (I := I) (M := Y.M)
      CenterOfMassConditions (I := I) Y.metric mu points join x rad) : Prop :=
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  letI : SigmaCompactSpace Y.M := Y.sigmaCompact
  letI : T2Space Y.M := Y.t2
  letI : ConnectedSpace Y.M := hconn
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  letI : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  letI : T3Space Y.M := inferInstance
  letI : RiemannianBundle
      (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle (I := I)
  letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  letI : IsContinuousRiemannianBundle E
      (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
  letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
  letI : CompleteSpace Y.M :=
    MetricComplete.complete (I := I) Y hcomplete
  letI : MetricSpace Y.M :=
    HopfRinow.riemMetricSpace (I := I) (M := Y.M)
  ∃ (hq : 0 < q)
      (e : OpenPartialHomeomorph (E × E) (E × E))
      (he : IsNormalDiag (I := I) Y hcomplete hconn p q delta e (c := c)),
    NormalDiagFence (I := I) Y p q e (c := c) ∧
      let B := IsNormalDiag.toBranch (I := I) Y hcomplete hconn p hq he
      let y := centerOfMass (I := I) Y.metric mu points join x rad hcm
      let z := c.inv y
      let xi : ι → E := fun i ↦ c.inv (points i)
      y ∈ c.restrictBall.target ∧
        HasCenterOfMassChartSolution (I := I) Y.metric (normal_enorm (I := I) Y)
          p c B z (mu, xi)

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/CenterMap/Construction/ChartSolution.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/Source/CageScale.lean ======
section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Bundle Manifold Set TopologicalSpace
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Riemannian

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]


theorem aliveSlots_tail
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real) :
    ∀ᶠ k in Filter.atTop, ∀ gamma : Fin (pb.A r),
      (seqCenter hd D P (L.φ k) (gamma : Nat)).isSome =
        L.alive (gamma : Nat) :=
  Filter.eventually_all.mpr fun gamma => L.alive_eventually (gamma : Nat)


theorem hat_mem_live
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real)
    {k : Nat} {gamma : Fin (pb.A r)} {x : (X.obj (L.φ k)).M}
    (hstable : (seqCenter hd D P (L.φ k) (gamma : Nat)).isSome =
      L.alive (gamma : Nat))
    (hx : x ∈ NetLimitData.hatBall (I := I) (X := X) hd D P L pb r k gamma) :
    L.alive (gamma : Nat) = true := by
  cases hc : seqCenter hd D P (L.φ k) (gamma : Nat) with
  | none => simp [NetLimitData.hatBall, hc] at hx
  | some c => simpa [hc] using hstable.symm


theorem hat_dist_centerD
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real)
    {k : Nat} {gamma : Fin (pb.A r)} {x : (X.obj (L.φ k)).M}
    (hx : x ∈ NetLimitData.hatBall (I := I) (X := X) hd D P L pb r k gamma) :
    letI : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
    dist x (seqCenterD (I := I) hd P L k (gamma : Nat)) <
      4 * L.lamInf (gamma : Nat) := by
  let : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
  cases hc : seqCenter hd D P (L.φ k) (gamma : Nat) with
  | none => simp [NetLimitData.hatBall, hc] at hx
  | some c => simpa [NetLimitData.hatBall, seqCenterD, hc] using hx


theorem seqCenterD_dist_le
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (hre : hd.RealizesDistance) (L : NetLimitData hd D P)
    (gamma : Nat) (hgamma : L.alive gamma = true) :
    ∀ᶠ k in Filter.atTop,
      hd.dist (L.φ k) (seqCenterD (I := I) hd P L k gamma)
          (X.obj (L.φ k)).basepoint ≤
        2 * hd.lambda D 0 * (gamma : Real) := by
  filter_upwards [seqCenterD_live (I := I) hd P L gamma hgamma] with k hk
  let : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
  have : ProperSpace (X.obj (L.φ k)).M := (P (L.φ k)).proper
  rw [← ProperMetricOn.dist_eq hd hre P (L.φ k)]
  have hr : seqRadius hd D P (L.φ k) gamma =
      dist (seqCenterD (I := I) hd P L k gamma)
        (X.obj (L.φ k)).basepoint := by
    unfold seqRadius
    exact OrderedNet.netRadius_of_center _ _ _ gamma hk
  rw [← hr]
  exact (seqRadius_mem hd hD P (L.φ k) gamma).2


theorem seqCenterD_rInf_lt
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (hre : hd.RealizesDistance) (L : NetLimitData hd D P) (gamma : Nat) :
    ∀ᶠ k in Filter.atTop,
      hd.dist (L.φ k) (seqCenterD (I := I) hd P L k gamma)
          (X.obj (L.φ k)).basepoint < L.rInf gamma + 1 := by
  have hrad : ∀ᶠ k in Filter.atTop,
      seqRadius hd D P (L.φ k) gamma < L.rInf gamma + 1 :=
    (L.tendsto gamma).eventually (Iio_mem_nhds (by linarith))
  filter_upwards [hrad] with k hk
  let : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
  rw [← ProperMetricOn.dist_eq hd hre P (L.φ k),
    ← seqCenterD_dist_eq (I := I) hd P L k gamma]
  exact hk


theorem liveCenters_rInf
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (hre : hd.RealizesDistance) (L : NetLimitData hd D P)
    (pb : hd.PackingBound D) (r : Real) :
    ∀ᶠ k in Filter.atTop, ∀ gamma : LiveSlot (I := I) L pb r,
      hd.dist (L.φ k) (seqCenterD (I := I) hd P L k (gamma.1 : Nat))
          (X.obj (L.φ k)).basepoint < L.rInf (gamma.1 : Nat) + 1 :=
  Filter.eventually_all.mpr fun gamma =>
    seqCenterD_rInf_lt (I := I) hd P hre L (gamma.1 : Nat)


theorem lamInf_lt_halfMin
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) {D aMin : Real} (hD : 0 < D)
    (hphys : 8 * Real.exp hd.C < aMin * D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (gamma : Nat) :
    4 * L.lamInf gamma <
      (aMin * hd.mu (L.rInf gamma + 1)) / 2 := by
  have hratio : hd.lambda D (L.rInf gamma) ≤
      Real.exp hd.C * hd.lambda D (L.rInf gamma + 1) := by
    simpa only [mul_one] using hd.lambda_exp_le hD
      (s := L.rInf gamma + 1) (t := L.rInf gamma) (d := 1) (by linarith)
  have hhat : (8 * Real.exp hd.C) * hd.lambda D (L.rInf gamma + 1) <
      aMin * hd.mu (L.rInf gamma + 1) := by
    rw [InjectivityRadiusDecay.lambda]
    calc
      (8 * Real.exp hd.C) * (hd.mu (L.rInf gamma + 1) / D) =
          ((8 * Real.exp hd.C) / D) * hd.mu (L.rInf gamma + 1) := by ring
      _ < aMin * hd.mu (L.rInf gamma + 1) :=
        mul_lt_mul_of_pos_right ((div_lt_iff₀ hD).2 hphys)
          (hd.mu_pos (L.rInf gamma + 1))
  calc
    4 * L.lamInf gamma = 4 * hd.lambda D (L.rInf gamma) := rfl
    _ ≤ 4 * (Real.exp hd.C * hd.lambda D (L.rInf gamma + 1)) :=
      mul_le_mul_of_nonneg_left hratio (by norm_num)
    _ = ((8 * Real.exp hd.C) * hd.lambda D (L.rInf gamma + 1)) / 2 := by ring
    _ < (aMin * hd.mu (L.rInf gamma + 1)) / 2 :=
      div_lt_div_of_pos_right hhat (by norm_num)


theorem exists_cage_radius
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) {D aMin : Real} (hD : 0 < D)
    (haMin : 0 < aMin)
    (hphys : 8 * Real.exp hd.C < aMin * D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (gamma : Nat)
    (eps : Real) (heps : 0 < eps) :
    ∃ rad : Real, 0 < rad ∧ rad < eps ∧
      ENNReal.ofReal (4 * L.lamInf gamma + 6 * rad) <
        ENNReal.ofReal ((aMin * hd.mu (L.rInf gamma + 1)) / 2) := by
  let rho := aMin * hd.mu (L.rInf gamma + 1)
  let gap := rho / 2 - 4 * L.lamInf gamma
  have hgap : 0 < gap := by
    dsimp only [gap, rho]
    linarith [lamInf_lt_halfMin hd hD hphys P L gamma]
  let rad := min (gap / 12) (eps / 2)
  have hrad : 0 < rad := by
    dsimp only [rad]
    exact lt_min (div_pos hgap (by norm_num)) (div_pos heps (by norm_num))
  have hradGap : rad ≤ gap / 12 := min_le_left _ _
  have hradEps : rad ≤ eps / 2 := min_le_right _ _
  have hreal : 4 * L.lamInf gamma + 6 * rad < rho / 2 := by
    dsimp only [gap] at hradGap
    nlinarith
  refine ⟨rad, hrad, by linarith, ?_⟩
  exact (ENNReal.ofReal_lt_ofReal_iff
    (div_pos (mul_pos haMin (hd.mu_pos _)) (by norm_num))).2 (by
      simpa only [rho] using hreal)


theorem eventually_cage_radius_bound
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) {D aMin : Real} (hD : 0 < D)
    (haMin : 0 < aMin) (hphys : 8 * Real.exp hd.C < aMin * D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real) (n : Nat)
    (s : Set (X.obj (L.φ n)).M)
    (radSeq : Nat → Nat → (X.obj (L.φ n)).M → Real)
    (htail : ∀ epsilon > 0, ∃ N : Nat,
      ∀ a ≥ N, ∀ b ≥ N, ∀ x ∈ s, radSeq a b x < epsilon) :
    ∃ N : Nat, ∀ a ≥ N, ∀ b ≥ N, ∀ x ∈ s,
      ∀ gamma : LiveSlot (I := I) L pb r,
        ENNReal.ofReal
            (4 * L.lamInf (gamma.1 : Nat) + 2 * radSeq a b x) <
          ENNReal.ofReal
            ((aMin * hd.mu (L.rInf (gamma.1 : Nat) + 1)) / 2) := by
  classical
  let epsilon : LiveSlot (I := I) L pb r → Real := fun gamma =>
    ((aMin * hd.mu (L.rInf (gamma.1 : Nat) + 1)) / 2 -
      4 * L.lamInf (gamma.1 : Nat)) / 2
  have hepsilon : ∀ gamma : LiveSlot (I := I) L pb r, 0 < epsilon gamma := by
    intro gamma
    dsimp only [epsilon]
    nlinarith [lamInf_lt_halfMin hd hD hphys P L (gamma.1 : Nat)]
  choose N hN using fun gamma : LiveSlot (I := I) L pb r =>
    htail (epsilon gamma) (hepsilon gamma)
  let Nmax : Nat := Finset.univ.sup N
  refine ⟨Nmax, ?_⟩
  intro a ha b hb x hx gamma
  have hgamma : N gamma ≤ Nmax :=
    Finset.le_sup (s := Finset.univ) (f := N) (Finset.mem_univ gamma)
  have hrad := hN gamma a (hgamma.trans ha) b (hgamma.trans hb) x hx
  have hreal : 4 * L.lamInf (gamma.1 : Nat) + 2 * radSeq a b x <
      (aMin * hd.mu (L.rInf (gamma.1 : Nat) + 1)) / 2 := by
    dsimp only [epsilon] at hrad
    linarith
  exact (ENNReal.ofReal_lt_ofReal_iff
    (div_pos (mul_pos haMin (hd.mu_pos _)) (by norm_num))).2 hreal

theorem liveCenters_dist_le
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (hre : hd.RealizesDistance) (L : NetLimitData hd D P)
    (pb : hd.PackingBound D) (r : Real) :
    ∀ᶠ k in Filter.atTop, ∀ gamma : LiveSlot (I := I) L pb r,
      hd.dist (L.φ k) (seqCenterD (I := I) hd P L k (gamma.1 : Nat))
          (X.obj (L.φ k)).basepoint ≤
        2 * hd.lambda D 0 * (gamma.1 : Real) :=
  Filter.eventually_all.mpr fun gamma =>
    seqCenterD_dist_le (I := I) hd hD P hre L (gamma.1 : Nat) gamma.2

theorem liveCenters_cage
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (hre : hd.RealizesDistance) (L : NetLimitData hd D P)
    (pb : hd.PackingBound D) (r : Real) :
    ∀ᶠ k in Filter.atTop, ∀ gamma : LiveSlot (I := I) L pb r,
      hd.dist (L.φ k) (seqCenterD (I := I) hd P L k (gamma.1 : Nat))
          (X.obj (L.φ k)).basepoint ≤
        2 * hd.lambda D 0 * (pb.A r : Real) := by
  filter_upwards [liveCenters_dist_le hd hD P hre L pb r] with k hk
  intro gamma
  refine (hk gamma).trans ?_
  apply mul_le_mul_of_nonneg_left
  · exact_mod_cast Nat.le_of_lt gamma.1.isLt
  · exact (mul_pos (by norm_num) (hd.lambda_pos hD 0)).le

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/Source/CageScale.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/CenterMap/Construction/Extension.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Set Bundle Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [ConnectedSpace M] [T3Space M]

noncomputable def centerConfigurationOn
    (g : SmoothRiemannianMetric I M) (p : M) {ι : Type} [Fintype ι]
    (join : M -> M -> Real -> M) (r : Real)
    (V : Set ((ι -> Real) × (ι -> E)))
    (h : forall params, params ∈ V ->
      CenterOfMassConditions (I := I) g params.1
        (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i))
        join p r) :
    ((ι -> Real) × (ι -> E)) -> M :=
  centerAverageOn (I := I) g V (fun params => params.1)
    (fun params i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i))
    join (fun _ => p) (fun _ => r) (fun _ => p) h

noncomputable def chartCenterOn
    (g : SmoothRiemannianMetric I M) (p : M) {ι : Type} [Fintype ι]
    (join : M -> M -> Real -> M) (r : Real)
    (V : Set ((ι -> Real) × (ι -> E)))
    (h : forall params, params ∈ V ->
      CenterOfMassConditions (I := I) g params.1
        (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i))
        join p r)
    (params : (ι -> Real) × (ι -> E)) : E :=
  NormalCoordinates.normalChartAt (I := I) g p (centerConfigurationOn (I := I) g p join r V h params)

theorem centerConfigurationOn_eq
    (g : SmoothRiemannianMetric I M) (p : M) {ι : Type} [Fintype ι]
    (join : M -> M -> Real -> M) (r : Real)
    {V : Set ((ι -> Real) × (ι -> E))}
    (h : forall params, params ∈ V ->
      CenterOfMassConditions (I := I) g params.1
        (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i))
        join p r)
    {params : (ι -> Real) × (ι -> E)} (hparams : params ∈ V) :
    centerConfigurationOn (I := I) g p join r V h params =
      centerOfMass (I := I) g params.1
        (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i))
        join p r (h params hparams) := by
  exact centerAverage.on_eq (I := I) (g := g)
    (μ := fun q : (ι -> Real) × (ι -> E) => q.1)
    (points := fun q i => (NormalCoordinates.normalChartAt (I := I) g p).symm (q.2 i))
    (join := join) (p := fun _ => p) (r := fun _ => r) (qstar := fun _ => p)
    h hparams

section SmoothDomain

variable [hRiemannianBundle : RiemannianBundle (fun x : M => TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem centerOfMass_normalChartCenterOfMassEquationWithBranch_eq_zero
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (B : DiagonalInverseBranch (I := I) g hEnorm p)
    {ι : Type} [Fintype ι] (mu : ι -> Real) (xi : ι -> E)
    (join : M -> M -> Real -> M) (r : Real)
    (h : CenterOfMassConditions (I := I) g mu
      (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))
      join p r)
    (hcenter : centerOfMass (I := I) g mu
      (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))
      join p r h ∈ (NormalCoordinates.normalChartAt (I := I) g p).source)
    (hdiff :
      letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
        ⟨g.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
        ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
      letI : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
      ∀ i : ι, MDifferentiableAt I 𝓘(Real, Real)
        (CenterOfMass.halfSqDist
          ((NormalCoordinates.normalChartAt (I := I) g p).symm (xi i)))
        (centerOfMass (I := I) g mu
          (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
          join p r h))
    (hsrc :
      letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
        ⟨g.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
        ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
      letI : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
      ∀ i : ι, (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i) ∈
        (NormalCoordinates.normalChartAt (I := I) g
          (centerOfMass (I := I) g mu
            (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
            join p r h)).source)
    (hsmall :
      letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
        ⟨g.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
        ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
      letI : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
      ∀ i : ι,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i) ≠
          centerOfMass (I := I) g mu
            (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
            join p r h ->
        Real.sqrt
          (g.inner
            (centerOfMass (I := I) g mu
              (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
              join p r h)
            (NormalCoordinates.normalChartAt (I := I) g
              (centerOfMass (I := I) g mu
                (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
                join p r h)
              ((NormalCoordinates.normalChartAt (I := I) g p).symm (xi i)) : E)
            (NormalCoordinates.normalChartAt (I := I) g
              (centerOfMass (I := I) g mu
                (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
                join p r h)
              ((NormalCoordinates.normalChartAt (I := I) g p).symm (xi i)) : E)) <
          centerOfMass.equationRadius (I := I) h)
    (hread : ∀ i,
      (centerOfMass (I := I) g mu
          (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
          join p r h,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i)) ∈ B.coordinateDomain)
    (hreal : ∀ i,
      Real.sqrt
        (g.inner
          (centerOfMass (I := I) g mu
            (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
            join p r h)
          (B.inv
            (centerOfMass (I := I) g mu
                (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
                join p r h,
              (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))).snd
          (B.inv
            (centerOfMass (I := I) g mu
                (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
                join p r h,
              (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))).snd) <
        expDiffeoRadius (I := I) g hEnorm
          (centerOfMass (I := I) g mu
            (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
            join p r h)) :
    normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B
      (NormalCoordinates.normalChartAt (I := I) g p
        (centerOfMass (I := I) g mu
          (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))
          join p r h))
      (mu, xi) = 0 := by
  let c := centerOfMass (I := I) g mu
    (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))
    join p r h
  obtain ⟨i₀, _⟩ := h.μ_pos
  have hbase : c ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    with_unfolding_all exact (hread i₀).2
  have hpt (i : ι) :
      B.inv (c, (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i)) =
        (⟨c, (show TangentSpace I c from
          (NormalCoordinates.normalChartAt (I := I) g c
            ((NormalCoordinates.normalChartAt (I := I) g p).symm (xi i)) : E))⟩ :
          TangentBundle I M) := by
    exact B.inv_eq_normal_lt (hread i).1 (hreal i)
  have hbook := centerOfMass.expInv_equation_of_lt (I := I) h hdiff hsrc hsmall
  have hcoordinates := (weighted_diagonalInverseCoordinates_sum_eq_zero_iff (I := I) g hEnorm p B mu c
    (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))
    hbase hpt).2 hbook
  have hdecode : (NormalCoordinates.normalChartAt (I := I) g p).symm
      (NormalCoordinates.normalChartAt (I := I) g p c) = c :=
    (NormalCoordinates.normalChartAt (I := I) g p).left_inv hcenter
  unfold normalChartCenterOfMassEquationWithBranch
  rw [hdecode]
  exact hcoordinates

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem centerOfMass_normalChartCenterOfMassEquationStandard_eq_zero
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) {ι : Type} [Fintype ι] (mu : ι -> Real) (xi : ι -> E)
    (join : M -> M -> Real -> M) (r : Real)
    (h : CenterOfMassConditions (I := I) g mu
      (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))
      join p r)
    (hcenter : centerOfMass (I := I) g mu
      (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))
      join p r h ∈ (NormalCoordinates.normalChartAt (I := I) g p).source)
    (hdiff :
      letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
        ⟨g.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
        ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
      letI : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
      ∀ i : ι, MDifferentiableAt I 𝓘(Real, Real)
        (CenterOfMass.halfSqDist
          ((NormalCoordinates.normalChartAt (I := I) g p).symm (xi i)))
        (centerOfMass (I := I) g mu
          (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
          join p r h))
    (hsrc :
      letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
        ⟨g.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
        ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
      letI : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
      ∀ i : ι, (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i) ∈
        (NormalCoordinates.normalChartAt (I := I) g
          (centerOfMass (I := I) g mu
            (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
            join p r h)).source)
    (hsmall :
      letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
        ⟨g.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
        ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
      letI : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
      ∀ i : ι,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i) ≠
          centerOfMass (I := I) g mu
            (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
            join p r h ->
        Real.sqrt
          (g.inner
            (centerOfMass (I := I) g mu
              (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
              join p r h)
            (NormalCoordinates.normalChartAt (I := I) g
              (centerOfMass (I := I) g mu
                (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
                join p r h)
              ((NormalCoordinates.normalChartAt (I := I) g p).symm (xi i)) : E)
            (NormalCoordinates.normalChartAt (I := I) g
              (centerOfMass (I := I) g mu
                (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
                join p r h)
              ((NormalCoordinates.normalChartAt (I := I) g p).symm (xi i)) : E)) <
          centerOfMass.equationRadius (I := I) h)
    (hbase : centerOfMass (I := I) g mu
      (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))
      join p r h ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (hproj : ∀ i,
      (diagExpInv (I := I) g hEnorm p
        (centerOfMass (I := I) g mu
            (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
            join p r h,
          (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))).proj =
        centerOfMass (I := I) g mu
          (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
          join p r h)
    (hintr : ∀ i,
      expMapIntrinsic (I := I) g hEnorm
        (centerOfMass (I := I) g mu
          (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
          join p r h)
        (diagExpInv (I := I) g hEnorm p
          (centerOfMass (I := I) g mu
              (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
              join p r h,
            (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))).snd =
          (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))
    (hreal : ∀ i,
      Real.sqrt
        (g.inner
          (centerOfMass (I := I) g mu
            (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
            join p r h)
          (diagExpInv (I := I) g hEnorm p
            (centerOfMass (I := I) g mu
                (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
                join p r h,
              (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))).snd
          (diagExpInv (I := I) g hEnorm p
            (centerOfMass (I := I) g mu
                (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
                join p r h,
              (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))).snd) <
        expDiffeoRadius (I := I) g hEnorm
          (centerOfMass (I := I) g mu
            (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
            join p r h)) :
    normalChartCenterOfMassEquationStandard (I := I) g hEnorm p
      (NormalCoordinates.normalChartAt (I := I) g p
        (centerOfMass (I := I) g mu
          (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))
          join p r h))
      (mu, xi) = 0 := by
  let c := centerOfMass (I := I) g mu
    (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))
    join p r h
  have hbook := centerOfMass.expInv_equation_of_lt (I := I) h hdiff hsrc hsmall
  have hpt (i : ι) := diagInv_eq_normal_lt (I := I) g hEnorm p c
    ((NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))
    (hproj i) (hintr i) (hreal i)
  have hcoordinates := (weighted_trivialized_diagExpInv_sum_eq_zero_iff (I := I) g hEnorm p mu c
    (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))
    hbase hpt).2 hbook
  have hdecode : (NormalCoordinates.normalChartAt (I := I) g p).symm
      (NormalCoordinates.normalChartAt (I := I) g p c) = c :=
    (NormalCoordinates.normalChartAt (I := I) g p).left_inv hcenter
  unfold normalChartCenterOfMassEquationStandard
  rw [hdecode]
  exact hcoordinates

omit [T3Space M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [ConnectedSpace M] in
theorem exists_center_of_mass_equation_extension_with_branch
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (D : DiagonalInverseBranch (I := I) g hEnorm p)
    {ι : Type} [Fintype ι]
    {A B : Set ((ι -> Real) × (ι -> E))} (hA : IsCompact A) (hAB : A ⊆ B)
    (c : ((ι -> Real) × (ι -> E)) -> E) (hc : ContinuousOn c B)
    (hzero : ∀ params ∈ B,
      normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p D (c params) params = 0)
    (hjoint : ∀ params ∈ A, ContDiffAt Real 1
      (fun w : E × ((ι -> Real) × (ι -> E)) =>
        normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p D w.1 w.2) (c params, params))
    (hinv : ∀ params ∈ A, ∃ L : E ≃L[Real] E,
      HasFDerivAt
        (fun z : E => normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p D z params)
        (L : E →L[Real] E) (c params)) :
    ∃ (T : Set (E × ((ι -> Real) × (ι -> E))))
        (V : Set ((ι -> Real) × (ι -> E)))
        (z : ((ι -> Real) × (ι -> E)) -> E),
      IsOpen T ∧ IsOpen V ∧
      (∀ params ∈ A, (c params, params) ∈ T) ∧
      Set.InjOn
        (fun w : E × ((ι -> Real) × (ι -> E)) =>
          (normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p D w.1 w.2, w.2)) T ∧
      A ⊆ V ∧ ContinuousOn z V ∧
      (∀ params ∈ V, normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p D (z params) params = 0) ∧
      Set.EqOn z c (B ∩ V) := by
  apply Analysis.exists_root_extension_of_local_homeomorph
    (G := fun z params => normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p D z params)
    hA hAB c hc hzero
  intro params hparams
  exact existsPinnedLocal
    (fun z params => normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p D z params)
    (c params) params one_ne_zero (hjoint params hparams) (hinv params hparams)

omit [T3Space M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [ConnectedSpace M] in
theorem exists_center_of_mass_equation_extension
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) {ι : Type} [Fintype ι]
    {A B : Set ((ι -> Real) × (ι -> E))} (hA : IsCompact A) (hAB : A ⊆ B)
    (c : ((ι -> Real) × (ι -> E)) -> E) (hc : ContinuousOn c B)
    (hzero : ∀ params ∈ B,
      normalChartCenterOfMassEquationStandard (I := I) g hEnorm p (c params) params = 0)
    (hjoint : ∀ params ∈ A, ContDiffAt Real 1
      (fun w : E × ((ι -> Real) × (ι -> E)) =>
        normalChartCenterOfMassEquationStandard (I := I) g hEnorm p w.1 w.2) (c params, params))
    (hinv : ∀ params ∈ A, ∃ L : E ≃L[Real] E,
      HasFDerivAt
        (fun z : E => normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z params)
        (L : E →L[Real] E) (c params)) :
    ∃ (T : Set (E × ((ι -> Real) × (ι -> E))))
        (V : Set ((ι -> Real) × (ι -> E)))
        (z : ((ι -> Real) × (ι -> E)) -> E),
      IsOpen T ∧ IsOpen V ∧
      (∀ params ∈ A, (c params, params) ∈ T) ∧
      Set.InjOn
        (fun w : E × ((ι -> Real) × (ι -> E)) =>
          (normalChartCenterOfMassEquationStandard (I := I) g hEnorm p w.1 w.2, w.2)) T ∧
      A ⊆ V ∧ ContinuousOn z V ∧
      (∀ params ∈ V, normalChartCenterOfMassEquationStandard (I := I) g hEnorm p (z params) params = 0) ∧
      Set.EqOn z c (B ∩ V) := by
  apply Analysis.exists_root_extension_of_local_homeomorph
    (G := fun z params => normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z params)
    hA hAB c hc hzero
  intro params hparams
  exact existsPinnedLocal
    (fun z params => normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z params)
    (c params) params one_ne_zero (hjoint params hparams) (hinv params hparams)

omit [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem chartCenterOn_cont
    (g : SmoothRiemannianMetric I M) (p : M) {ι : Type} [Fintype ι]
    (join : M -> M -> Real -> M) (r : Real)
    (V : Set ((ι -> Real) × (ι -> E)))
    (h : ∀ params, params ∈ V ->
      CenterOfMassConditions (I := I) g params.1
        (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i))
        join p r)
    (hpts : Continuous (fun params : V => fun i =>
      (NormalCoordinates.normalChartAt (I := I) g p).symm (params.1.2 i)))
    (hsrc : ∀ params : V,
      centerOfMass (I := I) g params.1.1
        (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.1.2 i))
        join p r (h params params.2) ∈
          (NormalCoordinates.normalChartAt (I := I) g p).source) :
    ContinuousOn (chartCenterOn (I := I) g p join r V h) V := by
  let _ := hRiemannianBundle
  rw [continuousOn_iff_continuous_domRestrict]
  let H : ∀ params : V,
      CenterOfMassConditions (I := I) g params.1.1
        (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.1.2 i))
        join p r := fun params => h params params.2
  let f : V -> E := fun params =>
    NormalCoordinates.normalChartAt (I := I) g p
      (centerOfMass (I := I) g params.1.1
        (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.1.2 i))
        join p r (H params))
  have hf : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro params
    have hμ : Continuous (fun q : V => q.1.1) :=
      continuous_fst.comp continuous_subtype_val
    have hcm := centerOfMass_cont (I := I) g
      (fun q : V => q.1.1)
      (fun q : V => fun i =>
        (NormalCoordinates.normalChartAt (I := I) g p).symm (q.1.2 i))
      join p r params H hμ hpts
    have hchart : ContinuousAt
        (fun q : M => (NormalCoordinates.normalChartAt (I := I) g p q : E))
        (centerOfMass (I := I) g params.1.1
          (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm
            (params.1.2 i)) join p r (H params)) :=
      (NormalCoordinates.normalChartAt (I := I) g p).contMDiffOn_toFun.continuousOn.continuousAt
        ((NormalCoordinates.normalChartAt (I := I) g p).open_source.mem_nhds
          (hsrc params))
    exact hchart.tendsto.comp hcm
  have heq : V.domRestrict (chartCenterOn (I := I) g p join r V h) = f := by
    funext params
    change NormalCoordinates.normalChartAt (I := I) g p
      (centerConfigurationOn (I := I) g p join r V h params) = f params
    rw [centerConfigurationOn_eq (I := I) g p join r h params.2]
  rw [heq]
  exact hf

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem center_of_mass_equation_extension_with_branch_contDiffOn
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : forall (x : M) (w : TangentSpace I x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (p : M) (B : DiagonalInverseBranch (I := I) g hEnorm p)
    {ι : Type} [Fintype ι]
    (z : ((ι -> Real) × (ι -> E)) -> E)
    {V : Set ((ι -> Real) × (ι -> E))} (hV : IsOpen V)
    (hchz : ∀ params0 ∈ V, forall n : Nat, ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun z : E => (NormalCoordinates.normalChartAt (I := I) g p).symm z)
      (z params0))
    (hchxi : ∀ params0 ∈ V, forall n : Nat, forall i, ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun xi : E => (NormalCoordinates.normalChartAt (I := I) g p).symm xi)
      (params0.2 i))
    (hsm : ∀ params0 ∈ V, forall n : Nat, forall i,
      ContMDiffAt (I.prod I) 𝓘(ℝ, E) (n : ℕ∞)
        (fun yq : M × M => B.diagonalInverseCoordinates yq)
        ((NormalCoordinates.normalChartAt (I := I) g p).symm (z params0),
          (NormalCoordinates.normalChartAt (I := I) g p).symm (params0.2 i)))
    (hinv : ∀ params0 ∈ V, exists L : E ≃L[Real] E,
      HasFDerivAt (fun z : E => normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B z params0)
        (L : E →L[Real] E) (z params0))
    (hzero : ∀ params0 ∈ V,
      normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B (z params0) params0 = 0)
    (hzcont : ContinuousOn z V) :
    ContDiffOn Real (∞ : WithTop ℕ∞) z V := by
  rw [contDiffOn_infty]
  intro n params0 hparams
  have hsolves : ∀ᶠ eventuallyParams in nhds params0,
      normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B (z eventuallyParams) eventuallyParams = 0 := by
    filter_upwards [hV.mem_nhds hparams] with params hparamsV
    exact hzero params hparamsV
  have hcont : Filter.Tendsto z (nhds params0) (nhds (z params0)) :=
    (hzcont.continuousAt (hV.mem_nhds hparams)).tendsto
  obtain ⟨f, _hf0, hfcd, _hfsolves, huniq⟩ :=
    normalChartCenterOfMassEquationWithBranch_implicitFunction_contDiffAt (I := I) g hEnorm p B (z params0) params0
      (max 1 n) (le_max_left 1 n)
    (hchz params0 hparams (max 1 n))
    (hchxi params0 hparams (max 1 n))
    (hsm params0 hparams (max 1 n))
    (hinv params0 hparams) (hzero params0 hparams)
  have huniq' := (hcont.prodMk_nhds Filter.tendsto_id).eventually huniq
  have hid : z =ᶠ[nhds params0] f := by
    filter_upwards [huniq', hsolves] with params hu hs
    exact hu hs
  exact ((hfcd.congr_of_eventuallyEq hid).of_le
    (by exact_mod_cast le_max_right 1 n)).contDiffWithinAt

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem center_of_mass_equation_extension_contDiffOn
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : forall (x : M) (w : TangentSpace I x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (p : M) {ι : Type} [Fintype ι]
    (z : ((ι -> Real) × (ι -> E)) -> E)
    {V : Set ((ι -> Real) × (ι -> E))} (hV : IsOpen V)
    (hchz : ∀ params0 ∈ V, forall n : Nat, ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun z : E => (NormalCoordinates.normalChartAt (I := I) g p).symm z)
      (z params0))
    (hchxi : ∀ params0 ∈ V, forall n : Nat, forall i, ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun xi : E => (NormalCoordinates.normalChartAt (I := I) g p).symm xi)
      (params0.2 i))
    (hsm : ∀ params0 ∈ V, forall n : Nat, forall i,
      ContMDiffAt (I.prod I) 𝓘(ℝ, E) (n : ℕ∞)
        (fun yq : M × M => (trivializationAt E (TangentSpace I) p
          (diagExpInv (I := I) g hEnorm p yq)).2)
        ((NormalCoordinates.normalChartAt (I := I) g p).symm (z params0),
          (NormalCoordinates.normalChartAt (I := I) g p).symm (params0.2 i)))
    (hinv : ∀ params0 ∈ V, exists L : E ≃L[Real] E,
      HasFDerivAt (fun z : E => normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z params0)
        (L : E →L[Real] E) (z params0))
    (hzero : ∀ params0 ∈ V,
      normalChartCenterOfMassEquationStandard (I := I) g hEnorm p (z params0) params0 = 0)
    (hzcont : ContinuousOn z V) :
    ContDiffOn Real (∞ : WithTop ℕ∞) z V := by
  rw [contDiffOn_infty]
  intro n params0 hparams
  have hsolves : ∀ᶠ eventuallyParams in nhds params0,
      normalChartCenterOfMassEquationStandard (I := I) g hEnorm p (z eventuallyParams) eventuallyParams = 0 := by
    filter_upwards [hV.mem_nhds hparams] with params hparamsV
    exact hzero params hparamsV
  have hcont : Filter.Tendsto z (nhds params0) (nhds (z params0)) :=
    (hzcont.continuousAt (hV.mem_nhds hparams)).tendsto
  obtain ⟨f, _hf0, hfcd, _hfsolves, huniq⟩ :=
    normalChartCenterOfMassEquationStandard_implicitFunction_contDiffAt (I := I) g hEnorm p (z params0) params0
      (max 1 n) (le_max_left 1 n)
    (hchz params0 hparams (max 1 n))
    (hchxi params0 hparams (max 1 n))
    (hsm params0 hparams (max 1 n))
    (hinv params0 hparams) (hzero params0 hparams)
  have huniq' := (hcont.prodMk_nhds Filter.tendsto_id).eventually huniq
  have hid : z =ᶠ[nhds params0] f := by
    filter_upwards [huniq', hsolves] with params hu hs
    exact hu hs
  exact ((hfcd.congr_of_eventuallyEq hid).of_le
    (by exact_mod_cast le_max_right 1 n)).contDiffWithinAt

end SmoothDomain

end CheegerGromovCompactness
end DifferentialGeometry

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Set Bundle Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

theorem centerOfMass_normalChartCenterOfMassEquationWithBranch_eq_zero_of_normalBounds
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hb : NormalCoordMetricBounds (I := I) X) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn x q δ e)
    (hf : NormalDiagFence (I := I) (X.obj k) x q e)
    {ι : Type} [Fintype ι] (mu : ι → Real) (xi : ι → E)
    (join : (X.obj k).M → (X.obj k).M → Real → (X.obj k).M)
    (p : (X.obj k).M) (r : Real) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle (I := I)
    letI : (z : (X.obj k).M) → InnerProductSpace Real (TangentSpace I z) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    let points : ι → (X.obj k).M := fun i ↦
      (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x).symm (xi i)
    ∀ h : CenterOfMassConditions (I := I) (X.obj k).metric mu points join p r,
      0 < ρ →
      2 * ρ < (q : Real) →
      ρ ≤ hb.radius k x →
      ρ / 2 ≤ metricCoerciveExpRadius (I := I) (X.obj k).metric x →
      let c := centerOfMass (I := I) (X.obj k).metric mu points join p r h
      (∀ i, max (riemannianEDist I x c) (riemannianEDist I x (points i)) <
        ENNReal.ofReal (ρ / 2)) →
      let B : DiagonalInverseBranch (I := I) (X.obj k).metric
          (normal_enorm (I := I) (X.obj k)) x :=
        IsNormalDiag.toBranch (I := I) (Y := X.obj k)
          (hcomplete := hcomplete) (hconn := hconn) (x := x)
          (q := q) (δ := δ) (e := e) (hq := hq) (h := he)
      normalChartCenterOfMassEquationWithBranch (I := I) (X.obj k).metric
        (normal_enorm (I := I) (X.obj k)) x B
        (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x c)
        (mu, xi) = 0 := by
  classical
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle (I := I)
  let : (z : (X.obj k).M) → InnerProductSpace Real (TangentSpace I z) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  dsimp only
  intro h hρ hρq hρmetric hρexp hpairs
  let points : ι → (X.obj k).M := fun i ↦
    (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x).symm (xi i)
  let c := centerOfMass (I := I) (X.obj k).metric mu points join p r h
  let B := IsNormalDiag.toBranch (I := I) (X.obj k) hcomplete hconn x hq he
  change ∀ i, max (riemannianEDist I x c) (riemannianEDist I x (points i)) <
    ENNReal.ofReal (ρ / 2) at hpairs
  have hdiff (i : ι) : MDifferentiableAt I 𝓘(Real, Real)
      (CenterOfMass.halfSqDist (points i)) c := by
    let S : Set (X.obj k).M :=
      {z | max (riemannianEDist I x z) (riemannianEDist I x (points i)) <
        ENNReal.ofReal (ρ / 2)}
    have hSopen : IsOpen S := by
      dsimp only [S]
      exact isOpen_lt
        ((continuous_riemannianEDist (I := I) (X.obj k).metric x).max
          continuous_const) continuous_const
    have hsmooth : ContMDiffOn I 𝓘(Real) ∞
        (CenterOfMass.halfSqDist (points i)) S := by
      simpa only [S] using
        IsNormalDiag.halfSqDist_contMDiffOn (I := I) hb k hcomplete hconn x hq he hf
          hρ hρq hρmetric hρexp
    have hcS : c ∈ S := by
      with_unfolding_all exact hpairs i
    exact (hsmooth.contMDiffAt (hSopen.mem_nhds hcS)).mdifferentiableAt (by simp)
  have hgrad (i : ι) :
      gradientFun (I := I) (X.obj k).metric
          (CenterOfMass.halfSqDist (points i)) c =
        -(show TangentSpace I c from (B.inv (c, points i)).snd) := by
    simpa only [B] using
      IsNormalDiag.grad_half_inv (I := I) hb k hcomplete hconn x hq he hf
        hρ hρq hρmetric hρexp (hpairs i)
  have hbook : ∑ i : ι, mu i •
      (show TangentSpace I c from (B.inv (c, points i)).snd) = 0 :=
    centerOfMass.invB_equation (I := I) h
      (fun i ↦ show TangentSpace I c from (B.inv (c, points i)).snd) hdiff hgrad
  obtain ⟨i₀, _hi₀⟩ := h.μ_pos
  have hcLt : riemannianEDist I x c < ENNReal.ofReal (ρ / 2) :=
    (le_max_left _ _).trans_lt (hpairs i₀)
  have hcFin : riemannianEDist I x c ≠ ⊤ :=
    ne_of_lt (hcLt.trans ENNReal.ofReal_lt_top)
  have hcReal : (riemannianEDist I x c).toReal < ρ / 2 :=
    (ENNReal.lt_ofReal_iff_toReal_lt hcFin).mp hcLt
  have hcSource :=
    (NormalCoordMetricBounds.chart_mem_norm_le (I := I)
      k x c ⟨hcFin, hcReal.trans_le hρexp⟩).1
  have hbase : c ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    apply NormalCoordinates.exp_target_sub_chart (I := I) (X.obj k).metric x
    rwa [← NormalCoordinates.normalChartAt_source_eq]
  have hdom (i : ι) : (c, points i) ∈ B.dom := by
    exact (IsNormalDiag.inv_is_min (I := I) hb k hcomplete hconn x hq he hf
      hρ hρq hρmetric hρexp (hpairs i)).choose_spec.1
  have hinvBase (i : ι) :
      B.inv (c, points i) =
        (⟨c, (show TangentSpace I c from (B.inv (c, points i)).snd)⟩ :
          TangentBundle I (X.obj k).M) := by
    refine Bundle.TotalSpace.ext (B.proj_eq (hdom i)) ?_
    exact heq_of_eq rfl
  have hterm (i : ι) :
      B.diagonalInverseCoordinates (c, points i) =
        (trivializationAt E (TangentSpace I) x).continuousLinearEquivAt Real c hbase
          (show TangentSpace I c from (B.inv (c, points i)).snd) := by
    unfold DiagonalInverseBranch.diagonalInverseCoordinates
    rw [hinvBase i]
    exact congrArg Prod.snd
      ((trivializationAt E (TangentSpace I) x).apply_eq_prod_continuousLinearEquivAt
        Real c hbase _)
  have hcoordinates : (∑ i : ι, mu i • B.diagonalInverseCoordinates (c, points i)) = 0 := by
    calc
      (∑ i : ι, mu i • B.diagonalInverseCoordinates (c, points i)) =
          (trivializationAt E (TangentSpace I) x).continuousLinearEquivAt Real c hbase
            (∑ i : ι, mu i •
              (show TangentSpace I c from (B.inv (c, points i)).snd)) := by
        simp_rw [hterm]
        rw [map_sum]
        exact Finset.sum_congr rfl (fun i _ => (map_smul _ (mu i) _).symm)
      _ = (trivializationAt E (TangentSpace I) x).continuousLinearEquivAt Real c hbase 0 :=
        congrArg _ hbook
      _ = 0 := map_zero _
  have hdecode :
      (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x).symm
          (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x c) = c :=
    (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x).left_inv hcSource
  change normalChartCenterOfMassEquationWithBranch (I := I) (X.obj k).metric
    (normal_enorm (I := I) (X.obj k)) x B
    (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x c) (mu, xi) = 0
  unfold normalChartCenterOfMassEquationWithBranch
  rw [hdecode]
  exact hcoordinates

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/CenterMap/Construction/Extension.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/Construction/Branch.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Bundle Manifold Set TopologicalSpace
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

def HasControlledLiveNormalBranches
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X} {D : Real}
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real) (n : Nat)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (aMin : Real) (q : LiveSlot L pb r → NNReal)
    (δ : LiveSlot L pb r → Real) : Prop :=
  ∀ gamma : LiveSlot L pb r,
    HasControlledNormalBranch (I := I) (X.obj (L.φ n))
      (hcomplete.complete (L.φ n)) (hconn (L.φ n))
      (seqCenterD hd P L n (gamma.1 : Nat)) (q gamma) (δ gamma)
      (aMin * hd.mu (L.rInf (gamma.1 : Nat) + 1))

theorem exists_slot_min
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    {hb : NormalCoordMetricBounds (I := I) X}
    (h : NormalRadiusProfile hd hb)
    (hre : hd.RealizesDistance)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M) :
    let N : NNReal :=
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊
    let T : NNReal := N⁻¹
    ∃ aMin : Real, 0 < aMin ∧
      ∀ {D : Real} (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
        (L : NetLimitData hd D P)
        (pb : hd.PackingBound D) (r : Real),
        ∃ q : LiveSlot L pb r → NNReal,
          ∃ δ : LiveSlot L pb r → Real,
            (∀ gamma : LiveSlot L pb r,
              let Rgamma := L.rInf (gamma.1 : Nat) + 1
              let rho := aMin * hd.mu Rgamma
              0 < q gamma ∧ 0 < δ gamma ∧ 0 < rho ∧
                2 * rho < (q gamma : Real)) ∧
            (∀ gamma : LiveSlot L pb r,
              6 * (q gamma : Real) <
                h.phaseRadius (L.rInf (gamma.1 : Nat) + 1)) ∧
            (∀ gamma : LiveSlot L pb r,
              3 * hb.metricC 1 * (2 * (q gamma : Real)) ^ 2 ≤
                (2 / 3 : Real) * (q gamma : Real)) ∧
            (∀ gamma : LiveSlot L pb r,
              PhaseFlow.phaseErr (normalPhaseK hb (2 * q gamma)) < T) ∧
            (∀ gamma : LiveSlot L pb r,
              N * (T - PhaseFlow.phaseErr
                    (normalPhaseK hb (2 * q gamma)))⁻¹ *
                  PhaseFlow.phaseErr (normalPhaseK hb (2 * q gamma)) < 1 / 24) ∧
            (∀ᶠ k in Filter.atTop, ∀ gamma : LiveSlot L pb r,
              let Rgamma := L.rInf (gamma.1 : Nat) + 1
              let rho := aMin * hd.mu Rgamma
              let x := seqCenterD hd P L k (gamma.1 : Nat)
              letI : TopologicalSpace (X.obj (L.φ k)).M :=
                (X.obj (L.φ k)).topology
              letI : ChartedSpace H (X.obj (L.φ k)).M :=
                (X.obj (L.φ k)).charted
              letI : IsManifold I ∞ (X.obj (L.φ k)).M :=
                (X.obj (L.φ k)).smooth
              letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
                (X.obj (L.φ k)).t2TangentBundle
              Metric.ball (0 : E) rho ⊆
                normalQuarter (I := I) (X.obj (L.φ k)) x) ∧
            ∀ᶠ k in Filter.atTop, ∀ gamma : LiveSlot L pb r,
              let Rgamma := L.rInf (gamma.1 : Nat) + 1
              let rho := aMin * hd.mu Rgamma
              let x := seqCenterD hd P L k (gamma.1 : Nat)
              letI : TopologicalSpace (X.obj (L.φ k)).M :=
                (X.obj (L.φ k)).topology
              letI : ChartedSpace H (X.obj (L.φ k)).M :=
                (X.obj (L.φ k)).charted
              letI : IsManifold I ∞ (X.obj (L.φ k)).M :=
                (X.obj (L.φ k)).smooth
              letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
                (X.obj (L.φ k)).t2TangentBundle
              HasControlledNormalBranch (I := I) (X.obj (L.φ k))
                  (hcomplete.complete (L.φ k)) (hconn (L.φ k)) x
                  (q gamma) (δ gamma) rho ∧
                rho ≤ hb.radius (L.φ k) x ∧
                rho / 2 ≤ Geometry.Riemannian.metricCoerciveExpRadius
                  (I := I) (X.obj (L.φ k)).metric x := by
  classical
  let N : NNReal :=
    ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
      (E × E) →L[Real] (E × E))‖₊
  let T : NNReal := N⁻¹
  obtain ⟨aq, aδ, aMin, haq, haδ, haMin, hscale⟩ :=
    normalMinScale (I := I) h hcomplete hconn
  refine ⟨aMin, haMin, ?_⟩
  intro D P L pb r
  have hslot : ∀ gamma : LiveSlot L pb r,
      ∃ (q : NNReal) (δ : Real),
        0 < q ∧ 0 < δ ∧
        (q : Real) = aq * hd.mu (L.rInf (gamma.1 : Nat) + 1) ∧
        aδ * hd.mu (L.rInf (gamma.1 : Nat) + 1) ≤ δ ∧
        6 * (q : Real) < h.phaseRadius (L.rInf (gamma.1 : Nat) + 1) ∧
        3 * hb.metricC 1 * (2 * (q : Real)) ^ 2 ≤
          (2 / 3 : Real) * (q : Real) ∧
        PhaseFlow.phaseErr (normalPhaseK hb (2 * q)) < T ∧
        N * (T - PhaseFlow.phaseErr (normalPhaseK hb (2 * q)))⁻¹ *
            PhaseFlow.phaseErr (normalPhaseK hb (2 * q)) < 1 / 24 ∧
        2 * (aMin * hd.mu (L.rInf (gamma.1 : Nat) + 1)) < (q : Real) ∧
        ∀ k (x : (X.obj k).M),
          hd.dist k x (X.obj k).basepoint ≤ L.rInf (gamma.1 : Nat) + 1 →
          letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
          letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
          letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
          letI : T2Space (TangentBundle I (X.obj k).M) :=
            (X.obj k).t2TangentBundle
          HasControlledNormalBranch (I := I) (X.obj k) (hcomplete.complete k)
              (hconn k) x q δ (aMin * hd.mu (L.rInf (gamma.1 : Nat) + 1)) ∧
            aMin * hd.mu (L.rInf (gamma.1 : Nat) + 1) ≤ hb.radius k x ∧
            (aMin * hd.mu (L.rInf (gamma.1 : Nat) + 1)) / 2 ≤
              Geometry.Riemannian.metricCoerciveExpRadius (I := I) (X.obj k).metric x := by
    intro gamma
    apply hscale
    nlinarith [(L.rInf_mem (gamma.1 : Nat)).1]
  choose q δ hdata using hslot
  refine ⟨q, δ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro gamma
    rcases hdata gamma with
      ⟨hq, hδ, _hqeq, _hδlower, _hqWide, _hqAcc, _herr, _hinvErr, hqMin,
        _hcentres⟩
    dsimp only
    exact ⟨hq, hδ, mul_pos haMin (hd.mu_pos _), hqMin⟩
  · intro gamma
    rcases hdata gamma with
      ⟨_hq, _hδ, _hqeq, _hδlower, hqWide, _hqAcc, _herr, _hinvErr, _hqMin,
        _hcentres⟩
    exact hqWide
  · intro gamma
    rcases hdata gamma with
      ⟨_hq, _hδ, _hqeq, _hδlower, _hqWide, hqAcc, _herr, _hinvErr, _hqMin,
        _hcentres⟩
    exact hqAcc
  · intro gamma
    rcases hdata gamma with
      ⟨_hq, _hδ, _hqeq, _hδlower, _hqWide, _hqAcc, herr, _hinvErr, _hqMin,
        _hcentres⟩
    exact herr
  · intro gamma
    rcases hdata gamma with
      ⟨_hq, _hδ, _hqeq, _hδlower, _hqWide, _hqAcc, _herr, hinvErr, _hqMin,
        _hcentres⟩
    exact hinvErr
  · filter_upwards [liveCenters_rInf hd P hre L pb r] with k hk
    intro gamma
    rcases hdata gamma with
      ⟨_hq, _hδ, _hqeq, _hδlower, hqWide, _hqAcc, _herr, _hinvErr, hqMin,
        _hcentres⟩
    let : TopologicalSpace (X.obj (L.φ k)).M :=
      (X.obj (L.φ k)).topology
    let : ChartedSpace H (X.obj (L.φ k)).M :=
      (X.obj (L.φ k)).charted
    let : IsManifold I ∞ (X.obj (L.φ k)).M :=
      (X.obj (L.φ k)).smooth
    let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    dsimp only
    have hρphase : aMin * hd.mu (L.rInf (gamma.1 : Nat) + 1) <
        h.phaseRadius (L.rInf (gamma.1 : Nat) + 1) := by
      nlinarith
    apply (Metric.ball_subset_ball hρphase.le).trans
    change Metric.ball (0 : E)
        (h.phaseRadius (L.rInf (gamma.1 : Nat) + 1)) ⊆
      Metric.ball (0 : E)
        (Geometry.Riemannian.expMapC2Radius (I := I)
          (X.obj (L.φ k)).metric
          (seqCenterD hd P L k (gamma.1 : Nat)) / 4)
    exact h.phaseRadius_exp (hk gamma).le
  · filter_upwards [liveCenters_rInf hd P hre L pb r] with k hk
    intro gamma
    rcases hdata gamma with
      ⟨_hq, _hδ, _hqeq, _hδlower, _hqWide, _hqAcc, _herr, _hinvErr, _hqMin,
        hcentres⟩
    let : TopologicalSpace (X.obj (L.φ k)).M :=
      (X.obj (L.φ k)).topology
    let : ChartedSpace H (X.obj (L.φ k)).M :=
      (X.obj (L.φ k)).charted
    let : IsManifold I ∞ (X.obj (L.φ k)).M :=
      (X.obj (L.φ k)).smooth
    let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    exact hcentres (L.φ k) (seqCenterD hd P L k (gamma.1 : Nat)) (hk gamma).le

theorem exists_live_dom
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (hre : hd.RealizesDistance) (L : NetLimitData hd D P)
    (pb : hd.PackingBound D) (r : Real)
    {hb : NormalCoordMetricBounds (I := I) X}
    (h : NormalRadiusProfile hd hb)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M) :
    ∃ aρ : Real, 0 < aρ ∧ ∃ (q : NNReal) (δ : Real),
      ∀ᶠ k in Filter.atTop, ∀ gamma : LiveSlot L pb r,
        HasNormalBranchDom (I := I) (X.obj (L.φ k))
          (hcomplete.complete (L.φ k)) (hconn (L.φ k))
          (seqCenterD hd P L k (gamma.1 : Nat)) q δ
          (aρ * hd.mu (2 * hd.lambda D 0 * (pb.A r : Real))) := by
  obtain ⟨aq, aδ, aρ, haq, haδ, haρ, hscale⟩ :=
    exists_normal_branch_domain_scales (I := I) h hcomplete hconn
  have hR : 0 ≤ 2 * hd.lambda D 0 * (pb.A r : Real) := by
    exact mul_nonneg
      (mul_nonneg (by norm_num) (hd.lambda_pos hD 0).le) (by positivity)
  obtain ⟨q, δ, hq, hδ, hqeq, hδlower, hqWide, hdom⟩ :=
    hscale (2 * hd.lambda D 0 * (pb.A r : Real)) hR
  refine ⟨aρ, haρ, q, δ, ?_⟩
  filter_upwards [liveCenters_cage hd hD P hre L pb r] with k hk
  exact fun gamma => hdom (L.φ k) (seqCenterD hd P L k (gamma.1 : Nat)) (hk gamma)

theorem exists_live_min
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (hre : hd.RealizesDistance) (L : NetLimitData hd D P)
    (pb : hd.PackingBound D) (r : Real)
    {hb : NormalCoordMetricBounds (I := I) X}
    (h : NormalRadiusProfile hd hb)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M) :
    ∃ aMin : Real, 0 < aMin ∧ ∃ (q : NNReal) (δ : Real),
      let Rlive := 2 * hd.lambda D 0 * (pb.A r : Real)
      let ρ := aMin * hd.mu Rlive
      0 < q ∧ 0 < δ ∧ 0 < ρ ∧ 2 * ρ < (q : Real) ∧
      ∀ᶠ k in Filter.atTop, ∀ gamma : LiveSlot L pb r,
        letI : TopologicalSpace (X.obj (L.φ k)).M :=
          (X.obj (L.φ k)).topology
        letI : ChartedSpace H (X.obj (L.φ k)).M :=
          (X.obj (L.φ k)).charted
        letI : IsManifold I ∞ (X.obj (L.φ k)).M :=
          (X.obj (L.φ k)).smooth
        letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
          (X.obj (L.φ k)).t2TangentBundle
        let x := seqCenterD hd P L k (gamma.1 : Nat)
        HasControlledNormalBranch (I := I) (X.obj (L.φ k))
            (hcomplete.complete (L.φ k)) (hconn (L.φ k)) x q δ ρ ∧
          ρ ≤ hb.radius (L.φ k) x ∧
          ρ / 2 ≤ Geometry.Riemannian.metricCoerciveExpRadius
            (I := I) (X.obj (L.φ k)).metric x := by
  obtain ⟨aq, aδ, aMin, haq, haδ, haMin, hscale⟩ :=
    normalMinScale (I := I) h hcomplete hconn
  let Rlive : Real := 2 * hd.lambda D 0 * (pb.A r : Real)
  have hRlive : 0 ≤ Rlive := by
    dsimp only [Rlive]
    exact mul_nonneg
      (mul_nonneg (by norm_num) (hd.lambda_pos hD 0).le) (by positivity)
  obtain ⟨q, δ, hq, hδ, hqeq, hδlower, hqWide, _hqAcc, _herr, _hinvErr,
      hqMin, hcentres⟩ := hscale Rlive hRlive
  let ρ : Real := aMin * hd.mu Rlive
  have hρ : 0 < ρ := by
    dsimp only [ρ]
    exact mul_pos haMin (hd.mu_pos Rlive)
  have h2ρ : 2 * ρ < (q : Real) := by
    simpa only [ρ] using hqMin
  refine ⟨aMin, haMin, q, δ, ?_⟩
  dsimp only
  refine ⟨hq, hδ, hρ, h2ρ, ?_⟩
  filter_upwards [liveCenters_cage hd hD P hre L pb r] with k hk
  intro gamma
  let : TopologicalSpace (X.obj (L.φ k)).M :=
    (X.obj (L.φ k)).topology
  let : ChartedSpace H (X.obj (L.φ k)).M :=
    (X.obj (L.φ k)).charted
  let : IsManifold I ∞ (X.obj (L.φ k)).M :=
    (X.obj (L.φ k)).smooth
  let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
    (X.obj (L.φ k)).t2TangentBundle
  simpa only [Rlive, ρ] using
    hcentres (L.φ k) (seqCenterD hd P L k (gamma.1 : Nat)) (hk gamma)

theorem HasControlledNormalBranch.exists_centerOfMass_equation
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hb : NormalCoordMetricBounds (I := I) X) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ ρ : Real}
    (hfull : HasControlledNormalBranch (I := I) (X.obj k) hcomplete hconn x q δ ρ)
    {ι : Type} [Fintype ι] (mu : ι → Real) (points : ι → (X.obj k).M)
    (join : (X.obj k).M → (X.obj k).M → Real → (X.obj k).M)
    (p : (X.obj k).M) (r R : Real) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle (I := I)
    letI : (z : (X.obj k).M) → InnerProductSpace Real (TangentSpace I z) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    ∀ h : CenterOfMassConditions (I := I) (X.obj k).metric mu points join p r,
      dist p x ≤ R →
      ENNReal.ofReal (R + 2 * r) < ENNReal.ofReal (ρ / 2) →
      0 < ρ →
      2 * ρ < (q : Real) →
      ρ ≤ hb.radius k x →
      ρ / 2 ≤ metricCoerciveExpRadius (I := I) (X.obj k).metric x →
      ∃ (hq : 0 < q) (e : OpenPartialHomeomorph (E × E) (E × E))
          (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn x q δ e),
        NormalDiagFence (I := I) (X.obj k) x q e ∧
          let B := IsNormalDiag.toBranch
            (I := I) (X.obj k) hcomplete hconn x hq he
          let c := centerOfMass (I := I) (X.obj k).metric mu points join p r h
          let xi : ι → E := fun i =>
            NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x (points i)
          normalChartCenterOfMassEquationWithBranch (I := I) (X.obj k).metric
            (normal_enorm (I := I) (X.obj k)) x B
            (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x c)
            (mu, xi) = 0 := by
  classical
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle (I := I)
  let : (z : (X.obj k).M) → InnerProductSpace Real (TangentSpace I z) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  intro h hpq hscale hρ hρq hρmetric hρexp
  have hpairs₀ := centerPairs_lt_le (I := I) (X.obj k).metric
    mu points join p r h x R hpq hscale
  let c := centerOfMass (I := I) (X.obj k).metric mu points join p r h
  have hpairs : ∀ i,
      max (riemannianEDist I x c) (riemannianEDist I x (points i)) <
        ENNReal.ofReal (ρ / 2) := by
    simpa only [c, riemannianEDist_comm] using hpairs₀
  have hsrc (i : ι) :
      points i ∈ (NormalCoordinates.normalChartAt
        (I := I) (X.obj k).metric x).source := by
    have hiLt := (le_max_right (riemannianEDist I x c)
      (riemannianEDist I x (points i))).trans_lt (hpairs i)
    have hiFin : riemannianEDist I x (points i) ≠ ⊤ :=
      ne_of_lt (hiLt.trans ENNReal.ofReal_lt_top)
    have hiReal : (riemannianEDist I x (points i)).toReal < ρ / 2 :=
      (ENNReal.lt_ofReal_iff_toReal_lt hiFin).mp hiLt
    exact (NormalCoordMetricBounds.chart_mem_norm_le (I := I) k x (points i)
      ⟨hiFin, hiReal.trans_le hρexp⟩).1
  let xi : ι → E := fun i =>
    NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x (points i)
  have hdecode :
      (fun i => (NormalCoordinates.normalChartAt
        (I := I) (X.obj k).metric x).symm (xi i)) = points := by
    funext i
    exact (NormalCoordinates.normalChartAt
      (I := I) (X.obj k).metric x).left_inv (hsrc i)
  have h' : CenterOfMassConditions (I := I) (X.obj k).metric mu
      (fun i => (NormalCoordinates.normalChartAt
        (I := I) (X.obj k).metric x).symm (xi i)) join p r := by
    rw [hdecode]
    exact h
  dsimp only [HasControlledNormalBranch] at hfull
  rcases hfull with ⟨hq, e, he, hf, _hclosed, _hδdom, _htransport⟩
  refine ⟨hq, e, he, hf, ?_⟩
  have hpairs' := centerPairs_lt_le (I := I) (X.obj k).metric mu
    (fun i => (NormalCoordinates.normalChartAt
      (I := I) (X.obj k).metric x).symm (xi i))
    join p r h' x R hpq hscale
  have hpairs'' : ∀ i,
      max (riemannianEDist I x
          (centerOfMass (I := I) (X.obj k).metric mu
            (fun j => (NormalCoordinates.normalChartAt
              (I := I) (X.obj k).metric x).symm (xi j)) join p r h'))
        (riemannianEDist I x
          ((NormalCoordinates.normalChartAt
            (I := I) (X.obj k).metric x).symm (xi i))) <
        ENNReal.ofReal (ρ / 2) := by
    simpa only [riemannianEDist_comm] using hpairs'
  have hz := centerOfMass_normalChartCenterOfMassEquationWithBranch_eq_zero_of_normalBounds (I := I) hb k hcomplete hconn x hq he hf
    mu xi join p r h' hρ hρq hρmetric hρexp hpairs''
  simpa only [xi, hdecode] using hz

theorem HasControlledNormalBranch.exists_centerOfMass_derivative
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hb : NormalCoordMetricBounds (I := I) X) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ ρ : Real}
    (hfull : HasControlledNormalBranch (I := I) (X.obj k) hcomplete hconn x q δ ρ)
    {ι : Type} [Fintype ι] (mu : ι → Real) (points : ι → (X.obj k).M)
    (join : (X.obj k).M → (X.obj k).M → Real → (X.obj k).M)
    (p : (X.obj k).M) (r R : Real) (hsum : ∑ i, mu i = 1) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle (I := I)
    letI : (z : (X.obj k).M) → InnerProductSpace Real (TangentSpace I z) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    ∀ h : CenterOfMassConditions (I := I) (X.obj k).metric mu points join p r,
      dist p x ≤ R →
      ENNReal.ofReal (R + 2 * r) < ENNReal.ofReal (ρ / 2) →
      0 < ρ →
      2 * ρ < (q : Real) →
      ρ ≤ hb.radius k x →
      ρ / 2 ≤ metricCoerciveExpRadius (I := I) (X.obj k).metric x →
      ∃ (hq : 0 < q) (e : OpenPartialHomeomorph (E × E) (E × E))
          (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn x q δ e),
        NormalDiagFence (I := I) (X.obj k) x q e ∧
          let B := IsNormalDiag.toBranch
            (I := I) (X.obj k) hcomplete hconn x hq he
          let c := centerOfMass (I := I) (X.obj k).metric mu points join p r h
          let z := NormalCoordinates.normalChartAt
            (I := I) (X.obj k).metric x c
          let xi : ι → E := fun i =>
            NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x (points i)
          c ∈ (NormalCoordinates.normalChartAt
              (I := I) (X.obj k).metric x).source ∧
            (∀ i, (z, xi i) ∈ e.target) ∧
              z ∈ normalBall (I := I) (X.obj k) x ∧
              normalChartCenterOfMassEquationWithBranch (I := I) (X.obj k).metric
                  (normal_enorm (I := I) (X.obj k)) x B z (mu, xi) = 0 ∧
                ∃ L : E ≃L[Real] E,
                  HasFDerivAt
                    (fun u : E => normalChartCenterOfMassEquationWithBranch (I := I) (X.obj k).metric
                      (normal_enorm (I := I) (X.obj k)) x B u (mu, xi))
                    (L : E →L[Real] E) z ∧
                    ∃ (f : ((ι → Real) × (ι → E)) → E)
                        (Df : ((ι → Real) × (ι → E)) →L[Real] E),
                      f (mu, xi) = z ∧ HasStrictFDerivAt f Df (mu, xi) ∧
                        (∀ᶠ params in nhds (mu, xi),
                          normalChartCenterOfMassEquationWithBranch (I := I) (X.obj k).metric
                            (normal_enorm (I := I) (X.obj k)) x B
                            (f params) params = 0) ∧
                        (∀ᶠ zp in nhds (z, (mu, xi)),
                          normalChartCenterOfMassEquationWithBranch (I := I) (X.obj k).metric
                              (normal_enorm (I := I) (X.obj k)) x B
                              zp.1 zp.2 = 0 →
                            zp.1 = f zp.2) := by
  classical
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle (I := I)
  let : (z : (X.obj k).M) → InnerProductSpace Real (TangentSpace I z) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  intro h hpq hscale hρ hρq hρmetric hρexp
  have hpairs₀ := centerPairs_lt_le (I := I) (X.obj k).metric
    mu points join p r h x R hpq hscale
  let c := centerOfMass (I := I) (X.obj k).metric mu points join p r h
  have hpairs : ∀ i,
      max (riemannianEDist I x c) (riemannianEDist I x (points i)) <
        ENNReal.ofReal (ρ / 2) := by
    simpa only [c, riemannianEDist_comm] using hpairs₀
  have hsrc (i : ι) :
      points i ∈ (NormalCoordinates.normalChartAt
        (I := I) (X.obj k).metric x).source := by
    have hiLt := (le_max_right (riemannianEDist I x c)
      (riemannianEDist I x (points i))).trans_lt (hpairs i)
    have hiFin : riemannianEDist I x (points i) ≠ ⊤ :=
      ne_of_lt (hiLt.trans ENNReal.ofReal_lt_top)
    have hiReal : (riemannianEDist I x (points i)).toReal < ρ / 2 :=
      (ENNReal.lt_ofReal_iff_toReal_lt hiFin).mp hiLt
    exact (NormalCoordMetricBounds.chart_mem_norm_le (I := I) k x (points i)
      ⟨hiFin, hiReal.trans_le hρexp⟩).1
  let xi : ι → E := fun i =>
    NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x (points i)
  have hdecode :
      (fun i => (NormalCoordinates.normalChartAt
        (I := I) (X.obj k).metric x).symm (xi i)) = points := by
    funext i
    exact (NormalCoordinates.normalChartAt
      (I := I) (X.obj k).metric x).left_inv (hsrc i)
  have h' : CenterOfMassConditions (I := I) (X.obj k).metric mu
      (fun i => (NormalCoordinates.normalChartAt
        (I := I) (X.obj k).metric x).symm (xi i)) join p r := by
    rw [hdecode]
    exact h
  dsimp only [HasControlledNormalBranch] at hfull
  rcases hfull with
    ⟨hq, e, he, hf, _hclosed, _hδdom, _hhom, _hpair, _hinv,
      _hδinv, eta, heta, happrox⟩
  refine ⟨hq, e, he, hf, ?_⟩
  have hpairs' := centerPairs_lt_le (I := I) (X.obj k).metric mu
    (fun i => (NormalCoordinates.normalChartAt
      (I := I) (X.obj k).metric x).symm (xi i))
    join p r h' x R hpq hscale
  have hpairs'' : ∀ i,
      max (riemannianEDist I x
          (centerOfMass (I := I) (X.obj k).metric mu
            (fun j => (NormalCoordinates.normalChartAt
              (I := I) (X.obj k).metric x).symm (xi j)) join p r h'))
        (riemannianEDist I x
          ((NormalCoordinates.normalChartAt
            (I := I) (X.obj k).metric x).symm (xi i))) <
        ENNReal.ofReal (ρ / 2) := by
    simpa only [riemannianEDist_comm] using hpairs'
  have hzero' := centerOfMass_normalChartCenterOfMassEquationWithBranch_eq_zero_of_normalBounds (I := I) hb k hcomplete hconn x hq he hf
    mu xi join p r h' hρ hρq hρmetric hρexp hpairs''
  have hzero : normalChartCenterOfMassEquationWithBranch (I := I) (X.obj k).metric
      (normal_enorm (I := I) (X.obj k)) x
      (IsNormalDiag.toBranch (I := I) (X.obj k) hcomplete hconn x hq he)
      (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x c)
      (mu, xi) = 0 := by
    simpa only [c, xi, hdecode] using hzero'
  obtain ⟨i0, _hi0⟩ := h.μ_pos
  have hcLt : riemannianEDist I x c < ENNReal.ofReal (ρ / 2) :=
    (le_max_left _ _).trans_lt (hpairs i0)
  have hcFin : riemannianEDist I x c ≠ ⊤ :=
    ne_of_lt (hcLt.trans ENNReal.ofReal_lt_top)
  have hcReal : (riemannianEDist I x c).toReal < ρ / 2 :=
    (ENNReal.lt_ofReal_iff_toReal_lt hcFin).mp hcLt
  have hcSource : c ∈ (NormalCoordinates.normalChartAt
      (I := I) (X.obj k).metric x).source :=
    (NormalCoordMetricBounds.chart_mem_norm_le (I := I) k x c
      ⟨hcFin, hcReal.trans_le hρexp⟩).1
  have htgt (i : ι) :
      (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x c,
        xi i) ∈ e.target := by
    have hdom := (IsNormalDiag.inv_is_min (I := I) hb k hcomplete hconn x
      hq he hf hρ hρq hρmetric hρexp (hpairs i)).choose_spec.1
    simpa only [xi] using
      IsNormalDiag.target_of_chart_dom (I := I) (X.obj k) hcomplete hconn x
        hq he hf hcSource (hsrc i) hdom
  have hzNormal :
      NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x c ∈
        normalBall (I := I) (X.obj k) x := by
    have hpre : e.symm
        (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x c,
          xi i0) ∈ Metric.ball (0 : E × E) q := by
      rw [← he.1]
      exact e.map_target (htgt i0)
    have hout := (hf (e.symm
      (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x c,
        xi i0)) (Metric.ball_subset_closedBall hpre)).2.1
    rw [e.right_inv (htgt i0)] at hout
    change NormalCoordinates.normalChartAt
      (I := I) (X.obj k).metric x c ∈
        Metric.ball (0 : E)
          (expMapC2Radius (I := I) (X.obj k).metric x)
    with_unfolding_all
      exact hout
  have heta_one : eta < 1 := heta.trans (by norm_num)
  have hsol := IsNormalDiag.normalChartCenterOfMassEquationWithBranch_has_strict_solution (I := I) (X.obj k) hcomplete hconn x
    hq he hf happrox heta_one
    (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x c)
    mu xi htgt h.μ_nonneg hsum hzero
  simpa only [c, xi] using ⟨hcSource, htgt, hzNormal, hzero, hsol⟩

theorem HasControlledNormalBranch.exists_centerOfMass_solution
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hb : NormalCoordMetricBounds (I := I) X) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ ρ : Real}
    (hfull : HasControlledNormalBranch (I := I) (X.obj k) hcomplete hconn x q δ ρ)
    {ι : Type} [Fintype ι] (mu : ι → Real) (points : ι → (X.obj k).M)
    (join : (X.obj k).M → (X.obj k).M → Real → (X.obj k).M)
    (p : (X.obj k).M) (r R : Real) (hsum : ∑ i, mu i = 1) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle (I := I)
    letI : (z : (X.obj k).M) → InnerProductSpace Real (TangentSpace I z) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    ∀ h : CenterOfMassConditions (I := I) (X.obj k).metric mu points join p r,
      dist p x ≤ R →
      ENNReal.ofReal (R + 2 * r) < ENNReal.ofReal (ρ / 2) →
      0 < ρ →
      2 * ρ < (q : Real) →
      ρ ≤ hb.radius k x →
      ρ / 2 ≤ metricCoerciveExpRadius (I := I) (X.obj k).metric x →
      HasChartCenterOfMassSolution (I := I) (X.obj k) hcomplete hconn x
        (c2RadiusNormalBallChart (I := I) (X.obj k) x)
        (q := q) (delta := δ) mu points join p r h := by
  classical
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle (I := I)
  let : (z : (X.obj k).M) → InnerProductSpace Real (TangentSpace I z) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  intro h hpq hscale hρ hρq hρmetric hρexp
  have hpairs₀ := centerPairs_lt_le (I := I) (X.obj k).metric
    mu points join p r h x R hpq hscale
  let y := centerOfMass (I := I) (X.obj k).metric mu points join p r h
  have hpairs : ∀ i,
      max (riemannianEDist I x y) (riemannianEDist I x (points i)) <
        ENNReal.ofReal (ρ / 2) := by
    simpa only [y, riemannianEDist_comm] using hpairs₀
  have hsrc (i : ι) :
      points i ∈ (NormalCoordinates.normalChartAt
        (I := I) (X.obj k).metric x).source := by
    have hiLt := (le_max_right (riemannianEDist I x y)
      (riemannianEDist I x (points i))).trans_lt (hpairs i)
    have hiFin : riemannianEDist I x (points i) ≠ ⊤ :=
      ne_of_lt (hiLt.trans ENNReal.ofReal_lt_top)
    have hiReal : (riemannianEDist I x (points i)).toReal < ρ / 2 :=
      (ENNReal.lt_ofReal_iff_toReal_lt hiFin).mp hiLt
    exact (NormalCoordMetricBounds.chart_mem_norm_le (I := I) k x (points i)
      ⟨hiFin, hiReal.trans_le hρexp⟩).1
  let xi : ι → E := fun i =>
    NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x (points i)
  have hdecode :
      (fun i => (NormalCoordinates.normalChartAt
        (I := I) (X.obj k).metric x).symm (xi i)) = points := by
    funext i
    exact (NormalCoordinates.normalChartAt
      (I := I) (X.obj k).metric x).left_inv (hsrc i)
  have h' : CenterOfMassConditions (I := I) (X.obj k).metric mu
      (fun i => (NormalCoordinates.normalChartAt
        (I := I) (X.obj k).metric x).symm (xi i)) join p r := by
    rw [hdecode]
    exact h
  dsimp only [HasControlledNormalBranch] at hfull
  rcases hfull with
    ⟨hq, e, he, hf, _hclosed, _hδdom, _hhom, _hpair, _hinv,
      _hδinv, eta, heta, happrox⟩
  have heta_one : eta < 1 := heta.trans (by norm_num)
  have hpairs' := centerPairs_lt_le (I := I) (X.obj k).metric mu
    (fun i => (NormalCoordinates.normalChartAt
      (I := I) (X.obj k).metric x).symm (xi i))
    join p r h' x R hpq hscale
  have hpairs'' : ∀ i,
      max (riemannianEDist I x
          (centerOfMass (I := I) (X.obj k).metric mu
            (fun j => (NormalCoordinates.normalChartAt
              (I := I) (X.obj k).metric x).symm (xi j)) join p r h'))
        (riemannianEDist I x
          ((NormalCoordinates.normalChartAt
            (I := I) (X.obj k).metric x).symm (xi i))) <
        ENNReal.ofReal (ρ / 2) := by
    simpa only [riemannianEDist_comm] using hpairs'
  have hzero' := centerOfMass_normalChartCenterOfMassEquationWithBranch_eq_zero_of_normalBounds (I := I) hb k hcomplete hconn x
    hq he hf
    mu xi join p r h' hρ hρq hρmetric hρexp hpairs''
  have hzeroB₀ :
      normalChartCenterOfMassEquationWithBranch (I := I) (X.obj k).metric
        (normal_enorm (I := I) (X.obj k)) x
        (IsNormalDiag.toBranch (I := I) (X.obj k)
          hcomplete hconn x hq he)
        (NormalCoordinates.normalChartAt
          (I := I) (X.obj k).metric x y) (mu, xi) = 0 := by
    simpa only [y, xi, hdecode] using hzero'
  obtain ⟨i₀, _hi₀⟩ := h.μ_pos
  have hyLt : riemannianEDist I x y < ENNReal.ofReal (ρ / 2) :=
    (le_max_left _ _).trans_lt (hpairs i₀)
  have hyFin : riemannianEDist I x y ≠ ⊤ :=
    ne_of_lt (hyLt.trans ENNReal.ofReal_lt_top)
  have hyReal : (riemannianEDist I x y).toReal < ρ / 2 :=
    (ENNReal.lt_ofReal_iff_toReal_lt hyFin).mp hyLt
  have hySource : y ∈ (NormalCoordinates.normalChartAt
      (I := I) (X.obj k).metric x).source :=
    (NormalCoordMetricBounds.chart_mem_norm_le (I := I) k x y
      ⟨hyFin, hyReal.trans_le hρexp⟩).1
  have htgt (i : ι) :
      (NormalCoordinates.normalChartAt
          (I := I) (X.obj k).metric x y,
        xi i) ∈ e.target := by
    have hdom := (IsNormalDiag.inv_is_min (I := I) hb k hcomplete hconn x
      hq he hf hρ hρq hρmetric hρexp (hpairs i)).choose_spec.1
    simpa only [xi] using
      IsNormalDiag.target_of_chart_dom (I := I) (X.obj k)
        hcomplete hconn x hq he hf hySource (hsrc i) hdom
  have hzNormal :
      NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x y ∈
        normalBall (I := I) (X.obj k) x := by
    have hpre : e.symm
        (NormalCoordinates.normalChartAt
          (I := I) (X.obj k).metric x y, xi i₀) ∈
        Metric.ball (0 : E × E) q := by
      rw [← he.1]
      exact e.map_target (htgt i₀)
    have hout := (hf (e.symm
      (NormalCoordinates.normalChartAt
        (I := I) (X.obj k).metric x y, xi i₀))
      (Metric.ball_subset_closedBall hpre)).2.1
    rw [e.right_inv (htgt i₀)] at hout
    change NormalCoordinates.normalChartAt
      (I := I) (X.obj k).metric x y ∈
        Metric.ball (0 : E)
          (expMapC2Radius (I := I) (X.obj k).metric x)
    with_unfolding_all
      exact hout
  let c := c2RadiusNormalBallChart (I := I) (X.obj k) x
  let z := NormalCoordinates.normalChartAt
    (I := I) (X.obj k).metric x y
  have htgtZ (i : ι) : (z, xi i) ∈ e.target := by
    simpa only [z] using htgt i
  have hzNormalZ : z ∈ normalBall (I := I) (X.obj k) x := by
    simpa only [z] using hzNormal
  have hzeroB :
      normalChartCenterOfMassEquationWithBranch (I := I) (X.obj k).metric
        (normal_enorm (I := I) (X.obj k)) x
        (IsNormalDiag.toBranch (I := I) (X.obj k)
          hcomplete hconn x hq he) z (mu, xi) = 0 := by
    simpa only [z] using hzeroB₀
  have hzBall : z ∈ Metric.ball (0 : E) c.radius := by
    change z ∈ Metric.ball (0 : E)
      (expMapC2Radius (I := I) (X.obj k).metric x) at hzNormalZ
    with_unfolding_all
      exact hzNormalZ
  have hxiBall (i : ι) : xi i ∈ Metric.ball (0 : E) c.radius :=
    (IsNormalDiag.target_mem_ball (I := I) (X.obj k)
      hcomplete hconn x he hf (htgtZ i)).2
  have hyDecode : c.hom z = y := by
    have hzExpSource : z ∈ (NormalCoordinates.expMapDiffeo
        (I := I) (X.obj k).metric x).source := by
      have hzTarget := (NormalCoordinates.normalChartAt
        (I := I) (X.obj k).metric x).map_source hySource
      simpa only [z, NormalCoordinates.normalChartAt_target_eq] using hzTarget
    calc
      c.hom z = NormalCoordinates.expMapDiffeo
          (I := I) (X.obj k).metric x z := by
        simpa only [c] using c2_radius_normal_ball_chart_apply
          (I := I) (X.obj k) x z
      _ = expMap (I := I) (X.obj k).metric x
          (show TangentSpace I x from z) :=
        NormalCoordinates.expMapDiffeo_apply_eq
          (I := I) (X.obj k).metric x hzExpSource
      _ = y := by
        simpa only [z] using expMap_normalChartAt
          (I := I) (X.obj k).metric x hySource
  have hzTarget : c.hom z ∈ c.restrictBall.target := by
    have hmap := c.restrictBall.map_source hzBall
    change c.hom z ∈ c.restrictBall.target at hmap
    exact hmap
  have hyTarget : y ∈ c.restrictBall.target := by
    rw [← hyDecode]
    exact hzTarget
  let B := IsNormalDiag.toBranch
    (I := I) (X.obj k) hcomplete hconn x hq he
  have hdom (i : ι) :
      (c.hom z, c.hom (xi i)) ∈ B.chartCoordinateDomain c := by
    have hpair :
        normalPair (I := I) (X.obj k) x (z, xi i) (c := c) ∈ B.dom := by
      rw [← (IsNormalDiag.branch_coordinate_transport (I := I) (X.obj k)
        hcomplete hconn x hq he hf).2.1]
      refine ⟨(z, xi i), htgtZ i, ?_⟩
      exact c.pairHome_apply (z, xi i)
    refine ⟨?_, hzTarget⟩
    simpa only [normalPair, NormalBallChart.pair] using hpair
  have hvel : invVelocitySum e mu xi z = 0 :=
    (IsNormalDiag.normalChartCenterOfMass_zero_iff (I := I) (X.obj k)
      hcomplete hconn x hq he hf z mu xi htgtZ hzNormalZ).mp hzeroB
  have hzeroC :
      chartCenterOfMassEquation (I := I) (X.obj k).metric
        (normal_enorm (I := I) (X.obj k)) x c B z (mu, xi) = 0 :=
    (IsNormalDiag.chartCenterOfMassEquation_zero_iff (I := I) (X.obj k)
      hcomplete hconn x hq he hf z mu xi htgtZ).mpr hvel
  have hsol := IsNormalDiag.chartCenterOfMassEquation_has_strict_solution (I := I) (X.obj k)
    hcomplete hconn x hq he hf happrox heta_one z mu xi
    htgtZ h.μ_nonneg hsum ⟨hzBall, hxiBall, hdom, hzeroC⟩
  dsimp only [HasChartCenterOfMassSolution]
  refine ⟨hq, e, he, hf, ?_⟩
  change y ∈ c.restrictBall.target ∧
    HasCenterOfMassChartSolution (I := I) (X.obj k).metric
      (normal_enorm (I := I) (X.obj k)) x c B z (mu, xi)
  exact ⟨hyTarget, hzBall, hxiBall, hdom, hzeroC, hsol⟩

theorem exists_hat_center_of_mass_equation_at
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) {D aMin : Real}
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (hre : hd.RealizesDistance) (L : NetLimitData hd D P)
    (pb : hd.PackingBound D) (r : Real) (k : Nat)
    {hb : NormalCoordMetricBounds (I := I) X}
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (q : LiveSlot L pb r → NNReal) (δ : LiveSlot L pb r → Real)
    (hqdata : ∀ gamma : LiveSlot L pb r,
      let Rgamma := L.rInf (gamma.1 : Nat) + 1
      let rho := aMin * hd.mu Rgamma
      0 < q gamma ∧ 0 < δ gamma ∧ 0 < rho ∧
        2 * rho < (q gamma : Real))
    (hbranch : ∀ gamma : LiveSlot L pb r,
      let Rgamma := L.rInf (gamma.1 : Nat) + 1
      let rho := aMin * hd.mu Rgamma
      let x0 := seqCenterD hd P L k (gamma.1 : Nat)
      letI : TopologicalSpace (X.obj (L.φ k)).M :=
        (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M :=
        (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M :=
        (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      HasControlledNormalBranch (I := I) (X.obj (L.φ k))
          (hcomplete.complete (L.φ k)) (hconn (L.φ k)) x0
          (q gamma) (δ gamma) rho ∧
        rho ≤ hb.radius (L.φ k) x0 ∧
        rho / 2 ≤ metricCoerciveExpRadius (I := I) (X.obj (L.φ k)).metric x0)
    (alpha : LiveSlot L pb r)
    :
    letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    letI : IsManifold I 1 (X.obj (L.φ k)).M := IsManifold.of_le
      (I := I) (M := (X.obj (L.φ k)).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj (L.φ k)).M :=
      (X.obj (L.φ k)).sigmaCompact
    letI : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
    letI : ConnectedSpace (X.obj (L.φ k)).M := hconn (L.φ k)
    letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ k)).M :=
      Manifold.metrizableSpace I (X.obj (L.φ k)).M
    letI : T3Space (X.obj (L.φ k)).M := inferInstance
    letI : RiemannianBundle
        (fun z : (X.obj (L.φ k)).M ↦ TangentSpace I z) :=
      (X.obj (L.φ k)).riemBundle (I := I)
    letI : (z : (X.obj (L.φ k)).M) →
        InnerProductSpace Real (TangentSpace I z) :=
      (X.obj (L.φ k)).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj (L.φ k)).M ↦ TangentSpace I z) :=
      (X.obj (L.φ k)).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj (L.φ k)).M :=
      (X.obj (L.φ k)).emetricSpace (I := I)
    letI : CompleteSpace (X.obj (L.φ k)).M :=
      MetricComplete.complete (I := I) (X.obj (L.φ k))
        (hcomplete.complete (L.φ k))
    letI : MetricSpace (X.obj (L.φ k)).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ k)).M)
    ∀ (mu : Fin (pb.A r) → Real)
        (points : Fin (pb.A r) → (X.obj (L.φ k)).M)
        (join : (X.obj (L.φ k)).M → (X.obj (L.φ k)).M → Real →
          (X.obj (L.φ k)).M)
        (x : (X.obj (L.φ k)).M) (rad : Real),
      ∀ h : CenterOfMassConditions (I := I) (X.obj (L.φ k)).metric mu points join x rad,
        x ∈ NetLimitData.hatBall (I := I) (X := X) hd D P L pb r k alpha.1 →
        ENNReal.ofReal
            (4 * L.lamInf (alpha.1 : Nat) + 2 * rad) <
          ENNReal.ofReal
            ((aMin * hd.mu (L.rInf (alpha.1 : Nat) + 1)) / 2) →
          ∃ (hq : 0 < q alpha)
              (e : OpenPartialHomeomorph (E × E) (E × E))
              (he : IsNormalDiag (I := I) (X.obj (L.φ k))
                (hcomplete.complete (L.φ k)) (hconn (L.φ k))
                (seqCenterD hd P L k (alpha.1 : Nat))
                (q alpha) (δ alpha) e),
            NormalDiagFence (I := I) (X.obj (L.φ k))
                (seqCenterD hd P L k (alpha.1 : Nat)) (q alpha) e ∧
              let x0 := seqCenterD hd P L k (alpha.1 : Nat)
              let B := IsNormalDiag.toBranch (I := I) (X.obj (L.φ k))
                (hcomplete.complete (L.φ k)) (hconn (L.φ k)) x0 hq he
              let c := centerOfMass (I := I) (X.obj (L.φ k)).metric
                mu points join x rad h
              let xi : Fin (pb.A r) → E := fun i =>
                NormalCoordinates.normalChartAt
                  (I := I) (X.obj (L.φ k)).metric x0 (points i)
              normalChartCenterOfMassEquationWithBranch (I := I) (X.obj (L.φ k)).metric
                (normal_enorm (I := I) (X.obj (L.φ k))) x0 B
                (NormalCoordinates.normalChartAt
                  (I := I) (X.obj (L.φ k)).metric x0 c)
                (mu, xi) = 0 := by
  classical
  let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
  let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
  let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
  let : IsManifold I 1 (X.obj (L.φ k)).M := IsManifold.of_le
    (I := I) (M := (X.obj (L.φ k)).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj (L.φ k)).M :=
    (X.obj (L.φ k)).sigmaCompact
  let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
  let : ConnectedSpace (X.obj (L.φ k)).M := hconn (L.φ k)
  let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
    (X.obj (L.φ k)).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj (L.φ k)).M :=
    Manifold.metrizableSpace I (X.obj (L.φ k)).M
  let : T3Space (X.obj (L.φ k)).M := inferInstance
  let : RiemannianBundle
      (fun z : (X.obj (L.φ k)).M ↦ TangentSpace I z) :=
    (X.obj (L.φ k)).riemBundle (I := I)
  let : (z : (X.obj (L.φ k)).M) →
      InnerProductSpace Real (TangentSpace I z) :=
    (X.obj (L.φ k)).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj (L.φ k)).M ↦ TangentSpace I z) :=
    (X.obj (L.φ k)).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj (L.φ k)).M :=
    (X.obj (L.φ k)).emetricSpace (I := I)
  let : CompleteSpace (X.obj (L.φ k)).M :=
    MetricComplete.complete (I := I) (X.obj (L.φ k))
      (hcomplete.complete (L.φ k))
  let : MetricSpace (X.obj (L.φ k)).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ k)).M)
  intro mu points join x rad h hxhat hradCage
  let x0 := seqCenterD hd P L k (alpha.1 : Nat)
  let rho0 := aMin * hd.mu (L.rInf (alpha.1 : Nat) + 1)
  rcases hqdata alpha with ⟨hq, _hδ, hρ, hρq⟩
  rcases hbranch alpha with ⟨hfull, hρmetric, hρexp⟩
  have hproper :
      (letI : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
       dist x x0) < 4 * L.lamInf (alpha.1 : Nat) := by
    simpa only [x0] using hat_dist_centerD hd P L pb r hxhat
  have hhd : hd.dist (L.φ k) x x0 < 4 * L.lamInf (alpha.1 : Nat) := by
    rw [← ProperMetricOn.dist_eq hd hre P (L.φ k) x x0]
    exact hproper
  have hed : riemannianEDist I x x0 =
      ENNReal.ofReal (hd.dist (L.φ k) x x0) := by
    have hrealize := hre.edist_eq (L.φ k) x x0
    calc
      riemannianEDist I x x0 = edist x x0 :=
        (IsRiemannianManifold.out (I := I) x x0).symm
      _ = ENNReal.ofReal (hd.dist (L.φ k) x x0) := by
        simpa [PointedRiemannianManifold.emetricSpace] using hrealize
  have hpq : dist x x0 ≤ 4 * L.lamInf (alpha.1 : Nat) := by
    rw [HopfRinow.riemMetric_dist_eq, hed,
      ENNReal.toReal_ofReal (hre.dist_nonneg (L.φ k) x x0)]
    exact hhd.le
  have hresult := HasControlledNormalBranch.exists_centerOfMass_equation (I := I) hb (L.φ k)
    (hcomplete.complete (L.φ k)) (hconn (L.φ k)) x0 hfull
    mu points join x rad (4 * L.lamInf (alpha.1 : Nat)) h hpq
    hradCage hρ hρq hρmetric hρexp
  simpa only [x0, rho0] using hresult

theorem exists_hat_center_of_mass_solution_at
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) {D aMin : Real}
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (hre : hd.RealizesDistance) (L : NetLimitData hd D P)
    (pb : hd.PackingBound D) (r : Real) (k : Nat)
    {hb : NormalCoordMetricBounds (I := I) X}
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (q : LiveSlot L pb r → NNReal) (δ : LiveSlot L pb r → Real)
    (hqdata : ∀ gamma : LiveSlot L pb r,
      let Rgamma := L.rInf (gamma.1 : Nat) + 1
      let rho := aMin * hd.mu Rgamma
      0 < q gamma ∧ 0 < δ gamma ∧ 0 < rho ∧
        2 * rho < (q gamma : Real))
    (hbranch : ∀ gamma : LiveSlot L pb r,
      let Rgamma := L.rInf (gamma.1 : Nat) + 1
      let rho := aMin * hd.mu Rgamma
      let x0 := seqCenterD hd P L k (gamma.1 : Nat)
      letI : TopologicalSpace (X.obj (L.φ k)).M :=
        (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M :=
        (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M :=
        (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      HasControlledNormalBranch (I := I) (X.obj (L.φ k))
          (hcomplete.complete (L.φ k)) (hconn (L.φ k)) x0
          (q gamma) (δ gamma) rho ∧
        rho ≤ hb.radius (L.φ k) x0 ∧
        rho / 2 ≤ metricCoerciveExpRadius (I := I) (X.obj (L.φ k)).metric x0)
    (alpha : LiveSlot L pb r) :
    letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    letI : IsManifold I 1 (X.obj (L.φ k)).M := IsManifold.of_le
      (I := I) (M := (X.obj (L.φ k)).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj (L.φ k)).M :=
      (X.obj (L.φ k)).sigmaCompact
    letI : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
    letI : ConnectedSpace (X.obj (L.φ k)).M := hconn (L.φ k)
    letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ k)).M :=
      Manifold.metrizableSpace I (X.obj (L.φ k)).M
    letI : T3Space (X.obj (L.φ k)).M := inferInstance
    letI : RiemannianBundle
        (fun z : (X.obj (L.φ k)).M ↦ TangentSpace I z) :=
      (X.obj (L.φ k)).riemBundle (I := I)
    letI : (z : (X.obj (L.φ k)).M) →
        InnerProductSpace Real (TangentSpace I z) :=
      (X.obj (L.φ k)).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj (L.φ k)).M ↦ TangentSpace I z) :=
      (X.obj (L.φ k)).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj (L.φ k)).M :=
      (X.obj (L.φ k)).emetricSpace (I := I)
    letI : CompleteSpace (X.obj (L.φ k)).M :=
      MetricComplete.complete (I := I) (X.obj (L.φ k))
        (hcomplete.complete (L.φ k))
    letI : MetricSpace (X.obj (L.φ k)).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ k)).M)
    ∀ (mu : Fin (pb.A r) → Real)
        (points : Fin (pb.A r) → (X.obj (L.φ k)).M)
        (join : (X.obj (L.φ k)).M → (X.obj (L.φ k)).M → Real →
          (X.obj (L.φ k)).M)
        (x : (X.obj (L.φ k)).M) (rad : Real),
      ∀ h : CenterOfMassConditions (I := I) (X.obj (L.φ k)).metric mu points join x rad,
        ∑ i, mu i = 1 →
        x ∈ NetLimitData.hatBall (I := I) (X := X) hd D P L pb r k alpha.1 →
        ENNReal.ofReal
            (4 * L.lamInf (alpha.1 : Nat) + 2 * rad) <
          ENNReal.ofReal
            ((aMin * hd.mu (L.rInf (alpha.1 : Nat) + 1)) / 2) →
          ∃ (hq : 0 < q alpha)
              (e : OpenPartialHomeomorph (E × E) (E × E))
              (he : IsNormalDiag (I := I) (X.obj (L.φ k))
                (hcomplete.complete (L.φ k)) (hconn (L.φ k))
                (seqCenterD hd P L k (alpha.1 : Nat))
                (q alpha) (δ alpha) e),
            NormalDiagFence (I := I) (X.obj (L.φ k))
                (seqCenterD hd P L k (alpha.1 : Nat)) (q alpha) e ∧
              let x0 := seqCenterD hd P L k (alpha.1 : Nat)
              let B := IsNormalDiag.toBranch (I := I) (X.obj (L.φ k))
                (hcomplete.complete (L.φ k)) (hconn (L.φ k)) x0 hq he
              let c := centerOfMass (I := I) (X.obj (L.φ k)).metric
                mu points join x rad h
              let z := NormalCoordinates.normalChartAt
                (I := I) (X.obj (L.φ k)).metric x0 c
              let xi : Fin (pb.A r) → E := fun i =>
                NormalCoordinates.normalChartAt
                  (I := I) (X.obj (L.φ k)).metric x0 (points i)
              c ∈ (NormalCoordinates.normalChartAt
                  (I := I) (X.obj (L.φ k)).metric x0).source ∧
                (∀ i, (z, xi i) ∈ e.target) ∧
                  z ∈ normalBall (I := I) (X.obj (L.φ k)) x0 ∧
                  normalChartCenterOfMassEquationWithBranch (I := I) (X.obj (L.φ k)).metric
                      (normal_enorm (I := I) (X.obj (L.φ k))) x0 B
                      z (mu, xi) = 0 ∧
                    ∃ Lcm : E ≃L[Real] E,
                      HasFDerivAt
                          (fun u : E => normalChartCenterOfMassEquationWithBranch (I := I)
                            (X.obj (L.φ k)).metric
                            (normal_enorm (I := I) (X.obj (L.φ k))) x0 B
                            u (mu, xi))
                          (Lcm : E →L[Real] E) z ∧
                        ∃ (f : ((Fin (pb.A r) → Real) ×
                              (Fin (pb.A r) → E)) → E)
                            (Df : ((Fin (pb.A r) → Real) ×
                              (Fin (pb.A r) → E)) →L[Real] E),
                          f (mu, xi) = z ∧ HasStrictFDerivAt f Df (mu, xi) ∧
                            (∀ᶠ params in nhds (mu, xi),
                              normalChartCenterOfMassEquationWithBranch (I := I) (X.obj (L.φ k)).metric
                                (normal_enorm (I := I) (X.obj (L.φ k))) x0 B
                                (f params) params = 0) ∧
                            (∀ᶠ zp in nhds (z, (mu, xi)),
                              normalChartCenterOfMassEquationWithBranch (I := I) (X.obj (L.φ k)).metric
                                  (normal_enorm (I := I) (X.obj (L.φ k))) x0 B
                                  zp.1 zp.2 = 0 →
                                zp.1 = f zp.2) := by
  classical
  let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
  let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
  let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
  let : IsManifold I 1 (X.obj (L.φ k)).M := IsManifold.of_le
    (I := I) (M := (X.obj (L.φ k)).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj (L.φ k)).M :=
    (X.obj (L.φ k)).sigmaCompact
  let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
  let : ConnectedSpace (X.obj (L.φ k)).M := hconn (L.φ k)
  let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
    (X.obj (L.φ k)).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj (L.φ k)).M :=
    Manifold.metrizableSpace I (X.obj (L.φ k)).M
  let : T3Space (X.obj (L.φ k)).M := inferInstance
  let : RiemannianBundle
      (fun z : (X.obj (L.φ k)).M ↦ TangentSpace I z) :=
    (X.obj (L.φ k)).riemBundle (I := I)
  let : (z : (X.obj (L.φ k)).M) →
      InnerProductSpace Real (TangentSpace I z) :=
    (X.obj (L.φ k)).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj (L.φ k)).M ↦ TangentSpace I z) :=
    (X.obj (L.φ k)).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj (L.φ k)).M :=
    (X.obj (L.φ k)).emetricSpace (I := I)
  let : CompleteSpace (X.obj (L.φ k)).M :=
    MetricComplete.complete (I := I) (X.obj (L.φ k))
      (hcomplete.complete (L.φ k))
  let : MetricSpace (X.obj (L.φ k)).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ k)).M)
  intro mu points join x rad h hsum hxhat hradCage
  let x0 := seqCenterD hd P L k (alpha.1 : Nat)
  let rho0 := aMin * hd.mu (L.rInf (alpha.1 : Nat) + 1)
  rcases hqdata alpha with ⟨hq, _hδ, hρ, hρq⟩
  rcases hbranch alpha with ⟨hfull, hρmetric, hρexp⟩
  have hproper :
      (letI : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
       dist x x0) < 4 * L.lamInf (alpha.1 : Nat) := by
    simpa only [x0] using hat_dist_centerD hd P L pb r hxhat
  have hhd : hd.dist (L.φ k) x x0 < 4 * L.lamInf (alpha.1 : Nat) := by
    rw [← ProperMetricOn.dist_eq hd hre P (L.φ k) x x0]
    exact hproper
  have hed : riemannianEDist I x x0 =
      ENNReal.ofReal (hd.dist (L.φ k) x x0) := by
    have hrealize := hre.edist_eq (L.φ k) x x0
    calc
      riemannianEDist I x x0 = edist x x0 :=
        (IsRiemannianManifold.out (I := I) x x0).symm
      _ = ENNReal.ofReal (hd.dist (L.φ k) x x0) := by
        simpa [PointedRiemannianManifold.emetricSpace] using hrealize
  have hpq : dist x x0 ≤ 4 * L.lamInf (alpha.1 : Nat) := by
    rw [HopfRinow.riemMetric_dist_eq, hed,
      ENNReal.toReal_ofReal (hre.dist_nonneg (L.φ k) x x0)]
    exact hhd.le
  have hresult := HasControlledNormalBranch.exists_centerOfMass_derivative (I := I) hb (L.φ k)
    (hcomplete.complete (L.φ k)) (hconn (L.φ k)) x0 hfull
    mu points join x rad (4 * L.lamInf (alpha.1 : Nat)) hsum h hpq
    hradCage hρ hρq hρmetric hρexp
  simpa only [x0, rho0] using hresult

theorem exists_hat_center_of_massC_at
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) {D aMin : Real}
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (hre : hd.RealizesDistance) (L : NetLimitData hd D P)
    (pb : hd.PackingBound D) (r : Real) (k : Nat)
    {hb : NormalCoordMetricBounds (I := I) X}
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (q : LiveSlot L pb r → NNReal) (δ : LiveSlot L pb r → Real)
    (hqdata : ∀ gamma : LiveSlot L pb r,
      let Rgamma := L.rInf (gamma.1 : Nat) + 1
      let rho := aMin * hd.mu Rgamma
      0 < q gamma ∧ 0 < δ gamma ∧ 0 < rho ∧
        2 * rho < (q gamma : Real))
    (hbranch : ∀ gamma : LiveSlot L pb r,
      let Rgamma := L.rInf (gamma.1 : Nat) + 1
      let rho := aMin * hd.mu Rgamma
      let x0 := seqCenterD hd P L k (gamma.1 : Nat)
      letI : TopologicalSpace (X.obj (L.φ k)).M :=
        (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M :=
        (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M :=
        (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      HasControlledNormalBranch (I := I) (X.obj (L.φ k))
          (hcomplete.complete (L.φ k)) (hconn (L.φ k)) x0
          (q gamma) (δ gamma) rho ∧
        rho ≤ hb.radius (L.φ k) x0 ∧
        rho / 2 ≤ metricCoerciveExpRadius (I := I) (X.obj (L.φ k)).metric x0)
    (alpha : LiveSlot L pb r) :
    letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    letI : IsManifold I 1 (X.obj (L.φ k)).M := IsManifold.of_le
      (I := I) (M := (X.obj (L.φ k)).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj (L.φ k)).M :=
      (X.obj (L.φ k)).sigmaCompact
    letI : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
    letI : ConnectedSpace (X.obj (L.φ k)).M := hconn (L.φ k)
    letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ k)).M :=
      Manifold.metrizableSpace I (X.obj (L.φ k)).M
    letI : T3Space (X.obj (L.φ k)).M := inferInstance
    letI : RiemannianBundle
        (fun z : (X.obj (L.φ k)).M ↦ TangentSpace I z) :=
      (X.obj (L.φ k)).riemBundle (I := I)
    letI : (z : (X.obj (L.φ k)).M) →
        InnerProductSpace Real (TangentSpace I z) :=
      (X.obj (L.φ k)).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj (L.φ k)).M ↦ TangentSpace I z) :=
      (X.obj (L.φ k)).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj (L.φ k)).M :=
      (X.obj (L.φ k)).emetricSpace (I := I)
    letI : CompleteSpace (X.obj (L.φ k)).M :=
      MetricComplete.complete (I := I) (X.obj (L.φ k))
        (hcomplete.complete (L.φ k))
    letI : MetricSpace (X.obj (L.φ k)).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ k)).M)
    ∀ (mu : Fin (pb.A r) → Real)
        (points : Fin (pb.A r) → (X.obj (L.φ k)).M)
        (join : (X.obj (L.φ k)).M → (X.obj (L.φ k)).M → Real →
          (X.obj (L.φ k)).M)
        (x : (X.obj (L.φ k)).M) (rad : Real),
      ∀ h : CenterOfMassConditions (I := I) (X.obj (L.φ k)).metric mu points join x rad,
        ∑ i, mu i = 1 →
        x ∈ NetLimitData.hatBall (I := I) (X := X) hd D P L pb r k alpha.1 →
        ENNReal.ofReal
            (4 * L.lamInf (alpha.1 : Nat) + 2 * rad) <
          ENNReal.ofReal
            ((aMin * hd.mu (L.rInf (alpha.1 : Nat) + 1)) / 2) →
          HasChartCenterOfMassSolution (I := I) (X.obj (L.φ k))
            (hcomplete.complete (L.φ k)) (hconn (L.φ k))
            (seqCenterD hd P L k (alpha.1 : Nat))
            (c2RadiusNormalBallChart (I := I) (X.obj (L.φ k))
              (seqCenterD hd P L k (alpha.1 : Nat)))
            (q := q alpha) (delta := δ alpha) mu points join x rad h := by
  classical
  let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
  let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
  let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
  let : IsManifold I 1 (X.obj (L.φ k)).M := IsManifold.of_le
    (I := I) (M := (X.obj (L.φ k)).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj (L.φ k)).M :=
    (X.obj (L.φ k)).sigmaCompact
  let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
  let : ConnectedSpace (X.obj (L.φ k)).M := hconn (L.φ k)
  let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
    (X.obj (L.φ k)).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj (L.φ k)).M :=
    Manifold.metrizableSpace I (X.obj (L.φ k)).M
  let : T3Space (X.obj (L.φ k)).M := inferInstance
  let : RiemannianBundle
      (fun z : (X.obj (L.φ k)).M ↦ TangentSpace I z) :=
    (X.obj (L.φ k)).riemBundle (I := I)
  let : (z : (X.obj (L.φ k)).M) →
      InnerProductSpace Real (TangentSpace I z) :=
    (X.obj (L.φ k)).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj (L.φ k)).M ↦ TangentSpace I z) :=
    (X.obj (L.φ k)).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj (L.φ k)).M :=
    (X.obj (L.φ k)).emetricSpace (I := I)
  let : CompleteSpace (X.obj (L.φ k)).M :=
    MetricComplete.complete (I := I) (X.obj (L.φ k))
      (hcomplete.complete (L.φ k))
  let : MetricSpace (X.obj (L.φ k)).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ k)).M)
  intro mu points join x rad h hsum hxhat hradCage
  let x0 := seqCenterD hd P L k (alpha.1 : Nat)
  let rho0 := aMin * hd.mu (L.rInf (alpha.1 : Nat) + 1)
  rcases hqdata alpha with ⟨_hq, _hδ, hρ, hρq⟩
  rcases hbranch alpha with ⟨hfull, hρmetric, hρexp⟩
  have hproper :
      (letI : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
       dist x x0) < 4 * L.lamInf (alpha.1 : Nat) := by
    simpa only [x0] using hat_dist_centerD hd P L pb r hxhat
  have hhd : hd.dist (L.φ k) x x0 < 4 * L.lamInf (alpha.1 : Nat) := by
    rw [← ProperMetricOn.dist_eq hd hre P (L.φ k) x x0]
    exact hproper
  have hed : riemannianEDist I x x0 =
      ENNReal.ofReal (hd.dist (L.φ k) x x0) := by
    have hrealize := hre.edist_eq (L.φ k) x x0
    calc
      riemannianEDist I x x0 = edist x x0 :=
        (IsRiemannianManifold.out (I := I) x x0).symm
      _ = ENNReal.ofReal (hd.dist (L.φ k) x x0) := by
        simpa [PointedRiemannianManifold.emetricSpace] using hrealize
  have hpq : dist x x0 ≤ 4 * L.lamInf (alpha.1 : Nat) := by
    rw [HopfRinow.riemMetric_dist_eq, hed,
      ENNReal.toReal_ofReal (hre.dist_nonneg (L.φ k) x x0)]
    exact hhd.le
  have hresult := HasControlledNormalBranch.exists_centerOfMass_solution (I := I) hb (L.φ k)
    (hcomplete.complete (L.φ k)) (hconn (L.φ k)) x0 hfull
    mu points join x rad (4 * L.lamInf (alpha.1 : Nat)) hsum h hpq
    hradCage hρ hρq hρmetric hρexp
  simpa only [x0, rho0] using hresult

theorem exists_hat_center_of_mass_equation
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) {D aMin : Real}
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (hre : hd.RealizesDistance) (L : NetLimitData hd D P)
    (pb : hd.PackingBound D) (r : Real) (k : Nat)
    {hb : NormalCoordMetricBounds (I := I) X}
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (q : LiveSlot L pb r → NNReal) (δ : LiveSlot L pb r → Real)
    (hstable : ∀ gamma : Fin (pb.A r),
      (seqCenter hd D P (L.φ k) (gamma : Nat)).isSome =
        L.alive (gamma : Nat))
    (hqdata : ∀ gamma : LiveSlot L pb r,
      let Rgamma := L.rInf (gamma.1 : Nat) + 1
      let rho := aMin * hd.mu Rgamma
      0 < q gamma ∧ 0 < δ gamma ∧ 0 < rho ∧
        2 * rho < (q gamma : Real))
    (hbranch : ∀ gamma : LiveSlot L pb r,
      let Rgamma := L.rInf (gamma.1 : Nat) + 1
      let rho := aMin * hd.mu Rgamma
      let x0 := seqCenterD hd P L k (gamma.1 : Nat)
      letI : TopologicalSpace (X.obj (L.φ k)).M :=
        (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M :=
        (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M :=
        (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      HasControlledNormalBranch (I := I) (X.obj (L.φ k))
          (hcomplete.complete (L.φ k)) (hconn (L.φ k)) x0
          (q gamma) (δ gamma) rho ∧
        rho ≤ hb.radius (L.φ k) x0 ∧
        rho / 2 ≤ metricCoerciveExpRadius (I := I) (X.obj (L.φ k)).metric x0)
    :
    letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    letI : IsManifold I 1 (X.obj (L.φ k)).M := IsManifold.of_le
      (I := I) (M := (X.obj (L.φ k)).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj (L.φ k)).M :=
      (X.obj (L.φ k)).sigmaCompact
    letI : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
    letI : ConnectedSpace (X.obj (L.φ k)).M := hconn (L.φ k)
    letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ k)).M :=
      Manifold.metrizableSpace I (X.obj (L.φ k)).M
    letI : T3Space (X.obj (L.φ k)).M := inferInstance
    letI : RiemannianBundle
        (fun z : (X.obj (L.φ k)).M ↦ TangentSpace I z) :=
      (X.obj (L.φ k)).riemBundle (I := I)
    letI : (z : (X.obj (L.φ k)).M) →
        InnerProductSpace Real (TangentSpace I z) :=
      (X.obj (L.φ k)).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj (L.φ k)).M ↦ TangentSpace I z) :=
      (X.obj (L.φ k)).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj (L.φ k)).M :=
      (X.obj (L.φ k)).emetricSpace (I := I)
    letI : CompleteSpace (X.obj (L.φ k)).M :=
      MetricComplete.complete (I := I) (X.obj (L.φ k))
        (hcomplete.complete (L.φ k))
    letI : MetricSpace (X.obj (L.φ k)).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ k)).M)
    ∀ (mu : Fin (pb.A r) → Real)
        (points : Fin (pb.A r) → (X.obj (L.φ k)).M)
        (join : (X.obj (L.φ k)).M → (X.obj (L.φ k)).M → Real →
          (X.obj (L.φ k)).M)
        (x : (X.obj (L.φ k)).M) (rad : Real),
      ∀ h : CenterOfMassConditions (I := I) (X.obj (L.φ k)).metric mu points join x rad,
        (∀ gamma, mu gamma ≠ 0 →
          x ∈ NetLimitData.hatBall (I := I) (X := X) hd D P L pb r k gamma) →
        (∀ gamma : LiveSlot L pb r,
          ENNReal.ofReal
              (4 * L.lamInf (gamma.1 : Nat) + 2 * rad) <
            ENNReal.ofReal
              ((aMin * hd.mu (L.rInf (gamma.1 : Nat) + 1)) / 2)) →
        ∃ gamma : LiveSlot L pb r,
          ∃ (hq : 0 < q gamma)
              (e : OpenPartialHomeomorph (E × E) (E × E))
              (he : IsNormalDiag (I := I) (X.obj (L.φ k))
                (hcomplete.complete (L.φ k)) (hconn (L.φ k))
                (seqCenterD hd P L k (gamma.1 : Nat))
                (q gamma) (δ gamma) e),
            NormalDiagFence (I := I) (X.obj (L.φ k))
                (seqCenterD hd P L k (gamma.1 : Nat)) (q gamma) e ∧
              let x0 := seqCenterD hd P L k (gamma.1 : Nat)
              let B := IsNormalDiag.toBranch (I := I) (X.obj (L.φ k))
                (hcomplete.complete (L.φ k)) (hconn (L.φ k)) x0 hq he
              let c := centerOfMass (I := I) (X.obj (L.φ k)).metric
                mu points join x rad h
              let xi : Fin (pb.A r) → E := fun i ↦
                NormalCoordinates.normalChartAt
                  (I := I) (X.obj (L.φ k)).metric x0 (points i)
              normalChartCenterOfMassEquationWithBranch (I := I) (X.obj (L.φ k)).metric
                (normal_enorm (I := I) (X.obj (L.φ k))) x0 B
                (NormalCoordinates.normalChartAt
                  (I := I) (X.obj (L.φ k)).metric x0 c)
                (mu, xi) = 0 := by
  classical
  let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
  let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
  let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
  let : IsManifold I 1 (X.obj (L.φ k)).M := IsManifold.of_le
    (I := I) (M := (X.obj (L.φ k)).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj (L.φ k)).M :=
    (X.obj (L.φ k)).sigmaCompact
  let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
  let : ConnectedSpace (X.obj (L.φ k)).M := hconn (L.φ k)
  let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
    (X.obj (L.φ k)).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj (L.φ k)).M :=
    Manifold.metrizableSpace I (X.obj (L.φ k)).M
  let : T3Space (X.obj (L.φ k)).M := inferInstance
  let : RiemannianBundle
      (fun z : (X.obj (L.φ k)).M ↦ TangentSpace I z) :=
    (X.obj (L.φ k)).riemBundle (I := I)
  let : (z : (X.obj (L.φ k)).M) →
      InnerProductSpace Real (TangentSpace I z) :=
    (X.obj (L.φ k)).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj (L.φ k)).M ↦ TangentSpace I z) :=
    (X.obj (L.φ k)).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj (L.φ k)).M :=
    (X.obj (L.φ k)).emetricSpace (I := I)
  let : CompleteSpace (X.obj (L.φ k)).M :=
    MetricComplete.complete (I := I) (X.obj (L.φ k))
      (hcomplete.complete (L.φ k))
  let : MetricSpace (X.obj (L.φ k)).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ k)).M)
  intro mu points join x rad h hhat hradCage
  obtain ⟨gamma, hgamma⟩ := h.μ_pos
  have hxhat := hhat gamma (ne_of_gt hgamma)
  have halive : L.alive (gamma : Nat) = true :=
    hat_mem_live hd P L pb r (hstable gamma) hxhat
  let gammaLive : LiveSlot L pb r := ⟨gamma, halive⟩
  refine ⟨gammaLive, ?_⟩
  exact exists_hat_center_of_mass_equation_at (I := I) hd P hre L pb r k hcomplete hconn
    q δ hqdata hbranch gammaLive mu points join x rad h hxhat (hradCage gammaLive)

theorem exists_center_of_mass_branch
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hb : NormalCoordMetricBounds (I := I) X) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ ρ : Real}
    (hdom : HasNormalBranchDom (I := I) (X.obj k) hcomplete hconn x q δ ρ)
    {ι : Type} [Fintype ι] (μ : ι → Real) (points : ι → (X.obj k).M)
    (join : (X.obj k).M → (X.obj k).M → Real → (X.obj k).M)
    (p : (X.obj k).M) (r R : Real) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle (I := I)
    letI : (y : (X.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    ∀ h : CenterOfMassConditions (I := I) (X.obj k).metric μ points join p r,
      (letI : MetricSpace (X.obj k).M :=
          HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M);
        dist p x ≤ R) →
      ENNReal.ofReal (R + 2 * r) < ENNReal.ofReal (ρ / 2) →
      ρ / 2 < metricCoerciveExpRadius (I := I) (X.obj k).metric x →
      ∃ B : DiagonalInverseBranch (I := I) (X.obj k).metric
          (normal_enorm (I := I) (X.obj k)) x,
        ∀ i, (centerOfMass (I := I) (ι := ι) (X.obj k).metric μ points join p r h,
          points i) ∈ B.coordinateDomain := by
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle (I := I)
  let : (y : (X.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  intro h hpq hscale hρExp
  have hpairs : ∀ i,
      max
        (riemannianEDist I
          (centerOfMass (I := I) (ι := ι) (X.obj k).metric μ points join p r h) x)
        (riemannianEDist I (points i) x) < ENNReal.ofReal (ρ / 2) :=
    centerPairs_lt_le (I := I) (X.obj k).metric μ points join p r h x R hpq hscale
  exact HasNormalBranchDom.exists_branch_containing_pairs (I := I) hb k hcomplete hconn x hdom
    (fun _ ↦ centerOfMass (I := I) (ι := ι) (X.obj k).metric μ points join p r h) points
    hρExp (by simpa [riemannianEDist_comm] using hpairs)

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/Construction/Branch.lean ======
