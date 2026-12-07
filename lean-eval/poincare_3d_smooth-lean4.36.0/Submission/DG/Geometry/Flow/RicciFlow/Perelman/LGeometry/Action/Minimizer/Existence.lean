-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Regularity/Interior.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Minimizer/PrefixMinimality.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Minimizer/EulerLagrangeRegularity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Minimizer/C1Regularity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Minimizer/Extension.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Minimizer/RegularizedExistence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Minimizer/Existence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.ChartPartition.Regularity.AccelerationAtNodes
import Submission.DG.Analysis.Calculus.Manifold.AbsolutelyContinuous
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.ChartPartition.Construction.TwoPieceSplicing
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Integrability
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Minimizer.RegularizedC1Attainment
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.Congruence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.ChartPartition.Construction.Sobolev
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Minimizer.CarrierC1Regularity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.ExponentialMap
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.ChartPartition.Regularity.C1
import Submission.DG.Geometry.Exponential.Variation.Jacobi
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.LocalExistence.Curve
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Length
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Defs

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Regularity/Interior.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}

private theorem has_fin_segment
    {m : Nat} (hm : 0 < m) (t : Fin (m + 1) → Real)
    (ht : Monotone t) {a b s : Real} (ht0 : t 0 = a)
    (htlast : t (Fin.last m) = b) (hs : s ∈ Icc a b) :
    ∃ i : Fin m, s ∈ Icc (t i.castSucc) (t i.succ) := by
  let P : Nat → Prop := fun k ↦ ∃ hk : k < m + 1, s ≤ t ⟨k, hk⟩
  have hP : ∃ k, P k := by
    refine ⟨m, Nat.lt_succ_self m, ?_⟩
    have hlast : t ⟨m, Nat.lt_succ_self m⟩ = b := by
      simpa only [Fin.last] using htlast
    simpa only [hlast] using hs.2
  let k := Nat.find hP
  rcases Nat.find_spec hP with ⟨hklt, hks⟩
  by_cases hk0 : k = 0
  · let i : Fin m := ⟨0, hm⟩
    refine ⟨i, ?_⟩
    have hsa : s = a := by
      apply le_antisymm
      · have hidx : (⟨k, hklt⟩ : Fin (m + 1)) = 0 := by
          ext
          exact hk0
        rw [hidx, ht0] at hks
        exact hks
      · exact hs.1
    subst s
    constructor
    · have hidx : i.castSucc = (0 : Fin (m + 1)) := by ext; rfl
      rw [hidx, ht0]
    · rw [← ht0]
      exact ht (Fin.zero_le _)
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    let i : Fin m := ⟨k - 1, by omega⟩
    have hprev : ¬ P (k - 1) := Nat.find_min hP (by omega)
    refine ⟨i, ?_⟩
    constructor
    · have hnot : ¬ s ≤ t ⟨k - 1, by omega⟩ := by
        intro hle
        exact hprev ⟨by omega, hle⟩
      exact le_of_lt (lt_of_not_ge hnot)
    · have hidx : i.succ = (⟨k, hklt⟩ : Fin (m + 1)) := by
        ext
        change k - 1 + 1 = k
        omega
      rw [hidx]
      exact hks

omit [CompactSpace M] in
theorem lRegularizedAction_minimizer_differentiable_and_acceleration_eq_on_interior
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (T a b : Real) {m : Nat} (t : Fin (m + 1) → Real)
    (ht : StrictMono t) (ht0 : t 0 = a)
    (htlast : t (Fin.last m) = b)
    (p : Fin m → M) (gamma : Real → M) (hgamma : Continuous gamma)
    (u : (i : Fin m) → timeH1 E (partitionIntervalLength t i))
    (hsrc : ∀ i, MapsTo gamma
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source)
    (hrep : ∀ i, EqOn (u i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)))
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular)
    (hmin : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b) :
    ∀ s ∈ Ioo a b,
      MDifferentiableAt (modelWithCornersSelf Real Real) I gamma s ∧
      DifferentiableAt Real
        (chartRepAt (I := I) gamma
          (fun r ↦ lVelocity (I := I) gamma r) s) s ∧
      covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) gamma
          (fun r ↦ lVelocity (I := I) gamma r) s =
        lRegularizedAccel S T s (gamma s) (lVelocity (I := I) gamma s) := by
  classical
  intro s hs
  cases m with
  | zero =>
      have hab : a = b := ht0.symm.trans
        ((congrArg t (Fin.ext (by simp))).trans htlast)
      exfalso
      rw [hab] at hs
      exact (hs.1.trans hs.2).false
  | succ n =>
      obtain ⟨i, hi⟩ := has_fin_segment (Nat.succ_pos n) t ht.monotone
        ht0 htlast ⟨hs.1.le, hs.2.le⟩
      by_cases hleft : s = t i.castSucc
      · have hi0 : i ≠ 0 := by
          intro hi0
          subst i
          have hzero : (0 : Fin (n + 1)).castSucc =
              (0 : Fin (n + 2)) := by ext; rfl
          rw [hzero, ht0] at hleft
          exact hs.1.ne hleft.symm
        obtain ⟨q, hq⟩ := Fin.exists_succ_eq.mpr hi0
        cases n with
        | zero => exact Fin.elim0 q
        | succ n =>
            have hsnode : s = t q.succ.castSucc := by
              rw [hleft, ← hq]
            rw [hsnode]
            exact lRegularizedAction_minimizer_acceleration_eq_at_partition_nodes (I := I) S hS T a b t ht ht0 htlast p
              gamma hgamma u hsrc hrep hreg hmin q
      · by_cases hright : s = t i.succ
        · have hilast : i ≠ Fin.last n := by
            intro hilast
            subst i
            have hidx : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
            rw [hidx, htlast] at hright
            exact hs.2.ne hright
          obtain ⟨q, hq⟩ := Fin.exists_castSucc_eq.mpr hilast
          cases n with
          | zero => exact Fin.elim0 q
          | succ n =>
              have hsnode : s = t q.succ.castSucc := by
                rw [hright]
                congr 1
                apply Fin.ext
                have hv := congrArg Fin.val hq
                simp only [Fin.val_castSucc] at hv
                simp only [Fin.val_succ, Fin.val_castSucc]
                omega
              rw [hsnode]
              exact lRegularizedAction_minimizer_acceleration_eq_at_partition_nodes (I := I) S hS T a b t ht ht0 htlast p
                gamma hgamma u hsrc hrep hreg hmin q
        · have hsopen : s ∈ Ioo (t i.castSucc) (t i.succ) :=
            ⟨lt_of_le_of_ne hi.1 (Ne.symm hleft),
              lt_of_le_of_ne hi.2 hright⟩
          have hgamma2 := lRegularizedAction_minimizer_contMDiffAt_two_of_mem_chart_piece_interior (I := I) S hS T a b t ht ht0
            htlast p gamma hgamma u hsrc hrep hreg hmin i s hsopen
          exact ⟨hgamma2.mdifferentiableAt (by norm_num),
            DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve.velocity_coord_diff
              (I := I) gamma s hgamma2,
            lRegularizedAction_minimizer_acceleration_eq_on_chart_piece_interior (I := I) S hS T a b t ht ht0 htlast p
              gamma hgamma u hsrc hrep hreg hmin i s hsopen⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}


omit [CompactSpace M] in
theorem lRegularizedAction_minimizer_differentiable_and_acceleration_eq_on_interior_of_spatial_derivatives
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (T a b : Real) {m : Nat} (t : Fin (m + 1) → Real)
    (ht : StrictMono t) (ht0 : t 0 = a)
    (htlast : t (Fin.last m) = b)
    (p : Fin m → M) (gamma : Real → M) (hgamma : Continuous gamma)
    (u : (i : Fin m) → timeH1 E (partitionIntervalLength t i))
    (hsrc : ∀ i, MapsTo gamma
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source)
    (hrep : ∀ i, EqOn (u i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)))
    (J : Set Real) (hJ : J ⊆ D.carrier)
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J)
    (hreg : ∀ s ∈ Ioo a b, T - s ^ 2 ∈ D.regular)
    (hGramFd : ∀ i, ContinuousOn (fun z : Real × E => fderiv Real
      (fun y : E => chartGramOp (I := I) S.family (p i) (z.1, y)) z.2)
      (J ×ˢ interior (extChartAt I (p i)).target))
    (hScalFd : ∀ i, ContinuousOn (fun z : Real × E => fderiv Real
      (DifferentialGeometry.Tensor.Coordinates.scalarOnE (I := I) (p i) (S.scalar z.1)) z.2)
      (J ×ˢ interior (extChartAt I (p i)).target))
    (hmin : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b) :
    ∀ s ∈ Ioo a b,
      MDifferentiableAt (modelWithCornersSelf Real Real) I gamma s ∧
      DifferentiableAt Real
        (chartRepAt (I := I) gamma
          (fun r ↦ lVelocity (I := I) gamma r) s) s ∧
      covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) gamma
          (fun r ↦ lVelocity (I := I) gamma r) s =
        lRegularizedAccel S T s (gamma s) (lVelocity (I := I) gamma s) := by
  classical
  intro s hs
  cases m with
  | zero =>
      have hab : a = b := ht0.symm.trans
        ((congrArg t (Fin.ext (by simp))).trans htlast)
      exfalso
      rw [hab] at hs
      exact (hs.1.trans hs.2).false
  | succ n =>
      obtain ⟨i, hi⟩ := has_fin_segment (Nat.succ_pos n) t ht.monotone
        ht0 htlast ⟨hs.1.le, hs.2.le⟩
      by_cases hleft : s = t i.castSucc
      · have hi0 : i ≠ 0 := by
          intro hi0
          subst i
          have hzero : (0 : Fin (n + 1)).castSucc =
              (0 : Fin (n + 2)) := by ext; rfl
          rw [hzero, ht0] at hleft
          exact hs.1.ne hleft.symm
        obtain ⟨q, hq⟩ := Fin.exists_succ_eq.mpr hi0
        cases n with
        | zero => exact Fin.elim0 q
        | succ n =>
            have hsnode : s = t q.succ.castSucc := by
              rw [hleft, ← hq]
            rw [hsnode]
            exact lRegularizedAction_minimizer_acceleration_eq_at_partition_nodes_of_spatial_derivatives (I := I) S hS T a b t ht ht0 htlast p
              gamma hgamma u hsrc hrep J hJ htime hreg hGramFd hScalFd hmin q
      · by_cases hright : s = t i.succ
        · have hilast : i ≠ Fin.last n := by
            intro hilast
            subst i
            have hidx : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
            rw [hidx, htlast] at hright
            exact hs.2.ne hright
          obtain ⟨q, hq⟩ := Fin.exists_castSucc_eq.mpr hilast
          cases n with
          | zero => exact Fin.elim0 q
          | succ n =>
              have hsnode : s = t q.succ.castSucc := by
                rw [hright]
                congr 1
                apply Fin.ext
                have hv := congrArg Fin.val hq
                simp only [Fin.val_castSucc] at hv
                simp only [Fin.val_succ, Fin.val_castSucc]
                omega
              rw [hsnode]
              exact lRegularizedAction_minimizer_acceleration_eq_at_partition_nodes_of_spatial_derivatives (I := I) S hS T a b t ht ht0 htlast p
                gamma hgamma u hsrc hrep J hJ htime hreg hGramFd hScalFd hmin q
        · have hsopen : s ∈ Ioo (t i.castSucc) (t i.succ) :=
            ⟨lt_of_le_of_ne hi.1 (Ne.symm hleft),
              lt_of_le_of_ne hi.2 hright⟩
          have hgamma2 := lRegularizedAction_minimizer_contMDiffAt_two_of_mem_chart_piece_interior_of_spatial_derivatives (I := I) S hS T a b t ht ht0
            htlast p gamma hgamma u hsrc hrep J hJ htime hreg hGramFd hScalFd hmin i s hsopen
          exact ⟨hgamma2.mdifferentiableAt (by norm_num),
            DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve.velocity_coord_diff
              (I := I) gamma s hgamma2,
            lRegularizedAction_minimizer_acceleration_eq_on_chart_piece_interior_of_spatial_derivatives (I := I) S hS T a b t ht ht0 htlast p
              gamma hgamma u hsrc hrep J hJ htime hreg hGramFd hScalFd hmin i s hsopen⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Regularity/Interior.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Minimizer/PrefixMinimality.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Filter Function Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {D : RealTimeInterval}

section Prefix

variable {M : Type u} [UniformSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M]

omit [CompactSpace M] in
theorem lRegularized_prefix_min
    (S : SolutionOn (I := I) (M := M) D)
    (hMet : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric)
    (hSc : ScalarSTContOn (I := I) (M := M) S)
    (T a c b : Real) (hac : a < c) (hcb : c < b)
    (gamma : Real → M)
    (hgamma : ContMDiffOn (modelWithCornersSelf Real Real) I 1 gamma
      (Icc a b))
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular)
    (hmin : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b) :
    ∀ delta : Real → M,
      ContMDiffOn (modelWithCornersSelf Real Real) I 1 delta (Icc a c) →
      delta a = gamma a → delta c = gamma c →
      lRegularizedAction S T gamma a c ≤ lRegularizedAction S T delta a c := by
  intro delta hdelta hda hdc
  have hgammaTail : ContMDiffOn (modelWithCornersSelf Real Real) I 1 gamma
      (Icc c b) := hgamma.mono (by
    intro s hs
    exact ⟨hac.le.trans hs.1, hs.2⟩)
  obtain ⟨eta, m, t, p, u, hetaDelta, hetaGamma, htmono, ht0, htlast,
      _hc, hsrc, hrep⟩ :=
    exists_chartH1_join (I := I) a c b hac hcb delta gamma
      hdelta hgammaTail hdc
  obtain ⟨alpha, _w, halpha, halphaa, halphab, _hsrcAlpha, _hrepAlpha,
      _hw, _huniform, haction⟩ :=
    lAction_c1_dense (I := I) S hMet hSc T a b t htmono ht0 htlast p eta u
      hsrc hrep hreg
  have hetaA : eta a = gamma a :=
    (hetaDelta ⟨le_rfl, hac.le⟩).trans hda
  have hetaB : eta b = gamma b := hetaGamma ⟨hcb.le, le_rfl⟩
  have hwhole : lRegularizedAction S T gamma a b ≤ lRegularizedAction S T eta a b := by
    apply ge_of_tendsto haction
    exact Eventually.of_forall fun n ↦
      hmin (alpha n) (halpha n) ((halphaa n).trans hetaA)
        ((halphab n).trans hetaB)
  have hregAC : ∀ s ∈ Icc a c, T - s ^ 2 ∈ D.regular := by
    intro s hs
    exact hreg s ⟨hs.1, hs.2.trans hcb.le⟩
  have hregCB : ∀ s ∈ Icc c b, T - s ^ 2 ∈ D.regular := by
    intro s hs
    exact hreg s ⟨hac.le.trans hs.1, hs.2⟩
  have hgammaHead : ContMDiffOn (modelWithCornersSelf Real Real) I 1 gamma
      (Icc a c) := hgamma.mono (by
    intro s hs
    exact ⟨hs.1, hs.2.trans hcb.le⟩)
  have hetaHead : ContMDiffOn (modelWithCornersSelf Real Real) I 1 eta
      (Icc a c) := hdelta.congr fun s hs ↦ hetaDelta hs
  have hetaTail : ContMDiffOn (modelWithCornersSelf Real Real) I 1 eta
      (Icc c b) := hgammaTail.congr fun s hs ↦ hetaGamma hs
  have hgammaIntAC :=
    intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one (I := I) S hMet hSc T a c hac.le gamma hgammaHead hregAC
  have hgammaIntCB :=
    intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one (I := I) S hMet hSc T c b hcb.le gamma hgammaTail hregCB
  have hetaIntAC :=
    intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one (I := I) S hMet hSc T a c hac.le eta hetaHead hregAC
  have hetaIntCB :=
    intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one (I := I) S hMet hSc T c b hcb.le eta hetaTail hregCB
  have hgammaAdd :=
    lRegularizedAction_add (I := I) S T gamma a c b hgammaIntAC hgammaIntCB
  have hetaAdd := lRegularizedAction_add (I := I) S T eta a c b hetaIntAC hetaIntCB
  have hetaAC : lRegularizedAction S T eta a c = lRegularizedAction S T delta a c := by
    apply lRegularizedAction_congr (I := I) S T
    intro s hs
    have hs' : s ∈ Ioo a c := by
      simpa only [uIoo_of_le hac.le] using hs
    exact hetaDelta ⟨hs'.1.le, hs'.2.le⟩
  have hetaCB : lRegularizedAction S T eta c b = lRegularizedAction S T gamma c b := by
    apply lRegularizedAction_congr (I := I) S T
    intro s hs
    have hs' : s ∈ Ioo c b := by
      simpa only [uIoo_of_le hcb.le] using hs
    exact hetaGamma ⟨hs'.1.le, hs'.2.le⟩
  rw [← hgammaAdd, ← hetaAdd, hetaAC, hetaCB] at hwhole
  linarith

end Prefix

section Compact

variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

theorem lRegularizedCostC1_eq_on
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T t0 t1 a b : Real) (hab : a < b)
    (htime : Icc t0 t1 ⊆ D.carrier)
    (hback : ∀ s ∈ Icc a b, T - s ^ 2 ∈ Icc t0 t1)
    (x y : M) (gamma : Real → M)
    (hgamma : ContMDiffOn (modelWithCornersSelf Real Real) I 1 gamma
      (Icc a b))
    (hga : gamma a = x) (hgb : gamma b = y)
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular)
    (hmin : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta a = x → delta b = y →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b) :
    lRegularizedAction S T gamma a b = lRegularizedCostC1 S T a b x y := by
  let c : Real := (a + b) / 2
  have hac : a < c := by
    simp only [c]
    linarith
  have hcb : c < b := by
    simp only [c]
    linarith
  have hgammaHead : ContMDiffOn (modelWithCornersSelf Real Real) I 1 gamma
      (Icc a c) := hgamma.mono (by
    intro s hs
    exact ⟨hs.1, hs.2.trans hcb.le⟩)
  have hgammaTail : ContMDiffOn (modelWithCornersSelf Real Real) I 1 gamma
      (Icc c b) := hgamma.mono (by
    intro s hs
    exact ⟨hac.le.trans hs.1, hs.2⟩)
  obtain ⟨eta, m, t, p, u, hetaHead, hetaTail, htmono, ht0, htlast,
      _hc, hsrc, hrep⟩ :=
    exists_chartH1_join (I := I) a c b hac hcb gamma gamma
      hgammaHead hgammaTail rfl
  have hMet : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric :=
    hS.smoothMetric
  have hSc : ScalarSTContOn (I := I) (M := M) S := ⟨hS.scalarCont⟩
  obtain ⟨alpha, _w, halpha, halphaa, halphab, _hsrcAlpha, _hrepAlpha,
      _hw, _huniform, haction⟩ :=
    lAction_c1_dense (I := I) S hMet hSc T a b t htmono ht0 htlast p eta u
      hsrc hrep hreg
  have hetaA : eta a = x := (hetaHead ⟨le_rfl, hac.le⟩).trans hga
  have hetaB : eta b = y := (hetaTail ⟨hcb.le, le_rfl⟩).trans hgb
  have hetaEq : lRegularizedAction S T eta a b = lRegularizedAction S T gamma a b := by
    apply lRegularizedAction_congr (I := I) S T
    intro s hs
    have hs' : s ∈ Ioo a b := by
      simpa only [uIoo_of_le hab.le] using hs
    by_cases hsc : s ≤ c
    · exact hetaHead ⟨hs'.1.le, hsc⟩
    · exact hetaTail ⟨(lt_of_not_ge hsc).le, hs'.2.le⟩
  have hcostGamma : lRegularizedCostC1 S T a b x y ≤ lRegularizedAction S T gamma a b := by
    rw [← hetaEq]
    apply ge_of_tendsto haction
    exact Eventually.of_forall fun n ↦
      lRegularizedCostC1_le (I := I) S hS T t0 t1 a b hab.le htime hback x y
        (alpha n) (halpha n) ((halphaa n).trans hetaA)
        ((halphab n).trans hetaB) hreg
  have hcosts : {r : Real | ∃ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta ∧
        delta a = x ∧ delta b = y ∧ lRegularizedAction S T delta a b = r}.Nonempty := by
    refine ⟨lRegularizedAction S T (alpha 0) a b, alpha 0, halpha 0,
      (halphaa 0).trans hetaA, (halphab 0).trans hetaB, rfl⟩
  have hgammaCost : lRegularizedAction S T gamma a b ≤ lRegularizedCostC1 S T a b x y := by
    change lRegularizedAction S T gamma a b ≤ sInf {r : Real | ∃ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta ∧
        delta a = x ∧ delta b = y ∧ lRegularizedAction S T delta a b = r}
    apply le_csInf hcosts
    intro r hr
    obtain ⟨delta, hdelta, hda, hdb, rfl⟩ := hr
    exact hmin delta hdelta hda hdb
  exact le_antisymm hgammaCost hcostGamma

end Compact

end DifferentialGeometry.PDE.RicciFlow.Perelman

end

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Set Filter MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {D : RealTimeInterval}

theorem lRegularizedAction_minimal_on_subinterval_of_absolutelyContinuousOnInterval
    (S : SolutionOn (I := I) (M := M) D) (T a c d b : ℝ)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (gamma : ℝ → M) (hgamma : Manifold.absolutelyContinuousOnInterval I gamma a b)
    (hint : IntervalIntegrable (lRegularizedLagrangian S T gamma) volume a b)
    (hmin : ∀ eta : ℝ → M, Manifold.absolutelyContinuousOnInterval I eta a b →
      IntervalIntegrable (lRegularizedLagrangian S T eta) volume a b →
      eta a = gamma a → eta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T eta a b) :
    ∀ delta : ℝ → M, Manifold.absolutelyContinuousOnInterval I delta c d →
      IntervalIntegrable (lRegularizedLagrangian S T delta) volume c d →
      delta c = gamma c → delta d = gamma d →
      lRegularizedAction S T gamma c d ≤ lRegularizedAction S T delta c d := by
  classical
  intro delta hdelta hdeltaInt hdeltaC hdeltaD
  have hab := hac.trans (hcd.trans hdb)
  have hgammaAC (s t : ℝ) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
      Manifold.absolutelyContinuousOnInterval I gamma s t :=
    Manifold.absolutelyContinuousOnInterval_mono hgamma (by
      simpa only [uIcc_of_le hst, uIcc_of_le hab] using Icc_subset_Icc has htb)
  have hgammaInt (s t : ℝ) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
      IntervalIntegrable (lRegularizedLagrangian S T gamma) volume s t :=
    hint.mono_set (by
      simpa only [uIcc_of_le hst, uIcc_of_le hab] using Icc_subset_Icc has htb)
  let beta : ℝ → M := (Iic c).piecewise gamma delta
  have hbetaLeft (r : ℝ) (hr : r ≤ c) : beta r = gamma r := ite_eq_left hr
  have hbetaRight (r : ℝ) (hr : c ≤ r) : beta r = delta r := by
    rcases hr.eq_or_lt with hr | hr
    · subst r
      exact (hbetaLeft c le_rfl).trans hdeltaC.symm
    · exact ite_eq_right (not_le.mpr hr)
  have hbeta : Manifold.absolutelyContinuousOnInterval I beta a d :=
    Manifold.absolutelyContinuousOnInterval_piecewise_Iic
      (hgammaAC a c le_rfl hac (hcd.trans hdb)) hdelta hac hcd hdeltaC.symm
  let eta : ℝ → M := (Iic d).piecewise beta gamma
  have heta : Manifold.absolutelyContinuousOnInterval I eta a b :=
    Manifold.absolutelyContinuousOnInterval_piecewise_Iic hbeta
      (hgammaAC d b (hac.trans hcd) hdb le_rfl) (hac.trans hcd) hdb
      ((hbetaRight d hcd).trans hdeltaD)
  have hleft : EqOn eta gamma (Icc a c) := by
    intro r hr
    exact (ite_eq_left (hr.2.trans hcd)).trans (hbetaLeft r hr.2)
  have hmiddle : EqOn eta delta (Icc c d) := by
    intro r hr
    exact (ite_eq_left hr.2).trans (hbetaRight r hr.1)
  have hright : EqOn eta gamma (Icc d b) := by
    intro r hr
    rcases hr.1.eq_or_lt with heq | hlt
    · subst r
      exact (hmiddle ⟨hcd, le_rfl⟩).trans hdeltaD
    · exact ite_eq_right (not_le.mpr hlt)
  have hlag (alpha beta : ℝ → M) (s t : ℝ) (hst : s ≤ t)
      (heq : EqOn alpha beta (Icc s t)) :
      EqOn (lRegularizedLagrangian S T alpha) (lRegularizedLagrangian S T beta) (uIoo s t) := by
    intro r hr
    rw [uIoo_of_le hst] at hr
    have hn : alpha =ᶠ[𝓝 r] beta := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
      exact heq (Ioo_subset_Icc_self hx)
    have hv := hn.self_of_nhds
    have hder := hn.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := I)
    unfold lRegularizedLagrangian lVelocity
    rw [hv, hder]
    rfl
  have hlagLeft := hlag eta gamma a c hac hleft
  have hlagMiddle := hlag eta delta c d hcd hmiddle
  have hlagRight := hlag eta gamma d b hdb hright
  have hgammaIntLeft := hgammaInt a c le_rfl hac (hcd.trans hdb)
  have hgammaIntMiddle := hgammaInt c d hac hcd hdb
  have hgammaIntRight := hgammaInt d b (hac.trans hcd) hdb le_rfl
  have hetaIntLeft := hgammaIntLeft.congr_uIoo hlagLeft.symm
  have hetaIntMiddle := hdeltaInt.congr_uIoo hlagMiddle.symm
  have hetaIntRight := hgammaIntRight.congr_uIoo hlagRight.symm
  have hwhole := hmin eta heta ((hetaIntLeft.trans hetaIntMiddle).trans hetaIntRight)
    (hleft ⟨le_rfl, hac⟩) (hright ⟨hdb, le_rfl⟩)
  have hactLeft : lRegularizedAction S T eta a c = lRegularizedAction S T gamma a c :=
    intervalIntegral.integral_congr_uIoo hlagLeft
  have hactMiddle : lRegularizedAction S T eta c d = lRegularizedAction S T delta c d :=
    intervalIntegral.integral_congr_uIoo hlagMiddle
  have hactRight : lRegularizedAction S T eta d b = lRegularizedAction S T gamma d b :=
    intervalIntegral.integral_congr_uIoo hlagRight
  rw [← lRegularizedAction_add S T gamma a d b (hgammaIntLeft.trans hgammaIntMiddle) hgammaIntRight,
    ← lRegularizedAction_add S T gamma a c d hgammaIntLeft hgammaIntMiddle,
    ← lRegularizedAction_add S T eta a d b (hetaIntLeft.trans hetaIntMiddle) hetaIntRight,
    ← lRegularizedAction_add S T eta a c d hetaIntLeft hetaIntMiddle,
    hactLeft, hactMiddle, hactRight] at hwhole
  linarith

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Minimizer/PrefixMinimality.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Minimizer/EulerLagrangeRegularity.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Function Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}

omit [CompactSpace M] in
theorem lMinCurve_regularity
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T a b : Real) (hab : a < b) {m : Nat} (t : Fin (m + 1) → Real)
    (htmono : Monotone t) (ht0 : t 0 = a)
    (htlast : t (Fin.last m) = b) (p : Fin m → M)
    (gamma : Real → M) (hgamma : Continuous gamma)
    (u : (i : Fin m) → timeH1 E (partitionIntervalLength t i))
    (hsrc : ∀ i, MapsTo gamma (Icc (t i.castSucc) (t i.succ))
      (chartAt H (p i)).source)
    (hrep : ∀ i, EqOn (u i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)))
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular)
    (hmin : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b) :
    ∀ s ∈ Ioo a b,
      MDifferentiableAt (modelWithCornersSelf Real Real) I gamma s ∧
      DifferentiableAt Real
        (chartRepAt (I := I) gamma
          (fun r ↦ lVelocity (I := I) gamma r) s) s ∧
      covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) gamma
          (fun r ↦ lVelocity (I := I) gamma r) s =
        lRegularizedAccel S T s (gamma s) (lVelocity (I := I) gamma s) := by
  classical
  obtain ⟨k, s, _q, p', u', hs, _hq, hs0, hslast, _hseg, _hp,
      hsrc', hrep'⟩ := exists_strict_chart_partition (I := I) t htmono p u gamma hsrc hrep
  have hs0a : s 0 = a := hs0.trans ht0
  have hslastb : s (Fin.last k) = b := hslast.trans htlast
  have hk : 0 < k := by
    cases k with
    | zero =>
        exfalso
        apply hab.ne
        exact hs0a.symm.trans ((congrArg s (Fin.ext (by simp))).trans hslastb)
    | succ k => omega
  exact lRegularizedAction_minimizer_differentiable_and_acceleration_eq_on_interior (I := I) S hS T a b s hs hs0a hslastb p'
    gamma hgamma u' hsrc' hrep' hreg hmin

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Function Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}

omit [CompactSpace M] in
theorem lMinCurve_regularizedGeodesicOn_of_spatial_derivatives
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T a b : Real) {m : Nat} (t : Fin (m + 1) → Real)
    (htmono : Monotone t) (ht0 : t 0 = a)
    (htlast : t (Fin.last m) = b) (p : Fin m → M)
    (gamma : Real → M) (hgamma : Continuous gamma)
    (u : (i : Fin m) → timeH1 E (partitionIntervalLength t i))
    (hsrc : ∀ i, MapsTo gamma (Icc (t i.castSucc) (t i.succ))
      (chartAt H (p i)).source)
    (hrep : ∀ i, EqOn (u i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)))
    (U : Set Real) (hU : U ⊆ D.carrier)
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ U)
    (hreg : ∀ s ∈ Ioo a b, T - s ^ 2 ∈ D.regular)
    (hGramFd : ∀ p : M, ContinuousOn (fun z : Real × E => fderiv Real
      (fun y : E => chartGramOp (I := I) S.family p (z.1, y)) z.2)
      (U ×ˢ interior (extChartAt I p).target))
    (hScalFd : ∀ p : M, ContinuousOn (fun z : Real × E => fderiv Real
      (DifferentialGeometry.Tensor.Coordinates.scalarOnE (I := I) p (S.scalar z.1)) z.2)
      (U ×ˢ interior (extChartAt I p).target))
    (hmin : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b) :
    IsLRegularizedGeodesicOn S T gamma (Ioo a b) := by
  classical
  obtain ⟨k, s, _q, p', u', hs, _hq, hs0, hslast, _hseg, _hp,
      hsrc', hrep'⟩ := exists_strict_chart_partition (I := I) t htmono p u gamma hsrc hrep
  have hs0a : s 0 = a := hs0.trans ht0
  have hslastb : s (Fin.last k) = b := hslast.trans htlast
  intro r hr
  refine ⟨hreg r hr, ?_⟩
  exact lRegularizedAction_minimizer_differentiable_and_acceleration_eq_on_interior_of_spatial_derivatives
    (I := I) S hS T a b s hs hs0a hslastb p' gamma hgamma u' hsrc' hrep'
    U hU htime hreg (fun i => hGramFd (p' i)) (fun i => hScalFd (p' i)) hmin r hr

end DifferentialGeometry.PDE.RicciFlow.Perelman

end

end
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Set Filter MeasureTheory
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [TopologicalSpace.PseudoMetrizableSpace M] {D : RealTimeInterval}

theorem lMinCurve_regularizedGeodesicOn_of_absolutelyContinuousOnInterval_of_spatial_derivatives
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T a b : ℝ) (gamma : ℝ → M)
    (hgamma : Manifold.absolutelyContinuousOnInterval I gamma a b)
    (hint : IntervalIntegrable (lRegularizedLagrangian S T gamma) volume a b)
    (U : Set ℝ) (hU : U ⊆ D.carrier)
    (htime : ∀ r ∈ Icc a b, T - r ^ 2 ∈ U)
    (hreg : ∀ r ∈ Ioo a b, T - r ^ 2 ∈ D.regular)
    (hGramFd : ∀ p : M, ContinuousOn (fun z : ℝ × E => fderiv ℝ
      (fun y : E => chartGramOp (I := I) S.family p (z.1, y)) z.2)
      (U ×ˢ interior (extChartAt I p).target))
    (hScalFd : ∀ p : M, ContinuousOn (fun z : ℝ × E => fderiv ℝ
      (DifferentialGeometry.Tensor.Coordinates.scalarOnE (I := I) p (S.scalar z.1)) z.2)
      (U ×ˢ interior (extChartAt I p).target))
    (hmin : ∀ delta : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b) :
    IsLRegularizedGeodesicOn S T gamma (Ioo a b) := by
  by_cases hab : a < b
  swap
  · intro r hr
    exact (hab (hr.1.trans hr.2)).elim
  let : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  let f : C(Icc a b, M) :=
    ⟨fun r => gamma r.val, (hgamma.1.mono Icc_subset_uIcc).domRestrict⟩
  let eta : ℝ → M := IccExtend hab.le f
  have heta : Continuous eta := (continuous_IccExtend_iff (h := hab.le)).mpr f.continuous
  have heq : EqOn eta gamma (Icc a b) := fun r hr => IccExtend_of_mem hab.le f hr
  have hetaAC : Manifold.absolutelyContinuousOnInterval I eta a b :=
    Manifold.absolutelyContinuousOnInterval_congr hgamma (by
      simpa only [uIcc_of_le hab.le] using heq.symm)
  have hlag : EqOn (lRegularizedLagrangian S T gamma)
      (lRegularizedLagrangian S T eta) (uIoo a b) := by
    intro r hr
    rw [uIoo_of_le hab.le] at hr
    have hn : gamma =ᶠ[𝓝 r] eta := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
      exact (heq (Ioo_subset_Icc_self hx)).symm
    have hv := hn.self_of_nhds
    have hder := hn.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := I)
    rw [hv] at hder
    unfold lRegularizedLagrangian lVelocity
    rw [hv, hder]
    with_unfolding_all rfl
  have hetaInt := hint.congr_uIoo hlag
  obtain ⟨m, t, p, u, ht0, htmono, htlast, hsrc, hrep, _⟩ :=
    exists_timeH1_chart_partition_of_absolutelyContinuousOnInterval S hS.smoothMetric
      ⟨hS.scalarCont⟩ T a b hab.le eta hetaAC hetaInt (fun r hr => hU (htime r hr))
  have hact : lRegularizedAction S T eta a b = lRegularizedAction S T gamma a b :=
    lRegularizedAction_congr S T eta gamma a b (by
      intro r hr
      exact heq (Ioo_subset_Icc_self (by simpa only [uIoo_of_le hab.le] using hr)))
  have hminEta : ∀ delta : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 delta →
      delta a = eta a → delta b = eta b →
      lRegularizedAction S T eta a b ≤ lRegularizedAction S T delta a b := by
    intro delta hdelta ha hb
    rw [hact]
    exact hmin delta hdelta (ha.trans (heq ⟨le_rfl, hab.le⟩))
      (hb.trans (heq ⟨hab.le, le_rfl⟩))
  have hgeo := lMinCurve_regularizedGeodesicOn_of_spatial_derivatives
    S hS T a b t htmono ht0 htlast p eta heta u hsrc hrep
    U hU htime hreg hGramFd hScalFd hminEta
  apply hgeo.congr_of_eventuallyEq
  intro r hr
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
  exact (heq (Ioo_subset_Icc_self hx)).symm

end DifferentialGeometry.PDE.RicciFlow.Perelman

end

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Set MeasureTheory
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [TopologicalSpace.PseudoMetrizableSpace M] {D : RealTimeInterval}

theorem lMinCurve_regularizedGeodesicOn_of_absolutelyContinuousOnInterval
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T a b : ℝ) (gamma : ℝ → M)
    (hgamma : Manifold.absolutelyContinuousOnInterval I gamma a b)
    (hint : IntervalIntegrable (lRegularizedLagrangian S T gamma) volume a b)
    (hreg : ∀ r ∈ Icc a b, T - r ^ 2 ∈ D.regular)
    (hmin : ∀ delta : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b) :
    IsLRegularizedGeodesicOn S T gamma (Ioo a b) := by
  apply lMinCurve_regularizedGeodesicOn_of_absolutelyContinuousOnInterval_of_spatial_derivatives
    S hS T a b gamma hgamma hint D.regular D.regular_subset hreg
    (fun r hr => hreg r (Ioo_subset_Icc_self hr)) _ _ hmin
  · intro p
    have hs := chartGramOp_smooth hS.smoothMetric p
      (K := interior (extChartAt I p).target) Subset.rfl
    have hfd := hs.continuousOn_fderiv_of_isOpen
      (D.regular_isOpen.prod isOpen_interior) (by simp)
    have hc := ((ContinuousLinearMap.compL ℝ E (ℝ × E) (E →L[ℝ] E)).flip
      (ContinuousLinearMap.inr ℝ ℝ E)).continuous.comp_continuousOn hfd
    exact hc.congr fun z hz =>
      chartGramOp_spatial_fderiv_eq S.family hS.smoothMetric p hz.1 hz.2
  · intro p
    exact (chartScalCov_smooth S hS p).continuousOn.congr fun z hz =>
      (chartScalCov_eq S hS p hz.1 hz.2).symm

end DifferentialGeometry.PDE.RicciFlow.Perelman

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [TopologicalSpace.PseudoMetrizableSpace M] {D : RealTimeInterval}

theorem lMinCurve_regularizedGeodesicOn_of_absolutelyContinuousOnInterval_of_minimal
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T a b : ℝ) (gamma : ℝ → M)
    (hgamma : Manifold.absolutelyContinuousOnInterval I gamma a b)
    (hint : IntervalIntegrable (lRegularizedLagrangian S T gamma) volume a b)
    (hreg : ∀ r ∈ Ioo a b, T - r ^ 2 ∈ D.regular)
    (hmin : ∀ delta : ℝ → M,
      Manifold.absolutelyContinuousOnInterval I delta a b →
      IntervalIntegrable (lRegularizedLagrangian S T delta) volume a b →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b) :
    IsLRegularizedGeodesicOn S T gamma (Ioo a b) := by
  let : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  intro r hr
  obtain ⟨c, hac, hcr⟩ := exists_between hr.1
  obtain ⟨d, hrd, hdb⟩ := exists_between hr.2
  have hcd : c < d := hcr.trans hrd
  have hsub : uIcc c d ⊆ uIcc a b := by
    rw [uIcc_of_le hcd.le, uIcc_of_le (hr.1.trans hr.2).le]
    exact Icc_subset_Icc hac.le hdb.le
  have hgammaCD := Manifold.absolutelyContinuousOnInterval_mono hgamma hsub
  have hintCD := hint.mono_set hsub
  have hregCD (t : ℝ) (ht : t ∈ Icc c d) : T - t ^ 2 ∈ D.regular :=
    hreg t ⟨hac.trans_le ht.1, ht.2.trans_lt hdb⟩
  have hminCD := lRegularizedAction_minimal_on_subinterval_of_absolutelyContinuousOnInterval
    S T a c d b hac.le hcd.le hdb.le gamma hgamma hint hmin
  have hgeo := lMinCurve_regularizedGeodesicOn_of_absolutelyContinuousOnInterval
    S hS T c d gamma hgammaCD hintCD hregCD (by
      intro delta hdelta hdeltaC hdeltaD
      apply hminCD delta
        (Manifold.absolutelyContinuousOnInterval_of_contMDiffOn hdelta.contMDiffOn)
        _ hdeltaC hdeltaD
      exact intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one
        S hS.smoothMetric ⟨hS.scalarCont⟩ T c d hcd.le delta hdelta.contMDiffOn hregCD)
  exact hgeo r ⟨hcr, hrd⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Minimizer/EulerLagrangeRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Minimizer/C1Regularity.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Function Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}

omit [CompactSpace M] in
theorem lMinCurve_c1
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T a b : Real) (hab : a < b) {m : Nat} (t : Fin (m + 1) → Real)
    (htmono : Monotone t) (ht0 : t 0 = a)
    (htlast : t (Fin.last m) = b) (p : Fin m → M)
    (gamma : Real → M) (hgamma : Continuous gamma)
    (u : (i : Fin m) → timeH1 E (partitionIntervalLength t i))
    (hsrc : ∀ i, MapsTo gamma (Icc (t i.castSucc) (t i.succ))
      (chartAt H (p i)).source)
    (hrep : ∀ i, EqOn (u i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)))
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular)
    (hmin : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b) :
    ContMDiffOn (modelWithCornersSelf Real Real) I 1 gamma (Icc a b) := by
  classical
  obtain ⟨k, s, _q, p', u', hs, _hq, hs0, hslast, _hseg, _hp,
      hsrc', hrep'⟩ := exists_strict_chart_partition (I := I) t htmono p u gamma hsrc hrep
  have hs0a : s 0 = a := hs0.trans ht0
  have hslastb : s (Fin.last k) = b := hslast.trans htlast
  have hk : 0 < k := by
    cases k with
    | zero =>
        exfalso
        apply hab.ne
        exact hs0a.symm.trans ((congrArg s (Fin.ext (by simp))).trans hslastb)
    | succ k => omega
  have hpos : ∀ i : Fin k, s i.castSucc < s i.succ := by
    intro i
    exact hs Fin.castSucc_lt_succ
  exact lRegularizedAction_minimizer_contMDiffOn_one_of_chart_partition (I := I) S hS T a b hk s hs0a hslastb p' gamma
    hgamma u' hpos hsrc' hrep' hreg hmin

end DifferentialGeometry.PDE.RicciFlow.Perelman

end

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Set MeasureTheory
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [TopologicalSpace.PseudoMetrizableSpace M] {D : RealTimeInterval}

theorem lMinCurve_c1_of_absolutelyContinuousOnInterval
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T a b : ℝ) (hab : a < b) (gamma : ℝ → M)
    (hgamma : Manifold.absolutelyContinuousOnInterval I gamma a b)
    (hint : IntervalIntegrable (lRegularizedLagrangian S T gamma) volume a b)
    (hreg : ∀ r ∈ Icc a b, T - r ^ 2 ∈ D.regular)
    (hmin : ∀ delta : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b) :
    ContMDiffOn 𝓘(ℝ, ℝ) I 1 gamma (Icc a b) := by
  apply lMinCurve_c1_of_absolutelyContinuousOnInterval_of_spatial_derivatives
    S hS T a b hab gamma hgamma hint D.regular D.regular_subset hreg
    (fun r hr => hreg r (Ioo_subset_Icc_self hr)) _ _ hmin
  · intro p
    have hs := chartGramOp_smooth hS.smoothMetric p
      (K := interior (extChartAt I p).target) Subset.rfl
    have hfd := hs.continuousOn_fderiv_of_isOpen
      (D.regular_isOpen.prod isOpen_interior) (by simp)
    have hc := ((ContinuousLinearMap.compL ℝ E (ℝ × E) (E →L[ℝ] E)).flip
      (ContinuousLinearMap.inr ℝ ℝ E)).continuous.comp_continuousOn hfd
    exact hc.congr fun z hz =>
      chartGramOp_spatial_fderiv_eq S.family hS.smoothMetric p hz.1 hz.2
  · intro p
    exact (chartScalCov_smooth S hS p).continuousOn.congr fun z hz =>
      (chartScalCov_eq S hS p hz.1 hz.2).symm

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Minimizer/C1Regularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Minimizer/Extension.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {D : RealTimeInterval}

omit [InnerProductSpace Real E] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem phase_of_germ
    (S : SolutionOn (I := I) (M := M) D) (T : Real) (x : M)
    {r : Real} {alpha beta : Real → M} {v : Real → E}
    (hcurve : alpha =ᶠ[𝓝 r] beta)
    (hv : v =ᶠ[𝓝 r]
      chartRepAtBase (I := I) x beta
        (fun s ↦ lVelocity (I := I) beta s))
    (hsrc : beta r ∈ (chartAt H x).source)
    (hsol :
      MDifferentiableAt (modelWithCornersSelf Real Real) I beta r ∧
        DifferentiableAt Real
          (chartRepAt (I := I) beta
            (fun s ↦ lVelocity (I := I) beta s) r) r ∧
        covDerivAlong (I := I) (S.base.metric (T - r ^ 2)) beta
            (fun s ↦ lVelocity (I := I) beta s) r =
          lRegularizedAccel S T r (beta r) (lVelocity (I := I) beta r)) :
    HasDerivAt
      (fun s ↦ (chartCurve (I := I) x alpha s, v s))
      (lPhaseField S T x r (chartCurve (I := I) x alpha r, v r)) r := by
  let X : ∀ s, TangentSpace I (beta s) :=
    fun s ↦ lVelocity (I := I) beta s
  let zbeta : Real → E × E := fun s ↦
    (chartCurve (I := I) x beta s, chartRepAtBase (I := I) x beta X s)
  let zalpha : Real → E × E := fun s ↦
    (chartCurve (I := I) x alpha s, v s)
  have hz : zalpha =ᶠ[𝓝 r] zbeta := by
    filter_upwards [hcurve, hv] with s hcurve_s hv_s
    apply Prod.ext
    · exact congrArg (extChartAt I x) hcurve_s
    · exact hv_s
  have hphase : HasDerivAt zbeta
      (lPhaseField S T x r (zbeta r)) r := by
    simpa only [zbeta, X] using
      lRegularizedCurve_phase (I := I) S T x beta r
        hsol.1 hsrc hsol.2.1 hsol.2.2
  have hphase' := hphase.congr_of_eventuallyEq hz
  exact hphase'.congr_deriv (by
    rw [show (chartCurve (I := I) x alpha r, v r) = zbeta r by
      simpa only [zalpha] using hz.eq_of_nhds])

omit [InnerProductSpace Real E] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem regularityAt_of_punct
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T c : Real)
    (alpha : Real → M) (v : Real → E)
    (hreg : T - c ^ 2 ∈ D.regular)
    (hqcont : ContinuousAt (chartCurve (I := I) (alpha c) alpha) c)
    (hvcont : ContinuousAt v c)
    (hsrc : ∀ᶠ r in 𝓝 c, alpha r ∈ (chartAt H (alpha c)).source)
    (hmdpunct : ∀ᶠ r in 𝓝[≠] c,
      MDifferentiableAt (modelWithCornersSelf Real Real) I alpha r)
    (hphasepunct : ∀ᶠ r in 𝓝[≠] c,
      HasDerivAt
        (fun s ↦ (chartCurve (I := I) (alpha c) alpha s, v s))
        (lPhaseField S T (alpha c) r
          (chartCurve (I := I) (alpha c) alpha r, v r)) r) :
    MDifferentiableAt (modelWithCornersSelf Real Real) I alpha c ∧
      DifferentiableAt Real
        (chartRepAt (I := I) alpha
          (fun s ↦ lVelocity (I := I) alpha s) c) c ∧
      covDerivAlong (I := I) (S.base.metric (T - c ^ 2)) alpha
          (fun s ↦ lVelocity (I := I) alpha s) c =
        lRegularizedAccel S T c (alpha c) (lVelocity (I := I) alpha c) := by
  let x : M := alpha c
  let X : ∀ r, TangentSpace I (alpha r) :=
    fun r ↦ lVelocity (I := I) alpha r
  let q : Real → E := chartCurve (I := I) x alpha
  have hqpunct : ∀ᶠ r in 𝓝[≠] c, HasDerivAt q (v r) r := by
    filter_upwards [hphasepunct] with r hr
    have hfst := hasFDerivAt_fst.comp_hasDerivAt r hr
    change HasDerivAt (chartCurve (I := I) (alpha c) alpha) (v r) r at hfst
    simpa only [q, x] using hfst
  have hqder : HasDerivAt q (v c) c := by
    exact DifferentialGeometry.hasDerivAt_of_punct
      (by simpa only [q, x] using hqpunct)
      (by simpa only [q, x] using hqcont) hvcont
  have hxc : alpha c ∈ (chartAt H x).source := by
    simpa only [x] using mem_chart_source H (alpha c)
  have htarget : (q c) ∈ interior (extChartAt I x).target := by
    rw [(isOpen_extChartAt_target (I := I) x).interior_eq]
    exact (extChartAt I x).map_source (by
      simpa only [q, x, chartCurve, extChartAt_source] using hxc)
  let z : Real → E × E := fun r ↦ (q r, v r)
  have hcurve : lPhaseCurve (I := I) x z =ᶠ[𝓝 c] alpha := by
    filter_upwards [hsrc] with r hrsrc
    simp only [lPhaseCurve, z, q, chartCurve]
    exact (extChartAt I x).left_inv (by
      simpa only [x, extChartAt_source] using hrsrc)
  have hmdiff : MDifferentiableAt
      (modelWithCornersSelf Real Real) I alpha c := by
    have hphase := lPhaseCurve_mdiff (I := I) x z c
      (by simpa only [z] using hqder.differentiableAt) htarget
    exact hphase.congr_of_eventuallyEq hcurve.symm
  have hrep_punct :
      (fun r ↦ chartRepAtBase (I := I) x alpha X r) =ᶠ[𝓝[≠] c] v := by
    filter_upwards [hqpunct, hmdpunct,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds hsrc]
      with r hqr hmdr hrsrc
    have hbridge :=
      DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve.chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
        (I := I) (M := M) hmdr x hrsrc
    have hderiv : deriv ((extChartAt I x) ∘ alpha) r = v r := by
      have h := hqr.deriv
      change deriv ((extChartAt I x) ∘ alpha) r = v r at h
      exact h
    rw [fderiv_apply_one_eq_deriv, hderiv] at hbridge
    simpa only [q, X, chartCurve, chartRepAtBase_apply, lVelocity] using hbridge
  have hrep_c : chartRepAtBase (I := I) x alpha X c = v c := by
    have hbridge :=
      DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve.chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
        (I := I) (M := M) hmdiff x hxc
    have hderiv : deriv ((extChartAt I x) ∘ alpha) c = v c := by
      have h := hqder.deriv
      change deriv ((extChartAt I x) ∘ alpha) c = v c at h
      exact h
    rw [fderiv_apply_one_eq_deriv, hderiv] at hbridge
    simpa only [q, X, chartCurve, chartRepAtBase_apply, lVelocity] using hbridge
  have hrep :
      (fun r ↦ chartRepAtBase (I := I) x alpha X r) =ᶠ[𝓝 c] v :=
    eventuallyEq_nhds_of_eventuallyEq_nhdsNE hrep_punct hrep_c
  have hzcont : ContinuousAt z c := by
    have hqcont' : ContinuousAt q c := by
      simpa only [q, x] using hqcont
    exact hqcont'.prodMk hvcont
  have hzc : (z c).1 ∈ interior (extChartAt I x).target := by
    simpa only [z] using htarget
  have hgcont : ContinuousAt
      (fun r ↦ lPhaseField S T x r (z r)) c := by
    exact (lPhaseField_smoothAt S hS T x hreg hzc).continuousAt.comp_of_eq
      (continuousAt_id.prodMk hzcont) rfl
  have hzder : HasDerivAt z (lPhaseField S T x c (z c)) c :=
    DifferentialGeometry.hasDerivAt_of_punct
      (by simpa only [z, q, x] using hphasepunct) hzcont hgcont
  have hveldiff : DifferentiableAt Real
      (chartRepAt (I := I) alpha X c) c := by
    have hsnd := hasFDerivAt_snd.comp_hasDerivAt c hzder
    have hv : DifferentiableAt Real v c := by
      have h := hsnd.differentiableAt
      change DifferentiableAt Real v c at h
      exact h
    exact hv.congr_of_eventuallyEq (by
      simpa only [X, x, chartRepAtBase_foot] using hrep)
  have hphase := lPhase_accel (I := I) S T x z c hzder hzc
  have hvelEq : ∀ᶠ r in 𝓝 c,
      (lPhaseVelocity (I := I) x z r : E) = (X r : E) := by
    filter_upwards [hsrc, hrep] with r hrsrc hrepr
    have hrbase : alpha r ∈
        (trivializationAt E (TangentSpace I) x).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hrsrc
    simp only [lPhaseVelocity, lPhaseCurve, z, q, chartCurve]
    rw [(extChartAt I x).left_inv (by
      simpa only [x, extChartAt_source] using hrsrc)]
    rw [← hrepr]
    simp only [chartRepAtBase_apply]
    exact congrArg (fun A : TangentSpace I (alpha r) ↦ (A : E))
      (trivFromE_trivToE (I := I) x hrbase (X r))
  have hcov :=
    DifferentialGeometry.Geometry.Riemannian.covDerivAlong_congr_curve
      (I := I) (S.base.metric (T - c ^ 2))
      (lPhaseVelocity (I := I) x z) X hcurve hvelEq
  refine ⟨hmdiff, hveldiff, ?_⟩
  change
    (covDerivAlong (I := I) (S.base.metric (T - c ^ 2)) alpha X c : E) =
      (lRegularizedAccel S T c (alpha c) (X c) : E)
  rw [← hcov]
  have hphaseE :
      (covDerivAlong (I := I) (S.base.metric (T - c ^ 2))
        (lPhaseCurve (I := I) x z) (lPhaseVelocity (I := I) x z) c : E) =
        (lRegularizedAccel S T c (lPhaseCurve (I := I) x z c)
          (lPhaseVelocity (I := I) x z c) : E) :=
    congrArg
      (fun A : TangentSpace I (lPhaseCurve (I := I) x z c) ↦ (A : E)) hphase
  rw [hphaseE, hcurve.self_of_nhds, hvelEq.self_of_nhds]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_lRegularizedExtOn
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (T a b : Real) (hab : a < b) (gamma : Real → M)
    (hc1 : ContMDiffOn (modelWithCornersSelf Real Real) I 1 gamma (Icc a b))
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular)
    (hsol : ∀ s ∈ Ioo a b,
      MDifferentiableAt (modelWithCornersSelf Real Real) I gamma s ∧
        DifferentiableAt Real
          (chartRepAt (I := I) gamma
            (fun r ↦ lVelocity (I := I) gamma r) s) s ∧
        covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) gamma
            (fun r ↦ lVelocity (I := I) gamma r) s =
          lRegularizedAccel S T s (gamma s) (lVelocity (I := I) gamma s)) :
    ∃ alpha : Real → M,
      EqOn alpha gamma (Icc a b) ∧
        ∃ e : Real, 0 < e ∧
          ∀ s ∈ Ioo (a - e) (b + e),
          T - s ^ 2 ∈ D.regular ∧
            MDifferentiableAt (modelWithCornersSelf Real Real) I alpha s ∧
            DifferentiableAt Real
              (chartRepAt (I := I) alpha
                (fun r ↦ lVelocity (I := I) alpha r) s) s ∧
            covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha
                (fun r ↦ lVelocity (I := I) alpha r) s =
              lRegularizedAccel S T s (alpha s) (lVelocity (I := I) alpha s) := by
  classical
  let xa : M := gamma a
  let xb : M := gamma b
  have hga_cont : ContinuousWithinAt gamma (Icc a b) a :=
    hc1.continuousOn a ⟨le_rfl, hab.le⟩
  have hgb_cont : ContinuousWithinAt gamma (Icc a b) b :=
    hc1.continuousOn b ⟨hab.le, le_rfl⟩
  have hga_source0 : gamma a ∈ (chartAt H xa).source := by
    simpa only [xa] using mem_chart_source H (gamma a)
  have hgb_source0 : gamma b ∈ (chartAt H xb).source := by
    simpa only [xb] using mem_chart_source H (gamma b)
  have hga_pre : gamma ⁻¹' (chartAt H xa).source ∈ 𝓝[Icc a b] a :=
    hga_cont.preimage_mem_nhdsWithin
      ((chartAt H xa).open_source.mem_nhds hga_source0)
  have hgb_pre : gamma ⁻¹' (chartAt H xb).source ∈ 𝓝[Icc a b] b :=
    hgb_cont.preimage_mem_nhdsWithin
      ((chartAt H xb).open_source.mem_nhds hgb_source0)
  rw [nhdsWithin_Icc_eq_nhdsGE hab] at hga_pre
  rw [nhdsWithin_Icc_eq_nhdsLE hab] at hgb_pre
  obtain ⟨da0, hada0, hda0_source⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hga_pre
  obtain ⟨db0, hdb0b, hdb0_source⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp hgb_pre
  let da : Real := min da0 b
  let db : Real := max db0 a
  have hada : a < da := by simpa only [da] using lt_min hada0 hab
  have hdbb : db < b := by simpa only [db] using max_lt hdb0b hab
  have hda_le : da ≤ b := min_le_right _ _
  have ha_db : a ≤ db := le_max_right _ _
  have hda_source : MapsTo gamma (Icc a da) (chartAt H xa).source := by
    intro s hs
    exact hda0_source ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
  have hdb_source : MapsTo gamma (Icc db b) (chartAt H xb).source := by
    intro s hs
    exact hdb0_source ⟨(le_max_left _ _).trans hs.1, hs.2⟩
  let qa : Real → E := chartCurve (I := I) xa gamma
  let qb : Real → E := chartCurve (I := I) xb gamma
  have hqa1 : ContDiffOn Real 1 qa (Icc a da) := by
    have hchart :=
      ((contMDiffOn_iff_target.mp (hc1.mono (fun (s : Real) (hs : s ∈ Icc a da) ↦
        ⟨hs.1, hs.2.trans hda_le⟩))).2 xa).mono
        (fun s hs ↦ ⟨hs, by
          rw [extChartAt_source]
          exact hda_source hs⟩)
    have h := hchart.contDiffOn
    change ContDiffOn Real 1 qa (Icc a da) at h
    exact h
  have hqb1 : ContDiffOn Real 1 qb (Icc db b) := by
    have hchart :=
      ((contMDiffOn_iff_target.mp (hc1.mono (fun (s : Real) (hs : s ∈ Icc db b) ↦
        ⟨ha_db.trans hs.1, hs.2⟩))).2 xb).mono
        (fun s hs ↦ ⟨hs, by
          rw [extChartAt_source]
          exact hdb_source hs⟩)
    have h := hchart.contDiffOn
    change ContDiffOn Real 1 qb (Icc db b) at h
    exact h
  let va : Real → E := derivWithin qa (Icc a da)
  let vb : Real → E := derivWithin qb (Icc db b)
  have hva_cont : ContinuousOn va (Icc a da) := by
    simpa only [va] using
      hqa1.continuousOn_derivWithin (uniqueDiffOn_Icc hada) (by norm_num)
  have hvb_cont : ContinuousOn vb (Icc db b) := by
    simpa only [vb] using
      hqb1.continuousOn_derivWithin (uniqueDiffOn_Icc hdbb) (by norm_num)
  let Aa : TangentSpace I xa :=
    trivFromE (I := I) xa xa (va a)
  let Ab : TangentSpace I xb :=
    trivFromE (I := I) xb xb (vb b)
  obtain ⟨epsa, hepsa, eta, heta0, hetaVelocity, hetaSolution⟩ :=
    exists_lRegularizedCurve_at S hS T a xa Aa (hreg a ⟨le_rfl, hab.le⟩)
  obtain ⟨epsb, hepsb, theta, htheta0, hthetaVelocity, hthetaSolution⟩ :=
    exists_lRegularizedCurve_at S hS T b xb Ab (hreg b ⟨hab.le, le_rfl⟩)
  let alpha : Real → M := fun s ↦
    if s < a then eta s else if s ≤ b then gamma s else theta s
  have halpha_a : alpha a = gamma a := by simp only [alpha, lt_self_iff_false,
    ite_false, hab.le, ite_true]
  have halpha_b : alpha b = gamma b := by simp only [alpha, not_lt_of_ge hab.le,
    ite_false, le_rfl, ite_true]
  have halpha_eq : EqOn alpha gamma (Icc a b) := by
    intro s hs
    simp only [alpha, ite_eq_right (not_lt_of_ge hs.1), ite_eq_left hs.2]
  have ha_local : a ∈ Ioo (a - epsa) (a + epsa) := ⟨by linarith, by linarith⟩
  have hb_local : b ∈ Ioo (b - epsb) (b + epsb) := ⟨by linarith, by linarith⟩
  have heta_a := hetaSolution a ha_local
  have htheta_b := hthetaSolution b hb_local
  have heta_cont : ContinuousAt eta a := heta_a.1.continuousAt
  have htheta_cont : ContinuousAt theta b := htheta_b.1.continuousAt
  have halpha_cont_a : ContinuousAt alpha a := by
    have hleft : ContinuousWithinAt alpha (Iic a) a := by
      apply heta_cont.continuousWithinAt.congr
      · intro s hs
        rcases lt_or_eq_of_le (show s ≤ a from hs) with hsa | rfl
        · simp only [alpha, ite_eq_left hsa]
        · simpa only [halpha_a] using heta0.symm
      · simpa only [halpha_a] using heta0.symm
    have hright0 : ContinuousWithinAt gamma (Ici a) a :=
      hga_cont.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hab)
    have hright : ContinuousWithinAt alpha (Ici a) a := by
      apply hright0.congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin,
          Filter.Eventually.filter_mono nhdsWithin_le_nhds
            (Iic_mem_nhds hab)] with s hs hsb
        simp only [alpha, ite_eq_right (not_lt_of_ge (show a ≤ s from hs)), ite_eq_left hsb]
      · exact halpha_a
    have hunion := hleft.union hright
    simpa only [Iic_union_Ici, continuousWithinAt_univ] using hunion
  have halpha_cont_b : ContinuousAt alpha b := by
    have hleft0 : ContinuousWithinAt gamma (Iic b) b :=
      hgb_cont.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hab)
    have hleft : ContinuousWithinAt alpha (Iic b) b := by
      apply hleft0.congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin,
          Filter.Eventually.filter_mono nhdsWithin_le_nhds
            (Ioi_mem_nhds hab)] with s hs has
        simp only [alpha, ite_eq_right (not_lt_of_ge has.le),
          ite_eq_left (show s ≤ b from hs)]
      · exact halpha_b
    have hright : ContinuousWithinAt alpha (Ici b) b := by
      apply htheta_cont.continuousWithinAt.congr
      · intro s hs
        rcases eq_or_lt_of_le (show b ≤ s from hs) with rfl | hbs
        · simpa only [halpha_b] using htheta0.symm
        · simp only [alpha, ite_eq_right (not_lt_of_ge (hab.trans hbs).le),
            ite_eq_right (not_le_of_gt hbs)]
      · simpa only [halpha_b] using htheta0.symm
    have hunion := hleft.union hright
    simpa only [Iic_union_Ici, continuousWithinAt_univ] using hunion
  let Xeta : ∀ s, TangentSpace I (eta s) :=
    fun s ↦ lVelocity (I := I) eta s
  let Xtheta : ∀ s, TangentSpace I (theta s) :=
    fun s ↦ lVelocity (I := I) theta s
  let veta : Real → E := chartRepAtBase (I := I) xa eta Xeta
  let vtheta : Real → E := chartRepAtBase (I := I) xb theta Xtheta
  have heta_source_a : eta a ∈ (chartAt H xa).source := by
    rw [heta0]
    exact hga_source0
  have htheta_source_b : theta b ∈ (chartAt H xb).source := by
    rw [htheta0]
    exact hgb_source0
  have veta_diff : DifferentiableAt Real veta a := by
    simpa only [veta, Xeta] using
      chartRep_base_diff (I := I) eta Xeta a xa heta_a.1 heta_source_a heta_a.2.1
  have vtheta_diff : DifferentiableAt Real vtheta b := by
    simpa only [vtheta, Xtheta] using
      chartRep_base_diff (I := I) theta Xtheta b xb htheta_b.1
        htheta_source_b htheta_b.2.1
  have veta_a : veta a = va a := by
    change trivToE (I := I) xa (eta a) (lVelocity (I := I) eta a) = va a
    rw [heta0, hetaVelocity]
    simp only [Aa]
    exact trivToE_trivFromE (I := I) xa
      (FiberBundle.mem_baseSet_trivializationAt' xa) (va a)
  have vtheta_b : vtheta b = vb b := by
    change trivToE (I := I) xb (theta b) (lVelocity (I := I) theta b) = vb b
    rw [htheta0, hthetaVelocity]
    simp only [Ab]
    exact trivToE_trivFromE (I := I) xb
      (FiberBundle.mem_baseSet_trivializationAt' xb) (vb b)
  let vA : Real → E := fun s ↦ if s < a then veta s else va s
  let vB : Real → E := fun s ↦ if s ≤ b then vb s else vtheta s
  have hvA_cont : ContinuousAt vA a := by
    have hleft : ContinuousWithinAt vA (Iic a) a := by
      apply veta_diff.continuousAt.continuousWithinAt.congr
      · intro s hs
        rcases lt_or_eq_of_le (show s ≤ a from hs) with hsa | rfl
        · simp only [vA, ite_eq_left hsa]
        · simp only [vA, lt_self_iff_false, ite_false, veta_a]
      · simp only [vA, lt_self_iff_false, ite_false, veta_a]
    have hright : ContinuousWithinAt vA (Ici a) a := by
      have h := (hva_cont a ⟨le_rfl, hada.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE hada)
      apply h.congr
      · intro s hs
        simp only [vA, ite_eq_right (not_lt_of_ge (show a ≤ s from hs))]
      · simp only [vA, lt_self_iff_false, ite_false]
    have hunion := hleft.union hright
    simpa only [Iic_union_Ici, continuousWithinAt_univ] using hunion
  have hvB_cont : ContinuousAt vB b := by
    have hleft : ContinuousWithinAt vB (Iic b) b := by
      have h := (hvb_cont b ⟨hdbb.le, le_rfl⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE hdbb)
      apply h.congr
      · intro s hs
        simp only [vB, ite_eq_left (show s ≤ b from hs)]
      · simp only [vB, le_rfl, ite_true]
    have hright : ContinuousWithinAt vB (Ici b) b := by
      apply vtheta_diff.continuousAt.continuousWithinAt.congr
      · intro s hs
        rcases eq_or_lt_of_le (show b ≤ s from hs) with rfl | hbs
        · simp only [vB, le_rfl, ite_true, vtheta_b]
        · simp only [vB, ite_eq_right (not_le_of_gt hbs)]
      · simp only [vB, le_rfl, ite_true, vtheta_b]
    have hunion := hleft.union hright
    simpa only [Iic_union_Ici, continuousWithinAt_univ] using hunion
  have hsrcA : ∀ᶠ s in 𝓝 a, alpha s ∈ (chartAt H (alpha a)).source :=
    halpha_cont_a.eventually
      ((chartAt H (alpha a)).open_source.mem_nhds
        (mem_chart_source H (alpha a)))
  have hsrcB : ∀ᶠ s in 𝓝 b, alpha s ∈ (chartAt H (alpha b)).source :=
    halpha_cont_b.eventually
      ((chartAt H (alpha b)).open_source.mem_nhds
        (mem_chart_source H (alpha b)))
  have hqcontA : ContinuousAt
      (chartCurve (I := I) (alpha a) alpha) a := by
    exact (continuousAt_extChartAt (I := I) (alpha a)).comp halpha_cont_a
  have hqcontB : ContinuousAt
      (chartCurve (I := I) (alpha b) alpha) b := by
    exact (continuousAt_extChartAt (I := I) (alpha b)).comp halpha_cont_b
  have heta_source : ∀ᶠ s in 𝓝 a, eta s ∈ (chartAt H xa).source :=
    heta_cont.eventually ((chartAt H xa).open_source.mem_nhds heta_source_a)
  have htheta_source : ∀ᶠ s in 𝓝 b, theta s ∈ (chartAt H xb).source :=
    htheta_cont.eventually ((chartAt H xb).open_source.mem_nhds htheta_source_b)
  have hphaseA : ∀ᶠ r in 𝓝[≠] a,
      HasDerivAt
        (fun s ↦ (chartCurve (I := I) (alpha a) alpha s, vA s))
        (lPhaseField S T (alpha a) r
          (chartCurve (I := I) (alpha a) alpha r, vA r)) r := by
    filter_upwards [self_mem_nhdsWithin,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (isOpen_Ioo.mem_nhds ha_local),
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hada),
      Filter.Eventually.filter_mono nhdsWithin_le_nhds heta_source]
      with r hra hrlocal hrda hreta_source
    have hrne : r ≠ a := by
      simpa only [mem_compl_iff, mem_singleton_iff] using hra
    rcases lt_or_gt_of_ne hrne with hra' | har'
    · have hcurve : alpha =ᶠ[𝓝 r] eta := by
        filter_upwards [Iio_mem_nhds hra'] with s hsa
        simp only [alpha, ite_eq_left (show s < a from hsa)]
      have hv : vA =ᶠ[𝓝 r] chartRepAtBase (I := I) xa eta Xeta := by
        filter_upwards [Iio_mem_nhds hra'] with s hsa
        simp only [vA, ite_eq_left (show s < a from hsa), veta]
      simpa only [halpha_a, xa] using
        phase_of_germ (I := I) S T xa hcurve hv hreta_source
          (hetaSolution r hrlocal)
    · have hrb : r < b := hrda.trans_le hda_le
      have hrgerm : alpha =ᶠ[𝓝 r] gamma := by
        filter_upwards [Ioo_mem_nhds har' hrb] with s hs
        simp only [alpha, ite_eq_right (not_lt_of_ge hs.1.le), ite_eq_left hs.2.le]
      have hvgerm : vA =ᶠ[𝓝 r]
          chartRepAtBase (I := I) xa gamma
            (fun s ↦ lVelocity (I := I) gamma s) := by
        filter_upwards [Ioo_mem_nhds har' hrda] with s hs
        simp only [vA, ite_eq_right (not_lt_of_ge hs.1.le)]
        have hsfull : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le hda_le⟩
        have hsdata := hsol s hsfull
        have hs_source := hda_source ⟨hs.1.le, hs.2.le⟩
        have hbridge :=
          DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve.chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
            (I := I) (M := M) hsdata.1 xa hs_source
        have hmem : Icc a da ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
        rw [fderiv_apply_one_eq_deriv, ← derivWithin_of_mem_nhds hmem] at hbridge
        have hbridge' := hbridge.symm
        change derivWithin qa (Icc a da) s = _ at hbridge'
        simpa only [va, chartRepAtBase_apply, lVelocity] using hbridge'
      have hr_source := hda_source ⟨har'.le, hrda.le⟩
      simpa only [halpha_a, xa] using
        phase_of_germ (I := I) S T xa hrgerm hvgerm hr_source
          (hsol r ⟨har', hrb⟩)
  have hmdA : ∀ᶠ r in 𝓝[≠] a,
      MDifferentiableAt (modelWithCornersSelf Real Real) I alpha r := by
    filter_upwards [self_mem_nhdsWithin,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (isOpen_Ioo.mem_nhds ha_local),
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hada)]
      with r hra hrlocal hrda
    have hrne : r ≠ a := by
      simpa only [mem_compl_iff, mem_singleton_iff] using hra
    rcases lt_or_gt_of_ne hrne with hra' | har'
    · have hcurve : alpha =ᶠ[𝓝 r] eta := by
        filter_upwards [Iio_mem_nhds hra'] with s hsa
        simp only [alpha, ite_eq_left (show s < a from hsa)]
      exact (hetaSolution r hrlocal).1.congr_of_eventuallyEq hcurve
    · have hrb : r < b := hrda.trans_le hda_le
      have hcurve : alpha =ᶠ[𝓝 r] gamma := by
        filter_upwards [Ioo_mem_nhds har' hrb] with s hs
        simp only [alpha, ite_eq_right (not_lt_of_ge hs.1.le), ite_eq_left hs.2.le]
      exact (hsol r ⟨har', hrb⟩).1.congr_of_eventuallyEq hcurve
  have hregA := regularityAt_of_punct (I := I) S hS T a alpha vA
    (hreg a ⟨le_rfl, hab.le⟩) hqcontA hvA_cont hsrcA hmdA hphaseA
  have hphaseB : ∀ᶠ r in 𝓝[≠] b,
      HasDerivAt
        (fun s ↦ (chartCurve (I := I) (alpha b) alpha s, vB s))
        (lPhaseField S T (alpha b) r
          (chartCurve (I := I) (alpha b) alpha r, vB r)) r := by
    filter_upwards [self_mem_nhdsWithin,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (isOpen_Ioo.mem_nhds hb_local),
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds hdbb),
      Filter.Eventually.filter_mono nhdsWithin_le_nhds htheta_source]
      with r hrb hrlocal hdbr hrtheta_source
    have hrne : r ≠ b := by
      simpa only [mem_compl_iff, mem_singleton_iff] using hrb
    rcases lt_or_gt_of_ne hrne with hrb' | hbr'
    · have har : a < r := lt_of_le_of_lt ha_db hdbr
      have hrgerm : alpha =ᶠ[𝓝 r] gamma := by
        filter_upwards [Ioo_mem_nhds har hrb'] with s hs
        simp only [alpha, ite_eq_right (not_lt_of_ge hs.1.le), ite_eq_left hs.2.le]
      have hvgerm : vB =ᶠ[𝓝 r]
          chartRepAtBase (I := I) xb gamma
            (fun s ↦ lVelocity (I := I) gamma s) := by
        filter_upwards [Ioo_mem_nhds hdbr hrb'] with s hs
        simp only [vB, ite_eq_left hs.2.le]
        have hsfull : s ∈ Ioo a b := ⟨lt_of_le_of_lt ha_db hs.1, hs.2⟩
        have hsdata := hsol s hsfull
        have hs_source := hdb_source ⟨hs.1.le, hs.2.le⟩
        have hbridge :=
          DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve.chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
            (I := I) (M := M) hsdata.1 xb hs_source
        have hmem : Icc db b ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
        rw [fderiv_apply_one_eq_deriv, ← derivWithin_of_mem_nhds hmem] at hbridge
        have hbridge' := hbridge.symm
        change derivWithin qb (Icc db b) s = _ at hbridge'
        simpa only [vb, chartRepAtBase_apply, lVelocity] using hbridge'
      have hr_source := hdb_source ⟨hdbr.le, hrb'.le⟩
      simpa only [halpha_b, xb] using
        phase_of_germ (I := I) S T xb hrgerm hvgerm hr_source
          (hsol r ⟨har, hrb'⟩)
    · have hcurve : alpha =ᶠ[𝓝 r] theta := by
        filter_upwards [Ioi_mem_nhds hbr'] with s hbs
        simp only [alpha, ite_eq_right (not_lt_of_ge (hab.trans hbs).le),
          ite_eq_right (not_le_of_gt (show b < s from hbs))]
      have hv : vB =ᶠ[𝓝 r] chartRepAtBase (I := I) xb theta Xtheta := by
        filter_upwards [Ioi_mem_nhds hbr'] with s hbs
        simp only [vB, ite_eq_right (not_le_of_gt (show b < s from hbs)), vtheta]
      simpa only [halpha_b, xb] using
        phase_of_germ (I := I) S T xb hcurve hv hrtheta_source
          (hthetaSolution r hrlocal)
  have hmdB : ∀ᶠ r in 𝓝[≠] b,
      MDifferentiableAt (modelWithCornersSelf Real Real) I alpha r := by
    filter_upwards [self_mem_nhdsWithin,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (isOpen_Ioo.mem_nhds hb_local),
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds hdbb)]
      with r hrb hrlocal hdbr
    have hrne : r ≠ b := by
      simpa only [mem_compl_iff, mem_singleton_iff] using hrb
    rcases lt_or_gt_of_ne hrne with hrb' | hbr'
    · have har : a < r := lt_of_le_of_lt ha_db hdbr
      have hcurve : alpha =ᶠ[𝓝 r] gamma := by
        filter_upwards [Ioo_mem_nhds har hrb'] with s hs
        simp only [alpha, ite_eq_right (not_lt_of_ge hs.1.le), ite_eq_left hs.2.le]
      exact (hsol r ⟨har, hrb'⟩).1.congr_of_eventuallyEq hcurve
    · have hcurve : alpha =ᶠ[𝓝 r] theta := by
        filter_upwards [Ioi_mem_nhds hbr'] with s hbs
        simp only [alpha, ite_eq_right (not_lt_of_ge (hab.trans hbs).le),
          ite_eq_right (not_le_of_gt (show b < s from hbs))]
      exact (hthetaSolution r hrlocal).1.congr_of_eventuallyEq hcurve
  have hregB := regularityAt_of_punct (I := I) S hS T b alpha vB
    (hreg b ⟨hab.le, le_rfl⟩) hqcontB hvB_cont hsrcB hmdB hphaseB
  have hclosed : ∀ s ∈ Icc a b,
      T - s ^ 2 ∈ D.regular ∧
        MDifferentiableAt (modelWithCornersSelf Real Real) I alpha s ∧
        DifferentiableAt Real
          (chartRepAt (I := I) alpha
            (fun r ↦ lVelocity (I := I) alpha r) s) s ∧
        covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha
            (fun r ↦ lVelocity (I := I) alpha r) s =
          lRegularizedAccel S T s (alpha s) (lVelocity (I := I) alpha s) := by
    intro s hs
    refine ⟨hreg s hs, ?_⟩
    rcases eq_or_lt_of_le hs.1 with rfl | has
    · exact hregA
    rcases eq_or_lt_of_le hs.2 with rfl | hsb
    · exact hregB
    have hsopen : s ∈ Ioo a b := ⟨has, hsb⟩
    have hsdata := hsol s hsopen
    have heq : alpha =ᶠ[𝓝 s] gamma := by
      filter_upwards [Ioo_mem_nhds has hsb] with r hr
      simp only [alpha, ite_eq_right (not_lt_of_ge hr.1.le), ite_eq_left hr.2.le]
    exact (lRegularizedData_congr (I := I) S T s heq ⟨hreg s hs, hsdata⟩).2
  let timeMap : Real → Real := fun s ↦ T - s ^ 2
  have htime_cont : Continuous timeMap :=
    continuous_const.fun_sub (continuous_id.fun_pow 2)
  have hregOpen : IsOpen (timeMap ⁻¹' D.regular) :=
    D.regular_isOpen.preimage htime_cont
  have haRegularity : a ∈ timeMap ⁻¹' D.regular :=
    hreg a ⟨le_rfl, hab.le⟩
  have hbRegularity : b ∈ timeMap ⁻¹' D.regular :=
    hreg b ⟨hab.le, le_rfl⟩
  obtain ⟨ra, hra, hraSub⟩ := Metric.isOpen_iff.mp hregOpen a haRegularity
  obtain ⟨rb, hrb, hrbSub⟩ := Metric.isOpen_iff.mp hregOpen b hbRegularity
  let e : Real := min (min epsa epsb) (min ra rb)
  have he : 0 < e := by
    simpa only [e] using lt_min (lt_min hepsa hepsb) (lt_min hra hrb)
  have he_epsa : e ≤ epsa :=
    (min_le_left _ _).trans (min_le_left _ _)
  have he_epsb : e ≤ epsb :=
    (min_le_left _ _).trans (min_le_right _ _)
  have he_ra : e ≤ ra :=
    (min_le_right _ _).trans (min_le_left _ _)
  have he_rb : e ≤ rb :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨alpha, halpha_eq, e, he, ?_⟩
  intro s hs
  by_cases hsa : s < a
  · have hlocal : s ∈ Ioo (a - epsa) (a + epsa) := by
      constructor
      · exact (sub_le_sub_left he_epsa a).trans_lt hs.1
      · linarith
    have hsRegularity : T - s ^ 2 ∈ D.regular := by
      apply hraSub
      rw [Metric.mem_ball, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr hsa.le)]
      linarith [hs.1, he_ra]
    have heq : alpha =ᶠ[𝓝 s] eta := by
      filter_upwards [Iio_mem_nhds hsa] with r hr
      change r < a at hr
      simp only [alpha, ite_eq_left hr]
    exact lRegularizedData_congr (I := I) S T s heq ⟨hsRegularity, hetaSolution s hlocal⟩
  by_cases hbs : b < s
  · have hlocal : s ∈ Ioo (b - epsb) (b + epsb) := by
      constructor
      · linarith
      · linarith [hs.2, he_epsb]
    have hsRegularity : T - s ^ 2 ∈ D.regular := by
      apply hrbSub
      rw [Metric.mem_ball, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr hbs.le)]
      linarith [hs.2, he_rb]
    have heq : alpha =ᶠ[𝓝 s] theta := by
      filter_upwards [Ioi_mem_nhds hbs] with r hr
      change b < r at hr
      simp only [alpha, ite_eq_right (not_lt_of_ge (hab.trans hr).le),
        ite_eq_right (not_le_of_gt hr)]
    exact lRegularizedData_congr (I := I) S T s heq ⟨hsRegularity, hthetaSolution s hlocal⟩
  exact hclosed s ⟨le_of_not_gt hsa, le_of_not_gt hbs⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_lRegularizedExt
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (T a b : Real) (hab : a < b) (gamma : Real → M)
    (hc1 : ContMDiffOn (modelWithCornersSelf Real Real) I 1 gamma (Icc a b))
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular)
    (hsol : ∀ s ∈ Ioo a b,
      MDifferentiableAt (modelWithCornersSelf Real Real) I gamma s ∧
        DifferentiableAt Real
          (chartRepAt (I := I) gamma
            (fun r ↦ lVelocity (I := I) gamma r) s) s ∧
        covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) gamma
            (fun r ↦ lVelocity (I := I) gamma r) s =
          lRegularizedAccel S T s (gamma s) (lVelocity (I := I) gamma s)) :
    ∃ alpha : Real → M,
      EqOn alpha gamma (Icc a b) ∧
        ∀ s ∈ Icc a b,
          T - s ^ 2 ∈ D.regular ∧
            MDifferentiableAt (modelWithCornersSelf Real Real) I alpha s ∧
            DifferentiableAt Real
              (chartRepAt (I := I) alpha
                (fun r ↦ lVelocity (I := I) alpha r) s) s ∧
            covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha
                (fun r ↦ lVelocity (I := I) alpha r) s =
              lRegularizedAccel S T s (alpha s) (lVelocity (I := I) alpha s) := by
  obtain ⟨alpha, halpha, e, he, hsolOpen⟩ :=
    exists_lRegularizedExtOn (I := I) S hS T a b hab gamma hc1 hreg hsol
  refine ⟨alpha, halpha, fun s hs ↦ hsolOpen s ?_⟩
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Minimizer/Extension.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Minimizer/RegularizedExistence.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Function Set
open scoped ContDiff Manifold

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}

theorem exists_lRegularizedMinOn
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T t0 t1 b : Real) (hb : 0 < b)
    (htime : Icc t0 t1 ⊆ D.carrier)
    (hback : ∀ s ∈ Icc (0 : Real) b, T - s ^ 2 ∈ Icc t0 t1)
    (x y : M) (alpha0 : Real → M)
    (halpha0 : ContMDiff (modelWithCornersSelf Real Real) I 1 alpha0)
    (h00 : alpha0 0 = x) (h0b : alpha0 b = y)
    (hreg : ∀ s ∈ Icc (0 : Real) b, T - s ^ 2 ∈ D.regular) :
    ∃ (alpha : Real → M) (Z : TangentSpace I x),
      IsLRegularizedCurveOn S T alpha (Icc (0 : Real) b) x Z ∧
        b ∈ lRegularizedDomain S T x Z ∧
          Set.EqOn (lRegularizedCurve S T x Z) alpha (Icc (0 : Real) b) ∧
            alpha b = y ∧
            lRegularizedAction S T alpha 0 b = lRegularizedCostC1 S T 0 b x y ∧
            ∀ delta : Real → M,
              ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
              delta 0 = x → delta b = y →
              lRegularizedAction S T alpha 0 b ≤ lRegularizedAction S T delta 0 b := by
  obtain ⟨gamma, m, t, p, uLim, _beta, _u, hgamma, hga, hgb, hcost,
      hmin, htmono, ht0, htlast, hsrc, hrep, _hbeta, _hbetaa, _hbetab,
      _hsrcBeta, _hrepBeta, _hu, _huniformBeta, _hbetaAct⟩ :=
    exists_lRegularizedMinC1 (I := I) S hS T t0 t1 0 b hb.le htime hback x y
      alpha0 halpha0 h00 h0b hreg
  have hmin' : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta 0 = gamma 0 → delta b = gamma b →
      lRegularizedAction S T gamma 0 b ≤ lRegularizedAction S T delta 0 b := by
    intro delta hdelta hda hdb
    exact hmin delta hdelta (hda.trans hga) (hdb.trans hgb)
  have hc1 : ContMDiffOn (modelWithCornersSelf Real Real) I 1 gamma
      (Icc (0 : Real) b) :=
    lMinCurve_c1 (I := I) S hS T 0 b hb t htmono ht0 htlast p gamma
      hgamma uLim hsrc hrep hreg hmin'
  have hsol : ∀ s ∈ Ioo (0 : Real) b,
      MDifferentiableAt (modelWithCornersSelf Real Real) I gamma s ∧
        DifferentiableAt Real
          (chartRepAt (I := I) gamma
            (fun r ↦ lVelocity (I := I) gamma r) s) s ∧
        covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) gamma
            (fun r ↦ lVelocity (I := I) gamma r) s =
          lRegularizedAccel S T s (gamma s) (lVelocity (I := I) gamma s) :=
    lMinCurve_regularity (I := I) S hS T 0 b hb t htmono ht0 htlast p gamma
      hgamma uLim hsrc hrep hreg hmin'
  obtain ⟨alpha, halpha, e, he, halphaSolution⟩ :=
    exists_lRegularizedExtOn (I := I) S hS T 0 b hb gamma hc1 hreg hsol
  have ha0 : alpha 0 = x :=
    (halpha ⟨le_rfl, hb.le⟩).trans hga
  have hab : alpha b = y :=
    (halpha ⟨hb.le, le_rfl⟩).trans hgb
  have haction : lRegularizedAction S T alpha 0 b = lRegularizedAction S T gamma 0 b := by
    apply lRegularizedAction_congr (I := I) S T alpha gamma 0 b
    intro s hs
    have hs' : s ∈ Ioo (0 : Real) b := by
      simpa only [uIoo_of_le hb.le] using hs
    exact halpha ⟨hs'.1.le, hs'.2.le⟩
  let Z : TangentSpace I x :=
    (2 : Real)⁻¹ • lVelocity (I := I) alpha 0
  have hvel : lVelocity (I := I) alpha 0 = 2 • Z := by
    have hreal : lVelocity (I := I) alpha 0 = (2 : Real) • Z := by
      simp only [Z]
      exact (smul_inv_smul₀ (by norm_num : (2 : Real) ≠ 0) _).symm
    exact hreal.trans (Nat.cast_smul_eq_nsmul Real 2 Z)
  have hcurve : IsLRegularizedCurveOn S T alpha (Icc (0 : Real) b) x Z :=
    ⟨ha0, hvel, fun s hs ↦ halphaSolution s
      ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  have hcurveOpen :
      IsLRegularizedCurveOn S T alpha (Ioo (-e) (b + e)) x Z := by
    refine ⟨ha0, hvel, ?_⟩
    simpa only [IsLRegularizedGeodesicOn, zero_sub] using halphaSolution
  have h0Open : (0 : Real) ∈ Ioo (-e) (b + e) := by
    constructor <;> linarith
  have hbOpen : b ∈ Ioo (-e) (b + e) := by
    constructor <;> linarith
  have hbDom : b ∈ lRegularizedDomain S T x Z :=
    ⟨alpha, Ioo (-e) (b + e), isOpen_Ioo, isPreconnected_Ioo,
      h0Open, hbOpen, hcurveOpen⟩
  have hmax : Set.EqOn (lRegularizedCurve S T x Z) alpha (Icc (0 : Real) b) :=
    lRegularizedCurve_eqIcc S hS T b e hb.le he hcurveOpen
  refine ⟨alpha, Z, hcurve, hbDom, hmax, hab, haction.trans hcost, ?_⟩
  intro delta hdelta hda hdb
  rw [haction]
  exact hmin delta hdelta hda hdb

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Minimizer/RegularizedExistence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Minimizer/Existence.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [CompactSpace M] in
theorem lCost_eq_regularity
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (x y : M) (tau : Real) (htau : 0 ≤ tau) :
    lCost S T x y tau =
      lRegularizedCostC1 S T 0 (Real.sqrt tau) x y := by
  unfold lCost lRegularizedCostC1
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨alpha, halpha, h0, ht, hr⟩
    refine ⟨alpha, halpha, h0, ht, ?_⟩
    rw [lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T alpha tau htau] at hr
    exact hr
  · rintro ⟨alpha, halpha, h0, ht, hr⟩
    refine ⟨alpha, halpha, h0, ht, ?_⟩
    rw [lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T alpha tau htau]
    exact hr

theorem exists_lMinimizer
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T t0 t1 tau : Real) (htau : 0 < tau)
    (htime : Icc t0 t1 ⊆ D.carrier)
    (hback : ∀ s ∈ Icc (0 : Real) (Real.sqrt tau),
      T - s ^ 2 ∈ Icc t0 t1)
    (x y : M) (alpha0 : Real → M)
    (halpha0 : ContMDiff (modelWithCornersSelf Real Real) I 1 alpha0)
    (h00 : alpha0 0 = x) (h0t : alpha0 (Real.sqrt tau) = y)
    (hreg : ∀ s ∈ Icc (0 : Real) (Real.sqrt tau),
      T - s ^ 2 ∈ D.regular) :
    ∃ (alpha : Real → M) (Z : TangentSpace I x),
      IsLRegularizedCurveOn S T alpha (Icc (0 : Real) (Real.sqrt tau)) x Z ∧
        Set.EqOn (lRegularizedCurve S T x Z) alpha
            (Icc (0 : Real) (Real.sqrt tau)) ∧
          (Z, tau) ∈ lExpPosDom S T x ∧
            lExp S T x Z tau = y ∧
              alpha (Real.sqrt tau) = y ∧
              lLength S T (squareRootReparametrization alpha) 0 tau = lCost S T x y tau ∧
              ∀ delta : Real → M,
                ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
                delta 0 = x → delta (Real.sqrt tau) = y →
                lLength S T (squareRootReparametrization alpha) 0 tau ≤
                  lLength S T (squareRootReparametrization delta) 0 tau := by
  have hsqrt : 0 < Real.sqrt tau := Real.sqrt_pos.2 htau
  obtain ⟨alpha, Z, hcurve, hbDom, hmax, hend, hcost, hmin⟩ :=
    exists_lRegularizedMinOn (I := I) S hS T t0 t1 (Real.sqrt tau) hsqrt
      htime hback x y alpha0 halpha0 h00 h0t hreg
  have hdom : (Z, tau) ∈ lExpPosDom S T x :=
    (mem_lExpPosDom S T x Z tau).2 ⟨htau, htau.le, hbDom⟩
  have hExp : lExp S T x Z tau = y := by
    have heq := hmax ⟨Real.sqrt_nonneg tau, le_rfl⟩
    have heq' : lExp S T x Z tau = alpha (Real.sqrt tau) := by
      simpa only [lExp] using heq
    exact heq'.trans hend
  refine ⟨alpha, Z, hcurve, hmax, hdom, hExp, hend, ?_, ?_⟩
  · calc
      lLength S T (squareRootReparametrization alpha) 0 tau =
          lRegularizedAction S T alpha 0 (Real.sqrt tau) :=
        lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T alpha tau htau.le
      _ = lRegularizedCostC1 S T 0 (Real.sqrt tau) x y := hcost
      _ = lCost S T x y tau :=
        (lCost_eq_regularity (I := I) S T x y tau htau.le).symm
  · intro delta hdelta hd0 hdt
    rw [lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T alpha tau htau.le,
      lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T delta tau htau.le]
    exact hmin delta hdelta hd0 hdt

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Minimizer/Existence.lean ======
