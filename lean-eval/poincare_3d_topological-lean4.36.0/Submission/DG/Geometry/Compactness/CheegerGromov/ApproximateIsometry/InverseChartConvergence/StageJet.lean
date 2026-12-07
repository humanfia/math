-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/MappingControl/Injectivity.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/LocalPullbackBounds/StageJet.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/InverseChartConvergence/StageJet.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Compactness.CheegerGromov.Gluing.Source.Buffer
import Submission.DG.Analysis.Calculus.Inverse.DerivativePerturbation
import Submission.DG.Geometry.Compactness.CheegerGromov.Gluing.MappingControl.Basic
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.ChartFamily
import Submission.DG.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricConvergence.StageJet
import Submission.DG.Analysis.Calculus.Inverse.MovingInverse
import Submission.DG.Geometry.Comparison.NormalCoordinates.ExponentialBallPartialDiffeomorph

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/MappingControl/Injectivity.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Set Filter Topology Bundle Manifold
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Riemannian

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}

theorem HasStageJetConvergence.inj_tail
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {s : Real} (hs : 0 ≤ s)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (hcomplete : ∀ j, MetricComplete (I := I) (X.obj j))
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (U C0 C1 : LiveSlot L inp.pack s → Set E)
    (aInf : (alpha : LiveSlot L inp.pack s) →
      Fin (inp.pack.A s) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack s) →
      InterSlot L inp.pack s alpha → E → E)
    (gInf : LiveSlot L inp.pack s →
      E → (E →L[Real] E →L[Real] Real))
    (hstage : HasStageJetConvergence (I := I) inp P L hs phi hphi
      U C0 C1 aInf Jinf Jbarinf gInf)
    (R0 R1 : Real)
    (hroom : R0 + (4 + 8 * Real.sqrt 2) * inp.decay.lambda inp.D 0 < R1)
    (hR1s : R1 < s) :
    ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N,
      let Lphi := L.subseq hphi
      let Yk := X.obj (Lphi.φ k)
      letI : MetricSpace Yk.M := (P (Lphi.φ k)).ms
      Set.InjOn (stageComparisonMap inp P Lphi s hs k l)
        (Lphi.hatSourceBall inp.decay P R0 k) := by
  classical
  have hstage0 := hstage
  rcases hstage with ⟨hdata, _hmetric, hjets, _hbase⟩
  have hlam0 : 0 < inp.decay.lambda inp.D 0 :=
    inp.decay.lambda_pos inp.divisor_pos 0
  have hcoef : 0 <
      (4 + 8 * Real.sqrt 2) * inp.decay.lambda inp.D 0 := by positivity
  have hR0R1 : R0 < R1 := by linarith
  have hR0s : R0 < s := hR0R1.trans hR1s
  obtain ⟨rho0, hrho0, hbuffer⟩ :=
    hdata.metric_buffer inp P L s hs U C0 C1 aInf Jinf Jbarinf
      hcomplete hconn
  let rho : Real := min rho0 (R1 - R0)
  have hrho : 0 < rho := by
    dsimp only [rho]
    exact lt_min hrho0 (sub_pos.mpr hR0R1)
  have hrho_le : rho ≤ rho0 := min_le_left _ _
  have hrho_room : rho ≤ R1 - R0 := min_le_right _ _
  obtain ⟨Nret, hret⟩ := hstage0.return_tail inp P L hs phi hphi
    U C0 C1 aInf Jinf Jbarinf gInf R0 R1 hroom hR1s
      (rho / 4) (div_pos hrho (by norm_num))
  obtain ⟨Njet, hjet⟩ := hjets R1 hR1s 1 (1 / 2 : Real) (by norm_num)
  refine ⟨max Nret Njet, ?_⟩
  intro k hk l hl
  have hkRet : Nret ≤ k := (le_max_left _ _).trans hk
  have hlRet : Nret ≤ l := (le_max_left _ _).trans hl
  have hkJet : Njet ≤ k := (le_max_right _ _).trans hk
  have hlJet : Njet ≤ l := (le_max_right _ _).trans hl
  dsimp only
  let Lphi := L.subseq hphi
  let Yk := X.obj (Lphi.φ k)
  let Yl := X.obj (Lphi.φ l)
  let : TopologicalSpace Yk.M := Yk.topology
  let : ChartedSpace H Yk.M := Yk.charted
  let : IsManifold I ∞ Yk.M := Yk.smooth
  let : T2Space Yk.M := Yk.t2
  let : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
  let : TopologicalSpace Yl.M := Yl.topology
  let : ChartedSpace H Yl.M := Yl.charted
  let : IsManifold I ∞ Yl.M := Yl.smooth
  let : T2Space Yl.M := Yl.t2
  let : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
  let : MetricSpace Yk.M := (P (Lphi.φ k)).ms
  let : MetricSpace Yl.M := (P (Lphi.φ l)).ms
  let F := stageComparisonMap inp P Lphi s hs k l
  let Hret := stageComparisonMap inp P Lphi s hs l k
  intro x hx y hy hFxy
  have hFxy' : F x = F y := by
    simpa only [F] using hFxy
  have hretx := hret k l hkRet hlRet x hx
  have hrety := hret k l hkRet hlRet y hy
  have hxyHalf : dist y x < rho / 2 := by
    calc
      dist y x ≤ dist y (Hret (F y)) + dist (Hret (F y)) x :=
        dist_triangle _ _ _
      _ = dist (Hret (F y)) y + dist (Hret (F x)) x := by
        rw [dist_comm y (Hret (F y)), hFxy']
      _ < rho / 4 + rho / 4 := by
        simpa only [F, Hret] using add_lt_add hrety hretx
      _ = rho / 2 := by ring
  have hxy : dist y x < rho0 :=
    hxyHalf.trans_le (by linarith [hrho, hrho_le])
  have hxLarge : x ∈ Lphi.hatSourceBall inp.decay P s k :=
    cball_subset_of_le hR0s.le hx
  obtain ⟨alpha, z, hzx, hball, hcoord⟩ := hbuffer k x hxLarge
  let ck := seqCenterD inp.decay P Lphi k (alpha.1 : Nat)
  let cl := seqCenterD inp.decay P Lphi l (alpha.1 : Nat)
  let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric ck
  let chiL := NormalCoordinates.normalChartAt (I := I) Yl.metric cl
  have hxBall : x ∈ Metric.ball x rho0 := Metric.mem_ball_self hrho0
  have hyBall : y ∈ Metric.ball x rho0 := by
    simpa only [Metric.mem_ball] using hxy
  obtain ⟨zx, hzxInt, hzxEq⟩ := hball hxBall
  obtain ⟨zy, hzyInt, hzyEq⟩ := hball hyBall
  obtain ⟨_hUopen, _hC0compact, _hC1compact, hC01, hC1U⟩ :=
    hdata.core_on inp P L s hs U C0 C1 aInf Jinf Jbarinf alpha
  obtain ⟨hconv, _hzero⟩ :=
    hdata.core_shape inp P L s hs U C0 C1 aInf Jinf Jbarinf alpha
  obtain ⟨hUmetric, hUexp, _hUmap⟩ :=
    hdata.geom_on inp P L s hs U C0 C1 aInf Jinf Jbarinf k alpha
  have hIntU : interior (C0 alpha) ⊆ U alpha :=
    interior_subset.trans (hC01.trans interior_subset |>.trans hC1U)
  have hUtgt : U alpha ⊆ chiK.target := by
    intro w hw
    have hwBall := hUexp hw
    rw [Metric.mem_ball, dist_zero_right] at hwBall
    change w ∈ (NormalCoordinates.expMapDiffeo
      (I := I) Yk.metric ck).source
    apply mem_expMapDiffeo_source_of_norm_lt_radius (I := I) Yk.metric ck
    exact hwBall
  have hchiX : chiK x = zx := by
    rw [← hzxEq]
    exact chiK.right_inv (hUtgt (hIntU hzxInt))
  have hchiY : chiK y = zy := by
    rw [← hzyEq]
    exact chiK.right_inv (hUtgt (hIntU hzyInt))
  have hcoordX0 := hcoord x hxBall
  rw [← ProperMetricOn.dist_eq inp.decay inp.realizes P (Lphi.φ k) x x,
      dist_self, mul_zero] at hcoordX0
  have hcoordX0' : dist (chiK x) z ≤ 0 := by
    simpa only [chiK, ck, Yk, Lphi] using hcoordX0
  have hzxCoord : zx = z := by
    apply dist_le_zero.mp
    simpa only [hchiX] using hcoordX0'
  have hcoordY0 := hcoord y hyBall
  rw [← ProperMetricOn.dist_eq inp.decay inp.realizes P (Lphi.φ k) y x]
      at hcoordY0
  have hcoordYX : dist zy zx ≤ Real.sqrt 2 * dist y x := by
    rw [hzxCoord]
    simpa only [chiK, ck, Yk, Lphi, hchiY] using hcoordY0
  have hequiv : NormalCoordMetricEquivOn (I := I) Yk ck (U alpha) := by
    intro w hw v
    exact inp.normalBounds.metric_equiv (Lphi.φ k) ck w (hUmetric hw) v
  let G : E → E := fun w ↦ chiL (F (chiK.symm w))
  have hsegInt : segment Real zx zy ⊆ interior (C0 alpha) :=
    hconv.interior.segment_subset hzxInt hzyInt
  have hsegR1 : ∀ w ∈ segment Real zx zy, chiK.symm w ∈
      Lphi.hatSourceBall inp.decay P R1 k := by
    intro w hw
    have hwInt := hsegInt hw
    have hwClosed : w ∈ Metric.closedBall zx (dist zx zy) :=
      segment_subset_closedBall_left zx zy hw
    have hwCoord : dist w zx ≤ dist zx zy := Metric.mem_closedBall.mp hwClosed
    have hsegU : segment Real w zx ⊆ U alpha := by
      intro q hq
      exact hIntU (hconv.interior.segment_subset hwInt hzxInt hq)
    have hsymm := NormalCoordMetricEquivOn.symm_dist_le
      (I := I) Yk (P (Lphi.φ k)) hequiv hUtgt hsegU
    have hlocal : dist (chiK.symm w) x < rho := by
      rw [← hzxEq]
      calc
        dist (chiK.symm w) (chiK.symm zx) ≤
            Real.sqrt 2 * dist w zx := by
          simpa only [chiK] using hsymm
        _ ≤ Real.sqrt 2 * dist zx zy := by gcongr
        _ ≤ Real.sqrt 2 * (Real.sqrt 2 * dist y x) := by
          gcongr
          simpa only [dist_comm] using hcoordYX
        _ = 2 * dist y x := by
          rw [← mul_assoc, Real.mul_self_sqrt (by norm_num : (0 : Real) ≤ 2)]
        _ < rho := by linarith
    rw [NetLimitData.hatSourceBall, Metric.mem_closedBall]
    have hxR0 : dist x Yk.basepoint ≤ R0 := by
      change dist x Yk.basepoint ≤ R0 at hx
      exact hx
    have hlt : dist (chiK.symm w) Yk.basepoint < R1 := by
      calc
        dist (chiK.symm w) Yk.basepoint ≤
            dist (chiK.symm w) x + dist x Yk.basepoint := dist_triangle _ _ _
        _ < rho + R0 := add_lt_add_of_lt_of_le hlocal hxR0
        _ ≤ R1 := by linarith
    exact hlt.le
  have hsegDiff : ∀ w ∈ segment Real zx zy, DifferentiableAt Real G w := by
    intro w hw
    have hwInt := hsegInt hw
    have hwR1 := hsegR1 w hw
    have hout := hjet k hkJet l hlJet alpha w
      (interior_subset hwInt) hwInt hwR1
    with_unfolding_all
      exact hout.2.1.differentiableAt (by simp)
  have hsegBd : ∀ w ∈ segment Real zx zy,
      ‖ContinuousLinearMap.id Real E - fderiv Real G w‖ ≤ (1 / 2 : Real) := by
    intro w hw
    have hwInt := hsegInt hw
    have hwR1 := hsegR1 w hw
    have hout := hjet k hkJet l hlJet alpha w
      (interior_subset hwInt) hwInt hwR1
    have hdiff : DifferentiableAt Real G w := hsegDiff w hw
    have hraw : mapDerivNorm 1 G id w ≤ (1 / 2 : Real) := by
      with_unfolding_all
        exact hout.2.2 1 le_rfl
    exact neumannOfDerivNorm hdiff hraw
  have hGinj : Set.InjOn G (segment Real zx zy) :=
    Coordinates.injOn_of_fderiv_near_id (convex_segment zx zy)
      (by norm_num) hsegDiff hsegBd
  have hGxy : G zx = G zy := by
    dsimp only [G]
    rw [hzxEq, hzyEq, hFxy']
  have hzyeq : zx = zy :=
    hGinj (left_mem_segment Real zx zy) (right_mem_segment Real zx zy) hGxy
  calc
    x = chiK.symm zx := hzxEq.symm
    _ = chiK.symm zy := congrArg chiK.symm hzyeq
    _ = y := hzyEq

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/MappingControl/Injectivity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/LocalPullbackBounds/StageJet.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Set Filter Topology
open Bundle Manifold
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Riemannian

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private theorem mapDerivNorm_tri
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    [NormedAddCommGroup F] [NormedSpace Real F]
    {f g h : E → F} {x : E} (j : Nat)
    (hf : ContDiffAt Real (∞ : WithTop ℕ∞) f x)
    (hg : ContDiffAt Real (∞ : WithTop ℕ∞) g x)
    (hh : ContDiffAt Real (∞ : WithTop ℕ∞) h x) :
    mapDerivNorm j f h x ≤ mapDerivNorm j f g x + mapDerivNorm j h g x := by
  have hfun : (fun y ↦ f y - h y) =
      (fun y ↦ f y - g y) - (fun y ↦ h y - g y) := by
    funext y
    simp only [Pi.sub_apply]
    abel
  rw [mapDerivNorm, hfun, iteratedFDeriv_sub_apply
    ((hf.sub hg).of_le (by exact_mod_cast le_top))
    ((hh.sub hg).of_le (by exact_mod_cast le_top))]
  exact norm_sub_le _ _

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}

theorem HasSupportedCenterMapConvergence.source_stay
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (hdata : HasSupportedCenterMapConvergence (I := I) inp P L r hr phi hphi U C0 C1
      aInf Jinf Jbarinf)
    (alpha : LiveSlot L inp.pack r) {R S eta : Real}
    (hRS : R < S) (heta : 0 < eta)
    (kn : Nat → Nat) (z : Nat → E) (zInf : E)
    (hzconv : Tendsto z atTop (𝓝 zInf))
    (hbuffer : ∀ n, Metric.closedBall (z n) eta ⊆ interior (C0 alpha))
    (hsource : ∀ n,
      let Lphi := L.subseq hphi
      let Yk := X.obj (Lphi.φ (kn n))
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : MetricSpace Yk.M := (P (Lphi.φ (kn n))).ms
      (NormalCoordinates.normalChartAt (I := I) Yk.metric
        (seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))).symm (z n) ∈
          Lphi.hatSourceBall inp.decay P R (kn n)) :
    ∃ q : Real, 0 < q ∧
      let V := Metric.ball zInf q
      let W := Metric.ball zInf (2 * q)
      IsOpen V ∧ IsCompact (closure V) ∧ closure V ⊆ W ∧
        W ⊆ interior (C0 alpha) ∧
        ∀ᶠ n in atTop,
          let Lphi := L.subseq hphi
          let Yk := X.obj (Lphi.φ (kn n))
          letI : TopologicalSpace Yk.M := Yk.topology
          letI : ChartedSpace H Yk.M := Yk.charted
          letI : IsManifold I ∞ Yk.M := Yk.smooth
          letI : T2Space Yk.M := Yk.t2
          letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
          letI : MetricSpace Yk.M := (P (Lphi.φ (kn n))).ms
          Set.MapsTo
            (NormalCoordinates.normalChartAt (I := I) Yk.metric
              (seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))).symm
            W (Lphi.hatSourceBall inp.decay P S (kn n)) := by
  classical
  obtain ⟨_hU, _hC0, _hC1, hC01, hC1U⟩ :=
    hdata.core_on inp P L r hr U C0 C1 aInf Jinf Jbarinf alpha
  have hIntU : interior (C0 alpha) ⊆ U alpha :=
    interior_subset.trans (hC01.trans (interior_subset.trans hC1U))
  let q : Real := min (eta / 8) ((S - R) / 8)
  have hq : 0 < q := by
    dsimp only [q]
    exact lt_min (by positivity) (by linarith)
  have hqEta : q ≤ eta / 8 := min_le_left _ _
  have hqGap : q ≤ (S - R) / 8 := min_le_right _ _
  have hzclose : ∀ᶠ n in atTop, dist (z n) zInf < q := by
    rw [eventually_atTop]
    exact (Metric.tendsto_atTop.1 hzconv) q hq
  obtain ⟨Nclose, hNclose⟩ := eventually_atTop.mp hzclose
  have hclose0 : dist (z Nclose) zInf < q := hNclose Nclose le_rfl
  refine ⟨q, hq, Metric.isOpen_ball, ?_, ?_, ?_, ?_⟩
  · rw [closure_ball zInf hq.ne']
    exact isCompact_closedBall zInf q
  · rw [closure_ball zInf hq.ne']
    exact Metric.closedBall_subset_ball (by linarith)
  · intro w hw
    have hwz : dist w (z Nclose) < eta := by
      calc
        dist w (z Nclose) ≤ dist w zInf + dist zInf (z Nclose) :=
          dist_triangle _ _ _
        _ < 2 * q + q := by
          have hw' : dist w zInf < 2 * q := Metric.mem_ball.mp hw
          rw [dist_comm zInf (z Nclose)]
          exact add_lt_add hw' hclose0
        _ < eta := by linarith
    exact hbuffer Nclose (Metric.mem_closedBall.mpr hwz.le)
  · filter_upwards [hzclose] with n hn
    dsimp only
    let Lphi := L.subseq hphi
    let Yk := X.obj (Lphi.φ (kn n))
    let : TopologicalSpace Yk.M := Yk.topology
    let : ChartedSpace H Yk.M := Yk.charted
    let : IsManifold I ∞ Yk.M := Yk.smooth
    let : T2Space Yk.M := Yk.t2
    let : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
    let : MetricSpace Yk.M := (P (Lphi.φ (kn n))).ms
    let ck := seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat)
    let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric ck
    intro w hw
    have hwzq : dist w (z n) < 3 * q := by
      calc
        dist w (z n) ≤ dist w zInf + dist zInf (z n) := dist_triangle _ _ _
        _ < 2 * q + q := by
          have hw' : dist w zInf < 2 * q := Metric.mem_ball.mp hw
          rw [dist_comm zInf (z n)]
          exact add_lt_add hw' hn
        _ = 3 * q := by ring
    have hwz : dist w (z n) < eta := by linarith
    have hsegInt : segment Real w (z n) ⊆ interior (C0 alpha) := by
      refine (segment_subset_closedBall_right w (z n)).trans ?_
      exact (Metric.closedBall_subset_closedBall hwz.le).trans (hbuffer n)
    obtain ⟨hRad, hExp, _hMaps⟩ :=
      hdata.geom_on inp P L r hr U C0 C1 aInf Jinf Jbarinf (kn n) alpha
    have hEquiv : NormalCoordMetricEquivOn (I := I) Yk ck (U alpha) := by
      intro v hv xi
      exact inp.normalBounds.metric_equiv (Lphi.φ (kn n)) ck v (hRad hv) xi
    have hUtgt : U alpha ⊆ chiK.target := by
      intro v hv
      have hvBall := hExp hv
      rw [Metric.mem_ball, dist_zero_right] at hvBall
      change v ∈ (NormalCoordinates.expMapDiffeo (I := I) Yk.metric ck).source
      apply mem_expMapDiffeo_source_of_norm_lt_radius (I := I) Yk.metric ck
      exact hvBall
    have hman := NormalCoordMetricEquivOn.symm_dist_le
      (I := I) Yk (P (Lphi.φ (kn n))) hEquiv hUtgt
        (hsegInt.trans hIntU)
    have hsqrt : Real.sqrt 2 ≤ 2 := by
      linarith [Real.sqrt_two_lt_three_halves]
    have hlocal : dist (chiK.symm w) (chiK.symm (z n)) < S - R := by
      calc
        dist (chiK.symm w) (chiK.symm (z n)) ≤
            Real.sqrt 2 * dist w (z n) := by
          simpa only [chiK] using hman
        _ ≤ 2 * dist w (z n) :=
          mul_le_mul_of_nonneg_right hsqrt dist_nonneg
        _ < S - R := by linarith
    have hzSource : dist (chiK.symm (z n)) Yk.basepoint ≤ R := by
      simpa only [NetLimitData.hatSourceBall, Metric.mem_closedBall,
        chiK, ck, Yk, Lphi] using hsource n
    have hdist : dist (chiK.symm w) Yk.basepoint < S := by
      calc
        dist (chiK.symm w) Yk.basepoint ≤
            dist (chiK.symm w) (chiK.symm (z n)) +
              dist (chiK.symm (z n)) Yk.basepoint := dist_triangle _ _ _
        _ < (S - R) + R := add_lt_add_of_lt_of_le hlocal (by
          exact hzSource)
        _ = S := by ring
    change dist (chiK.symm w) Yk.basepoint ≤ S
    exact hdist.le

theorem HasStageJetConvergence.pb_buf_tail
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (gInf : LiveSlot L inp.pack r →
      E → (E →L[Real] E →L[Real] Real))
    (hstage : HasStageJetConvergence (I := I) inp P L hr phi hphi
      U C0 C1 aInf Jinf Jbarinf gInf)
    (alpha : LiveSlot L inp.pack r) {R S eta : Real}
    (hRS : R < S) (hSr : S < r) (heta : 0 < eta)
    (p : Nat) (eps : Real) (heps : 0 < eps) :
    let Lphi := L.subseq hphi
    let A : Nat → Nat → E → E := fun k l z ↦
      let Yk := X.obj (Lphi.φ k)
      let Yl := X.obj (Lphi.φ l)
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : TopologicalSpace Yl.M := Yl.topology
      letI : ChartedSpace H Yl.M := Yl.charted
      letI : IsManifold I ∞ Yl.M := Yl.smooth
      letI : T2Space Yl.M := Yl.t2
      letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
      let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
        (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
      let chiL := NormalCoordinates.normalChartAt (I := I) Yl.metric
        (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
      chiL (stageComparisonMap inp P Lphi r hr k l (chiK.symm z))
    let B : Nat → E → (E →L[Real] E →L[Real] Real) := fun l ↦
      normalCoordMetric (I := I) (X.obj (Lphi.φ l))
        (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
    let Q : Nat → Nat → E → (E →L[Real] E →L[Real] Real) :=
      fun k l z ↦ _root_.DifferentialGeometry.CheegerGromovCompactness.pullbackForm
        (B l (A k l z), fderiv Real (A k l) z)
    ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N, ∀ j ≤ p, ∀ z : E,
      Metric.closedBall z eta ⊆ interior (C0 alpha) →
      let Yk := X.obj (Lphi.φ k)
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : MetricSpace Yk.M := (P (Lphi.φ k)).ms
      let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
        (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
      chiK.symm z ∈ Lphi.hatSourceBall inp.decay P R k →
        mapDerivNorm j (Q k l) (B k) z ≤ eps := by
  classical
  let : NormedAddCommGroup (E →L[Real] Real) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace Real (E →L[Real] Real) :=
    ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (E →L[Real] E →L[Real] Real) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace Real (E →L[Real] E →L[Real] Real) :=
    ContinuousLinearMap.toNormedSpace
  dsimp only
  let Lphi := L.subseq hphi
  let A : Nat → Nat → E → E := fun k l z ↦
    let Yk := X.obj (Lphi.φ k)
    let Yl := X.obj (Lphi.φ l)
    letI : TopologicalSpace Yk.M := Yk.topology
    letI : ChartedSpace H Yk.M := Yk.charted
    letI : IsManifold I ∞ Yk.M := Yk.smooth
    letI : T2Space Yk.M := Yk.t2
    letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
    letI : TopologicalSpace Yl.M := Yl.topology
    letI : ChartedSpace H Yl.M := Yl.charted
    letI : IsManifold I ∞ Yl.M := Yl.smooth
    letI : T2Space Yl.M := Yl.t2
    letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
    let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
    let chiL := NormalCoordinates.normalChartAt (I := I) Yl.metric
      (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
    chiL (stageComparisonMap inp P Lphi r hr k l (chiK.symm z))
  let B : Nat → E → (E →L[Real] E →L[Real] Real) := fun l ↦
    normalCoordMetric (I := I) (X.obj (Lphi.φ l))
      (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
  let Q : Nat → Nat → E → (E →L[Real] E →L[Real] Real) :=
    fun k l z ↦ _root_.DifferentialGeometry.CheegerGromovCompactness.pullbackForm
      (B l (A k l z), fderiv Real (A k l) z)
  change ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N, ∀ j ≤ p, ∀ z : E,
    Metric.closedBall z eta ⊆ interior (C0 alpha) →
    let Yk := X.obj (Lphi.φ k)
    letI : TopologicalSpace Yk.M := Yk.topology
    letI : ChartedSpace H Yk.M := Yk.charted
    letI : IsManifold I ∞ Yk.M := Yk.smooth
    letI : T2Space Yk.M := Yk.t2
    letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
    letI : MetricSpace Yk.M := (P (Lphi.φ k)).ms
    let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
    chiK.symm z ∈ Lphi.hatSourceBall inp.decay P R k →
      mapDerivNorm j (Q k l) (B k) z ≤ eps
  rcases hstage with ⟨hdata, hmetric, hjets, hbase⟩
  obtain ⟨hUopen, hC0compact, _hC1compact, hC01, hC1U⟩ :=
    hdata.core_on inp P L r hr U C0 C1 aInf Jinf Jbarinf alpha
  have hIntU : interior (C0 alpha) ⊆ U alpha :=
    interior_subset.trans (hC01.trans (interior_subset.trans hC1U))
  by_contra htail
  push Not at htail
  choose k hk l hl j hj z hbuffer hrest using htail
  have hrest' : ∀ n,
      let Yk := X.obj (Lphi.φ (k n))
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : MetricSpace Yk.M := (P (Lphi.φ (k n))).ms
      let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
        (seqCenterD inp.decay P Lphi (k n) (alpha.1 : Nat))
      chiK.symm (z n) ∈ Lphi.hatSourceBall inp.decay P R (k n) ∧
        eps < mapDerivNorm (j n) (Q (k n) (l n)) (B (k n)) (z n) := by
    intro n
    have hn := hrest n
    dsimp only at hn ⊢
    push Not at hn
    exact hn
  have hsource : ∀ n,
      let Yk := X.obj (Lphi.φ (k n))
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : MetricSpace Yk.M := (P (Lphi.φ (k n))).ms
      let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
        (seqCenterD inp.decay P Lphi (k n) (alpha.1 : Nat))
      chiK.symm (z n) ∈ Lphi.hatSourceBall inp.decay P R (k n) :=
    fun n ↦ (hrest' n).1
  have hbad : ∀ n,
      eps < mapDerivNorm (j n) (Q (k n) (l n)) (B (k n)) (z n) :=
    fun n ↦ (hrest' n).2
  have hzC0 : ∀ n, z n ∈ C0 alpha := by
    intro n
    exact interior_subset (hbuffer n (Metric.mem_closedBall_self heta.le))
  obtain ⟨zInf, _hzInf, ψ, hψ, hzconv⟩ :=
    hC0compact.tendsto_subseq hzC0
  let kn : Nat → Nat := fun n ↦ k (ψ n)
  let ln : Nat → Nat := fun n ↦ l (ψ n)
  let zn : Nat → E := fun n ↦ z (ψ n)
  have hkn : Tendsto kn atTop atTop :=
    (tendsto_atTop_mono hk tendsto_id).comp hψ.tendsto_atTop
  have hln : Tendsto ln atTop atTop :=
    (tendsto_atTop_mono hl tendsto_id).comp hψ.tendsto_atTop
  have hzn : Tendsto zn atTop (𝓝 zInf) := by
    change Tendsto (z ∘ ψ) atTop _
    exact hzconv
  have hbuffer' : ∀ n, Metric.closedBall (zn n) eta ⊆
      interior (C0 alpha) := fun n ↦ hbuffer (ψ n)
  have hsource' : ∀ n,
      let Yk := X.obj (Lphi.φ (kn n))
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : MetricSpace Yk.M := (P (Lphi.φ (kn n))).ms
      (NormalCoordinates.normalChartAt (I := I) Yk.metric
        (seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))).symm (zn n) ∈
          Lphi.hatSourceBall inp.decay P R (kn n) := by
    intro n
    simpa only [kn, zn, Lphi] using hsource (ψ n)
  obtain ⟨q, hq, hVopen, hVcompact, hVW, hWint, hstay⟩ :=
    hdata.source_stay inp P L hr phi hphi U C0 C1 aInf Jinf Jbarinf
      alpha hRS heta kn zn zInf hzn hbuffer' hsource'
  let V : Set E := Metric.ball zInf q
  let W : Set E := Metric.ball zInf (2 * q)
  have hstay' : ∀ᶠ n in atTop,
      let Yk := X.obj (Lphi.φ (kn n))
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : MetricSpace Yk.M := (P (Lphi.φ (kn n))).ms
      Set.MapsTo
        (NormalCoordinates.normalChartAt (I := I) Yk.metric
          (seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))).symm
        W (Lphi.hatSourceBall inp.decay P S (kn n)) := by
    simpa only [V, W, Lphi] using hstay
  have hQconv : MapCInfConvergenceOnCompacts V
      (fun n ↦ Q (kn n) (ln n)) (gInf alpha) := by
    simpa only [V, W, Q, B, A, Lphi] using
      HasStageJetConvergence.pb_convergence (I := I) inp P L hr phi hphi
        U C0 C1 aInf Jinf Jbarinf gInf
        ⟨hdata, hmetric, hjets, hbase⟩ S hSr alpha V W hVopen hVcompact
        hVW hWint kn ln hkn hln hstay'
  let K : Set E := Metric.closedBall zInf (q / 2)
  have hKcompact : IsCompact K := isCompact_closedBall zInf (q / 2)
  have hKV : K ⊆ V := by
    exact Metric.closedBall_subset_ball (by linarith)
  obtain ⟨hC1D, hgInf, hBconv, _hgEquiv⟩ := hmetric alpha
  have hKC1 : K ⊆ C1 alpha := by
    exact hKV.trans (subset_closure.trans (hVW.trans (hWint.trans
      (interior_subset.trans (hC01.trans interior_subset)))))
  have hKD : K ⊆ Metric.ball (0 : E)
      (inp.normalRadius.phaseRadius (L.rInf (alpha.1 : Nat) + 1)) :=
    hKC1.trans hC1D
  have hGconv : MapCInfConvergenceOnCompacts
      (Metric.ball (0 : E)
        (inp.normalRadius.phaseRadius (L.rInf (alpha.1 : Nat) + 1)))
      (fun n ↦ B (kn n)) (gInf alpha) := by
    simpa only [B, Lphi] using hBconv.comp_tendsto_atTop hkn
  obtain ⟨NQ, hNQ⟩ := hQconv K hKcompact hKV p (eps / 2) (by positivity)
  obtain ⟨NG, hNG⟩ := hGconv K hKcompact hKD p (eps / 2) (by positivity)
  obtain ⟨Nz, hNz⟩ := Metric.tendsto_atTop.1 hzn (q / 2) (by positivity)
  obtain ⟨Njet, hNjet⟩ := hjets S hSr 0 (eta / 2) (by positivity)
  let n := max (max NQ NG) (max Nz Njet)
  have hnQ : NQ ≤ n := (le_max_left NQ NG).trans (le_max_left _ _)
  have hnG : NG ≤ n := (le_max_right NQ NG).trans (le_max_left _ _)
  have hnZ : Nz ≤ n := (le_max_left Nz Njet).trans (le_max_right _ _)
  have hnJet : Njet ≤ n := (le_max_right Nz Njet).trans (le_max_right _ _)
  have hnψ : n ≤ ψ n := hψ.id_le n
  have hkJet : Njet ≤ kn n := by
    exact hnJet.trans (hnψ.trans (by simpa only [kn] using hk (ψ n)))
  have hlJet : Njet ≤ ln n := by
    exact hnJet.trans (hnψ.trans (by simpa only [ln] using hl (ψ n)))
  have hznK : zn n ∈ K := by
    change dist (zn n) zInf ≤ q / 2
    exact (hNz n hnZ).le
  have hQsmall : mapDerivNorm (j (ψ n)) (Q (kn n) (ln n))
      (gInf alpha) (zn n) ≤ eps / 2 :=
    hNQ n hnQ (j (ψ n)) (hj (ψ n)) (zn n) hznK
  have hGsmall : mapDerivNorm (j (ψ n)) (B (kn n))
      (gInf alpha) (zn n) ≤ eps / 2 :=
    hNG n hnG (j (ψ n)) (hj (ψ n)) (zn n) hznK
  have hznInt : zn n ∈ interior (C0 alpha) :=
    hbuffer' n (Metric.mem_closedBall_self heta.le)
  have hznC0 : zn n ∈ C0 alpha := interior_subset hznInt
  have hsrcS :
      let Yk := X.obj (Lphi.φ (kn n))
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : MetricSpace Yk.M := (P (Lphi.φ (kn n))).ms
      (NormalCoordinates.normalChartAt (I := I) Yk.metric
        (seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))).symm (zn n) ∈
          Lphi.hatSourceBall inp.decay P S (kn n) := by
    dsimp only
    let Yk := X.obj (Lphi.φ (kn n))
    let : TopologicalSpace Yk.M := Yk.topology
    let : ChartedSpace H Yk.M := Yk.charted
    let : IsManifold I ∞ Yk.M := Yk.smooth
    let : T2Space Yk.M := Yk.t2
    let : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
    let : MetricSpace Yk.M := (P (Lphi.φ (kn n))).ms
    have hsrc := hsource' n
    change dist
      ((NormalCoordinates.normalChartAt (I := I) Yk.metric
        (seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))).symm (zn n))
      Yk.basepoint ≤ R at hsrc
    change dist
      ((NormalCoordinates.normalChartAt (I := I) Yk.metric
        (seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))).symm (zn n))
      Yk.basepoint ≤ S
    exact hsrc.trans hRS.le
  have hjet := hNjet (kn n) hkJet (ln n) hlJet alpha (zn n) hznC0
    hznInt hsrcS
  have hAcd : ContDiffAt Real (∞ : WithTop ℕ∞) (A (kn n) (ln n)) (zn n) := by
    with_unfolding_all
      exact hjet.2.1
  have hAclose : dist (A (kn n) (ln n) (zn n)) (zn n) ≤ eta / 2 := by
    let Ykn := X.obj (Lphi.φ (kn n))
    let Yln := X.obj (Lphi.φ (ln n))
    let : TopologicalSpace Ykn.M := Ykn.topology
    let : ChartedSpace H Ykn.M := Ykn.charted
    let : IsManifold I ∞ Ykn.M := Ykn.smooth
    let : T2Space (TangentBundle I Ykn.M) := Ykn.t2TangentBundle
    let : TopologicalSpace Yln.M := Yln.topology
    let : ChartedSpace H Yln.M := Yln.charted
    let : IsManifold I ∞ Yln.M := Yln.smooth
    let : T2Space (TangentBundle I Yln.M) := Yln.t2TangentBundle
    let ckn := seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat)
    let cln := seqCenterD inp.decay P Lphi (ln n) (alpha.1 : Nat)
    have hhom : (c2RadiusNormalBallChart (I := I) Ykn ckn).hom (zn n) =
        (NormalCoordinates.normalChartAt (I := I) Ykn.metric ckn).symm
          (zn n) := by
      rfl
    have hinv : (c2RadiusNormalBallChart (I := I) Yln cln).inv =
        NormalCoordinates.normalChartAt (I := I) Yln.metric cln := by
      simpa only using c2_radius_normal_ball_chart_inv (I := I) Yln cln
    have hjet0 := hjet.2.2 0 le_rfl
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero, id_eq,
      MetricCompactnessAssumptions.toSeedWithDivisor, c2RadiusNormalChartFamily] at hjet0
    change ‖(c2RadiusNormalBallChart (I := I) Yln cln).inv
        (stageComparisonMap inp P Lphi r hr (kn n) (ln n)
          ((c2RadiusNormalBallChart (I := I) Ykn ckn).hom (zn n))) - zn n‖ ≤
      eta / 2 at hjet0
    rw [hinv, hhom] at hjet0
    simpa only [dist_eq_norm, A, Ykn, Yln, ckn, cln] using hjet0
  have hAzInt : A (kn n) (ln n) (zn n) ∈ interior (C0 alpha) := by
    apply hbuffer' n
    rw [Metric.mem_closedBall]
    exact hAclose.trans (by linarith)
  have hzU : zn n ∈ U alpha := hIntU hznInt
  have hAzU : A (kn n) (ln n) (zn n) ∈ U alpha := hIntU hAzInt
  have hgeomK := hdata.geom_on inp P L r hr U C0 C1 aInf Jinf Jbarinf
    (kn n) alpha
  have hgeomL := hdata.geom_on inp P L r hr U C0 C1 aInf Jinf Jbarinf
    (ln n) alpha
  have hBksm : ContDiffOn Real (∞ : WithTop ℕ∞) (B (kn n)) (U alpha) := by
    simpa only [B, Lphi] using
      (normal_coord_metric_cont_diff_on_exp_ball (I := I)
        (X.obj (Lphi.φ (kn n)))
        (seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))).mono hgeomK.2.1
  have hBlsm : ContDiffOn Real (∞ : WithTop ℕ∞) (B (ln n)) (U alpha) := by
    simpa only [B, Lphi] using
      (normal_coord_metric_cont_diff_on_exp_ball (I := I)
        (X.obj (Lphi.φ (ln n)))
        (seqCenterD inp.decay P Lphi (ln n) (alpha.1 : Nat))).mono hgeomL.2.1
  have hGcd : ContDiffAt Real (∞ : WithTop ℕ∞) (B (kn n)) (zn n) :=
    hBksm.contDiffAt (hUopen.mem_nhds hzU)
  have hgInfCd : ContDiffAt Real (∞ : WithTop ℕ∞) (gInf alpha) (zn n) := by
    apply hgInf.contDiffAt (Metric.isOpen_ball.mem_nhds (hC1D
      (interior_subset (hC01 hznC0))))
  have hBAcd : ContDiffAt Real (∞ : WithTop ℕ∞)
      (fun w ↦ B (ln n) (A (kn n) (ln n) w)) (zn n) :=
    (hBlsm.contDiffAt (hUopen.mem_nhds hAzU)).comp (zn n) hAcd
  have hDAcd : ContDiffAt Real (∞ : WithTop ℕ∞)
      (fun w ↦ fderiv Real (A (kn n) (ln n)) w) (zn n) :=
    hAcd.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)
  have hQcd : ContDiffAt Real (∞ : WithTop ℕ∞)
      (Q (kn n) (ln n)) (zn n) := by
    have hpair := hBAcd.prodMk hDAcd
    have hpull := (_root_.DifferentialGeometry.CheegerGromovCompactness.pullbackForm.contDiff
      (E := E) (F := E)).contDiffAt.comp (zn n) hpair
    change ContDiffAt Real (∞ : WithTop ℕ∞)
      (pullbackForm ∘ fun x =>
        (B (ln n) (A (kn n) (ln n) x),
          fderiv Real (A (kn n) (ln n)) x)) (zn n)
    exact hpull
  have hle : mapDerivNorm (j (ψ n)) (Q (kn n) (ln n))
      (B (kn n)) (zn n) ≤ eps := by
    calc
      mapDerivNorm (j (ψ n)) (Q (kn n) (ln n))
          (B (kn n)) (zn n) ≤
          mapDerivNorm (j (ψ n)) (Q (kn n) (ln n))
              (gInf alpha) (zn n) +
            mapDerivNorm (j (ψ n)) (B (kn n))
              (gInf alpha) (zn n) :=
        mapDerivNorm_tri (j (ψ n)) hQcd hgInfCd hGcd
      _ ≤ eps / 2 + eps / 2 := add_le_add hQsmall hGsmall
      _ = eps := by ring
  have hbad' := hbad (ψ n)
  simpa only [kn, ln, zn] using (not_lt_of_ge hle hbad')

theorem HasStageJetConvergence.pb_local_tail
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (gInf : LiveSlot L inp.pack r →
      E → (E →L[Real] E →L[Real] Real))
    (hstage : HasStageJetConvergence (I := I) inp P L hr phi hphi
      U C0 C1 aInf Jinf Jbarinf gInf)
    {R S : Real} (hRS : R < S) (hSr : S < r)
    (p : Nat) (eps : Real) (heps : 0 < eps) :
    let Lphi := L.subseq hphi
    let A : LiveSlot L inp.pack r → Nat → Nat → E → E :=
      fun alpha k l z ↦
        let Yk := X.obj (Lphi.φ k)
        let Yl := X.obj (Lphi.φ l)
        letI : TopologicalSpace Yk.M := Yk.topology
        letI : ChartedSpace H Yk.M := Yk.charted
        letI : IsManifold I ∞ Yk.M := Yk.smooth
        letI : T2Space Yk.M := Yk.t2
        letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
        letI : TopologicalSpace Yl.M := Yl.topology
        letI : ChartedSpace H Yl.M := Yl.charted
        letI : IsManifold I ∞ Yl.M := Yl.smooth
        letI : T2Space Yl.M := Yl.t2
        letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
        let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
          (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
        let chiL := NormalCoordinates.normalChartAt (I := I) Yl.metric
          (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
        chiL (stageComparisonMap inp P Lphi r hr k l (chiK.symm z))
    let B : LiveSlot L inp.pack r → Nat →
        E → (E →L[Real] E →L[Real] Real) := fun alpha l ↦
      normalCoordMetric (I := I) (X.obj (Lphi.φ l))
        (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
    let Q : LiveSlot L inp.pack r → Nat → Nat →
        E → (E →L[Real] E →L[Real] Real) := fun alpha k l z ↦
      _root_.DifferentialGeometry.CheegerGromovCompactness.pullbackForm
        (B alpha l (A alpha k l z), fderiv Real (A alpha k l) z)
    ∃ eta : LiveSlot L inp.pack r → Real,
      (∀ alpha, 0 < eta alpha) ∧
      ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N,
        let Yk := X.obj (Lphi.φ k)
        letI : TopologicalSpace Yk.M := Yk.topology
        letI : ChartedSpace H Yk.M := Yk.charted
        letI : IsManifold I ∞ Yk.M := Yk.smooth
        letI : T2Space Yk.M := Yk.t2
        letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
        letI : MetricSpace Yk.M := (P (Lphi.φ k)).ms
        ∀ y ∈ Lphi.hatSourceBall inp.decay P R k,
          ∃ (alpha : LiveSlot L inp.pack r) (z : E),
            (NormalCoordinates.normalChartAt (I := I) Yk.metric
              (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))).symm z = y ∧
            Metric.closedBall z (eta alpha) ⊆ interior (C0 alpha) ∧
            ∀ j ≤ p,
              mapDerivNorm j (Q alpha k l) (B alpha k) z ≤ eps := by
  classical
  dsimp only
  let Lphi := L.subseq hphi
  let A : LiveSlot L inp.pack r → Nat → Nat → E → E :=
    fun alpha k l z ↦
      let Yk := X.obj (Lphi.φ k)
      let Yl := X.obj (Lphi.φ l)
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : TopologicalSpace Yl.M := Yl.topology
      letI : ChartedSpace H Yl.M := Yl.charted
      letI : IsManifold I ∞ Yl.M := Yl.smooth
      letI : T2Space Yl.M := Yl.t2
      letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
      let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
        (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
      let chiL := NormalCoordinates.normalChartAt (I := I) Yl.metric
        (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
      chiL (stageComparisonMap inp P Lphi r hr k l (chiK.symm z))
  let B : LiveSlot L inp.pack r → Nat →
      E → (E →L[Real] E →L[Real] Real) := fun alpha l ↦
    normalCoordMetric (I := I) (X.obj (Lphi.φ l))
      (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
  let Q : LiveSlot L inp.pack r → Nat → Nat →
      E → (E →L[Real] E →L[Real] Real) := fun alpha k l z ↦
    _root_.DifferentialGeometry.CheegerGromovCompactness.pullbackForm
      (B alpha l (A alpha k l z), fderiv Real (A alpha k l) z)
  change ∃ eta : LiveSlot L inp.pack r → Real,
    (∀ alpha, 0 < eta alpha) ∧
    ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N,
      let Yk := X.obj (Lphi.φ k)
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : MetricSpace Yk.M := (P (Lphi.φ k)).ms
      ∀ y ∈ Lphi.hatSourceBall inp.decay P R k,
        ∃ (alpha : LiveSlot L inp.pack r) (z : E),
          (NormalCoordinates.normalChartAt (I := I) Yk.metric
            (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))).symm z = y ∧
          Metric.closedBall z (eta alpha) ⊆ interior (C0 alpha) ∧
          ∀ j ≤ p, mapDerivNorm j (Q alpha k l) (B alpha k) z ≤ eps
  obtain ⟨eta, heta, hcover⟩ :=
    hstage.1.buffer_cover inp P L r hr U C0 C1 aInf Jinf Jbarinf
  have hlocal : ∀ alpha : LiveSlot L inp.pack r,
      ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N, ∀ j ≤ p, ∀ z : E,
        Metric.closedBall z (eta alpha) ⊆ interior (C0 alpha) →
        let Yk := X.obj (Lphi.φ k)
        letI : TopologicalSpace Yk.M := Yk.topology
        letI : ChartedSpace H Yk.M := Yk.charted
        letI : IsManifold I ∞ Yk.M := Yk.smooth
        letI : T2Space Yk.M := Yk.t2
        letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
        letI : MetricSpace Yk.M := (P (Lphi.φ k)).ms
        let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
          (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
        chiK.symm z ∈ Lphi.hatSourceBall inp.decay P R k →
          mapDerivNorm j (Q alpha k l) (B alpha k) z ≤ eps := by
    intro alpha
    simpa only [Q, B, A, Lphi] using
      hstage.pb_buf_tail inp P L hr phi hphi U C0 C1 aInf Jinf Jbarinf
        gInf alpha hRS hSr (heta alpha) p eps heps
  choose Nalpha hNalpha using hlocal
  let := Fintype.ofFinite (LiveSlot L inp.pack r)
  refine ⟨eta, heta, Finset.univ.sup Nalpha, ?_⟩
  intro k hk l hl
  dsimp only
  let Yk := X.obj (Lphi.φ k)
  let : TopologicalSpace Yk.M := Yk.topology
  let : ChartedSpace H Yk.M := Yk.charted
  let : IsManifold I ∞ Yk.M := Yk.smooth
  let : T2Space Yk.M := Yk.t2
  let : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
  let : MetricSpace Yk.M := (P (Lphi.φ k)).ms
  intro y hy
  have hyBig : y ∈ Lphi.hatSourceBall inp.decay P r k :=
    cball_subset_of_le (hRS.trans hSr).le hy
  obtain ⟨alpha, z, hzy, hzbuffer⟩ := hcover k y hyBig
  let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
    (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
  have hzy' : chiK.symm z = y := by
    with_unfolding_all
      exact hzy
  have hzSource : chiK.symm z ∈ Lphi.hatSourceBall inp.decay P R k := by
    simpa only [hzy'] using hy
  have hAlpha : Nalpha alpha ≤ Finset.univ.sup Nalpha :=
    Finset.le_sup (f := Nalpha) (Finset.mem_univ alpha)
  have hkAlpha : Nalpha alpha ≤ k := hAlpha.trans hk
  have hlAlpha : Nalpha alpha ≤ l := hAlpha.trans hl
  refine ⟨alpha, z, hzy', hzbuffer, ?_⟩
  intro j hj
  simpa only [chiK, Yk, Lphi] using
    hNalpha alpha k hkAlpha l hlAlpha j hj z hzbuffer hzSource

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/LocalPullbackBounds/StageJet.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/InverseChartConvergence/StageJet.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Set Filter Topology Bundle Manifold
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem exists_inv_seq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    [FiniteDimensional Real E]
    {A G : Nat → E → E} {Q W K : Set E}
    (hQ : IsOpen Q) (hW : IsOpen W) (hK : IsCompact K)
    (hKQ : K ⊆ Q) (hQW : closure Q ⊆ W)
    (hconv : MapCInfConvergenceOnCompacts Q A id)
    (hgood : ∀ᶠ n in atTop,
      IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E)
          (∞ : WithTop ℕ∞) (A n) W ∧
        Set.InjOn (A n) W ∧ LeftInvOn (G n) (A n) W) :
    ∃ V : Set E,
      IsOpen V ∧ IsCompact (closure V) ∧ K ⊆ V ∧
        MapCInfConvergenceOnCompacts V G id ∧
        ∀ᶠ n in atTop, ContDiffOn Real (∞ : WithTop ℕ∞) (G n) V := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp hgood
  have hex : ∀ n, N ≤ n →
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E)
          E E (∞ : WithTop ℕ∞),
        Φ.source = W ∧ Φ.target = A n '' W ∧
          Set.EqOn Φ (A n) W := by
    intro n hn
    exact exists_partial_diffeomorph_of_is_local_diffeomorph_on_inj_on (hN n hn).1 hW (hN n hn).2.1
  let Φ : (n : Nat) → N ≤ n →
      PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E)
        E E (∞ : WithTop ℕ∞) := fun n hn ↦ Classical.choose (hex n hn)
  let e : Nat → OpenPartialHomeomorph E E := fun n ↦
    if hn : N ≤ n then (Φ n hn).toOpenPartialHomeomorph
    else OpenPartialHomeomorph.refl E
  let eInf : OpenPartialHomeomorph E E := OpenPartialHomeomorph.refl E
  have heq : ∀ n, N ≤ n → Set.EqOn (e n) (A n) W := by
    intro n hn
    rw [show e n = (Φ n hn).toOpenPartialHomeomorph by simp [e, hn]]
    rw [← OpenPartialHomeomorph.coe_toPartialEquiv]
    exact (Classical.choose_spec (hex n hn)).2.2
  have hsource : ∀ n, closure Q ⊆ (e n).source := by
    intro n
    by_cases hn : N ≤ n
    · have hsrc : (Φ n hn).source = W :=
        (Classical.choose_spec (hex n hn)).1
      simp only [e, dite_eq_left hn]
      change closure Q ⊆ (Φ n hn).source
      rw [hsrc]
      exact hQW
    · simp only [e, dite_eq_right hn, OpenPartialHomeomorph.refl_source,
        subset_univ]
  have hstage_cd : ∀ n, ContDiffOn Real (∞ : WithTop ℕ∞) (e n : E → E) Q := by
    intro n
    by_cases hn : N ≤ n
    · have hcd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E)
          (∞ : WithTop ℕ∞) (Φ n hn : E → E) W := by
        have hsrc : (Φ n hn).source = W :=
          (Classical.choose_spec (hex n hn)).1
        rw [← hsrc]
        exact (Φ n hn).contMDiffOn_toFun
      have hcd' : ContDiffOn Real (∞ : WithTop ℕ∞)
          (Φ n hn : E → E) W := by
        simpa only [contMDiffOn_iff_contDiffOn] using hcd
      rw [show e n = (Φ n hn).toOpenPartialHomeomorph by simp [e, hn]]
      rw [← OpenPartialHomeomorph.coe_toPartialEquiv]
      exact hcd'.mono (subset_closure.trans hQW)
    · simpa only [e, dite_eq_right hn, OpenPartialHomeomorph.refl_apply,
        id_eq] using
        (contDiff_id : ContDiff Real (∞ : WithTop ℕ∞) (id : E → E)).contDiffOn
  have he_convergence : MapCInfConvergenceOnCompacts Q (fun n ↦ (e n : E → E)) id := by
    apply hconv.congr_eventually hQ
    · filter_upwards [eventually_atTop.2 ⟨N, fun n hn ↦ hn⟩] with n hn
      intro z hz
      exact heq n hn (subset_closure.trans hQW hz)
    · exact Set.eqOn_refl id Q
  have heInf_cd : ContDiffOn Real (∞ : WithTop ℕ∞)
      (eInf : E → E) Q := by
    simpa only [eInf, OpenPartialHomeomorph.refl_apply, id_eq] using
      (contDiff_id : ContDiff Real (∞ : WithTop ℕ∞) (id : E → E)).contDiffOn
  have heInf_symm_cd : ContDiffOn Real (∞ : WithTop ℕ∞)
      (eInf.symm : E → E) eInf.target := by
    simpa only [eInf, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, id_eq] using
      (contDiff_id : ContDiff Real (∞ : WithTop ℕ∞) (id : E → E)).contDiffOn
  have hKt : K ⊆ eInf.target := by
    simp only [eInf, OpenPartialHomeomorph.refl_target, subset_univ]
  have hKpre : eInf.symm '' K ⊆ Q := by
    rintro _ ⟨x, hx, rfl⟩
    exact hKQ hx
  have hsymm :=
    OpenPartialHomeomorph.exists_symm_cInf
      (X := E) (e := e) (eInf := eInf) (Q := Q) (K := K)
      hQ hK he_convergence (Filter.Eventually.of_forall hsource) hstage_cd
      heInf_cd heInf_symm_cd hKt hKpre
  obtain ⟨V, hV, hVcompact, hKV, _hVtarget, _hVpre, hstage, hinv⟩ := hsymm
  have heq_inv : ∀ᶠ n in atTop,
      Set.EqOn (G n) (e n).symm V := by
    filter_upwards [eventually_atTop.2 ⟨N, fun n hn ↦ hn⟩, hstage] with n hn hstageN
    intro w hw
    have hwTarget : w ∈ (e n).target := hstageN.1 (subset_closure hw)
    have hpreQ : (e n).symm w ∈ Q := hstageN.2 (subset_closure hw)
    have hpreW : (e n).symm w ∈ W := hQW (subset_closure hpreQ)
    have hew : e n ((e n).symm w) = w := (e n).right_inv hwTarget
    have hAw : A n ((e n).symm w) = w := by
      exact (heq n hn hpreW).symm.trans hew
    calc
      G n w = G n (A n ((e n).symm w)) := congrArg (G n) hAw.symm
      _ = (e n).symm w := (hN n hn).2.2 hpreW
  have hGconv : MapCInfConvergenceOnCompacts V G id := by
    apply hinv.congr_eventually hV
    · exact heq_inv
    · exact Set.eqOn_refl id V
  have hGcd : ∀ᶠ n in atTop,
      ContDiffOn Real (∞ : WithTop ℕ∞) (G n) V := by
    filter_upwards [eventually_atTop.2 ⟨N, fun n hn ↦ hn⟩,
      hstage, heq_inv] with n hn hstageN heqN
    have hsymm : ContDiffOn Real (∞ : WithTop ℕ∞)
        ((e n).symm : E → E) V := by
      have hraw : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E)
          (∞ : WithTop ℕ∞) ((Φ n hn).symm : E → E)
          (Φ n hn).target :=
        (Φ n hn).symm.contMDiffOn_toFun
      have hraw' : ContDiffOn Real (∞ : WithTop ℕ∞)
          ((Φ n hn).symm : E → E) (Φ n hn).target := by
        simpa only [contMDiffOn_iff_contDiffOn] using hraw
      have hsub : V ⊆ (Φ n hn).target := by
        intro w hw
        have hw' : w ∈ (e n).target := hstageN.1 (subset_closure hw)
        rw [show e n = (Φ n hn).toOpenPartialHomeomorph by simp [e, hn]] at hw'
        exact hw'
      rw [show e n = (Φ n hn).toOpenPartialHomeomorph by simp [e, hn]]
      rw [← OpenPartialHomeomorph.coe_toPartialEquiv_symm]
      exact hraw'.mono hsub
    exact hsymm.congr fun _w hw ↦ heqN hw
  exact ⟨V, hV, hVcompact, hKV, hGconv, hGcd⟩

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}

theorem HasStageJetConvergence.inv_chart_convergence
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (hcomplete : ∀ j, MetricComplete (I := I) (X.obj j))
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (gInf : LiveSlot L inp.pack r →
      E → (E →L[Real] E →L[Real] Real))
    (hstage : HasStageJetConvergence (I := I) inp P L hr phi hphi
      U C0 C1 aInf Jinf Jbarinf gInf)
    (S T Vrad : Real) (hST : S < T)
    (hroom : T + (4 + 8 * Real.sqrt 2) * inp.decay.lambda inp.D 0 < Vrad)
    (hVr : Vrad < r)
    (alpha : LiveSlot L inp.pack r)
    (Q W K : Set E) (hQ : IsOpen Q) (hW : IsOpen W)
    (hK : IsCompact K) (hKQ : K ⊆ Q) (hQW : closure Q ⊆ W)
    (hWint : W ⊆ interior (C0 alpha))
    (kn ln : Nat → Nat)
    (hkn : Tendsto kn atTop atTop) (hln : Tendsto ln atTop atTop)
    (hsource : ∀ᶠ n in atTop,
      let Lphi := L.subseq hphi
      let Yk := X.obj (Lphi.φ (kn n))
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : MetricSpace Yk.M := (P (Lphi.φ (kn n))).ms
      Set.MapsTo
        (NormalCoordinates.normalChartAt (I := I) Yk.metric
          (seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))).symm
        W (Lphi.hatSourceBall inp.decay P S (kn n))) :
    let Lphi := L.subseq hphi
    let G : Nat → E → E := fun n w ↦
      let Yk := X.obj (Lphi.φ (kn n))
      let Yl := X.obj (Lphi.φ (ln n))
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : MetricSpace Yk.M := (P (Lphi.φ (kn n))).ms
      letI : Nonempty Yk.M := ⟨Yk.basepoint⟩
      letI : TopologicalSpace Yl.M := Yl.topology
      letI : ChartedSpace H Yl.M := Yl.charted
      letI : IsManifold I ∞ Yl.M := Yl.smooth
      letI : T2Space Yl.M := Yl.t2
      letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
      let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
        (seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))
      let chiL := NormalCoordinates.normalChartAt (I := I) Yl.metric
        (seqCenterD inp.decay P Lphi (ln n) (alpha.1 : Nat))
      let F :
          (X.obj (Lphi.φ (kn n))).M → (X.obj (Lphi.φ (ln n))).M :=
        stageComparisonMap (I := I) (X := X) (inp := inp) (P := P)
          (L := Lphi) (s := r) (hs := hr) (kn n) (ln n)
      chiK (Function.invFunOn F (Metric.ball Yk.basepoint T) (chiL.symm w))
    ∃ Vout : Set E,
      IsOpen Vout ∧ IsCompact (closure Vout) ∧ K ⊆ Vout ∧
        MapCInfConvergenceOnCompacts Vout G id ∧
        ∀ᶠ n in atTop,
          ContDiffOn Real (∞ : WithTop ℕ∞) (G n) Vout := by
  classical
  dsimp only
  let Lphi := L.subseq hphi
  let A : Nat → E → E := fun n z ↦
    let Yk := X.obj (Lphi.φ (kn n))
    let Yl := X.obj (Lphi.φ (ln n))
    letI : TopologicalSpace Yk.M := Yk.topology
    letI : ChartedSpace H Yk.M := Yk.charted
    letI : IsManifold I ∞ Yk.M := Yk.smooth
    letI : T2Space Yk.M := Yk.t2
    letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
    letI : TopologicalSpace Yl.M := Yl.topology
    letI : ChartedSpace H Yl.M := Yl.charted
    letI : IsManifold I ∞ Yl.M := Yl.smooth
    letI : T2Space Yl.M := Yl.t2
    letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
    let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
      (seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))
    let chiL := NormalCoordinates.normalChartAt (I := I) Yl.metric
      (seqCenterD inp.decay P Lphi (ln n) (alpha.1 : Nat))
    chiL (stageComparisonMap (I := I) (X := X) inp P Lphi r hr
      (kn n) (ln n)
      (chiK.symm z))
  let G : Nat → E → E := fun n w ↦
    let Yk := X.obj (Lphi.φ (kn n))
    let Yl := X.obj (Lphi.φ (ln n))
    letI : TopologicalSpace Yk.M := Yk.topology
    letI : ChartedSpace H Yk.M := Yk.charted
    letI : IsManifold I ∞ Yk.M := Yk.smooth
    letI : T2Space Yk.M := Yk.t2
    letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
    letI : MetricSpace Yk.M := (P (Lphi.φ (kn n))).ms
    letI : Nonempty Yk.M := ⟨Yk.basepoint⟩
    letI : TopologicalSpace Yl.M := Yl.topology
    letI : ChartedSpace H Yl.M := Yl.charted
    letI : IsManifold I ∞ Yl.M := Yl.smooth
    letI : T2Space Yl.M := Yl.t2
    letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
    let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
      (seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))
    let chiL := NormalCoordinates.normalChartAt (I := I) Yl.metric
      (seqCenterD inp.decay P Lphi (ln n) (alpha.1 : Nat))
    let F : Yk.M → Yl.M :=
      stageComparisonMap (I := I) (X := X) inp P Lphi r hr
        (kn n) (ln n)
    chiK (Function.invFunOn F (Metric.ball Yk.basepoint T) (chiL.symm w))
  change ∃ Vout : Set E,
    IsOpen Vout ∧ IsCompact (closure Vout) ∧ K ⊆ Vout ∧
      MapCInfConvergenceOnCompacts Vout G id ∧
      ∀ᶠ n in atTop,
        ContDiffOn Real (∞ : WithTop ℕ∞) (G n) Vout
  rcases hstage with ⟨hdata, hmetric, hjets, hbase⟩
  have hgap : 0 ≤
      (4 + 8 * Real.sqrt 2) * inp.decay.lambda inp.D 0 :=
    mul_nonneg (by positivity) (inp.decay.lambda_pos inp.divisor_pos 0).le
  have hTr : T < r := by linarith
  have hSr : S < r := hST.trans hTr
  have hQint : Q ⊆ interior (C0 alpha) :=
    subset_closure.trans (hQW.trans hWint)
  have hsourceQ : ∀ᶠ n in atTop,
      let Yk := X.obj (Lphi.φ (kn n))
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      Set.MapsTo
        (NormalCoordinates.normalChartAt (I := I) Yk.metric
          (seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))).symm
        Q (Lphi.hatSourceBall inp.decay P S (kn n)) := by
    filter_upwards [hsource] with n hn
    simpa only [Lphi] using
      hn.mono_left (subset_closure.trans hQW)
  have hAconv : MapCInfConvergenceOnCompacts Q A id := by
    simpa only [A, Lphi] using
      HasStageJetConvergence.chart_convergence
        (E := E) (H := H) (I := I) (X := X)
        (inp := inp) (P := P) (L := L) (r := r) (hr := hr)
        (phi := phi) (hphi := hphi)
        (U := U) (C0 := C0) (C1 := C1)
        (aInf := aInf) (Jinf := Jinf) (Jbarinf := Jbarinf)
        (gInf := gInf) (hstage := ⟨hdata, hmetric, hjets, hbase⟩)
        (R := S) (hRr := hSr) (alpha := alpha)
        (V := Q) (hVint := hQint)
        (kn := kn) (ln := ln) (hkn := hkn) (hln := hln)
        (hsource := hsourceQ)
  obtain ⟨Njet, hNjet⟩ := hjets S hSr 1 (1 / 2 : Real) (by norm_num)
  obtain ⟨Ninj, hNinj⟩ :=
    HasStageJetConvergence.inj_tail
      (E := E) (H := H) (I := I) (X := X)
      (inp := inp) (P := P) (L := L) (s := r) (hs := hr)
      (phi := phi) (hphi := hphi) (hcomplete := hcomplete)
      (hconn := hconn) (U := U) (C0 := C0) (C1 := C1)
      (aInf := aInf) (Jinf := Jinf) (Jbarinf := Jbarinf)
      (gInf := gInf) (hstage := ⟨hdata, hmetric, hjets, hbase⟩)
      (R0 := T) (R1 := Vrad) (hroom := hroom) (hR1s := hVr)
  obtain ⟨_hUopen, _hC0compact, _hC1compact, hC01, hC1U⟩ :=
    hdata.core_on inp P L r hr U C0 C1 aInf Jinf Jbarinf alpha
  have hIntU : interior (C0 alpha) ⊆ U alpha :=
    interior_subset.trans (hC01.trans (interior_subset.trans hC1U))
  have hgood : ∀ᶠ n in atTop,
      IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E)
          (∞ : WithTop ℕ∞) (A n) W ∧
        Set.InjOn (A n) W ∧ LeftInvOn (G n) (A n) W := by
    filter_upwards [hkn.eventually_ge_atTop (max Njet Ninj),
      hln.eventually_ge_atTop (max Njet Ninj), hsource] with n hnk hnl hsrc
    have hnkJet : Njet ≤ kn n := (le_max_left _ _).trans hnk
    have hnlJet : Njet ≤ ln n := (le_max_left _ _).trans hnl
    have hnkInj : Ninj ≤ kn n := (le_max_right _ _).trans hnk
    have hnlInj : Ninj ≤ ln n := (le_max_right _ _).trans hnl
    let Yk := X.obj (Lphi.φ (kn n))
    let Yl := X.obj (Lphi.φ (ln n))
    let : TopologicalSpace Yk.M := Yk.topology
    let : ChartedSpace H Yk.M := Yk.charted
    let : IsManifold I ∞ Yk.M := Yk.smooth
    let : T2Space Yk.M := Yk.t2
    let : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
    let : TopologicalSpace Yl.M := Yl.topology
    let : ChartedSpace H Yl.M := Yl.charted
    let : IsManifold I ∞ Yl.M := Yl.smooth
    let : T2Space Yl.M := Yl.t2
    let : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
    let : MetricSpace Yk.M := (P (Lphi.φ (kn n))).ms
    let : MetricSpace Yl.M := (P (Lphi.φ (ln n))).ms
    let : Nonempty Yk.M := ⟨Yk.basepoint⟩
    let F : Yk.M → Yl.M :=
      stageComparisonMap (I := I) (X := X) inp P Lphi r hr
        (kn n) (ln n)
    let ck := seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat)
    let cl := seqCenterD inp.decay P Lphi (ln n) (alpha.1 : Nat)
    let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric ck
    let chiL := NormalCoordinates.normalChartAt (I := I) Yl.metric cl
    have hjet (z : E) (hz : z ∈ W) :
        F (chiK.symm z) ∈ (normalExpPD (I := I) Yl cl).target ∧
          ContDiffAt Real ∞ (A n) z ∧
          ∀ j ≤ 1, mapDerivNorm j (A n) id z ≤ (1 / 2 : Real) := by
      have hzInt : z ∈ interior (C0 alpha) := hWint hz
      have hzSource := hsrc hz
      with_unfolding_all
        exact hNjet (kn n) hnkJet (ln n) hnlJet alpha z
          (interior_subset hzInt) hzInt hzSource
    have hAcd : ContDiffOn Real ∞ (A n) W := fun z hz ↦
      (hjet z hz).2.1.contDiffWithinAt
    have hAinv : ∀ z ∈ W,
        (fderiv Real (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E)
          z (A n)) (extChartAt 𝓘(ℝ, E) z z)).IsInvertible := by
      intro z hz
      have hdiff : DifferentiableAt Real (A n) z :=
        (hjet z hz).2.1.differentiableAt (by simp)
      have hraw : mapDerivNorm 1 (A n) id z ≤ (1 / 2 : Real) :=
        (hjet z hz).2.2 1 le_rfl
      have hneu := neumannOfDerivNorm hdiff hraw
      apply Coordinates.isInvertible_of_norm_id_sub_lt
      simpa only [writtenInExtChartAt_model_space, ext_chart_model_space_apply] using
        hneu.trans_lt (by norm_num)
    have hAloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
        (A n) W := by
      apply Coordinates.contMDiffOn_isLocalDiffeomorphOn_infty hW
      · simpa only [contMDiffOn_iff_contDiffOn] using hAcd
      · exact hAinv
    have hFInj := hNinj (kn n) hnkInj (ln n) hnlInj
    have hgeomK := hdata.geom_on inp P L r hr U C0 C1 aInf Jinf Jbarinf
      (kn n) alpha
    have hUtgt : U alpha ⊆ chiK.target := by
      intro z hz
      have hzBall := hgeomK.2.1 hz
      rw [Metric.mem_ball, dist_zero_right] at hzBall
      change z ∈ (NormalCoordinates.expMapDiffeo
        (I := I) Yk.metric ck).source
      apply mem_expMapDiffeo_source_of_norm_lt_radius (I := I) Yk.metric ck
      exact hzBall
    have hsmallTarget : ∀ q : Yl.M,
        q ∈ (normalExpPD (I := I) Yl cl).target → q ∈ chiL.source := by
      intro q hq
      rcases hq with ⟨v, hv, rfl⟩
      rw [NormalCoordinates.normalChartAt_source_eq]
      apply (NormalCoordinates.expMapDiffeo (I := I) Yl.metric cl).map_source
      apply mem_expMapDiffeo_source_of_norm_lt_radius (I := I) Yl.metric cl
      change v ∈ Metric.ball (0 : E) (expMapC2Radius (I := I) Yl.metric cl) at hv
      simpa only [Metric.mem_ball, dist_zero_right] using hv
    have hAinj : Set.InjOn (A n) W := by
      intro z hz w hw hzw
      have hzU : z ∈ U alpha := hIntU (hWint hz)
      have hwU : w ∈ U alpha := hIntU (hWint hw)
      have hzT : chiK.symm z ∈ Lphi.hatSourceBall inp.decay P T (kn n) :=
        cball_subset_of_le hST.le (hsrc hz)
      have hwT : chiK.symm w ∈ Lphi.hatSourceBall inp.decay P T (kn n) :=
        cball_subset_of_le hST.le (hsrc hw)
      have hFzSource : F (chiK.symm z) ∈ chiL.source := by
        exact hsmallTarget _ (hjet z hz).1
      have hFwSource : F (chiK.symm w) ∈ chiL.source := by
        exact hsmallTarget _ (hjet w hw).1
      have hFzw : F (chiK.symm z) = F (chiK.symm w) := by
        apply chiL.toPartialEquiv.injOn hFzSource hFwSource
        simpa only [A, F, chiK, chiL, ck, cl, Yk, Yl, Lphi] using hzw
      have hxy : chiK.symm z = chiK.symm w := by
        exact hFInj hzT hwT hFzw
      calc
        z = chiK (chiK.symm z) := (chiK.right_inv (hUtgt hzU)).symm
        _ = chiK (chiK.symm w) := congrArg chiK hxy
        _ = w := chiK.right_inv (hUtgt hwU)
    have hleft : LeftInvOn (G n) (A n) W := by
      intro z hz
      have hzU : z ∈ U alpha := hIntU (hWint hz)
      have hzClosed : chiK.symm z ∈
          Lphi.hatSourceBall inp.decay P S (kn n) := hsrc hz
      have hzBall : chiK.symm z ∈ Metric.ball Yk.basepoint T := by
        rw [Metric.mem_ball]
        have hzLe : dist (chiK.symm z) Yk.basepoint ≤ S := by
          change dist (chiK.symm z) Yk.basepoint ≤ S at hzClosed
          exact hzClosed
        exact hzLe.trans_lt hST
      have hFzSource : F (chiK.symm z) ∈ chiL.source := by
        exact hsmallTarget _ (hjet z hz).1
      have hdecode : chiL.symm (A n z) = F (chiK.symm z) := by
        with_unfolding_all
          exact chiL.left_inv hFzSource
      have hFInjBall : Set.InjOn F (Metric.ball Yk.basepoint T) := by
        exact hFInj.mono Metric.ball_subset_closedBall
      have hinv : Function.invFunOn F (Metric.ball Yk.basepoint T)
          (chiL.symm (A n z)) = chiK.symm z := by
        rw [hdecode]
        exact hFInjBall.leftInvOn_invFunOn hzBall
      change chiK (Function.invFunOn F (Metric.ball Yk.basepoint T)
        (chiL.symm (A n z))) = z
      rw [hinv]
      exact chiK.right_inv (hUtgt hzU)
    exact ⟨hAloc, hAinj, hleft⟩
  exact exists_inv_seq hQ hW hK hKQ hQW hAconv hgood

theorem HasStageJetConvergence.inv_chart_tail
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (hcomplete : ∀ j, MetricComplete (I := I) (X.obj j))
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (gInf : LiveSlot L inp.pack r →
      E → (E →L[Real] E →L[Real] Real))
    (hstage : HasStageJetConvergence (I := I) inp P L hr phi hphi
      U C0 C1 aInf Jinf Jbarinf gInf)
    (S T Vrad : Real) (hST : S < T)
    (hroom : T + (4 + 8 * Real.sqrt 2) * inp.decay.lambda inp.D 0 < Vrad)
    (hVr : Vrad < r)
    (alpha : LiveSlot L inp.pack r)
    (Q W K : Set E) (hQ : IsOpen Q) (hW : IsOpen W)
    (hK : IsCompact K) (hKQ : K ⊆ Q) (hQW : closure Q ⊆ W)
    (hWint : W ⊆ interior (C0 alpha))
    (hsource : ∃ Nsrc : Nat, ∀ k ≥ Nsrc,
      let Lphi := L.subseq hphi
      let Yk := X.obj (Lphi.φ k)
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : MetricSpace Yk.M := (P (Lphi.φ k)).ms
      Set.MapsTo
        (NormalCoordinates.normalChartAt (I := I) Yk.metric
          (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))).symm
        W (Lphi.hatSourceBall inp.decay P S k))
    (p : Nat) (eps : Real) (heps : 0 < eps) :
    let Lphi := L.subseq hphi
    let G : Nat → Nat → E → E := fun k l w ↦
      let Yk := X.obj (Lphi.φ k)
      let Yl := X.obj (Lphi.φ l)
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : MetricSpace Yk.M := (P (Lphi.φ k)).ms
      letI : Nonempty Yk.M := ⟨Yk.basepoint⟩
      letI : TopologicalSpace Yl.M := Yl.topology
      letI : ChartedSpace H Yl.M := Yl.charted
      letI : IsManifold I ∞ Yl.M := Yl.smooth
      letI : T2Space Yl.M := Yl.t2
      letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
      let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
        (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
      let chiL := NormalCoordinates.normalChartAt (I := I) Yl.metric
        (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
      let F : (X.obj (Lphi.φ k)).M → (X.obj (Lphi.φ l)).M :=
        stageComparisonMap (I := I) (X := X) (inp := inp) (P := P)
          (L := Lphi) (s := r) (hs := hr) k l
      chiK (Function.invFunOn F (Metric.ball Yk.basepoint T) (chiL.symm w))
    ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N, ∀ j ≤ p, ∀ w ∈ K,
      mapDerivNorm j (G k l) id w ≤ eps := by
  classical
  dsimp only
  let Lphi := L.subseq hphi
  let G : Nat → Nat → E → E := fun k l w ↦
    let Yk := X.obj (Lphi.φ k)
    let Yl := X.obj (Lphi.φ l)
    letI : TopologicalSpace Yk.M := Yk.topology
    letI : ChartedSpace H Yk.M := Yk.charted
    letI : IsManifold I ∞ Yk.M := Yk.smooth
    letI : T2Space Yk.M := Yk.t2
    letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
    letI : MetricSpace Yk.M := (P (Lphi.φ k)).ms
    letI : Nonempty Yk.M := ⟨Yk.basepoint⟩
    letI : TopologicalSpace Yl.M := Yl.topology
    letI : ChartedSpace H Yl.M := Yl.charted
    letI : IsManifold I ∞ Yl.M := Yl.smooth
    letI : T2Space Yl.M := Yl.t2
    letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
    let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
    let chiL := NormalCoordinates.normalChartAt (I := I) Yl.metric
      (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
    let F : Yk.M → Yl.M :=
      stageComparisonMap (I := I) (X := X) inp P Lphi r hr k l
    chiK (Function.invFunOn F (Metric.ball Yk.basepoint T) (chiL.symm w))
  change ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N, ∀ j ≤ p, ∀ w ∈ K,
    mapDerivNorm j (G k l) id w ≤ eps
  apply mapCInf_pair_tail (U := K) (Φ := G) (Φinf := id)
    ?_ hK Subset.rfl p eps heps
  intro kn ln hkn hln
  obtain ⟨Nsrc, hNsrc⟩ := hsource
  have hsourceSeq : ∀ᶠ n in atTop,
      let Yk := X.obj (Lphi.φ (kn n))
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : MetricSpace Yk.M := (P (Lphi.φ (kn n))).ms
      Set.MapsTo
        (NormalCoordinates.normalChartAt (I := I) Yk.metric
          (seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))).symm
        W (Lphi.hatSourceBall inp.decay P S (kn n)) := by
    filter_upwards [hkn.eventually_ge_atTop Nsrc] with n hn
    simpa only [Lphi] using hNsrc (kn n) hn
  obtain ⟨Vout, _hVopen, _hVcompact, hKVout, hconv, _hGcd⟩ :=
    HasStageJetConvergence.inv_chart_convergence (I := I) inp P L hr phi hphi
      hcomplete hconn U C0 C1 aInf Jinf Jbarinf gInf hstage
      S T Vrad hST hroom hVr alpha Q W K hQ hW hK hKQ hQW hWint
      kn ln hkn hln hsourceSeq
  intro K' hK' hK'K j
  simpa only [G, Lphi] using
    hconv K' hK' (hK'K.trans hKVout) j

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/InverseChartConvergence/StageJet.lean ======
