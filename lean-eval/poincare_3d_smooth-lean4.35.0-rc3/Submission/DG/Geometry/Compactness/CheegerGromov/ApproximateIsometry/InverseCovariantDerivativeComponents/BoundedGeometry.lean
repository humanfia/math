-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/MappingControl/HigherRegularity.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/Source/BufferHigherRegularity.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/MappingControl/InjectivityHigherRegularity.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricConvergence/BoundedGeometry.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/InverseChartConvergence/BoundedGeometry.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/LocalPullbackBounds/BoundedGeometry.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/InverseCovariantDerivativeComponents/BoundedGeometry.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.ChartFamily
import Submission.DG.Geometry.Compactness.CheegerGromov.Gluing.MappingControl.Basic
import Submission.DG.Geometry.Compactness.CheegerGromov.Gluing.Source.Buffer
import Submission.DG.Geometry.Compactness.CheegerGromov.Gluing.StageComparison.Basic
import Submission.DG.Topology.FirstExit
import Submission.DG.Analysis.Calculus.Inverse.DerivativePerturbation
import Submission.DG.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricConvergence.StageJet
import Submission.DG.Geometry.Compactness.CheegerGromov.ApproximateIsometry.InverseChartConvergence.StageJet
import Submission.DG.Geometry.Metric.Convergence.Metric.Tower

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/MappingControl/HigherRegularity.lean ======
section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Set Bundle Manifold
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

omit [CompleteSpace E] in
theorem eventually_seqCenterD_distance_lt_add
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) (s : Real)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (eps : Real) (heps : 0 < eps) :
    ∃ N : Nat, ∀ k l : Nat, N ≤ k → N ≤ l →
      ∀ alpha : LiveSlot L inp.pack s,
        let Lphi := L.subseq hphi
        let Yk := X.obj (Lphi.φ k)
        let Yl := X.obj (Lphi.φ l)
        letI : MetricSpace Yk.M := (P (Lphi.φ k)).ms
        letI : MetricSpace Yl.M := (P (Lphi.φ l)).ms
        dist (seqCenterD inp.decay P Lphi l (alpha.1 : Nat)) Yl.basepoint <
          dist (seqCenterD inp.decay P Lphi k (alpha.1 : Nat)) Yk.basepoint + eps := by
  let Lphi := L.subseq hphi
  have hrad : ∀ᶠ n in Filter.atTop, ∀ alpha : LiveSlot L inp.pack s,
      |seqRadius inp.decay inp.D P (Lphi.φ n) (alpha.1 : Nat) -
        L.rInf (alpha.1 : Nat)| < eps / 2 :=
    Filter.eventually_all.mpr fun alpha =>
      (Lphi.tendsto (alpha.1 : Nat)).eventually
        (Metric.ball_mem_nhds (L.rInf (alpha.1 : Nat)) (half_pos heps))
  rw [Filter.eventually_atTop] at hrad
  obtain ⟨N, hN⟩ := hrad
  refine ⟨N, ?_⟩
  intro k l hk hl alpha
  dsimp only
  let : MetricSpace (X.obj (Lphi.φ k)).M := (P (Lphi.φ k)).ms
  let : MetricSpace (X.obj (Lphi.φ l)).M := (P (Lphi.φ l)).ms
  rw [← seqCenterD_dist_eq inp.decay P Lphi l (alpha.1 : Nat),
    ← seqCenterD_dist_eq inp.decay P Lphi k (alpha.1 : Nat)]
  have hk' := abs_lt.mp (hN k hk alpha)
  have hl' := abs_lt.mp (hN l hl alpha)
  linarith

theorem BoundedGeometryNormalChartData.mapsTo_tail
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {s : Real} (hs : 0 ≤ s)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (V U C0 C1 : LiveSlot L inp.pack s → Set E)
    (aInf : (alpha : LiveSlot L inp.pack s) →
      Fin (inp.pack.A s) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack s) →
      InterSlot L inp.pack s alpha → E → E)
    (gInf : LiveSlot L inp.pack s →
      E → (E →L[Real] E →L[Real] Real))
    (hstage : HasStageJetConvergenceOn (I := I) inp P L hs phi hphi
      d.chart V U C0 C1 aInf Jinf Jbarinf gInf)
    (R0 R1 : Real)
    (hroom : R0 + (4 + 8 * Real.sqrt 2) * inp.decay.lambda inp.D 0 < R1)
    (hR1s : R1 < s) :
    ∃ N : Nat, ∀ k l : Nat, N ≤ k → N ≤ l →
      let Lphi := L.subseq hphi
      Set.MapsTo
        (stageComparisonMap inp P Lphi s hs k l (chart := d.chart))
        (Lphi.hatSourceBall inp.decay P R0 k)
        (Lphi.hatSourceBall inp.decay P R1 l) := by
  classical
  rcases hstage with ⟨hdata, _hmetric, hjets, _hbase⟩
  have hraw := hdata
  dsimp only [HasSupportedCenterMapConvergenceOn] at hraw
  rcases hraw with
    ⟨_hU, hU8, _hC0, _hC1, hC01, hC1U, hconvex, hzero,
      hbuffer, _hcore, hgeom, _hlim, _hweight, _htrans, _hsmooth⟩
  let Lphi := L.subseq hphi
  let lam0 := inp.decay.lambda inp.D 0
  have hlam0 : 0 < lam0 := inp.decay.lambda_pos inp.divisor_pos 0
  have hsqrt0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    linarith [Real.sqrt_two_lt_three_halves]
  have hcoef : 0 <
      (4 + 8 * Real.sqrt 2) * inp.decay.lambda inp.D 0 := by
    positivity
  have hR0R1 : R0 < R1 := by linarith
  have hR0s : R0 < s := hR0R1.trans hR1s
  let gap := R1 - (R0 + (4 + 8 * Real.sqrt 2) * lam0)
  have hgap : 0 < gap := by
    dsimp only [gap, lam0]
    exact sub_pos.mpr hroom
  obtain ⟨eta, heta, hbuffer⟩ := hbuffer
  let epsA : LiveSlot L inp.pack s → Real := fun alpha =>
    min (eta alpha / 2) (gap / 8)
  have hepsA : ∀ alpha, 0 < epsA alpha := by
    intro alpha
    dsimp only [epsA]
    exact lt_min (div_pos (heta alpha) (by norm_num))
      (div_pos hgap (by norm_num))
  have hjetA : ∀ alpha : LiveSlot L inp.pack s,
      HasStageJetTail (I := I) inp P L hs phi hphi C0 R0 0
        (epsA alpha) (chart := d.chart) := fun alpha =>
    hjets R0 hR0s 0 (epsA alpha) (hepsA alpha)
  choose Njet hNjet using hjetA
  let Njets := Finset.univ.sup Njet
  obtain ⟨Nrad, hrad⟩ := eventually_seqCenterD_distance_lt_add inp P L s phi hphi
    (gap / 4) (div_pos hgap (by norm_num))
  refine ⟨max Nrad Njets, ?_⟩
  intro k l hk hl
  have hkRad : Nrad ≤ k := (le_max_left _ _).trans hk
  have hlRad : Nrad ≤ l := (le_max_left _ _).trans hl
  dsimp only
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
  let F := stageComparisonMap inp P Lphi s hs k l (chart := d.chart)
  intro x hx
  have hxLarge : x ∈ Lphi.hatSourceBall inp.decay P s k :=
    cball_subset_of_le hR0s.le
      (by simpa only [NetLimitData.hatSourceBall, Yk] using hx)
  obtain ⟨alpha, z, hzx, hzbuffer⟩ := hbuffer k x hxLarge
  have hzSelf : z ∈ Metric.closedBall z (eta alpha) := by
    simpa only [Metric.mem_closedBall, dist_self] using (heta alpha).le
  have hzInt : z ∈ interior (C0 alpha) := hzbuffer hzSelf
  have hzC0 : z ∈ C0 alpha := interior_subset hzInt
  have hzU : z ∈ U alpha :=
    hC1U alpha (interior_subset (hC01 alpha hzC0))
  let ck := seqCenterD inp.decay P Lphi k (alpha.1 : Nat)
  let cl := seqCenterD inp.decay P Lphi l (alpha.1 : Nat)
  let chiK := d.chart (Lphi.φ k) ck
  let chiL := d.chart (Lphi.φ l) cl
  have hxEq : chiK.hom z = x := by
    simpa only [chiK, ck, Lphi, NetLimitData.subseq_phi,
      Function.comp_apply, seqCenterD_subseq,
      NormalChartFamily.hom] using hzx
  have hxCoord : chiK.hom z ∈
      Lphi.hatSourceBall inp.decay P R0 k := by
    rwa [hxEq]
  have hNjetMax : Njet alpha ≤ Njets :=
    Finset.le_sup (s := Finset.univ) (f := Njet) (Finset.mem_univ alpha)
  have hkJet : Njet alpha ≤ k :=
    hNjetMax.trans ((le_max_right _ _).trans hk)
  have hlJet : Njet alpha ≤ l :=
    hNjetMax.trans ((le_max_right _ _).trans hl)
  have hjet := hNjet alpha k hkJet l hlJet alpha z hzC0 hzInt hxCoord
  obtain ⟨hRadK, hmapK⟩ := (hgeom k).1 alpha
  obtain ⟨hRadL, _hmapL⟩ := (hgeom l).1 alpha
  have hxHat : x ∈
      Lphi.hatBall inp.decay inp.D P inp.pack s k alpha.1 := by
    rw [NetLimitData.hatBall_subseq]
    have hmem : chiK.hom z ∈
        L.hatBall inp.decay inp.D P inp.pack s (phi k) alpha.1 := by
      simpa only [chiK, ck, Lphi, NetLimitData.subseq_phi,
        Function.comp_apply, seqCenterD_subseq,
        NormalChartFamily.hom] using (hmapK hzU).1
    exact hxEq ▸ hmem
  have hxCenter : dist x ck < 4 * L.lamInf (alpha.1 : Nat) := by
    simpa only [ck, Lphi, NetLimitData.subseq_lamInf] using
      hat_dist_centerD inp.decay P Lphi inp.pack s hxHat
  have hlam : L.lamInf (alpha.1 : Nat) ≤ lam0 := by
    dsimp only [lam0, NetLimitData.lamInf]
    exact inp.decay.lambda_antitone inp.divisor_pos (L.rInf_mem (alpha.1 : Nat)).1
  let w := chiL.inv (F x)
  have hcoord : dist w z ≤ epsA alpha := by
    simpa only [mapDerivNorm, norm_iteratedFDeriv_zero, id_eq, dist_eq_norm,
      w, F, chiK, chiL, ck, cl, Yk, Yl, Lphi, hxEq] using
        hjet.2.2 0 le_rfl
  have hepsEta : epsA alpha ≤ eta alpha := by
    have hhalf : eta alpha / 2 ≤ eta alpha := by linarith [heta alpha]
    exact (min_le_left _ _).trans hhalf
  have hwBall : w ∈ Metric.closedBall z (eta alpha) := by
    change dist w z ≤ eta alpha
    exact hcoord.trans hepsEta
  have hwInt : w ∈ interior (C0 alpha) := hzbuffer hwBall
  have hwC0 : w ∈ C0 alpha := interior_subset hwInt
  have hseg : segment Real w 0 ⊆ U alpha := by
    intro q hq
    have hqC0 := (hconvex alpha).segment_subset hwC0 (hzero alpha) hq
    exact hC1U alpha (interior_subset (hC01 alpha hqC0))
  have hEquiv : chiL.MetricEquivOn Yl.metric (U alpha) := by
    intro q hq v
    exact d.metric_equiv (Lphi.φ l) cl q (hRadL hq) v
  have hUsrc : U alpha ⊆ chiL.hom.source := by
    intro q hq
    exact chiL.ball_subset (hRadL hq)
  have hman := NormalBallChart.MetricEquivOn.hom_dist_le
    (J := I) Yl (P (Lphi.φ l)) chiL hEquiv hUsrc hseg
  have hFw : chiL.hom w = F x := by
    have hright := chiL.restrictBall.right_inv hjet.1
    change chiL.hom
        (chiL.inv
          (stageComparisonMap inp P Lphi s hs k l
            (chiK.hom z) (chart := d.chart))) =
      stageComparisonMap inp P Lphi s hs k l
        (chiK.hom z) (chart := d.chart) at hright
    simpa only [w, F, hxEq] using hright
  have hzeroL : chiL.hom (0 : E) = cl := chiL.map_zero
  rw [hFw, hzeroL] at hman
  have hzNorm : ‖z‖ < 8 * L.lamInf (alpha.1 : Nat) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hU8 alpha hzU
  have hw0 : dist w 0 < epsA alpha + 8 * L.lamInf (alpha.1 : Nat) := by
    calc
      dist w 0 ≤ dist w z + dist z 0 := dist_triangle _ _ _
      _ < epsA alpha + 8 * L.lamInf (alpha.1 : Nat) := by
        rw [dist_zero_right]
        exact add_lt_add_of_le_of_lt hcoord hzNorm
  have hepsGap : epsA alpha ≤ gap / 8 := min_le_right _ _
  have hfirst : Real.sqrt 2 * epsA alpha ≤ gap / 4 := by
    calc
      Real.sqrt 2 * epsA alpha ≤ 2 * epsA alpha :=
        mul_le_mul_of_nonneg_right hsqrt2 (hepsA alpha).le
      _ ≤ 2 * (gap / 8) :=
        mul_le_mul_of_nonneg_left hepsGap (by norm_num)
      _ = gap / 4 := by ring
  have hsecond : Real.sqrt 2 * (8 * L.lamInf (alpha.1 : Nat)) ≤
      8 * Real.sqrt 2 * lam0 := by
    calc
      Real.sqrt 2 * (8 * L.lamInf (alpha.1 : Nat)) ≤
          Real.sqrt 2 * (8 * lam0) := by
        gcongr
      _ = 8 * Real.sqrt 2 * lam0 := by ring
  have hFCenter : dist (F x) cl <
      gap / 4 + 8 * Real.sqrt 2 * lam0 := by
    calc
      dist (F x) cl ≤ Real.sqrt 2 * dist w 0 := hman
      _ < Real.sqrt 2 *
          (epsA alpha + 8 * L.lamInf (alpha.1 : Nat)) :=
        mul_lt_mul_of_pos_left hw0 hsqrt0
      _ = Real.sqrt 2 * epsA alpha +
          Real.sqrt 2 * (8 * L.lamInf (alpha.1 : Nat)) := by ring
      _ ≤ gap / 4 + 8 * Real.sqrt 2 * lam0 := add_le_add hfirst hsecond
  have hxRad : dist x Yk.basepoint ≤ R0 := by
    simpa only [NetLimitData.hatSourceBall, Metric.mem_closedBall, Yk] using hx
  have hkCenter : dist ck Yk.basepoint < R0 + 4 * lam0 := by
    calc
      dist ck Yk.basepoint ≤ dist ck x + dist x Yk.basepoint :=
        dist_triangle _ _ _
      _ < 4 * L.lamInf (alpha.1 : Nat) + R0 := by
        rw [dist_comm ck x]
        exact add_lt_add_of_lt_of_le hxCenter hxRad
      _ ≤ 4 * lam0 + R0 := by gcongr
      _ = R0 + 4 * lam0 := by ring
  have hradPair := hrad k l hkRad hlRad alpha
  have hlCenter : dist cl Yl.basepoint <
      R0 + 4 * lam0 + gap / 4 := by
    dsimp only [Lphi, Yk, Yl, ck, cl] at hradPair
    linarith
  have hfinal : dist (F x) Yl.basepoint < R1 := by
    calc
      dist (F x) Yl.basepoint ≤
          dist (F x) cl + dist cl Yl.basepoint := dist_triangle _ _ _
      _ < (gap / 4 + 8 * Real.sqrt 2 * lam0) +
          (R0 + 4 * lam0 + gap / 4) := add_lt_add hFCenter hlCenter
      _ < R1 := by
        dsimp only [gap, lam0]
        linarith
  change dist (F x) Yl.basepoint ≤ R1
  exact hfinal.le

theorem BoundedGeometryNormalChartData.return_tail
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {s : Real} (hs : 0 ≤ s)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (V U C0 C1 : LiveSlot L inp.pack s → Set E)
    (aInf : (alpha : LiveSlot L inp.pack s) →
      Fin (inp.pack.A s) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack s) →
      InterSlot L inp.pack s alpha → E → E)
    (gInf : LiveSlot L inp.pack s →
      E → (E →L[Real] E →L[Real] Real))
    (hstage : HasStageJetConvergenceOn (I := I) inp P L hs phi hphi
      d.chart V U C0 C1 aInf Jinf Jbarinf gInf)
    (R0 R1 : Real)
    (hroom : R0 + (4 + 8 * Real.sqrt 2) * inp.decay.lambda inp.D 0 < R1)
    (hR1s : R1 < s) (eps : Real) (heps : 0 < eps) :
    ∃ N : Nat, ∀ k l : Nat, N ≤ k → N ≤ l →
      let Lphi := L.subseq hphi
      let Yk := X.obj (Lphi.φ k)
      let Yl := X.obj (Lphi.φ l)
      letI : MetricSpace Yk.M := (P (Lphi.φ k)).ms
      letI : MetricSpace Yl.M := (P (Lphi.φ l)).ms
      ∀ x ∈ Lphi.hatSourceBall inp.decay P R0 k,
        dist
          (stageComparisonMap inp P Lphi s hs l k
            (stageComparisonMap inp P Lphi s hs k l x
              (chart := d.chart))
            (chart := d.chart))
          x < eps := by
  classical
  obtain ⟨Nmap, hmap⟩ := d.mapsTo_tail inp P L hs phi hphi
    V U C0 C1 aInf Jinf Jbarinf gInf hstage R0 R1 hroom hR1s
  rcases hstage with ⟨hdata, _hmetric, hjets, _hbase⟩
  have hraw := hdata
  dsimp only [HasSupportedCenterMapConvergenceOn] at hraw
  rcases hraw with
    ⟨_hU, _hU8, _hC0, _hC1, hC01, hC1U, hconvex, _hzero,
      hbuffer, _hcore, hgeom, _hlim, _hweight, _htrans, _hsmooth⟩
  let Lphi := L.subseq hphi
  have hlam0 : 0 < inp.decay.lambda inp.D 0 :=
    inp.decay.lambda_pos inp.divisor_pos 0
  have hcoef : 0 <
      (4 + 8 * Real.sqrt 2) * inp.decay.lambda inp.D 0 := by
    positivity
  have hR0R1 : R0 < R1 := by linarith
  have hR0s : R0 < s := hR0R1.trans hR1s
  obtain ⟨eta, heta, hbuffer⟩ := hbuffer
  let delta : LiveSlot L inp.pack s → Real := fun alpha =>
    min (eta alpha / 4) (eps / 8)
  have hdelta : ∀ alpha, 0 < delta alpha := by
    intro alpha
    dsimp only [delta]
    exact lt_min (div_pos (heta alpha) (by norm_num))
      (div_pos heps (by norm_num))
  have hfwd : ∀ alpha : LiveSlot L inp.pack s,
      HasStageJetTail (I := I) inp P L hs phi hphi C0 R0 0
        (delta alpha) (chart := d.chart) := fun alpha =>
    hjets R0 hR0s 0 (delta alpha) (hdelta alpha)
  have hrev : ∀ alpha : LiveSlot L inp.pack s,
      HasStageJetTail (I := I) inp P L hs phi hphi C0 R1 0
        (delta alpha) (chart := d.chart) := fun alpha =>
    hjets R1 hR1s 0 (delta alpha) (hdelta alpha)
  choose Nfwd hNfwd using hfwd
  choose Nrev hNrev using hrev
  let Nf := Finset.univ.sup Nfwd
  let Nr := Finset.univ.sup Nrev
  refine ⟨max Nmap (max Nf Nr), ?_⟩
  intro k l hk hl
  have hkMap : Nmap ≤ k := (le_max_left _ _).trans hk
  have hlMap : Nmap ≤ l := (le_max_left _ _).trans hl
  dsimp only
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
  let Fkl := stageComparisonMap inp P Lphi s hs k l
    (chart := d.chart)
  let Flk := stageComparisonMap inp P Lphi s hs l k
    (chart := d.chart)
  intro x hx
  have hy := hmap k l hkMap hlMap hx
  have hxLarge : x ∈ Lphi.hatSourceBall inp.decay P s k :=
    cball_subset_of_le hR0s.le
      (by simpa only [NetLimitData.hatSourceBall, Yk] using hx)
  obtain ⟨alpha, z, hzx, hzbuffer⟩ := hbuffer k x hxLarge
  have hzSelf : z ∈ Metric.closedBall z (eta alpha) := by
    simpa only [Metric.mem_closedBall, dist_self] using (heta alpha).le
  have hzInt : z ∈ interior (C0 alpha) := hzbuffer hzSelf
  have hzC0 : z ∈ C0 alpha := interior_subset hzInt
  let ck := seqCenterD inp.decay P Lphi k (alpha.1 : Nat)
  let cl := seqCenterD inp.decay P Lphi l (alpha.1 : Nat)
  let chiK := d.chart (Lphi.φ k) ck
  let chiL := d.chart (Lphi.φ l) cl
  have hxEq : chiK.hom z = x := by
    simpa only [chiK, ck, Lphi, NetLimitData.subseq_phi,
      Function.comp_apply, seqCenterD_subseq,
      NormalChartFamily.hom] using hzx
  have hxCoord : chiK.hom z ∈
      Lphi.hatSourceBall inp.decay P R0 k := by
    rwa [hxEq]
  have hNf : Nfwd alpha ≤ Nf :=
    Finset.le_sup (s := Finset.univ) (f := Nfwd) (Finset.mem_univ alpha)
  have hNr : Nrev alpha ≤ Nr :=
    Finset.le_sup (s := Finset.univ) (f := Nrev) (Finset.mem_univ alpha)
  have hkF : Nfwd alpha ≤ k :=
    hNf.trans ((le_max_left _ _).trans ((le_max_right _ _).trans hk))
  have hlF : Nfwd alpha ≤ l :=
    hNf.trans ((le_max_left _ _).trans ((le_max_right _ _).trans hl))
  have hkR : Nrev alpha ≤ k :=
    hNr.trans ((le_max_right _ _).trans ((le_max_right _ _).trans hk))
  have hlR : Nrev alpha ≤ l :=
    hNr.trans ((le_max_right _ _).trans ((le_max_right _ _).trans hl))
  have hforward := hNfwd alpha k hkF l hlF alpha z hzC0 hzInt hxCoord
  let w := chiL.inv (Fkl x)
  have hwz : dist w z ≤ delta alpha := by
    simpa only [mapDerivNorm, norm_iteratedFDeriv_zero, id_eq, dist_eq_norm,
      w, Fkl, chiK, chiL, ck, cl, Yk, Yl, Lphi, hxEq] using
        hforward.2.2 0 le_rfl
  have hdeltaEta : delta alpha ≤ eta alpha / 4 := min_le_left _ _
  have hquarterEta : eta alpha / 4 ≤ eta alpha := by
    linarith [heta alpha]
  have hwBall : w ∈ Metric.closedBall z (eta alpha) := by
    change dist w z ≤ eta alpha
    exact hwz.trans (hdeltaEta.trans hquarterEta)
  have hwInt : w ∈ interior (C0 alpha) := hzbuffer hwBall
  have hwC0 : w ∈ C0 alpha := interior_subset hwInt
  have hFw : chiL.hom w = Fkl x := by
    have hright := chiL.restrictBall.right_inv hforward.1
    change chiL.hom
        (chiL.inv
          (stageComparisonMap inp P Lphi s hs k l
            (chiK.hom z) (chart := d.chart))) =
      stageComparisonMap inp P Lphi s hs k l
        (chiK.hom z) (chart := d.chart) at hright
    simpa only [w, Fkl, hxEq] using hright
  have hyCoord : chiL.hom w ∈
      Lphi.hatSourceBall inp.decay P R1 l := by
    rwa [hFw]
  have hreverse := hNrev alpha l hlR k hkR alpha w
    hwC0 hwInt hyCoord
  let u := chiK.inv (Flk (Fkl x))
  have huw : dist u w ≤ delta alpha := by
    simpa only [mapDerivNorm, norm_iteratedFDeriv_zero, id_eq, dist_eq_norm,
      u, w, Fkl, Flk, chiK, chiL, ck, cl, Yk, Yl, Lphi, hFw] using
        hreverse.2.2 0 le_rfl
  have huz : dist u z ≤ 2 * delta alpha := by
    calc
      dist u z ≤ dist u w + dist w z := dist_triangle _ _ _
      _ ≤ delta alpha + delta alpha := add_le_add huw hwz
      _ = 2 * delta alpha := by ring
  have htwoDeltaEta : 2 * delta alpha ≤ eta alpha := by
    calc
      2 * delta alpha ≤ 2 * (eta alpha / 4) :=
        mul_le_mul_of_nonneg_left hdeltaEta (by norm_num)
      _ ≤ eta alpha := by linarith [heta alpha]
  have huBall : u ∈ Metric.closedBall z (eta alpha) := by
    change dist u z ≤ eta alpha
    exact huz.trans htwoDeltaEta
  have huInt : u ∈ interior (C0 alpha) := hzbuffer huBall
  have huC0 : u ∈ C0 alpha := interior_subset huInt
  have hseg : segment Real u z ⊆ U alpha := by
    intro q hq
    have hqC0 := (hconvex alpha).segment_subset huC0 hzC0 hq
    exact hC1U alpha (interior_subset (hC01 alpha hqC0))
  obtain ⟨hRadK, _hmapK⟩ := (hgeom k).1 alpha
  have hEquiv : chiK.MetricEquivOn Yk.metric (U alpha) := by
    intro q hq v
    exact d.metric_equiv (Lphi.φ k) ck q (hRadK hq) v
  have hUsrc : U alpha ⊆ chiK.hom.source := by
    intro q hq
    exact chiK.ball_subset (hRadK hq)
  have hman := NormalBallChart.MetricEquivOn.hom_dist_le
    (J := I) Yk (P (Lphi.φ k)) chiK hEquiv hUsrc hseg
  have hHu : chiK.hom u = Flk (Fkl x) := by
    have hright := chiK.restrictBall.right_inv hreverse.1
    change chiK.hom
        (chiK.inv
          (stageComparisonMap inp P Lphi s hs l k
            (chiL.hom w) (chart := d.chart))) =
      stageComparisonMap inp P Lphi s hs l k
        (chiL.hom w) (chart := d.chart) at hright
    simpa only [u, Flk, Fkl, hFw] using hright
  rw [hHu, hxEq] at hman
  have hdeltaEps : delta alpha ≤ eps / 8 := min_le_right _ _
  have hcoordEps : dist u z ≤ eps / 4 := by
    calc
      dist u z ≤ 2 * delta alpha := huz
      _ ≤ 2 * (eps / 8) :=
        mul_le_mul_of_nonneg_left hdeltaEps (by norm_num)
      _ = eps / 4 := by ring
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    linarith [Real.sqrt_two_lt_three_halves]
  calc
    dist (Flk (Fkl x)) x ≤ Real.sqrt 2 * dist u z := hman
    _ ≤ 2 * dist u z :=
      mul_le_mul_of_nonneg_right hsqrt2 dist_nonneg
    _ ≤ 2 * (eps / 4) :=
      mul_le_mul_of_nonneg_left hcoordEps (by norm_num)
    _ < eps := by linarith

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/MappingControl/HigherRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/Source/BufferHigherRegularity.lean ======
section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Set Bundle Manifold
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
variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}

omit [CompleteSpace E] in
private theorem NormalBallChart.MetricEquivOn.inv_join_le
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn :
      letI : TopologicalSpace Y.M := Y.topology
      ConnectedSpace Y.M)
    (hEnorm :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : RiemannianBundle (fun x : Y.M ↦ TangentSpace I x) :=
        Y.riemBundle (I := I)
      ∀ (x : Y.M) (v : TangentSpace I x),
        ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (Y.metric.inner x v v)))
    {p : Y.M} (c : NormalChartAt (I := I) Y p) {U : Set E}
    (h :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      c.MetricEquivOn Y.metric U)
    {x y : Y.M} {t : Real} (ht : t ∈ Set.Icc (0 : Real) 1)
    (hjoin :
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
      letI : RiemannianBundle (fun z : Y.M ↦ TangentSpace I z) :=
        Y.riemBundle (I := I)
      letI : (z : Y.M) → InnerProductSpace Real (TangentSpace I z) :=
        Y.riemInner (I := I)
      letI : IsContinuousRiemannianBundle E
          (fun z : Y.M ↦ TangentSpace I z) := Y.riemBundle_cont (I := I)
      letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
      letI : CompleteSpace Y.M :=
        MetricComplete.complete (I := I) Y hcomplete
      Set.MapsTo (minJoin (I := I) Y.metric hEnorm x y)
        (Set.Icc (0 : Real) t)
        (c.hom.target ∩ c.inv ⁻¹' U)) :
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
    letI : RiemannianBundle (fun z : Y.M ↦ TangentSpace I z) :=
      Y.riemBundle (I := I)
    letI : (z : Y.M) → InnerProductSpace Real (TangentSpace I z) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : Y.M ↦ TangentSpace I z) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    dist (c.inv x)
        (c.inv (minJoin (I := I) Y.metric hEnorm x y t)) ≤
      Real.sqrt 2 * (riemannianEDist I x y).toReal * t := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun z : Y.M ↦ TangentSpace I z) :=
    Y.riemBundle (I := I)
  let : (z : Y.M) → InnerProductSpace Real (TangentSpace I z) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : Y.M ↦ TangentSpace I z) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  let w : TangentSpace I x := minimizingVec (I := I) Y.metric hEnorm x y
  let gamma : Real → Y.M := minJoin (I := I) Y.metric hEnorm x y
  let eta : Real → E := c.inv ∘ gamma
  let d : Real := (riemannianEDist I x y).toReal
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hgammaCont : Continuous gamma := by
    simpa only [gamma] using minJoin_cont (I := I) Y.metric hEnorm x y
  have hdiff : ∀ s ∈ Set.Icc (0 : Real) t,
      DifferentiableAt Real eta s := by
    intro s hs
    have hgammaDiff : MDifferentiableAt 𝓘(Real, Real) I gamma s := by
      have hsmooth := intrinsicGeodesic_contMDiffOn
        (I := I) Y.metric hEnorm x w
      have hm := hsmooth.mdifferentiableOn one_ne_zero s (Set.mem_univ s)
      with_unfolding_all
        exact hm.mdifferentiableAt (isOpen_univ.mem_nhds (Set.mem_univ s))
    have hinvDiff : MDifferentiableAt I 𝓘(Real, E) c.inv (gamma s) :=
      (c.hom.symm.contMDiffOn_toFun.mdifferentiableOn one_ne_zero _
        (hjoin hs).1).mdifferentiableAt
          (c.hom.open_target.mem_nhds (hjoin hs).1)
    exact mdifferentiableAt_iff_differentiableAt.mp
      (by simpa only [eta] using hinvDiff.comp s hgammaDiff)
  have hbound : ∀ s ∈ Set.Icc (0 : Real) t,
      ‖deriv eta s‖ ≤ Real.sqrt 2 * d := by
    intro s hs
    have hgammaDiff : MDifferentiableAt 𝓘(Real, Real) I gamma s := by
      have hsmooth := intrinsicGeodesic_contMDiffOn
        (I := I) Y.metric hEnorm x w
      have hm := hsmooth.mdifferentiableOn one_ne_zero s (Set.mem_univ s)
      with_unfolding_all
        exact hm.mdifferentiableAt (isOpen_univ.mem_nhds (Set.mem_univ s))
    have hinvDiff : MDifferentiableAt I 𝓘(Real, E) c.inv (gamma s) :=
      (c.hom.symm.contMDiffOn_toFun.mdifferentiableOn one_ne_zero _
        (hjoin hs).1).mdifferentiableAt
          (c.hom.open_target.mem_nhds (hjoin hs).1)
    have hetaDiff : MDifferentiableAt 𝓘(Real, Real) 𝓘(Real, E) eta s := by
      simpa only [eta] using hinvDiff.comp s hgammaDiff
    have hetaSource : eta s ∈ c.hom.source :=
      c.hom.map_target (hjoin hs).1
    have hhomDiff : MDifferentiableAt 𝓘(Real, E) I c.hom (eta s) :=
      (c.hom.contMDiffOn_toFun.mdifferentiableOn one_ne_zero _ hetaSource)
        |>.mdifferentiableAt (c.hom.open_source.mem_nhds hetaSource)
    have hnear : ∀ᶠ q in nhds s, gamma q ∈ c.hom.target :=
      hgammaCont.continuousAt.eventually
        (c.hom.open_target.mem_nhds (hjoin hs).1)
    have heq : c.hom ∘ eta =ᶠ[nhds s] gamma := by
      filter_upwards [hnear] with q hq
      change c.hom (c.hom.symm (gamma q)) = gamma q
      exact c.hom.right_inv hq
    have hcomp :
        (mfderiv 𝓘(Real, E) I c.hom (eta s)).comp
            (mfderiv 𝓘(Real, Real) 𝓘(Real, E) eta s) =
          mfderiv 𝓘(Real, Real) I gamma s := by
      have hderiv := Filter.EventuallyEq.mfderiv_eq
        (I := 𝓘(Real, Real)) (I' := I) heq
      rw [mfderiv_comp s hhomDiff hetaDiff] at hderiv
      refine hderiv.trans ?_
      ext
      rfl
    have hetaVelocity : mfderiv 𝓘(Real, Real) 𝓘(Real, E) eta s 1 =
        deriv eta s := by
      rw [mfderiv_eq_fderiv]
      exact fderiv_apply_one_eq_deriv
    have hvel : mfderiv 𝓘(Real, E) I c.hom (eta s) (deriv eta s) =
        mfderiv 𝓘(Real, Real) I gamma s 1 := by
      have hv := DFunLike.congr_fun hcomp (1 : Real)
      change (mfderiv 𝓘(Real, E) I c.hom (eta s))
          (mfderiv 𝓘(Real, Real) 𝓘(Real, E) eta s 1) =
        mfderiv 𝓘(Real, Real) I gamma s 1 at hv
      rw [hetaVelocity] at hv
      exact hv
    have hlaunch : Y.metric.inner x w w = d ^ 2 := by
      have hnonneg : 0 ≤ Y.metric.inner x w w :=
        gInner_self_nonneg (I := I) Y.metric x w
      calc
        Y.metric.inner x w w =
            (Real.sqrt (Y.metric.inner x w w)) ^ 2 :=
          (Real.sq_sqrt hnonneg).symm
        _ = d ^ 2 := by
          rw [minimizingVec_len (I := I) Y.metric hEnorm x y]
    have hspeed : Y.metric.inner (gamma s)
          (mfderiv 𝓘(Real, Real) I gamma s 1)
          (mfderiv 𝓘(Real, Real) I gamma s 1) = d ^ 2 := by
      calc
        _ = Y.metric.inner x w w := by
          with_unfolding_all
            exact intrinsicGeodesic_speedSq_eq (I := I) Y.metric hEnorm x w s
        _ = d ^ 2 := hlaunch
    have hbase : c.hom (eta s) = gamma s := heq.self_of_nhds
    have hmetric : c.metric Y.metric (eta s)
          (deriv eta s) (deriv eta s) = d ^ 2 := by
      rw [c.metric_apply, hbase]
      exact (congrArg
        (fun v => Y.metric.inner (gamma s) v v) hvel).trans hspeed
    have hlower := (h (eta s) (hjoin hs).2 (deriv eta s)).1
    rw [hmetric] at hlower
    have hsq : ‖deriv eta s‖ ^ 2 ≤ (Real.sqrt 2 * d) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : Real) ≤ 2)]
      nlinarith
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg 2) hd)
  have hmean := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := eta) hdiff hbound (convex_Icc (0 : Real) t)
    (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
  have hend : dist (c.inv x) (c.inv (gamma t)) =
      ‖eta t - eta 0‖ := by
    rw [dist_eq_norm]
    dsimp only [eta, Function.comp_apply]
    have hgammaZero : gamma 0 = x := by
      dsimp only [gamma]
      exact minJoin_zero (I := I) Y.metric hEnorm x y
    rw [hgammaZero]
    exact norm_sub_rev _ _
  rw [hend]
  have ht_abs : |t| = t := abs_of_nonneg ht.1
  simpa only [Real.norm_eq_abs, sub_zero, ht_abs, d, mul_assoc] using hmean

omit [CompleteSpace E] in
theorem NormalBallChart.MetricEquivOn.core_dist
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn :
      letI : TopologicalSpace Y.M := Y.topology
      ConnectedSpace Y.M)
    (hEnorm :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : RiemannianBundle (fun x : Y.M ↦ TangentSpace I x) :=
        Y.riemBundle (I := I)
      ∀ (x : Y.M) (v : TangentSpace I x),
        ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (Y.metric.inner x v v)))
    {p : Y.M} (c : NormalChartAt (I := I) Y p) {U C : Set E}
    (h :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      c.MetricEquivOn Y.metric U)
    (hCU : C ⊆ U)
    (hUsrc :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      U ⊆ c.hom.source)
    {z : E} {eta rho : Real} (heta : 0 < eta)
    (hclosed : Metric.closedBall z eta ⊆ interior C)
    (hrhoeta : Real.sqrt 2 * rho < eta) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : RiemannianBundle (fun x : Y.M ↦ TangentSpace I x) :=
      Y.riemBundle (I := I)
    {x | (riemannianEDist I (c.hom z) x).toReal < rho} ⊆
      {x | x ∈ c.hom '' interior C ∧
        dist (c.inv x) z ≤
          Real.sqrt 2 * (riemannianEDist I (c.hom z) x).toReal} := by
  classical
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun x : Y.M ↦ TangentSpace I x) :=
    Y.riemBundle (I := I)
  let : (x : Y.M) → InnerProductSpace Real (TangentSpace I x) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun x : Y.M ↦ TangentSpace I x) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  let : MetricSpace Y.M := HopfRinow.riemMetricSpace (I := I) (M := Y.M)
  let B := Metric.closedBall z eta
  let K : Set Y.M := c.hom '' B
  have hBC : B ⊆ interior C := hclosed
  have hBU : B ⊆ U := hBC.trans (interior_subset.trans hCU)
  have hBsrc : B ⊆ c.hom.source := hBU.trans hUsrc
  have hBcompact : IsCompact B := isCompact_closedBall z eta
  have hhomCont : ContinuousOn c.hom c.hom.source :=
    c.hom.contMDiffOn_toFun.continuousOn
  have hKcompact : IsCompact K :=
    hBcompact.image_of_continuousOn (hhomCont.mono hBsrc)
  have hKclosed : IsClosed K := hKcompact.isClosed
  have hballB : Metric.ball z eta ⊆ B := Metric.ball_subset_closedBall
  have hballSource : Metric.ball z eta ⊆ c.hom.source :=
    hballB.trans hBsrc
  let O : Set Y.M := c.hom '' Metric.ball z eta
  have hOopen : IsOpen O :=
    c.hom.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      Metric.isOpen_ball hballSource
  have hzball : z ∈ Metric.ball z eta := Metric.mem_ball_self heta
  have hyO : c.hom z ∈ O := ⟨z, hzball, rfl⟩
  have hOK : O ⊆ K := Set.image_mono hballB
  have hyInt : c.hom z ∈ interior K :=
    (interior_maximal hOK hOopen) hyO
  intro x hx
  let gamma : Real → Y.M :=
    minJoin (I := I) Y.metric hEnorm (c.hom z) x
  have hgammaCont : Continuous gamma := by
    simpa only [gamma] using
      minJoin_cont (I := I) Y.metric hEnorm (c.hom z) x
  have hgammaZero : gamma 0 = c.hom z := by
    dsimp only [gamma]
    exact minJoin_zero (I := I) Y.metric hEnorm (c.hom z) x
  have hgammaOne : gamma 1 = x := by
    dsimp only [gamma]
    exact minJoin_one (I := I) Y.metric hEnorm (c.hom z) x
  have hzSource : z ∈ c.hom.source :=
    hBsrc (Metric.mem_closedBall_self heta.le)
  have hInvZ : c.inv (c.hom z) = z := c.hom.left_inv hzSource
  have hgammaK : Set.MapsTo gamma (Set.Icc (0 : Real) 1) K := by
    intro q hq
    by_contra hqK
    have hqne : q ≠ 0 := by
      intro hqzero
      apply hqK
      simpa only [hqzero, hgammaZero] using interior_subset hyInt
    have hqpos : 0 < q := lt_of_le_of_ne hq.1 (Ne.symm hqne)
    obtain ⟨t, ht, hstay, hfront⟩ := exists_first_exit_frontier hKclosed hqpos
      (hgammaCont.continuousOn.mono (show
        Set.Icc (0 : Real) q ⊆ Set.Icc 0 1 from by
          intro s hs
          exact ⟨hs.1, hs.2.trans hq.2⟩))
      (by simpa only [hgammaZero] using hyInt) hqK
    have hfront' : gamma t ∈ K ∧ gamma t ∉ interior K := by
      rw [frontier, hKclosed.closure_eq] at hfront
      exact hfront
    obtain ⟨w, hwB, hwgamma⟩ := hfront'.1
    have hwSource : w ∈ c.hom.source := hBsrc hwB
    have hInvGamma : c.inv (gamma t) = w := by
      rw [← hwgamma]
      exact c.hom.left_inv hwSource
    have hwNotBall : w ∉ Metric.ball z eta := by
      intro hwball
      apply hfront'.2
      exact (interior_maximal hOK hOopen) ⟨w, hwball, hwgamma⟩
    have hwDist : dist z w = eta := by
      have hwle : dist w z ≤ eta := Metric.mem_closedBall.mp hwB
      have hwnlt : ¬ dist w z < eta := by
        simpa only [Metric.mem_ball, dist_comm] using hwNotBall
      rw [dist_comm]
      exact le_antisymm hwle (not_lt.mp hwnlt)
    have hjoin : Set.MapsTo gamma (Set.Icc (0 : Real) t)
        (c.hom.target ∩ c.inv ⁻¹' U) := by
      intro s hs
      obtain ⟨v, hvB, hvgamma⟩ := hstay s hs
      have hvSource : v ∈ c.hom.source := hBsrc hvB
      have htgt : gamma s ∈ c.hom.target := by
        rw [← hvgamma]
        exact c.hom.map_source hvSource
      have hinv : c.inv (gamma s) = v := by
        rw [← hvgamma]
        exact c.hom.left_inv hvSource
      refine ⟨htgt, ?_⟩
      change c.inv (gamma s) ∈ U
      rw [hinv]
      exact hBU hvB
    have htunit : t ∈ Set.Icc (0 : Real) 1 :=
      ⟨ht.1.le, ht.2.trans hq.2⟩
    have hprefix := NormalBallChart.MetricEquivOn.inv_join_le
      Y hcomplete hconn hEnorm c h htunit hjoin
    have hcoord : eta ≤
        Real.sqrt 2 * (riemannianEDist I (c.hom z) x).toReal * t := by
      have heq :
          dist (c.inv (c.hom z)) (c.inv (gamma t)) = eta := by
        rw [hInvZ, hInvGamma, hwDist]
      calc
        eta = dist (c.inv (c.hom z)) (c.inv (gamma t)) := heq.symm
        _ ≤ Real.sqrt 2 *
            (riemannianEDist I (c.hom z) x).toReal * t := by
          simpa only [gamma] using hprefix
    have hsqrt : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hdnonneg : 0 ≤ (riemannianEDist I (c.hom z) x).toReal :=
      ENNReal.toReal_nonneg
    have hsmall : Real.sqrt 2 *
        (riemannianEDist I (c.hom z) x).toReal * t <
          Real.sqrt 2 * rho := by
      have hfirst : Real.sqrt 2 *
          (riemannianEDist I (c.hom z) x).toReal < Real.sqrt 2 * rho :=
        mul_lt_mul_of_pos_left hx (Real.sqrt_pos.2 (by norm_num))
      calc
        Real.sqrt 2 * (riemannianEDist I (c.hom z) x).toReal * t ≤
            Real.sqrt 2 * (riemannianEDist I (c.hom z) x).toReal * 1 :=
          mul_le_mul_of_nonneg_left htunit.2 (mul_nonneg hsqrt hdnonneg)
        _ < Real.sqrt 2 * rho := by simpa only [mul_one] using hfirst
    linarith
  have hxK : x ∈ K := by
    have hxK' := hgammaK (by simp : (1 : Real) ∈ Set.Icc 0 1)
    simpa only [hgammaOne] using hxK'
  obtain ⟨w, hwB, hwx⟩ := hxK
  have hxcore : x ∈ c.hom '' interior C := ⟨w, hBC hwB, hwx⟩
  have hjoin : Set.MapsTo gamma (Set.Icc (0 : Real) 1)
      (c.hom.target ∩ c.inv ⁻¹' U) := by
    intro q hq
    obtain ⟨v, hvB, hvgamma⟩ := hgammaK hq
    have hvSource : v ∈ c.hom.source := hBsrc hvB
    have htgt : gamma q ∈ c.hom.target := by
      rw [← hvgamma]
      exact c.hom.map_source hvSource
    have hinv : c.inv (gamma q) = v := by
      rw [← hvgamma]
      exact c.hom.left_inv hvSource
    refine ⟨htgt, ?_⟩
    change c.inv (gamma q) ∈ U
    rw [hinv]
    exact hBU hvB
  have hfull := NormalBallChart.MetricEquivOn.inv_join_le
    Y hcomplete hconn hEnorm c h
      (by simp : (1 : Real) ∈ Set.Icc 0 1) hjoin
  have hcoord : dist (c.inv x) z ≤
      Real.sqrt 2 * (riemannianEDist I (c.hom z) x).toReal := by
    have hfull' : dist (c.inv (c.hom z)) (c.inv x) ≤
        Real.sqrt 2 * (riemannianEDist I (c.hom z) x).toReal := by
      rw [minJoin_one (I := I) Y.metric hEnorm (c.hom z) x] at hfull
      simpa only [mul_one] using hfull
    calc
      dist (c.inv x) z =
          dist (c.inv (c.hom z)) (c.inv x) := by
        rw [hInvZ, dist_comm]
      _ ≤ Real.sqrt 2 *
          (riemannianEDist I (c.hom z) x).toReal := hfull'
  exact ⟨hxcore, hcoord⟩

omit [CompleteSpace E] in
theorem BoundedGeometryNormalChartData.metric_buffer
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P)
    (r : Real) (hr : 0 ≤ r)
    {phi : Nat → Nat} {hphi : StrictMono phi}
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (h : HasSupportedCenterMapConvergenceOn (I := I) inp P L r hr phi hphi d.chart
      U C0 C1 aInf Jinf Jbarinf)
    (hcomplete : ∀ j, MetricComplete (I := I) (X.obj j))
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M) :
    let Lphi := L.subseq hphi
    ∃ rho : Real, 0 < rho ∧ ∀ k,
      let Y := X.obj (Lphi.φ k)
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space Y.M := Y.t2
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      letI : MetricSpace Y.M := (P (Lphi.φ k)).ms
      ∀ y ∈ Lphi.hatSourceBall inp.decay P r k,
        ∃ (alpha : LiveSlot L inp.pack r) (z : E),
          (d.chart (Lphi.φ k)
            (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))).hom z = y ∧
          Metric.ball y rho ⊆
            (d.chart (Lphi.φ k)
              (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))).hom ''
                interior (C0 alpha) ∧
          ∀ x ∈ Metric.ball y rho,
            dist
                ((d.chart (Lphi.φ k)
                  (seqCenterD inp.decay P Lphi k
                    (alpha.1 : Nat))).inv x) z ≤
              Real.sqrt 2 * inp.decay.dist (Lphi.φ k) x y := by
  classical
  let Lphi := L.subseq hphi
  have hraw := h
  dsimp only [HasSupportedCenterMapConvergenceOn] at hraw
  rcases hraw with
    ⟨_hU, _hU8, _hC0, _hC1, _hC01, _hC1U, _hconvex, _hzero,
      hbuffer, _hcore, _hgeom, _hlim, _hweight, _htrans, _hsmooth⟩
  obtain ⟨eta, heta, hbuffer⟩ := hbuffer
  let Yzero := X.obj (Lphi.φ 0)
  let : TopologicalSpace Yzero.M := Yzero.topology
  let : ChartedSpace H Yzero.M := Yzero.charted
  let : IsManifold I ∞ Yzero.M := Yzero.smooth
  let : T2Space Yzero.M := Yzero.t2
  let : T2Space (TangentBundle I Yzero.M) := Yzero.t2TangentBundle
  let : MetricSpace Yzero.M := (P (Lphi.φ 0)).ms
  have hbase : Yzero.basepoint ∈
      Lphi.hatSourceBall inp.decay P r 0 := by
    rw [NetLimitData.hatSourceBall, Metric.mem_closedBall, dist_self]
    exact hr
  obtain ⟨alphaZero, _zZero, _hzZero, _hclosedZero⟩ :=
    hbuffer 0 Yzero.basepoint hbase
  let : Nonempty (LiveSlot L inp.pack r) := ⟨alphaZero⟩
  let etaMin : Real := Finset.univ.inf' Finset.univ_nonempty eta
  have hetaMin : 0 < etaMin := by
    dsimp only [etaMin]
    rw [Finset.lt_inf'_iff]
    intro alpha _halpha
    exact heta alpha
  let rho : Real := etaMin / 4
  have hrho : 0 < rho := div_pos hetaMin (by norm_num)
  refine ⟨rho, hrho, ?_⟩
  intro k
  dsimp only
  let Y := X.obj (Lphi.φ k)
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : MetricSpace Y.M := (P (Lphi.φ k)).ms
  intro y hy
  obtain ⟨alpha, z, hzy, hzclosed⟩ := hbuffer k y hy
  have hetaMinLe : etaMin ≤ eta alpha := by
    dsimp only [etaMin]
    exact Finset.inf'_le (s := Finset.univ) (f := eta) (by simp)
  have hsqrtTwo : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : Real) ≤ 2)]
  have hrhoeta : Real.sqrt 2 * rho < eta alpha := by
    have hhalf : Real.sqrt 2 * rho < etaMin := by
      dsimp only [rho]
      have hsqrtNonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      nlinarith
    exact hhalf.trans_le hetaMinLe
  obtain ⟨_hUopen, _hC0compact, _hC1compact, hC01, hC1U⟩ :=
    h.core_on inp P L r hr d.chart U C0 C1 aInf Jinf Jbarinf alpha
  have hC0U : C0 alpha ⊆ U alpha :=
    (hC01.trans interior_subset).trans hC1U
  obtain ⟨hRad, _hmap⟩ :=
    h.geom_on inp P L r hr d.chart U C0 C1 aInf Jinf Jbarinf k alpha
  let c : Y.M := seqCenterD inp.decay P Lphi k (alpha.1 : Nat)
  let chi := d.chart (Lphi.φ k) c
  have hequiv : chi.MetricEquivOn Y.metric (U alpha) := by
    intro w hw v
    exact d.metric_equiv (Lphi.φ k) c w (hRad hw) v
  have hUsrc : U alpha ⊆ chi.hom.source := by
    intro w hw
    exact chi.ball_subset (hRad hw)
  let : RiemannianBundle (fun q : Y.M ↦ TangentSpace I q) :=
    Y.riemBundle (I := I)
  have hcore := NormalBallChart.MetricEquivOn.core_dist Y
    (hcomplete (Lphi.φ k)) (hconn (Lphi.φ k))
      (normal_enorm (I := I) Y) chi hequiv hC0U hUsrc
        (heta alpha) hzclosed hrhoeta
  have hcenter : chi.hom z = y := by
    with_unfolding_all
      exact hzy
  have hpoint (x : Y.M) (hx : x ∈ Metric.ball y rho) :
      x ∈ chi.hom '' interior (C0 alpha) ∧
        dist (chi.inv x) z ≤
          Real.sqrt 2 * inp.decay.dist (Lphi.φ k) x y := by
    have hxP : dist x y < rho := by
      simpa only [Metric.mem_ball] using hx
    have hdecay : inp.decay.dist (Lphi.φ k) x y < rho := by
      rw [← ProperMetricOn.dist_eq inp.decay inp.realizes P (Lphi.φ k) x y]
      exact hxP
    have hed : riemannianEDist I x y =
        ENNReal.ofReal (inp.decay.dist (Lphi.φ k) x y) := by
      have hrealize := inp.realizes.edist_eq (Lphi.φ k) x y
      change riemannianEDist I x y = _ at hrealize
      exact hrealize
    have hriem : (riemannianEDist I (chi.hom z) x).toReal < rho := by
      rw [hcenter, riemannianEDist_comm, hed, ENNReal.toReal_ofReal
        (inp.realizes.dist_nonneg (Lphi.φ k) x y)]
      exact hdecay
    have hp := hcore hriem
    refine ⟨hp.1, ?_⟩
    have hcoord := hp.2
    rw [hcenter, riemannianEDist_comm, hed, ENNReal.toReal_ofReal
      (inp.realizes.dist_nonneg (Lphi.φ k) x y)] at hcoord
    simpa only [chi, c] using hcoord
  refine ⟨alpha, z, hcenter, ?_, ?_⟩
  · intro x hx
    exact (hpoint x hx).1
  · intro x hx
    exact (hpoint x hx).2

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/Source/BufferHigherRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/MappingControl/InjectivityHigherRegularity.lean ======
section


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

theorem BoundedGeometryNormalChartData.inj_tail
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {s : Real} (hs : 0 ≤ s)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (hcomplete : ∀ j, MetricComplete (I := I) (X.obj j))
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (V U C0 C1 : LiveSlot L inp.pack s → Set E)
    (aInf : (alpha : LiveSlot L inp.pack s) →
      Fin (inp.pack.A s) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack s) →
      InterSlot L inp.pack s alpha → E → E)
    (gInf : LiveSlot L inp.pack s →
      E → (E →L[Real] E →L[Real] Real))
    (hstage : HasStageJetConvergenceOn (I := I) inp P L hs phi hphi
      d.chart V U C0 C1 aInf Jinf Jbarinf gInf)
    (R0 R1 : Real)
    (hroom : R0 + (4 + 8 * Real.sqrt 2) * inp.decay.lambda inp.D 0 < R1)
    (hR1s : R1 < s) :
    ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N,
      let Lphi := L.subseq hphi
      let Yk := X.obj (Lphi.φ k)
      letI : MetricSpace Yk.M := (P (Lphi.φ k)).ms
      Set.InjOn
        (stageComparisonMap inp P Lphi s hs k l (chart := d.chart))
        (Lphi.hatSourceBall inp.decay P R0 k) := by
  classical
  have hstage0 := hstage
  rcases hstage with ⟨hdata, _hmetric, hjets, _hbase⟩
  have hraw := hdata
  dsimp only [HasSupportedCenterMapConvergenceOn] at hraw
  rcases hraw with
    ⟨_hU, _hU8, _hC0, _hC1, _hC01, _hC1U, hconvex, _hzero,
      _hbuffer, _hcore, _hgeom, _hlim, _hweight, _htrans, _hsmooth⟩
  have hlam0 : 0 < inp.decay.lambda inp.D 0 :=
    inp.decay.lambda_pos inp.divisor_pos 0
  have hcoef : 0 <
      (4 + 8 * Real.sqrt 2) * inp.decay.lambda inp.D 0 := by
    positivity
  have hR0R1 : R0 < R1 := by linarith
  have hR0s : R0 < s := hR0R1.trans hR1s
  obtain ⟨rho0, hrho0, hbuffer⟩ :=
    d.metric_buffer inp P L s hs U C0 C1 aInf Jinf Jbarinf
      hdata hcomplete hconn
  let rho : Real := min rho0 (R1 - R0)
  have hrho : 0 < rho := by
    dsimp only [rho]
    exact lt_min hrho0 (sub_pos.mpr hR0R1)
  have hrho_le : rho ≤ rho0 := min_le_left _ _
  have hrho_room : rho ≤ R1 - R0 := min_le_right _ _
  obtain ⟨Nret, hret⟩ := d.return_tail inp P L hs phi hphi
    V U C0 C1 aInf Jinf Jbarinf gInf hstage0 R0 R1 hroom hR1s
      (rho / 4) (div_pos hrho (by norm_num))
  obtain ⟨Njet, hjet⟩ :=
    hjets R1 hR1s 1 (1 / 2 : Real) (by norm_num)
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
  let F := stageComparisonMap inp P Lphi s hs k l (chart := d.chart)
  let Hret := stageComparisonMap inp P Lphi s hs l k
    (chart := d.chart)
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
  let chiK := d.chart (Lphi.φ k) ck
  let chiL := d.chart (Lphi.φ l) cl
  have hxBall : x ∈ Metric.ball x rho0 := Metric.mem_ball_self hrho0
  have hyBall : y ∈ Metric.ball x rho0 := by
    simpa only [Metric.mem_ball] using hxy
  obtain ⟨zx, hzxInt, hzxEq⟩ := hball hxBall
  obtain ⟨zy, hzyInt, hzyEq⟩ := hball hyBall
  obtain ⟨_hUopen, _hC0compact, _hC1compact, hC01, hC1U⟩ :=
    hdata.core_on inp P L s hs d.chart U C0 C1 aInf Jinf Jbarinf alpha
  obtain ⟨hRad, _hmap⟩ :=
    hdata.geom_on inp P L s hs d.chart U C0 C1 aInf Jinf Jbarinf k alpha
  have hIntU : interior (C0 alpha) ⊆ U alpha :=
    interior_subset.trans
      ((hC01.trans interior_subset).trans hC1U)
  have hUsrc : U alpha ⊆ chiK.hom.source := by
    intro w hw
    exact chiK.ball_subset (hRad hw)
  have hchiX : chiK.inv x = zx := by
    rw [← hzxEq]
    exact chiK.hom.left_inv (hUsrc (hIntU hzxInt))
  have hchiY : chiK.inv y = zy := by
    rw [← hzyEq]
    exact chiK.hom.left_inv (hUsrc (hIntU hzyInt))
  have hcoordX0 := hcoord x hxBall
  rw [← ProperMetricOn.dist_eq inp.decay inp.realizes P (Lphi.φ k) x x,
      dist_self, mul_zero] at hcoordX0
  have hcoordX0' : dist (chiK.inv x) z ≤ 0 := by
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
  have hEquiv : chiK.MetricEquivOn Yk.metric (U alpha) := by
    intro w hw v
    exact d.metric_equiv (Lphi.φ k) ck w (hRad hw) v
  let G : E → E := fun w =>
    chiL.inv (F (chiK.hom w))
  have hsegInt : segment Real zx zy ⊆ interior (C0 alpha) :=
    (hconvex alpha).interior.segment_subset hzxInt hzyInt
  have hsegR1 : ∀ w ∈ segment Real zx zy, chiK.hom w ∈
      Lphi.hatSourceBall inp.decay P R1 k := by
    intro w hw
    have hwInt := hsegInt hw
    have hwClosed : w ∈ Metric.closedBall zx (dist zx zy) :=
      segment_subset_closedBall_left zx zy hw
    have hwCoord : dist w zx ≤ dist zx zy :=
      Metric.mem_closedBall.mp hwClosed
    have hsegU : segment Real w zx ⊆ U alpha := by
      intro q hq
      exact hIntU
        ((hconvex alpha).interior.segment_subset hwInt hzxInt hq)
    have hchart := NormalBallChart.MetricEquivOn.hom_dist_le
      (J := I) Yk (P (Lphi.φ k)) chiK hEquiv hUsrc hsegU
    have hlocal : dist (chiK.hom w) x < rho := by
      rw [← hzxEq]
      calc
        dist (chiK.hom w) (chiK.hom zx) ≤
            Real.sqrt 2 * dist w zx := hchart
        _ ≤ Real.sqrt 2 * dist zx zy := by gcongr
        _ ≤ Real.sqrt 2 * (Real.sqrt 2 * dist y x) := by
          gcongr
          simpa only [dist_comm] using hcoordYX
        _ = 2 * dist y x := by
          rw [← mul_assoc,
            Real.mul_self_sqrt (by norm_num : (0 : Real) ≤ 2)]
        _ < rho := by linarith
    rw [NetLimitData.hatSourceBall, Metric.mem_closedBall]
    have hxR0 : dist x Yk.basepoint ≤ R0 := by
      change dist x Yk.basepoint ≤ R0 at hx
      exact hx
    have hlt : dist (chiK.hom w) Yk.basepoint < R1 := by
      calc
        dist (chiK.hom w) Yk.basepoint ≤
            dist (chiK.hom w) x + dist x Yk.basepoint :=
          dist_triangle _ _ _
        _ < rho + R0 := add_lt_add_of_lt_of_le hlocal hxR0
        _ ≤ R1 := by linarith
    exact hlt.le
  have hsegDiff : ∀ w ∈ segment Real zx zy,
      DifferentiableAt Real G w := by
    intro w hw
    have hwInt := hsegInt hw
    have hwR1 := hsegR1 w hw
    have hout := hjet k hkJet l hlJet alpha w
      (interior_subset hwInt) hwInt hwR1
    exact (by
      simpa only [G, F, chiK, chiL, ck, cl, Yk, Yl, Lphi] using
        hout.2.1.differentiableAt (by simp))
  have hsegBd : ∀ w ∈ segment Real zx zy,
      ‖ContinuousLinearMap.id Real E - fderiv Real G w‖ ≤
        (1 / 2 : Real) := by
    intro w hw
    have hwInt := hsegInt hw
    have hwR1 := hsegR1 w hw
    have hout := hjet k hkJet l hlJet alpha w
      (interior_subset hwInt) hwInt hwR1
    have hdiff : DifferentiableAt Real G w := hsegDiff w hw
    have hraw : mapDerivNorm 1 G id w ≤ (1 / 2 : Real) := by
      simpa only [G, F, chiK, chiL, ck, cl, Yk, Yl, Lphi] using
        hout.2.2 1 le_rfl
    exact neumannOfDerivNorm hdiff hraw
  have hGinj : Set.InjOn G (segment Real zx zy) :=
    Coordinates.injOn_of_fderiv_near_id (convex_segment zx zy)
      (by norm_num) hsegDiff hsegBd
  have hGxy : G zx = G zy := by
    dsimp only [G]
    rw [hzxEq, hzyEq, hFxy']
  have hzyeq : zx = zy :=
    hGinj (left_mem_segment Real zx zy)
      (right_mem_segment Real zx zy) hGxy
  calc
    x = chiK.hom zx := hzxEq.symm
    _ = chiK.hom zy := congrArg chiK.hom hzyeq
    _ = y := hzyEq

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/MappingControl/InjectivityHigherRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricConvergence/BoundedGeometry.lean ======
section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Set Filter Topology
open Bundle Manifold
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}

theorem HasStageJetConvergenceOn.chart_convergence
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (chart : NormalChartFamily (I := I) X)
    (Vmetric U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (gInf : LiveSlot L inp.pack r →
      E → (E →L[Real] E →L[Real] Real))
    (hstage : HasStageJetConvergenceOn (I := I) inp P L hr phi hphi chart
      Vmetric U C0 C1 aInf Jinf Jbarinf gInf)
    (R : Real) (hRr : R < r) (alpha : LiveSlot L inp.pack r)
    (V : Set E) (hVint : V ⊆ interior (C0 alpha))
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
      Set.MapsTo
        (chart (Lphi.φ (kn n))
          (seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))).hom
        V (Lphi.hatSourceBall inp.decay P R (kn n))) :
    MapCInfConvergenceOnCompacts V
      (fun n z ↦
        let Lphi := L.subseq hphi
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
        let chiK := chart (Lphi.φ (kn n))
          (seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))
        let chiL := chart (Lphi.φ (ln n))
          (seqCenterD inp.decay P Lphi (ln n) (alpha.1 : Nat))
        chiL.inv (stageComparisonMap inp P Lphi r hr
          (kn n) (ln n) (chiK.hom z) (chart := chart))) id := by
  rcases hstage with ⟨_hdata, _hmetric, hjets, _hbase⟩
  intro K hK hKV p eps heps
  obtain ⟨Njet, hNjet⟩ := hjets R hRr p eps heps
  obtain ⟨Nk, hNk⟩ := eventually_atTop.mp (hkn.eventually_ge_atTop Njet)
  obtain ⟨Nl, hNl⟩ := eventually_atTop.mp (hln.eventually_ge_atTop Njet)
  obtain ⟨Ns, hNs⟩ := eventually_atTop.mp hsource
  refine ⟨max (max Nk Nl) Ns, ?_⟩
  intro n hn j hj z hzK
  have hnK : Nk ≤ n := (le_max_left Nk Nl).trans
    ((le_max_left (max Nk Nl) Ns).trans hn)
  have hnL : Nl ≤ n := (le_max_right Nk Nl).trans
    ((le_max_left (max Nk Nl) Ns).trans hn)
  have hnS : Ns ≤ n := (le_max_right (max Nk Nl) Ns).trans hn
  have hzV : z ∈ V := hKV hzK
  have hzInt : z ∈ interior (C0 alpha) := hVint hzV
  have hjet := hNjet (kn n) (hNk n hnK) (ln n) (hNl n hnL)
    alpha z (interior_subset hzInt)
  have hsrc := hNs n hnS hzV
  simpa only using (hjet hzInt hsrc).2.2 j hj

theorem HasStageJetConvergenceOn.pb_convergence
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (chart : NormalChartFamily (I := I) X)
    (Vmetric U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (gInf : LiveSlot L inp.pack r →
      E → (E →L[Real] E →L[Real] Real))
    (hstage : HasStageJetConvergenceOn (I := I) inp P L hr phi hphi chart
      Vmetric U C0 C1 aInf Jinf Jbarinf gInf)
    (R : Real) (hRr : R < r) (alpha : LiveSlot L inp.pack r)
    (V W : Set E) (hVopen : IsOpen V) (hVcompact : IsCompact (closure V))
    (hVW : closure V ⊆ W) (hWint : W ⊆ interior (C0 alpha))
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
      Set.MapsTo
        (chart (Lphi.φ (kn n))
          (seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))).hom
        W (Lphi.hatSourceBall inp.decay P R (kn n))) :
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
      let chiK := chart (Lphi.φ (kn n))
        (seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))
      let chiL := chart (Lphi.φ (ln n))
        (seqCenterD inp.decay P Lphi (ln n) (alpha.1 : Nat))
      chiL.inv (stageComparisonMap inp P Lphi r hr
        (kn n) (ln n) (chiK.hom z) (chart := chart))
    let B : Nat → E → (E →L[Real] E →L[Real] Real) := fun n ↦
      chart.metric (Lphi.φ (ln n))
        (seqCenterD inp.decay P Lphi (ln n) (alpha.1 : Nat))
    MapCInfConvergenceOnCompacts V
      (fun n z ↦ _root_.DifferentialGeometry.CheegerGromovCompactness.pullbackForm
        (B n (A n z), fderiv Real (A n) z))
      (gInf alpha) := by
  classical
  let : NormedAddCommGroup (E →L[Real] Real) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace Real (E →L[Real] Real) :=
    ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (E →L[Real] (E →L[Real] Real)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace Real (E →L[Real] (E →L[Real] Real)) :=
    ContinuousLinearMap.toNormedSpace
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
    let chiK := chart (Lphi.φ (kn n))
      (seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))
    let chiL := chart (Lphi.φ (ln n))
      (seqCenterD inp.decay P Lphi (ln n) (alpha.1 : Nat))
    chiL.inv (stageComparisonMap inp P Lphi r hr
      (kn n) (ln n) (chiK.hom z) (chart := chart))
  let B : Nat → E → (E →L[Real] E →L[Real] Real) := fun n ↦
    chart.metric (Lphi.φ (ln n))
      (seqCenterD inp.decay P Lphi (ln n) (alpha.1 : Nat))
  change MapCInfConvergenceOnCompacts V
    (fun n z ↦ _root_.DifferentialGeometry.CheegerGromovCompactness.pullbackForm
      (B n (A n z), fderiv Real (A n) z)) (gInf alpha)
  rcases hstage with ⟨hdata, hmetric, hjets, _hbase⟩
  obtain ⟨_hUopen, _hC0compact, _hC1compact, hC01, hC1U⟩ :=
    hdata.core_on inp P L r hr chart U C0 C1 aInf Jinf Jbarinf alpha
  obtain ⟨hC1V, hgInf, hBconv, _hgequiv⟩ := hmetric alpha
  let D : Set E := interior (C0 alpha)
  have hDopen : IsOpen D := isOpen_interior
  have hDU : D ⊆ U alpha :=
    interior_subset.trans (hC01.trans (interior_subset.trans hC1U))
  have hDVmetric : D ⊆ Vmetric alpha :=
    interior_subset.trans (hC01.trans (interior_subset.trans hC1V))
  have hWD : W ⊆ D := hWint
  have hVD : V ⊆ D := subset_closure.trans (hVW.trans hWD)
  have hclosureD : closure V ⊆ D := hVW.trans hWD
  obtain ⟨rho, hrho, hthick⟩ :=
    hVcompact.exists_cthickening_subset_open hDopen hclosureD
  have hAconvW : MapCInfConvergenceOnCompacts W A id := by
    simpa only [A, Lphi] using
      HasStageJetConvergenceOn.chart_convergence (I := I) inp P L hr phi hphi
        chart Vmetric U C0 C1 aInf Jinf Jbarinf gInf
        ⟨hdata, hmetric, hjets, _hbase⟩ R hRr alpha W hWint
        kn ln hkn hln hsource
  have hAconv : MapCInfConvergenceOnCompacts V A id := by
    intro K hK hKV p
    exact hAconvW K hK (hKV.trans (subset_closure.trans hVW)) p
  obtain ⟨Nclose, hNclose⟩ :=
    hAconvW (closure V) hVcompact hVW 0 (rho / 2) (by positivity)
  obtain ⟨Njet, hNjet⟩ := hjets R hRr 0 1 (by norm_num)
  have hgood : ∀ᶠ n in atTop,
      ContDiffOn Real (∞ : WithTop ℕ∞) (A n) V ∧
      Set.MapsTo (A n) V D ∧
      ContDiffOn Real (∞ : WithTop ℕ∞) (B n) D := by
    filter_upwards [hkn.eventually_ge_atTop Njet,
      hln.eventually_ge_atTop Njet, hsource,
      eventually_atTop.2 ⟨Nclose, hNclose⟩] with n hnk hnl hsrc hclose
    have hAcd : ContDiffOn Real (∞ : WithTop ℕ∞) (A n) V := by
      intro z hzV
      have hzW : z ∈ W := hVW (subset_closure hzV)
      have hzInt : z ∈ interior (C0 alpha) := hWint hzW
      have hjet := hNjet (kn n) hnk (ln n) hnl alpha z
        (interior_subset hzInt)
      have hsrcz := hsrc hzW
      simpa only [A, Lphi] using (hjet hzInt hsrcz).2.1.contDiffWithinAt
    have hAmap : Set.MapsTo (A n) V D := by
      intro z hzV
      have hzClosure : z ∈ closure V := subset_closure hzV
      have hzero := hclose 0 le_rfl z hzClosure
      have hdist : dist (A n z) z ≤ rho / 2 := by
        simpa only [mapDerivNorm, norm_iteratedFDeriv_zero, id_eq,
          dist_eq_norm, A, Lphi] using hzero
      have hdistRho : dist (A n z) z < rho := by linarith
      exact hthick (Metric.mem_cthickening_of_dist_le
        (A n z) z rho (closure V) hzClosure hdistRho.le)
    have hBcd : ContDiffOn Real (∞ : WithTop ℕ∞) (B n) D := by
      let Yl := X.obj (Lphi.φ (ln n))
      let : TopologicalSpace Yl.M := Yl.topology
      let : ChartedSpace H Yl.M := Yl.charted
      let : IsManifold I ∞ Yl.M := Yl.smooth
      let : T2Space Yl.M := Yl.t2
      let : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
      let cl := seqCenterD inp.decay P Lphi (ln n) (alpha.1 : Nat)
      let chiL := chart (Lphi.φ (ln n)) cl
      obtain ⟨hRad, _hmap⟩ :=
        hdata.geom_on inp P L r hr chart U C0 C1 aInf Jinf Jbarinf
          (ln n) alpha
      have hsmooth := chiL.metric_cont_diff_on Yl.metric hDopen
        (chiL.smooth_to.mono (hDU.trans hRad))
      simpa only [B, NormalChartFamily.metric, Yl, cl, chiL, Lphi] using hsmooth
    exact ⟨hAcd, hAmap, hBcd⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hgood
  let Ap : Nat → E → E := fun n ↦ if N ≤ n then A n else id
  let Bp : Nat → E → (E →L[Real] E →L[Real] Real) := fun n ↦
    if N ≤ n then B n else gInf alpha
  have hApconv : MapCInfConvergenceOnCompacts V Ap id := by
    apply hAconv.congr_eventually hVopen
    · filter_upwards [eventually_atTop.2 ⟨N, fun n hn ↦ hn⟩] with n hn
      intro z _hz
      simp only [Ap, ite_eq_left hn]
    · exact Set.eqOn_refl id V
  have hBpconv : MapCInfConvergenceOnCompacts D Bp (gInf alpha) := by
    have hBsub : MapCInfConvergenceOnCompacts D B (gInf alpha) := by
      intro K hK hKD p
      exact (hBconv.comp_tendsto_atTop hln) K hK
        (hKD.trans hDVmetric) p
    apply hBsub.congr_eventually hDopen
    · filter_upwards [eventually_atTop.2 ⟨N, fun n hn ↦ hn⟩] with n hn
      intro z _hz
      simp only [Bp, ite_eq_left hn]
    · exact Set.eqOn_refl (gInf alpha) D
  have hApc : ∀ n, ContDiffOn Real (∞ : WithTop ℕ∞) (Ap n) V := by
    intro n
    by_cases hn : N ≤ n
    · simpa only [Ap, ite_eq_left hn] using (hN n hn).1
    · simpa only [Ap, ite_eq_right hn] using
        (contDiff_id : ContDiff Real (∞ : WithTop ℕ∞) (id : E → E)).contDiffOn
  have hBpc : ∀ n, ContDiffOn Real (∞ : WithTop ℕ∞) (Bp n) D := by
    intro n
    by_cases hn : N ≤ n
    · simpa only [Bp, ite_eq_left hn] using (hN n hn).2.2
    · simpa only [Bp, ite_eq_right hn] using hgInf.mono hDVmetric
  have hApmap : ∀ n, Set.MapsTo (Ap n) V D := by
    intro n
    by_cases hn : N ≤ n
    · simpa only [Ap, ite_eq_left hn] using (hN n hn).2.1
    · intro z hz
      simpa only [Ap, ite_eq_right hn, id_eq] using hVD hz
  have hpb := MapCInfConvergenceOnCompacts.pullbackForm_comp_fderiv
    (V := E) (W := E) hVopen hDopen
      hApconv hBpconv hApc
      (contDiff_id : ContDiff Real (∞ : WithTop ℕ∞) (id : E → E)).contDiffOn
      hBpc (hgInf.mono hDVmetric) hVD hApmap
  apply hpb.congr_eventually hVopen
  · filter_upwards [eventually_atTop.2 ⟨N, fun n hn ↦ hn⟩] with n hn
    intro z _hz
    simp only [Ap, Bp, ite_eq_left hn]
  · intro z _hz
    change gInf alpha z =
      _root_.DifferentialGeometry.CheegerGromovCompactness.pullbackForm
        (gInf alpha z, fderiv Real id z)
    rw [fderiv_id]
    ext v w
    rfl

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricConvergence/BoundedGeometry.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/InverseChartConvergence/BoundedGeometry.lean ======
section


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

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}


theorem BoundedGeometryNormalChartData.inv_chart_convergence
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (hcomplete : ∀ j, MetricComplete (I := I) (X.obj j))
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (Vmetric U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (gInf : LiveSlot L inp.pack r →
      E → (E →L[Real] E →L[Real] Real))
    (hstage : HasStageJetConvergenceOn (I := I) inp P L hr phi hphi
      d.chart Vmetric U C0 C1 aInf Jinf Jbarinf gInf)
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
        (d.chart (Lphi.φ (kn n))
          (seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))).hom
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
      let chiK := d.chart (Lphi.φ (kn n))
        (seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))
      let chiL := d.chart (Lphi.φ (ln n))
        (seqCenterD inp.decay P Lphi (ln n) (alpha.1 : Nat))
      let F := stageComparisonMap inp P Lphi r hr
        (kn n) (ln n) (chart := d.chart)
      chiK.inv
        (Function.invFunOn F (Metric.ball Yk.basepoint T) (chiL.hom w))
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
    let chiK := d.chart (Lphi.φ (kn n))
      (seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))
    let chiL := d.chart (Lphi.φ (ln n))
      (seqCenterD inp.decay P Lphi (ln n) (alpha.1 : Nat))
    chiL.inv (stageComparisonMap inp P Lphi r hr
      (kn n) (ln n) (chiK.hom z) (chart := d.chart))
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
    let chiK := d.chart (Lphi.φ (kn n))
      (seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))
    let chiL := d.chart (Lphi.φ (ln n))
      (seqCenterD inp.decay P Lphi (ln n) (alpha.1 : Nat))
    let F := stageComparisonMap inp P Lphi r hr
      (kn n) (ln n) (chart := d.chart)
    chiK.inv
      (Function.invFunOn F (Metric.ball Yk.basepoint T) (chiL.hom w))
  change ∃ Vout : Set E,
    IsOpen Vout ∧ IsCompact (closure Vout) ∧ K ⊆ Vout ∧
      MapCInfConvergenceOnCompacts Vout G id ∧
      ∀ᶠ n in atTop,
        ContDiffOn Real (∞ : WithTop ℕ∞) (G n) Vout
  have hstage0 := hstage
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
        (d.chart (Lphi.φ (kn n))
          (seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))).hom
        Q (Lphi.hatSourceBall inp.decay P S (kn n)) := by
    filter_upwards [hsource] with n hn
    simpa only [Lphi] using
      hn.mono_left (subset_closure.trans hQW)
  have hAconv : MapCInfConvergenceOnCompacts Q A id := by
    simpa only [A, Lphi] using
      HasStageJetConvergenceOn.chart_convergence (I := I) inp P L hr phi hphi
        d.chart Vmetric U C0 C1 aInf Jinf Jbarinf gInf
        ⟨hdata, hmetric, hjets, hbase⟩ S hSr alpha Q hQint
        kn ln hkn hln hsourceQ
  obtain ⟨Njet, hNjet⟩ := hjets S hSr 1 (1 / 2 : Real) (by norm_num)
  obtain ⟨Ninj, hNinj⟩ :=
    d.inj_tail inp P L hr phi hphi hcomplete hconn
      Vmetric U C0 C1 aInf Jinf Jbarinf gInf hstage0
      T Vrad hroom hVr
  obtain ⟨_hUopen, _hC0compact, _hC1compact, hC01, hC1U⟩ :=
    hdata.core_on inp P L r hr d.chart U C0 C1 aInf Jinf Jbarinf alpha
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
    let F := stageComparisonMap inp P Lphi r hr
      (kn n) (ln n) (chart := d.chart)
    let ck := seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat)
    let cl := seqCenterD inp.decay P Lphi (ln n) (alpha.1 : Nat)
    let chiK := d.chart (Lphi.φ (kn n)) ck
    let chiL := d.chart (Lphi.φ (ln n)) cl
    have hjet (z : E) (hz : z ∈ W) :
        F (chiK.hom z) ∈ chiL.restrictBall.target ∧
          ContDiffAt Real ∞ (A n) z ∧
          ∀ j ≤ 1, mapDerivNorm j (A n) id z ≤ (1 / 2 : Real) := by
      have hzInt : z ∈ interior (C0 alpha) := hWint hz
      have hzSource := hsrc hz
      simpa only [A, F, chiK, chiL, ck, cl, Yk, Yl, Lphi] using
        hNjet (kn n) hnkJet (ln n) hnlJet alpha z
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
    obtain ⟨hRad, _hMaps⟩ :=
      hdata.geom_on inp P L r hr d.chart U C0 C1 aInf Jinf Jbarinf
        (kn n) alpha
    have hUsrc : U alpha ⊆ chiK.hom.source := by
      intro z hz
      exact chiK.ball_subset (hRad hz)
    have hdecode (q : Yl.M) (hq : q ∈ chiL.restrictBall.target) :
        chiL.hom (chiL.inv q) = q := by
      change chiL.hom (chiL.hom.symm q) = q
      apply chiL.hom.toPartialEquiv.right_inv
      rcases hq with ⟨z, hz, rfl⟩
      exact chiL.hom.map_source (chiL.ball_subset hz)
    have hAinj : Set.InjOn (A n) W := by
      intro z hz w hw hzw
      have hzU : z ∈ U alpha := hIntU (hWint hz)
      have hwU : w ∈ U alpha := hIntU (hWint hw)
      have hzT : chiK.hom z ∈
          Lphi.hatSourceBall inp.decay P T (kn n) :=
        cball_subset_of_le hST.le (hsrc hz)
      have hwT : chiK.hom w ∈
          Lphi.hatSourceBall inp.decay P T (kn n) :=
        cball_subset_of_le hST.le (hsrc hw)
      have hFzT : F (chiK.hom z) ∈ chiL.restrictBall.target :=
        (hjet z hz).1
      have hFwT : F (chiK.hom w) ∈ chiL.restrictBall.target :=
        (hjet w hw).1
      have hinvEq :
          chiL.inv (F (chiK.hom z)) =
            chiL.inv (F (chiK.hom w)) := by
        simpa only [A, F, chiK, chiL, ck, cl, Yk, Yl, Lphi] using hzw
      have hFzw : F (chiK.hom z) = F (chiK.hom w) := by
        calc
          F (chiK.hom z) =
              chiL.hom (chiL.inv (F (chiK.hom z))) :=
            (hdecode _ hFzT).symm
          _ = chiL.hom (chiL.inv (F (chiK.hom w))) :=
            congrArg chiL.hom hinvEq
          _ = F (chiK.hom w) := hdecode _ hFwT
      have hxy : chiK.hom z = chiK.hom w :=
        hFInj hzT hwT hFzw
      calc
        z = chiK.inv (chiK.hom z) :=
          (chiK.hom.left_inv (hUsrc hzU)).symm
        _ = chiK.inv (chiK.hom w) := congrArg chiK.inv hxy
        _ = w := chiK.hom.left_inv (hUsrc hwU)
    have hleft : LeftInvOn (G n) (A n) W := by
      intro z hz
      have hzU : z ∈ U alpha := hIntU (hWint hz)
      have hzClosed : chiK.hom z ∈
          Lphi.hatSourceBall inp.decay P S (kn n) := hsrc hz
      have hzBall : chiK.hom z ∈ Metric.ball Yk.basepoint T := by
        rw [Metric.mem_ball]
        have hzLe : dist (chiK.hom z) Yk.basepoint ≤ S := by
          change dist (chiK.hom z) Yk.basepoint ≤ S at hzClosed
          exact hzClosed
        exact hzLe.trans_lt hST
      have hFzT : F (chiK.hom z) ∈ chiL.restrictBall.target :=
        (hjet z hz).1
      have hdecodeA : chiL.hom (A n z) = F (chiK.hom z) := by
        simpa only [A, F, chiK, chiL, ck, cl, Yk, Yl, Lphi] using
          hdecode _ hFzT
      have hFInjBall : Set.InjOn F (Metric.ball Yk.basepoint T) :=
        hFInj.mono Metric.ball_subset_closedBall
      have hinv : Function.invFunOn F (Metric.ball Yk.basepoint T)
          (chiL.hom (A n z)) = chiK.hom z := by
        rw [hdecodeA]
        exact hFInjBall.leftInvOn_invFunOn hzBall
      change chiK.inv
        (Function.invFunOn F (Metric.ball Yk.basepoint T)
          (chiL.hom (A n z))) = z
      rw [hinv]
      exact chiK.hom.left_inv (hUsrc hzU)
    exact ⟨hAloc, hAinj, hleft⟩
  exact exists_inv_seq hQ hW hK hKQ hQW hAconv hgood

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/InverseChartConvergence/BoundedGeometry.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/LocalPullbackBounds/BoundedGeometry.lean ======
section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Set Filter Topology
open Bundle Manifold
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}

omit [CompleteSpace E] in
theorem BoundedGeometryNormalChartData.source_stay
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (hdata : HasSupportedCenterMapConvergenceOn (I := I) inp P L r hr phi hphi d.chart
      U C0 C1 aInf Jinf Jbarinf)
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
      (d.chart (Lphi.φ (kn n))
        (seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))).hom (z n) ∈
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
            (d.chart (Lphi.φ (kn n))
              (seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))).hom
            W (Lphi.hatSourceBall inp.decay P S (kn n)) := by
  classical
  obtain ⟨_hU, _hC0, _hC1, hC01, hC1U⟩ :=
    hdata.core_on inp P L r hr d.chart U C0 C1 aInf Jinf Jbarinf alpha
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
    let chiK := d.chart (Lphi.φ (kn n)) ck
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
    obtain ⟨hRad, _hMaps⟩ :=
      hdata.geom_on inp P L r hr d.chart U C0 C1 aInf Jinf Jbarinf
        (kn n) alpha
    have hEquiv : chiK.MetricEquivOn Yk.metric (U alpha) := by
      intro v hv xi
      exact d.metric_equiv (Lphi.φ (kn n)) ck v (hRad hv) xi
    have hUsrc : U alpha ⊆ chiK.hom.source := by
      intro v hv
      exact chiK.ball_subset (hRad hv)
    have hman := NormalBallChart.MetricEquivOn.hom_dist_le
      (J := I) Yk (P (Lphi.φ (kn n))) chiK hEquiv hUsrc
        (hsegInt.trans hIntU)
    have hsqrt : Real.sqrt 2 ≤ 2 := by
      linarith [Real.sqrt_two_lt_three_halves]
    have hlocal : dist (chiK.hom w) (chiK.hom (z n)) < S - R := by
      calc
        dist (chiK.hom w) (chiK.hom (z n)) ≤
            Real.sqrt 2 * dist w (z n) := hman
        _ ≤ 2 * dist w (z n) :=
          mul_le_mul_of_nonneg_right hsqrt dist_nonneg
        _ < S - R := by linarith
    have hzSource : dist (chiK.hom (z n)) Yk.basepoint ≤ R := by
      simpa only [NetLimitData.hatSourceBall, Metric.mem_closedBall,
        chiK, ck, Yk, Lphi] using hsource n
    have hdist : dist (chiK.hom w) Yk.basepoint < S := by
      calc
        dist (chiK.hom w) Yk.basepoint ≤
            dist (chiK.hom w) (chiK.hom (z n)) +
              dist (chiK.hom (z n)) Yk.basepoint := dist_triangle _ _ _
        _ < (S - R) + R := add_lt_add_of_lt_of_le hlocal hzSource
        _ = S := by ring
    change dist (chiK.hom w) Yk.basepoint ≤ S
    exact hdist.le

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/LocalPullbackBounds/BoundedGeometry.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/InverseCovariantDerivativeComponents/BoundedGeometry.lean ======
section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Set Filter Topology
open Bundle Manifold
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.PDE.RicciFlow

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}

theorem BoundedGeometryNormalChartData.inv_cov_comp_tail
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (hcomplete : ∀ j, MetricComplete (I := I) (X.obj j))
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (Vmetric U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (gInf : LiveSlot L inp.pack r →
      E → (E →L[Real] E →L[Real] Real))
    (hstage : HasStageJetConvergenceOn (I := I) inp P L hr phi hphi
      d.chart Vmetric U C0 C1 aInf Jinf Jbarinf gInf)
    {R S T Vrad : Real} (hRS : R < S) (hST : S < T)
    (hroom : T + (4 + 8 * Real.sqrt 2) * inp.decay.lambda inp.D 0 < Vrad)
    (hVr : Vrad < r)
    (e : Module.Basis (Fin (Module.finrank Real E)) Real E)
    (p : Nat) (eps : Real) (heps : 0 < eps) :
    letI : NormedAddCommGroup (E →L[Real] Real) :=
      ContinuousLinearMap.toNormedAddCommGroup
    letI : NormedSpace Real (E →L[Real] Real) :=
      ContinuousLinearMap.toNormedSpace
    letI : NormedAddCommGroup (E →L[Real] E →L[Real] Real) :=
      ContinuousLinearMap.toNormedAddCommGroup
    letI : NormedSpace Real (E →L[Real] E →L[Real] Real) :=
      ContinuousLinearMap.toNormedSpace
    let Lphi := L.subseq hphi
    let A : LiveSlot L inp.pack r → Nat → Nat → E → E :=
      fun alpha k l z =>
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
        let chiK := d.chart (Lphi.φ k)
          (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
        let chiL := d.chart (Lphi.φ l)
          (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
        chiL.inv (stageComparisonMap inp P Lphi r hr k l
          (chiK.hom z) (chart := d.chart))
    let G : LiveSlot L inp.pack r → Nat → Nat → E → E :=
      fun alpha k l w =>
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
        let chiK := d.chart (Lphi.φ k)
          (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
        let chiL := d.chart (Lphi.φ l)
          (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
        let F := stageComparisonMap inp P Lphi r hr k l
          (chart := d.chart)
        chiK.inv
          (Function.invFunOn F (Metric.ball Yk.basepoint T) (chiL.hom w))
    let B : LiveSlot L inp.pack r → Nat →
        E → (E →L[Real] E →L[Real] Real) := fun alpha k =>
      NormalChartFamily.metric d.chart (Lphi.φ k)
        (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
    let Q : LiveSlot L inp.pack r → Nat → Nat →
        E → (E →L[Real] E →L[Real] Real) := fun alpha k l w =>
      _root_.DifferentialGeometry.CheegerGromovCompactness.pullbackForm
        (B alpha k (G alpha k l w), fderiv Real (G alpha k l) w)
    let Gamma : LiveSlot L inp.pack r → Nat → E →
        Fin (Module.finrank Real E) → Fin (Module.finrank Real E) →
          Fin (Module.finrank Real E) → Real := fun alpha l z i j m =>
      e.coord m
        (MetricKoszul.raisedKoszulOp
          (B alpha l z) (fderiv Real (B alpha l) z)
          (e i) (e j))
    let tower : (alpha : LiveSlot L inp.pack r) →
        (k l a : Nat) → E →
          (Fin (2 + a) → Fin (Module.finrank Real E)) → Real :=
      fun alpha k l a =>
        iterCovComp (I := 𝓘(Real, E))
          (fun i _ => e i) (Gamma alpha l)
          (fun w slots => (Q alpha k l w - B alpha l w)
            (e (slots 0)) (e (slots 1))) a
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
            (d.chart (Lphi.φ k)
              (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))).hom z = y ∧
            Metric.closedBall z (eta alpha) ⊆ interior (C0 alpha) ∧
            ∀ a ≤ p, ∀ slots : Fin (2 + a) →
                Fin (Module.finrank Real E),
              |tower alpha k l a (A alpha k l z) slots| < eps := by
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
  let A : LiveSlot L inp.pack r → Nat → Nat → E → E :=
    fun alpha k l z =>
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
      let chiK := d.chart (Lphi.φ k)
        (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
      let chiL := d.chart (Lphi.φ l)
        (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
      chiL.inv (stageComparisonMap inp P Lphi r hr k l
        (chiK.hom z) (chart := d.chart))
  let G : LiveSlot L inp.pack r → Nat → Nat → E → E :=
    fun alpha k l w =>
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
      let chiK := d.chart (Lphi.φ k)
        (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
      let chiL := d.chart (Lphi.φ l)
        (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
      let F := stageComparisonMap inp P Lphi r hr k l
        (chart := d.chart)
      chiK.inv
        (Function.invFunOn F (Metric.ball Yk.basepoint T) (chiL.hom w))
  let B : LiveSlot L inp.pack r → Nat →
      E → (E →L[Real] E →L[Real] Real) := fun alpha k =>
    NormalChartFamily.metric d.chart (Lphi.φ k)
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
  let Q : LiveSlot L inp.pack r → Nat → Nat →
      E → (E →L[Real] E →L[Real] Real) := fun alpha k l w =>
    _root_.DifferentialGeometry.CheegerGromovCompactness.pullbackForm
      (B alpha k (G alpha k l w), fderiv Real (G alpha k l) w)
  let Gamma : LiveSlot L inp.pack r → Nat → E →
      Fin (Module.finrank Real E) → Fin (Module.finrank Real E) →
        Fin (Module.finrank Real E) → Real := fun alpha l z i j m =>
    e.coord m
      (MetricKoszul.raisedKoszulOp
        (B alpha l z) (fderiv Real (B alpha l) z)
        (e i) (e j))
  let tower : (alpha : LiveSlot L inp.pack r) →
      (k l a : Nat) → E →
        (Fin (2 + a) → Fin (Module.finrank Real E)) → Real :=
    fun alpha k l a =>
      iterCovComp (I := 𝓘(Real, E))
        (fun i _ => e i) (Gamma alpha l)
        (fun w slots => (Q alpha k l w - B alpha l w)
          (e (slots 0)) (e (slots 1))) a
  rcases hstage with ⟨hdata, hmetric, hjets, hbase⟩
  have hgap : 0 ≤
      (4 + 8 * Real.sqrt 2) * inp.decay.lambda inp.D 0 :=
    mul_nonneg (by positivity) (inp.decay.lambda_pos inp.divisor_pos 0).le
  have hTr : T < r := by linarith
  have hSr : S < r := hST.trans hTr
  have hraw := hdata
  dsimp only [HasSupportedCenterMapConvergenceOn] at hraw
  rcases hraw with
    ⟨_hUraw, _hU8, _hC0raw, _hC1raw, _hC01raw, _hC1Uraw,
      _hconvex, _hzero, hbufferData, _hcore, _hgeom, _hlim,
      _hweight, _htrans, _hsmooth⟩
  obtain ⟨eta, heta, hcover⟩ := hbufferData
  have hlocal : ∀ (alpha : LiveSlot L inp.pack r) (a : Fin (p + 1)),
      ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N, ∀ z : E,
        Metric.closedBall z (eta alpha) ⊆ interior (C0 alpha) →
        let Yk := X.obj (Lphi.φ k)
        letI : TopologicalSpace Yk.M := Yk.topology
        letI : ChartedSpace H Yk.M := Yk.charted
        letI : IsManifold I ∞ Yk.M := Yk.smooth
        letI : T2Space Yk.M := Yk.t2
        letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
        letI : MetricSpace Yk.M := (P (Lphi.φ k)).ms
        let chiK := d.chart (Lphi.φ k)
          (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
        chiK.hom z ∈ Lphi.hatSourceBall inp.decay P R k →
          ∀ slots : Fin (2 + (a : Nat)) → Fin (Module.finrank Real E),
            |tower alpha k l a (A alpha k l z) slots| < eps := by
    intro alpha a
    obtain ⟨_hUopen, hC0compact, _hC1compact, hC01, hC1U⟩ :=
      hdata.core_on inp P L r hr d.chart U C0 C1 aInf Jinf Jbarinf alpha
    have hIntU : interior (C0 alpha) ⊆ U alpha :=
      interior_subset.trans (hC01.trans (interior_subset.trans hC1U))
    by_contra htail
    push Not at htail
    choose k hk l hl z hbuffer hrest using htail
    have hrest' : ∀ n,
        let Yk := X.obj (Lphi.φ (k n))
        letI : TopologicalSpace Yk.M := Yk.topology
        letI : ChartedSpace H Yk.M := Yk.charted
        letI : IsManifold I ∞ Yk.M := Yk.smooth
        letI : T2Space Yk.M := Yk.t2
        letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
        letI : MetricSpace Yk.M := (P (Lphi.φ (k n))).ms
        let chiK := d.chart (Lphi.φ (k n))
          (seqCenterD inp.decay P Lphi (k n) (alpha.1 : Nat))
        chiK.hom (z n) ∈ Lphi.hatSourceBall inp.decay P R (k n) ∧
          ∃ slots : Fin (2 + (a : Nat)) → Fin (Module.finrank Real E),
            eps ≤ |tower alpha (k n) (l n) a
              (A alpha (k n) (l n) (z n)) slots| := by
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
        let chiK := d.chart (Lphi.φ (k n))
          (seqCenterD inp.decay P Lphi (k n) (alpha.1 : Nat))
        chiK.hom (z n) ∈ Lphi.hatSourceBall inp.decay P R (k n) :=
      fun n => (hrest' n).1
    choose slots hbad using fun n => (hrest' n).2
    have hzC0 : ∀ n, z n ∈ C0 alpha := by
      intro n
      exact interior_subset (hbuffer n
        (Metric.mem_closedBall_self (heta alpha).le))
    obtain ⟨zInf, _hzInf, ψ, hψ, hzconv⟩ :=
      hC0compact.tendsto_subseq hzC0
    let kn : Nat → Nat := fun n => k (ψ n)
    let ln : Nat → Nat := fun n => l (ψ n)
    let zn : Nat → E := fun n => z (ψ n)
    let slotn : Nat → (Fin (2 + (a : Nat)) →
        Fin (Module.finrank Real E)) := fun n => slots (ψ n)
    have hkn : Tendsto kn atTop atTop :=
      (tendsto_atTop_mono hk tendsto_id).comp hψ.tendsto_atTop
    have hln : Tendsto ln atTop atTop :=
      (tendsto_atTop_mono hl tendsto_id).comp hψ.tendsto_atTop
    have hzn : Tendsto zn atTop (𝓝 zInf) := by
      change Tendsto (Function.comp z ψ) atTop (nhds zInf)
      exact hzconv
    have hbuffer' : ∀ n, Metric.closedBall (zn n) (eta alpha) ⊆
        interior (C0 alpha) := fun n => hbuffer (ψ n)
    have hsource' : ∀ n,
        let Yk := X.obj (Lphi.φ (kn n))
        letI : TopologicalSpace Yk.M := Yk.topology
        letI : ChartedSpace H Yk.M := Yk.charted
        letI : IsManifold I ∞ Yk.M := Yk.smooth
        letI : T2Space Yk.M := Yk.t2
        letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
        letI : MetricSpace Yk.M := (P (Lphi.φ (kn n))).ms
        (d.chart (Lphi.φ (kn n))
          (seqCenterD inp.decay P Lphi (kn n)
            (alpha.1 : Nat))).hom (zn n) ∈
              Lphi.hatSourceBall inp.decay P R (kn n) := by
      intro n
      simpa only [kn, zn, Lphi] using hsource (ψ n)
    obtain ⟨q, hq, hVopen, hVcompact, hVW, hWint, hstay⟩ :=
      d.source_stay inp P L hr phi hphi U C0 C1 aInf Jinf Jbarinf
        hdata alpha hRS (heta alpha) kn zn zInf hzn hbuffer' hsource'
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
          (d.chart (Lphi.φ (kn n))
            (seqCenterD inp.decay P Lphi (kn n)
              (alpha.1 : Nat))).hom
          W (Lphi.hatSourceBall inp.decay P S (kn n)) := by
      simpa only [V, W, Lphi] using hstay
    have hAconvW : MapCInfConvergenceOnCompacts W
        (fun n => A alpha (kn n) (ln n)) id := by
      simpa only [A, Lphi] using
        HasStageJetConvergenceOn.chart_convergence (I := I) inp P L hr phi hphi
          d.chart Vmetric U C0 C1 aInf Jinf Jbarinf gInf
          ⟨hdata, hmetric, hjets, hbase⟩ S hSr alpha W hWint
          kn ln hkn hln hstay'
    let K : Set E := Metric.closedBall zInf (q / 2)
    have hKcompact : IsCompact K := isCompact_closedBall zInf (q / 2)
    have hKV : K ⊆ V := Metric.closedBall_subset_ball (by linarith)
    obtain ⟨Vout, hVoutOpen, hVoutCompact, hKVout, hGconv, hGcd⟩ :=
      d.inv_chart_convergence inp P L hr phi hphi hcomplete hconn
        Vmetric U C0 C1 aInf Jinf Jbarinf gInf
        ⟨hdata, hmetric, hjets, hbase⟩ S T Vrad hST hroom hVr
        alpha V W K hVopen Metric.isOpen_ball hKcompact hKV hVW hWint
        kn ln hkn hln hstay'
    let D : Set E := interior (C0 alpha)
    have hVD : V ⊆ D := by
      intro w hw
      exact hWint (hVW (subset_closure hw))
    have hKD : K ⊆ D := hKV.trans hVD
    have hKinter : K ⊆ Vout ∩ D := fun w hw => ⟨hKVout hw, hKD hw⟩
    obtain ⟨O, hOopen, hKO, hOclosure⟩ :=
      hKcompact.exists_isOpen_closure_subset
        ((hVoutOpen.inter isOpen_interior).mem_nhdsSet.mpr hKinter)
    have hOsubVout : O ⊆ Vout :=
      subset_closure.trans (hOclosure.trans inter_subset_left)
    have hOD : O ⊆ D :=
      subset_closure.trans (hOclosure.trans inter_subset_right)
    have hOclosureVout : closure O ⊆ Vout :=
      hOclosure.trans inter_subset_left
    have hOclosureD : closure O ⊆ D :=
      hOclosure.trans inter_subset_right
    have hOcompact : IsCompact (closure O) :=
      hVoutCompact.of_isClosed_subset isClosed_closure
        (hOclosureVout.trans subset_closure)
    have hGconvO : MapCInfConvergenceOnCompacts O
        (fun n => G alpha (kn n) (ln n)) id := by
      intro C hC hCO p'
      exact hGconv C hC (hCO.trans hOsubVout) p'
    have hGcdO : ∀ᶠ n in atTop,
        ContDiffOn Real (∞ : WithTop ℕ∞)
          (G alpha (kn n) (ln n)) O := by
      filter_upwards [hGcd] with n hn
      exact hn.mono hOsubVout
    have hGmapO : ∀ᶠ n in atTop,
        Set.MapsTo (G alpha (kn n) (ln n)) O D := by
      have hmapClosure : ∀ᶠ n in atTop,
          Set.MapsTo (G alpha (kn n) (ln n)) (closure O) D :=
        hGconv.eventually_mapsTo hOcompact hOclosureVout
          continuous_id.continuousOn isOpen_interior
          (fun w hw => hOclosureD hw)
      filter_upwards [hmapClosure] with n hn
      exact hn.mono subset_closure Subset.rfl
    obtain ⟨Nsm, hNsm⟩ := eventually_atTop.mp (hGcdO.and hGmapO)
    let Gp : Nat → E → E := fun n =>
      if Nsm ≤ n then G alpha (kn n) (ln n) else id
    have hGpconv : MapCInfConvergenceOnCompacts O Gp id := by
      apply hGconvO.congr_eventually hOopen
      · filter_upwards [eventually_atTop.2 ⟨Nsm, fun n hn => hn⟩] with n hn
        intro w _hw
        simp only [Gp, ite_eq_left hn]
      · exact Set.eqOn_refl id O
    have hGpcd : ∀ n, ContDiffOn Real (∞ : WithTop ℕ∞) (Gp n) O := by
      intro n
      by_cases hn : Nsm ≤ n
      · simpa only [Gp, ite_eq_left hn] using (hNsm n hn).1
      · simpa only [Gp, ite_eq_right hn] using
          (contDiff_id :
            ContDiff Real (∞ : WithTop ℕ∞) (id : E → E)).contDiffOn
    have hGpmap : ∀ n, Set.MapsTo (Gp n) O D := by
      intro n
      by_cases hn : Nsm ≤ n
      · simpa only [Gp, ite_eq_left hn] using (hNsm n hn).2
      · simp only [Gp, ite_eq_right hn]
        intro w hw
        exact hOD hw
    obtain ⟨hC1V, hgInf, hBconv, hgEquiv⟩ := hmetric alpha
    have hDVmetric : D ⊆ Vmetric alpha :=
      interior_subset.trans
        (hC01.trans (interior_subset.trans hC1V))
    have hOVmetric : O ⊆ Vmetric alpha := hOD.trans hDVmetric
    have hBkconvD : MapCInfConvergenceOnCompacts D
        (fun n => B alpha (kn n)) (gInf alpha) := by
      intro C hC hCD p'
      exact (hBconv.comp_tendsto_atTop hkn) C hC
        (hCD.trans hDVmetric) p'
    have hBlconvO : MapCInfConvergenceOnCompacts O
        (fun n => B alpha (ln n)) (gInf alpha) := by
      intro C hC hCO p'
      exact (hBconv.comp_tendsto_atTop hln) C hC
        (hCO.trans hOVmetric) p'
    have hDU : D ⊆ U alpha := hIntU
    have hBkcd : ∀ n, ContDiffOn Real (∞ : WithTop ℕ∞)
        (B alpha (kn n)) D := by
      intro n
      let Yk := X.obj (Lphi.φ (kn n))
      let : TopologicalSpace Yk.M := Yk.topology
      let : ChartedSpace H Yk.M := Yk.charted
      let : IsManifold I ∞ Yk.M := Yk.smooth
      let : T2Space Yk.M := Yk.t2
      let : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      let ck := seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat)
      let chiK := d.chart (Lphi.φ (kn n)) ck
      obtain ⟨hRad, _hmap⟩ :=
        hdata.geom_on inp P L r hr d.chart U C0 C1 aInf Jinf Jbarinf
          (kn n) alpha
      have hsmooth := chiK.metric_cont_diff_on Yk.metric isOpen_interior
        (chiK.smooth_to.mono (hDU.trans hRad))
      simpa only [B, NormalChartFamily.metric, Yk, ck, chiK, Lphi] using
        hsmooth
    have hBlcd : ∀ n, ContDiffOn Real (∞ : WithTop ℕ∞)
        (B alpha (ln n)) O := by
      intro n
      let Yl := X.obj (Lphi.φ (ln n))
      let : TopologicalSpace Yl.M := Yl.topology
      let : ChartedSpace H Yl.M := Yl.charted
      let : IsManifold I ∞ Yl.M := Yl.smooth
      let : T2Space Yl.M := Yl.t2
      let : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
      let cl := seqCenterD inp.decay P Lphi (ln n) (alpha.1 : Nat)
      let chiL := d.chart (Lphi.φ (ln n)) cl
      obtain ⟨hRad, _hmap⟩ :=
        hdata.geom_on inp P L r hr d.chart U C0 C1 aInf Jinf Jbarinf
          (ln n) alpha
      have hsmooth := chiL.metric_cont_diff_on Yl.metric hOopen
        (chiL.smooth_to.mono ((hOD.trans hDU).trans hRad))
      simpa only [B, NormalChartFamily.metric, Yl, cl, chiL, Lphi] using
        hsmooth
    have hgInfD : ContDiffOn Real (∞ : WithTop ℕ∞) (gInf alpha) D :=
      hgInf.mono hDVmetric
    have hgInfO : ContDiffOn Real (∞ : WithTop ℕ∞) (gInf alpha) O :=
      hgInf.mono hOVmetric
    have hBlco : ∀ n w, w ∈ O → IsCoercive (B alpha (ln n) w) := by
      intro n w hw
      let Yl := X.obj (Lphi.φ (ln n))
      let : TopologicalSpace Yl.M := Yl.topology
      let : ChartedSpace H Yl.M := Yl.charted
      let : IsManifold I ∞ Yl.M := Yl.smooth
      let : T2Space Yl.M := Yl.t2
      let : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
      let cl := seqCenterD inp.decay P Lphi (ln n) (alpha.1 : Nat)
      let chiL := d.chart (Lphi.φ (ln n)) cl
      obtain ⟨hRad, _hmap⟩ :=
        hdata.geom_on inp P L r hr d.chart U C0 C1 aInf Jinf Jbarinf
          (ln n) alpha
      have hco := (d.metric_equiv (Lphi.φ (ln n)) cl).coercive
        Yl.metric (hRad (hDU (hOD hw)))
      simpa only [B, NormalChartFamily.metric, Yl, cl, chiL, Lphi] using hco
    have hgInfCo : ∀ w, w ∈ O → IsCoercive (gInf alpha w) := by
      intro w hw
      refine ⟨1 / 2, by norm_num, ?_⟩
      intro v
      simpa only [pow_two, mul_assoc] using
        (hgEquiv w (hOVmetric hw) v).1
    let Qp : Nat → E → (E →L[Real] E →L[Real] Real) := fun n w =>
      _root_.DifferentialGeometry.CheegerGromovCompactness.pullbackForm
        (B alpha (kn n) (Gp n w), fderiv Real (Gp n) w)
    have hQraw := MapCInfConvergenceOnCompacts.pullbackForm_comp_fderiv
      hOopen isOpen_interior hGpconv hBkconvD hGpcd
      ((contDiff_id :
        ContDiff Real (∞ : WithTop ℕ∞) (id : E → E)).contDiffOn)
      hBkcd hgInfD hOD hGpmap
    have hQpconv : MapCInfConvergenceOnCompacts O Qp (gInf alpha) := by
      apply hQraw.congr hOopen
      · intro n
        exact Set.eqOn_refl (Qp n) O
      · intro w _hw
        ext u v
        simp only [
          _root_.DifferentialGeometry.CheegerGromovCompactness.pullbackForm_apply,
          fderiv_id, ContinuousLinearMap.id_apply, id_eq]
    have hQpcd : ∀ n, ContDiffOn Real (∞ : WithTop ℕ∞) (Qp n) O := by
      intro n
      have hBG : ContDiffOn Real (∞ : WithTop ℕ∞)
          (fun w => B alpha (kn n) (Gp n w)) O := by
        simpa only [Function.comp_def] using
          ContDiffOn.comp (hBkcd n) (hGpcd n) (hGpmap n)
      have hDG : ContDiffOn Real (∞ : WithTop ℕ∞)
          (fun w => fderiv Real (Gp n) w) O := by
        intro w hw
        exact (((hGpcd n).contDiffAt (hOopen.mem_nhds hw)).fderiv_right
          (m := (∞ : WithTop ℕ∞)) (by simp)).contDiffWithinAt
      have hpull :=
        (_root_.DifferentialGeometry.CheegerGromovCompactness.pullbackForm.contDiff
          (E := E) (F := E)).comp_contDiffOn (hBG.prodMk hDG)
      change ContDiffOn Real (∞ : WithTop ℕ∞)
        (_root_.DifferentialGeometry.CheegerGromovCompactness.pullbackForm ∘
          fun w => (B alpha (kn n) (Gp n w), fderiv Real (Gp n) w)) O
      exact hpull
    have htower := metric_tower_convergence hOopen e
      (fun n => B alpha (ln n)) Qp (gInf alpha)
      hBlconvO hQpconv hBlcd hQpcd hgInfO hBlco hgInfCo (a : Nat)
    obtain ⟨Ntower, hNtower⟩ :=
      htower K hKcompact hKO 0 (eps / 2) (by positivity)
    obtain ⟨Nclose, hNclose⟩ :=
      hAconvW (closure V) hVcompact hVW 0 (q / 4) (by positivity)
    obtain ⟨Nz, hNz⟩ :=
      Metric.tendsto_atTop.1 hzn (q / 4) (by positivity)
    let n := max (max (max Ntower Nclose) Nz) Nsm
    have hnTower : Ntower ≤ n :=
      ((le_max_left Ntower Nclose).trans (le_max_left _ Nz)).trans
        (le_max_left _ Nsm)
    have hnClose : Nclose ≤ n :=
      ((le_max_right Ntower Nclose).trans (le_max_left _ Nz)).trans
        (le_max_left _ Nsm)
    have hnZ : Nz ≤ n :=
      (le_max_right (max Ntower Nclose) Nz).trans (le_max_left _ Nsm)
    have hnSm : Nsm ≤ n := le_max_right _ _
    have hznDist : dist (zn n) zInf < q / 4 := hNz n hnZ
    have hznV : zn n ∈ V := by
      rw [Metric.mem_ball]
      linarith
    have hAzDist :
        dist (A alpha (kn n) (ln n) (zn n)) (zn n) ≤ q / 4 := by
      have hraw := hNclose n hnClose 0 le_rfl
        (zn n) (subset_closure hznV)
      simpa only [mapDerivNorm, norm_iteratedFDeriv_zero, id_eq,
        dist_eq_norm] using hraw
    have hAnK : A alpha (kn n) (ln n) (zn n) ∈ K := by
      change dist (A alpha (kn n) (ln n) (zn n)) zInf ≤ q / 2
      calc
        dist (A alpha (kn n) (ln n) (zn n)) zInf
            ≤ dist (A alpha (kn n) (ln n) (zn n)) (zn n) +
                dist (zn n) zInf := dist_triangle _ _ _
        _ ≤ q / 4 + q / 4 := add_le_add hAzDist hznDist.le
        _ = q / 2 := by ring
    have hnorm :
        ‖iterCovComp (I := 𝓘(Real, E))
          (fun i _ => e i)
          (fun w i j m =>
            e.coord m
              (MetricKoszul.raisedKoszulOp
                (B alpha (ln n) w) (fderiv Real (B alpha (ln n)) w)
                (e i) (e j)))
          (fun w (slots : Fin 2 → Fin (Module.finrank Real E)) =>
            (Qp n w - B alpha (ln n) w)
            (e (slots 0)) (e (slots 1)))
          (a : Nat) (A alpha (kn n) (ln n) (zn n))‖ ≤ eps / 2 := by
      have hraw := hNtower n hnTower 0 le_rfl
        (A alpha (kn n) (ln n) (zn n)) hAnK
      simp only [mapDerivNorm, norm_iteratedFDeriv_zero] at hraw
      rw [show (fun _ : Fin (2 + (a : Nat)) →
        Fin (Module.finrank Real E) => (0 : Real)) = 0 by rfl, sub_zero] at hraw
      exact hraw
    have hcomponent :
        ‖tower alpha (kn n) (ln n) a
          (A alpha (kn n) (ln n) (zn n)) (slotn n)‖ ≤ eps / 2 := by
      have hpi := (norm_le_pi_norm
        (iterCovComp (I := 𝓘(Real, E))
          (fun i _ => e i)
          (fun w i j m =>
            e.coord m
              (MetricKoszul.raisedKoszulOp
                (B alpha (ln n) w) (fderiv Real (B alpha (ln n)) w)
                (e i) (e j)))
          (fun w (slots : Fin 2 → Fin (Module.finrank Real E)) =>
            (Qp n w - B alpha (ln n) w)
            (e (slots 0)) (e (slots 1)))
          (a : Nat) (A alpha (kn n) (ln n) (zn n))) (slotn n)).trans hnorm
      simpa only [Qp, Gp, ite_eq_left hnSm, tower, Gamma, Q] using hpi
    have hsmall :
        |tower alpha (kn n) (ln n) a
          (A alpha (kn n) (ln n) (zn n)) (slotn n)| < eps := by
      have habs :
          |tower alpha (kn n) (ln n) a
            (A alpha (kn n) (ln n) (zn n)) (slotn n)| ≤ eps / 2 := by
        simpa only [Real.norm_eq_abs] using hcomponent
      linarith
    have hbadn := hbad (ψ n)
    have hbadn' : eps ≤
        |tower alpha (kn n) (ln n) a
          (A alpha (kn n) (ln n) (zn n)) (slotn n)| := by
      simpa only [kn, ln, zn, slotn] using hbadn
    exact (not_lt_of_ge hbadn') hsmall
  choose Naa hNaa using hlocal
  let := Fintype.ofFinite (LiveSlot L inp.pack r)
  let Nalpha : LiveSlot L inp.pack r → Nat := fun alpha =>
    Finset.univ.sup (fun a : Fin (p + 1) => Naa alpha a)
  refine ⟨eta, heta, Finset.univ.sup Nalpha, ?_⟩
  intro k hk l hl
  let Yk := X.obj (Lphi.φ k)
  let : TopologicalSpace Yk.M := Yk.topology
  let : ChartedSpace H Yk.M := Yk.charted
  let : IsManifold I ∞ Yk.M := Yk.smooth
  let : T2Space Yk.M := Yk.t2
  let : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
  let : MetricSpace Yk.M := (P (Lphi.φ k)).ms
  intro y hy
  have hyBig : y ∈ Lphi.hatSourceBall inp.decay P r k :=
    cball_subset_of_le (hRS.trans (hST.trans hTr)).le hy
  obtain ⟨alpha, z, hzy, hzbuffer⟩ := hcover k y hyBig
  let chiK := d.chart (Lphi.φ k)
    (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
  have hzy' : chiK.hom z = y := by
    change NormalChartFamily.hom d.chart (L.φ (phi k))
      (seqCenterD inp.decay P L (phi k) (alpha.1 : Nat)) z = y
    exact hzy
  have hzSource : chiK.hom z ∈
      Lphi.hatSourceBall inp.decay P R k := by
    simpa only [hzy'] using hy
  have hAlpha : Nalpha alpha ≤ Finset.univ.sup Nalpha :=
    Finset.le_sup (f := Nalpha) (Finset.mem_univ alpha)
  have hkAlpha : Nalpha alpha ≤ k := hAlpha.trans hk
  have hlAlpha : Nalpha alpha ≤ l := hAlpha.trans hl
  refine ⟨alpha, z, hzy', hzbuffer, ?_⟩
  intro a ha slots
  let afin : Fin (p + 1) := ⟨a, Nat.lt_succ_iff.mpr ha⟩
  have hAfin : Naa alpha afin ≤ Nalpha alpha :=
    Finset.le_sup (f := fun b : Fin (p + 1) => Naa alpha b)
      (Finset.mem_univ afin)
  have hkAfin : Naa alpha afin ≤ k := hAfin.trans hkAlpha
  have hlAfin : Naa alpha afin ≤ l := hAfin.trans hlAlpha
  simpa only [chiK, Yk, Lphi, afin] using
    hNaa alpha afin k hkAfin l hlAfin z hzbuffer hzSource slots

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/InverseCovariantDerivativeComponents/BoundedGeometry.lean ======
