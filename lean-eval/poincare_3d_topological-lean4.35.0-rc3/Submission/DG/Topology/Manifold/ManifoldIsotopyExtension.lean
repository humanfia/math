-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/BallEmbeddingIsotopyObstruction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/BallEmbeddingFamilyStraightening.lean, DifferentialGeometry/Topology/Manifold/OrientedBallChartStraightening.lean, DifferentialGeometry/Topology/Manifold/BallChartStraightening.lean, DifferentialGeometry/Topology/Manifold/ManifoldIsotopyExtension.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Contract.BallEmbeddingIsotopy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Submission.DG.Topology.Manifold.OrientationDiffeomorphTransport
import Submission.DG.Topology.ThreeManifold.ConnectedSum.BallChartTransportConnected
import Submission.DG.Topology.Manifold.BallChartPalaisTransport
import Submission.DG.Topology.Manifold.EmbeddedBallStraightening
import Submission.DG.Topology.Manifold.PartialDiffeomorphTrans

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/BallEmbeddingIsotopyObstruction.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

variable {U : Type u} [TopologicalSpace U] [ChartedSpace ThreeSpace U]
  [IsManifold ThreeModel ∞ U] {o : ManifoldOrientation ThreeModel U 3}

theorem not_supportedBallEmbeddingIsotopy_swap {ι : Type u} [DecidableEq ι]
    (e : ι → OrientedBallEmbedding U o) (i j : ι) (hij : i ≠ j)
    (hne : (e i).chart (0 : ThreeSpace) ≠ (e j).chart (0 : ThreeSpace)) :
    ¬ SupportedBallEmbeddingIsotopy ι U o e
      (fun k => if k = i then e j else if k = j then e i else e k) := by
  rintro ⟨J, V, r, -, -, -, -, -, hVfix, hr, -, hJ1, havoid⟩
  have hmem : (0 : ThreeSpace) ∈ Metric.closedBall (0 : ThreeSpace) r :=
    Metric.mem_closedBall_self hr.le
  have havoid' : (e i).chart (0 : ThreeSpace) ∉ V j := havoid i j hij (0 : ThreeSpace) hmem
  have hfix : J j 1 ((e i).chart (0 : ThreeSpace)) = (e i).chart (0 : ThreeSpace) :=
    hVfix j 1 havoid'
  have hJ1' : J j 1 ((e j).chart (0 : ThreeSpace)) = (e i).chart (0 : ThreeSpace) := by
    have h := hJ1 j (0 : ThreeSpace) hmem
    simpa [hij.symm] using h
  have hEq : J j 1 ((e j).chart (0 : ThreeSpace)) = J j 1 ((e i).chart (0 : ThreeSpace)) := by
    rw [hJ1', hfix]
  have hval : (e j).chart (0 : ThreeSpace) = (e i).chart (0 : ThreeSpace) := by
    have h := congrArg (fun x : U => (J j 1).symm x) hEq
    simpa using h
  exact hne hval.symm

theorem disjoint_chart_image_closedBall_affine
    {M : DifferentialGeometry.Topology.ClosedOrientedManifold.{u} 3}
    (c : DifferentialGeometry.Topology.OrientedBallChart M)
    (s : ThreeSpace) (r : ℝ) (hr : 0 < r) (hs : ‖s‖ + 2 * r ≤ 2) (hbig : 1 + r < ‖s‖) :
    Disjoint (c.chart '' Metric.closedBall (0 : ThreeSpace) 1)
      ((c.affine s r hr hs).chart '' Metric.closedBall (0 : ThreeSpace) 1) := by
  rw [Set.disjoint_left]
  rintro y ⟨x, hx, rfl⟩ ⟨x', hx', hxx'⟩
  have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hx'1 : ‖x'‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx'
  have hxs : x ∈ c.chart.source :=
    c.closedBall_subset_source (by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith)
  have hsx's : s + r • x' ∈ c.chart.source :=
    c.closedBall_subset_source (by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖s + r • x'‖ ≤ ‖s‖ + ‖r • x'‖ := norm_add_le _ _
        _ = ‖s‖ + r * ‖x'‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        _ ≤ ‖s‖ + r * 1 := by nlinarith [norm_nonneg s]
        _ ≤ 2 := by nlinarith)
  have hkey : (c.affine s r hr hs).chart x' = c.chart (s + r • x') :=
    DifferentialGeometry.Topology.OrientedBallChart.affine_apply c s r hr hs x'
  have hinj : x = s + r • x' :=
    c.chart.toPartialEquiv.injOn hxs hsx's (hxx'.symm.trans hkey)
  have hsub : x - r • x' = s := by rw [hinj]; simp
  have hnorm : ‖s‖ = ‖x - r • x'‖ := by rw [hsub]
  have hle : ‖x - r • x'‖ ≤ 1 + r := by
    calc ‖x - r • x'‖ ≤ ‖x‖ + ‖r • x'‖ := norm_sub_le _ _
      _ = ‖x‖ + r * ‖x'‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      _ ≤ 1 + r * 1 := by nlinarith [norm_nonneg x, norm_nonneg x']
      _ = 1 + r := by ring
  have : ‖s‖ ≤ 1 + r := by rw [hnorm]; exact hle
  linarith

theorem not_supportedBallEmbeddingIsotopy_standardThreeSphere :
    ∃ (e e' : Fin 2 → OrientedBallEmbedding
        (DifferentialGeometry.Topology.standardThreeSphereLift.{0}).Carrier
        (DifferentialGeometry.Topology.standardThreeSphereLift.{0}).orientation),
      (Pairwise fun i j => Disjoint ((e i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
        ((e j).chart '' Metric.closedBall (0 : ThreeSpace) 1)) ∧
      (Pairwise fun i j => Disjoint ((e' i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
        ((e' j).chart '' Metric.closedBall (0 : ThreeSpace) 1)) ∧
      ¬ SupportedBallEmbeddingIsotopy (Fin 2)
        (DifferentialGeometry.Topology.standardThreeSphereLift.{0}).Carrier
        (DifferentialGeometry.Topology.standardThreeSphereLift.{0}).orientation e e' := by
  let M : DifferentialGeometry.Topology.ClosedOrientedManifold.{0} 3 :=
    DifferentialGeometry.Topology.standardThreeSphereLift.{0}.toClosedOrientedManifold
  let c : DifferentialGeometry.Topology.OrientedBallChart M :=
    DifferentialGeometry.Topology.orientedBallChart
      DifferentialGeometry.Topology.standardThreeSphereLift.{0}
  set s : ThreeSpace := (3 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with hsdef
  have hnorm : ‖s‖ = 3 / 2 := by
    rw [hsdef, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    simp
  have hs : ‖s‖ + 2 * (1 / 8 : ℝ) ≤ 2 := by rw [hnorm]; norm_num
  have hbig : 1 + (1 / 8 : ℝ) < ‖s‖ := by rw [hnorm]; norm_num
  have hs0 : s ≠ 0 := by
    intro h0
    have h1 : ‖s‖ = 0 := by rw [h0, norm_zero]
    rw [hnorm] at h1
    norm_num at h1
  let d : DifferentialGeometry.Topology.OrientedBallChart M :=
    c.affine s (1 / 8) (by norm_num) hs
  have hdisj : Disjoint (c.chart '' Metric.closedBall (0 : ThreeSpace) 1)
      (d.chart '' Metric.closedBall (0 : ThreeSpace) 1) :=
    disjoint_chart_image_closedBall_affine c s (1 / 8) (by norm_num) hs hbig
  have hne : d.chart (0 : ThreeSpace) ≠ c.chart (0 : ThreeSpace) :=
    DifferentialGeometry.Topology.affine_chart_zero_ne c s (1 / 8)
      (by norm_num) hs hs0
  let e : Fin 2 → OrientedBallEmbedding M.Carrier M.orientation :=
    fun i => if i = 0 then OrientedBallEmbedding.ofOrientedBallChart c
      else OrientedBallEmbedding.ofOrientedBallChart d
  let e' : Fin 2 → OrientedBallEmbedding M.Carrier M.orientation :=
    fun i => if i = 0 then OrientedBallEmbedding.ofOrientedBallChart d
      else OrientedBallEmbedding.ofOrientedBallChart c
  have h0 : e 0 = OrientedBallEmbedding.ofOrientedBallChart c := by simp [e]
  have h1 : e 1 = OrientedBallEmbedding.ofOrientedBallChart d := by simp [e]
  have h1' : e' 1 = OrientedBallEmbedding.ofOrientedBallChart c := by simp [e']
  have h0' : e' 0 = OrientedBallEmbedding.ofOrientedBallChart d := by simp [e']
  have hchartc : (OrientedBallEmbedding.ofOrientedBallChart c).chart = c.chart := rfl
  have hchartd : (OrientedBallEmbedding.ofOrientedBallChart d).chart = d.chart := rfl
  have hswap : (fun k : Fin 2 =>
      if k = 0 then e 1 else if k = 1 then e 0 else e k) = e' := by
    funext k
    fin_cases k <;> simp [h0, h1, h0', h1']
  have hdisj_e : Pairwise fun i j : Fin 2 =>
      Disjoint ((e i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
        ((e j).chart '' Metric.closedBall (0 : ThreeSpace) 1) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa [h0, h1, hchartc, hchartd] using hdisj
    · simpa [h0, h1, hchartc, hchartd] using hdisj.symm
    · exact absurd rfl hij
  have hdisj_e' : Pairwise fun i j : Fin 2 =>
      Disjoint ((e' i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
        ((e' j).chart '' Metric.closedBall (0 : ThreeSpace) 1) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa [h0', h1', hchartc, hchartd] using hdisj.symm
    · simpa [h0', h1', hchartc, hchartd] using hdisj
    · exact absurd rfl hij
  refine ⟨e, e', ?_, ?_, ?_⟩
  · exact hdisj_e
  · exact hdisj_e'
  · rw [← hswap]
    refine not_supportedBallEmbeddingIsotopy_swap e 0 1 (by decide) ?_
    simpa [h0, h1, hchartc, hchartd] using hne.symm

theorem not_forall_supportedBallEmbeddingIsotopy :
    ¬ (∀ (ι : Type) [Fintype ι] (U : Type) [TopologicalSpace U]
        [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
        (o : ManifoldOrientation ThreeModel U 3) (e e' : ι → OrientedBallEmbedding U o),
        SupportedBallEmbeddingIsotopy ι U o e e') := by
  rintro h
  obtain ⟨e, e', -, -, hbad⟩ := not_supportedBallEmbeddingIsotopy_standardThreeSphere
  exact hbad (h (Fin 2) _ _ e e')

theorem not_forall_supportedBallEmbeddingIsotopy_universal :
    ¬ (∀ (ι : Type u) [Fintype ι] (U : Type u) [TopologicalSpace U]
        [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U] [T2Space U] [ConnectedSpace U]
        (o : ManifoldOrientation ThreeModel U 3) (e e' : ι → OrientedBallEmbedding U o),
        SupportedBallEmbeddingIsotopy ι U o e e') := by
  rintro h
  let M : DifferentialGeometry.Topology.ClosedOrientedManifold.{u} 3 :=
    DifferentialGeometry.Topology.standardThreeSphereLift.{u}.toClosedOrientedManifold
  let c : DifferentialGeometry.Topology.OrientedBallChart M :=
    DifferentialGeometry.Topology.orientedBallChart
      DifferentialGeometry.Topology.standardThreeSphereLift.{u}
  set s : ThreeSpace := (3 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with hsdef
  have hnorm : ‖s‖ = 3 / 2 := by
    rw [hsdef, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    simp
  have hs : ‖s‖ + 2 * (1 / 8 : ℝ) ≤ 2 := by rw [hnorm]; norm_num
  have hbig : 1 + (1 / 8 : ℝ) < ‖s‖ := by rw [hnorm]; norm_num
  have hs0 : s ≠ 0 := by
    intro h0
    have h1 : ‖s‖ = 0 := by rw [h0, norm_zero]
    rw [hnorm] at h1
    norm_num at h1
  let d : DifferentialGeometry.Topology.OrientedBallChart M :=
    c.affine s (1 / 8) (by norm_num) hs
  have hne : d.chart (0 : ThreeSpace) ≠ c.chart (0 : ThreeSpace) :=
    DifferentialGeometry.Topology.affine_chart_zero_ne c s (1 / 8) (by norm_num) hs hs0
  let e : ULift.{u, 0} (Fin 2) → OrientedBallEmbedding M.Carrier M.orientation :=
    fun i => if i.down = 0 then OrientedBallEmbedding.ofOrientedBallChart c
      else OrientedBallEmbedding.ofOrientedBallChart d
  let e' : ULift.{u, 0} (Fin 2) → OrientedBallEmbedding M.Carrier M.orientation :=
    fun i => if i.down = 0 then OrientedBallEmbedding.ofOrientedBallChart d
      else OrientedBallEmbedding.ofOrientedBallChart c
  have hswap : (fun k : ULift.{u, 0} (Fin 2) => if k = ULift.up 0 then e (ULift.up 1)
      else if k = ULift.up 1 then e (ULift.up 0) else e k) = e' := by
    funext k
    obtain ⟨n⟩ := k
    fin_cases n <;> simp [e, e']
  have hfrontier := h (ULift.{u, 0} (Fin 2)) M.Carrier M.orientation e e'
  rw [← hswap] at hfrontier
  refine not_supportedBallEmbeddingIsotopy_swap e (ULift.up 0) (ULift.up 1) (by simp) ?_ hfrontier
  have h0 : e (ULift.up 0) = OrientedBallEmbedding.ofOrientedBallChart c := by simp [e]
  have h1 : e (ULift.up 1) = OrientedBallEmbedding.ofOrientedBallChart d := by simp [e]
  have hchartc : (OrientedBallEmbedding.ofOrientedBallChart c).chart = c.chart := rfl
  have hchartd : (OrientedBallEmbedding.ofOrientedBallChart d).chart = d.chart := rfl
  simpa [h0, h1, hchartc, hchartd] using hne.symm

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/BallEmbeddingIsotopyObstruction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/BallEmbeddingFamilyStraightening.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Topology
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology (BallChart)

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

private def ballChartComp {U : Type u} [TopologicalSpace U] [ChartedSpace ThreeSpace U]
    (c : BallChart 3 (𝓡 3) U) (Φ : Diffeomorph ThreeModel ThreeModel U U ∞) :
    BallChart 3 (𝓡 3) U where
  chart := c.chart.trans Φ.toPartialDiffeomorph
  closedBall_subset_source := fun _ hx => ⟨c.closedBall_subset_source hx, trivial⟩

private lemma ballChartComp_chart_apply {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] (c : BallChart 3 (𝓡 3) U)
    (Φ : Diffeomorph ThreeModel ThreeModel U U ∞) (x : ThreeSpace) :
    (ballChartComp c Φ).chart x = Φ (c.chart x) := by
  change (c.chart.trans Φ.toPartialDiffeomorph).toPartialEquiv.toFun x = Φ (c.chart x)
  rw [PartialDiffeomorph.trans_toPartialEquiv, OpenPartialHomeomorph.trans_toPartialEquiv,
    PartialEquiv.trans_apply]
  rfl

private lemma ballChartComp_chart_image {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] (c : BallChart 3 (𝓡 3) U)
    (Φ : Diffeomorph ThreeModel ThreeModel U U ∞) (s : Set ThreeSpace) :
    (ballChartComp c Φ).chart '' s = Φ '' (c.chart '' s) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨c.chart x, ⟨x, hx, rfl⟩, (ballChartComp_chart_apply c Φ x).symm⟩
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, ballChartComp_chart_apply c Φ x⟩

def ballChartIsotopicAwayFromCompact {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] (b b' : BallChart 3 (𝓡 3) U) (C : Set U) : Prop :=
  ∃ (J : ℝ → Diffeomorph ThreeModel ThreeModel U U ∞) (K : Set U),
    IsCompact K ∧ Disjoint K C ∧ J 0 = Diffeomorph.refl ThreeModel U ∞ ∧
    ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞ (fun q : ℝ × U => J q.1 q.2) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
      (fun q : ℝ × U => (J q.1).symm q.2) ∧
    (∀ t, Set.EqOn (J t) (id : U → U) Kᶜ) ∧
    (∀ t, Set.EqOn (J t).symm (id : U → U) Kᶜ) ∧
    ∀ x ∈ Metric.closedBall (0 : ThreeSpace) 1, J 1 (b.chart x) = b'.chart x

def ballChartStraighteningAwayFromCompact : Prop :=
  ∀ (U : Type u) [TopologicalSpace U] [ChartedSpace ThreeSpace U]
    [IsManifold ThreeModel ∞ U] (b b' : BallChart 3 (𝓡 3) U) (C : Set U),
    IsCompact C →
    Disjoint (b.chart '' Metric.closedBall (0 : ThreeSpace) 1) C →
    Disjoint (b'.chart '' Metric.closedBall (0 : ThreeSpace) 1) C →
    ballChartIsotopicAwayFromCompact b b' C

private def ambientIsotopyConcat {U : Type u} [TopologicalSpace U] [ChartedSpace ThreeSpace U]
    (J J' : ℝ → Diffeomorph ThreeModel ThreeModel U U ∞) :
    ℝ → Diffeomorph ThreeModel ThreeModel U U ∞ :=
  fun t => (J (Real.smoothTransition t)).trans (J' (Real.smoothTransition t))

private lemma ambientIsotopyConcat_zero {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] (J J' : ℝ → Diffeomorph ThreeModel ThreeModel U U ∞)
    (hJ : J 0 = Diffeomorph.refl ThreeModel U ∞)
    (hJ' : J' 0 = Diffeomorph.refl ThreeModel U ∞) :
    ambientIsotopyConcat J J' 0 = Diffeomorph.refl ThreeModel U ∞ := by
  change (J (Real.smoothTransition 0)).trans (J' (Real.smoothTransition 0)) = _
  rw [Real.smoothTransition.zero, hJ, hJ', Diffeomorph.refl_trans]

private lemma contMDiff_ambientIsotopyConcat {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] (J J' : ℝ → Diffeomorph ThreeModel ThreeModel U U ∞)
    (hJ : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞ (fun q : ℝ × U => J q.1 q.2))
    (hJ' : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
      (fun q : ℝ × U => J' q.1 q.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
      (fun q : ℝ × U => ambientIsotopyConcat J J' q.1 q.2) := by
  have hσ : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × U => Real.smoothTransition q.1) :=
    (Real.smoothTransition.contDiff.contMDiff).comp contMDiff_fst
  have h₁ : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
      (fun q : ℝ × U => J (Real.smoothTransition q.1) q.2) :=
    hJ.comp (hσ.prodMk contMDiff_snd)
  have h₂ : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
      (fun q : ℝ × U => J' (Real.smoothTransition q.1)
        (J (Real.smoothTransition q.1) q.2)) :=
    hJ'.comp (hσ.prodMk h₁)
  exact h₂

private lemma contMDiff_ambientIsotopyConcat_symm {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] (J J' : ℝ → Diffeomorph ThreeModel ThreeModel U U ∞)
    (hJ : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
      (fun q : ℝ × U => (J q.1).symm q.2))
    (hJ' : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
      (fun q : ℝ × U => (J' q.1).symm q.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
      (fun q : ℝ × U => (ambientIsotopyConcat J J' q.1).symm q.2) := by
  have hσ : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × U => Real.smoothTransition q.1) :=
    (Real.smoothTransition.contDiff.contMDiff).comp contMDiff_fst
  have h₁ : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
      (fun q : ℝ × U => (J' (Real.smoothTransition q.1)).symm q.2) :=
    hJ'.comp (hσ.prodMk contMDiff_snd)
  have h₂ : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
      (fun q : ℝ × U => (J (Real.smoothTransition q.1)).symm
        ((J' (Real.smoothTransition q.1)).symm q.2)) :=
    hJ.comp (hσ.prodMk h₁)
  exact h₂

private lemma ambientIsotopyConcat_apply_eq_of_notMem {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] (J J' : ℝ → Diffeomorph ThreeModel ThreeModel U U ∞)
    {K K' : Set U} (hJ : ∀ t, Set.EqOn (J t) (id : U → U) Kᶜ)
    (hJ' : ∀ t, Set.EqOn (J' t) (id : U → U) K'ᶜ) {t : ℝ} {x : U}
    (hx : x ∉ K ∪ K') : ambientIsotopyConcat J J' t x = x := by
  have hxK : x ∉ K := fun h => hx (Or.inl h)
  have hxK' : x ∉ K' := fun h => hx (Or.inr h)
  have h1 : J (Real.smoothTransition t) x = x := hJ _ hxK
  have h2 : J' (Real.smoothTransition t) x = x := hJ' _ hxK'
  change J' (Real.smoothTransition t) (J (Real.smoothTransition t) x) = x
  rw [h1, h2]

private lemma ambientIsotopyConcat_symm_apply_eq_of_notMem {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] (J J' : ℝ → Diffeomorph ThreeModel ThreeModel U U ∞)
    {K K' : Set U} (hJ : ∀ t, Set.EqOn (J t).symm (id : U → U) Kᶜ)
    (hJ' : ∀ t, Set.EqOn (J' t).symm (id : U → U) K'ᶜ) {t : ℝ} {x : U}
    (hx : x ∉ K ∪ K') : (ambientIsotopyConcat J J' t).symm x = x := by
  have hxK : x ∉ K := fun h => hx (Or.inl h)
  have hxK' : x ∉ K' := fun h => hx (Or.inr h)
  have h1 : (J' (Real.smoothTransition t)).symm x = x := hJ' _ hxK'
  have h2 : (J (Real.smoothTransition t)).symm x = x := hJ _ hxK
  change (J (Real.smoothTransition t)).symm ((J' (Real.smoothTransition t)).symm x) = x
  rw [h1, h2]

theorem BallEmbeddingAmbientIsotopic.trans {ι : Type u} {U : Type u}
    [TopologicalSpace U] [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    {o : ManifoldOrientation ThreeModel U 3} {e e' e'' : ι → OrientedBallEmbedding U o}
    (h : BallEmbeddingAmbientIsotopic ι U o e e')
    (h' : BallEmbeddingAmbientIsotopic ι U o e' e'') :
    BallEmbeddingAmbientIsotopic ι U o e e'' := by
  obtain ⟨J, hJ0, hJc, hJi, K, hK, hKfix, hKfixi, r, hr0, hr1, hJmatch⟩ := h
  obtain ⟨J', hJ'0, hJ'c, hJ'i, K', hK', hK'fix, hK'fixi, r', hr'0, hr'1, hJ'match⟩ := h'
  refine ⟨ambientIsotopyConcat J J', ambientIsotopyConcat_zero J J' hJ0 hJ'0,
    contMDiff_ambientIsotopyConcat J J' hJc hJ'c, contMDiff_ambientIsotopyConcat_symm J J' hJi hJ'i,
    K ∪ K', hK.union hK', ?_, ?_, min r r', lt_min hr0 hr'0, (min_le_left r r').trans hr1,
    fun i x hx => ?_⟩
  · intro t x hx
    exact ambientIsotopyConcat_apply_eq_of_notMem J J' hKfix hK'fix hx
  · intro t x hx
    exact ambientIsotopyConcat_symm_apply_eq_of_notMem J J' hKfixi hK'fixi hx
  · change J' (Real.smoothTransition 1) (J (Real.smoothTransition 1) ((e i).chart x)) =
      (e'' i).chart x
    rw [Real.smoothTransition.one,
      hJmatch i x (Metric.closedBall_subset_closedBall (min_le_left _ _) hx),
      hJ'match i x (Metric.closedBall_subset_closedBall (min_le_right _ _) hx)]


private lemma exists_ambientIsotopy_matching_finset
    (h : ballChartStraighteningAwayFromCompact.{u}) {ι : Type u} {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U] (E E' : ι → BallChart 3 (𝓡 3) U)
    (hdisj : ∀ i j, i ≠ j →
      Disjoint ((E i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
        ((E j).chart '' Metric.closedBall (0 : ThreeSpace) 1))
    (hdisj' : ∀ i j, i ≠ j →
      Disjoint ((E' i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
        ((E' j).chart '' Metric.closedBall (0 : ThreeSpace) 1))
    (l : Finset ι) :
    ∃ (H : ℝ → Diffeomorph ThreeModel ThreeModel U U ∞) (K : Set U),
      H 0 = Diffeomorph.refl ThreeModel U ∞ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞ (fun q : ℝ × U => H q.1 q.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
        (fun q : ℝ × U => (H q.1).symm q.2) ∧
      IsCompact K ∧
      (∀ t, Set.EqOn (H t) (id : U → U) Kᶜ) ∧
      (∀ t, Set.EqOn (H t).symm (id : U → U) Kᶜ) ∧
      ∀ i ∈ l, ∀ x ∈ Metric.closedBall (0 : ThreeSpace) 1,
        H 1 ((E i).chart x) = (E' i).chart x := by
  classical
  revert E E'
  refine Finset.induction_on l ?_ ?_
  · intro E E' hdisj hdisj'
    exact ⟨fun _ => Diffeomorph.refl ThreeModel U ∞, ∅, rfl, contMDiff_snd, contMDiff_snd,
      isCompact_empty, (fun _ _ _ => rfl), (fun _ _ _ => rfl), fun i hi => by simp at hi⟩
  · intro a l ha ih E E' hdisj hdisj'
    obtain ⟨H, K, hH0, hHc, hHi, hK, hKfix, hKfixi, hmatch⟩ := ih E E' hdisj hdisj'
    let Ba : BallChart 3 (𝓡 3) U := ballChartComp (E a) (H 1)
    let C : Set U := ⋃ i : {i : ι // i ∈ l},
      (E' i.1).chart '' Metric.closedBall (0 : ThreeSpace) 1
    have hC : IsCompact C := by
      change IsCompact (⋃ i : {i : ι // i ∈ l},
        (E' i.1).chart '' Metric.closedBall (0 : ThreeSpace) 1)
      exact @isCompact_iUnion U _ {i : ι // i ∈ l}
        (fun i => (E' i.1).chart '' Metric.closedBall (0 : ThreeSpace) 1)
        (Finset.finite_toSet l).to_subtype (fun i => (E' i.1).isCompact_closedBall_image)
    have hCmem {y : U} (hy : y ∈ C) :
        ∃ i : {i : ι // i ∈ l}, ∃ x ∈ Metric.closedBall (0 : ThreeSpace) 1,
          (E' i.1).chart x = y := by
      simpa only [C, Set.mem_iUnion, Set.mem_image] using hy
    have hCmem' (i : ι) (hi : i ∈ l) {x : ThreeSpace}
        (hx : x ∈ Metric.closedBall (0 : ThreeSpace) 1) : (E' i).chart x ∈ C := by
      simp only [C, Set.mem_iUnion, Set.mem_image]
      exact ⟨⟨i, hi⟩, x, hx, rfl⟩
    have himg (i : ι) (hi : i ∈ l) :
        (E' i).chart '' Metric.closedBall (0 : ThreeSpace) 1 =
          H 1 '' ((E i).chart '' Metric.closedBall (0 : ThreeSpace) 1) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(E i).chart x, ⟨x, hx, rfl⟩, hmatch i hi x hx⟩
      · rintro ⟨z, ⟨x, hx, rfl⟩, hzy⟩
        exact ⟨x, hx, (hmatch i hi x hx).symm.trans hzy⟩
    have hBa : Ba.chart '' Metric.closedBall (0 : ThreeSpace) 1 =
        H 1 '' ((E a).chart '' Metric.closedBall (0 : ThreeSpace) 1) :=
      ballChartComp_chart_image (E a) (H 1) _
    have hdisjBa : Disjoint (Ba.chart '' Metric.closedBall (0 : ThreeSpace) 1) C := by
      rw [hBa, Set.disjoint_left]
      intro y hy hyC
      obtain ⟨u, hu, rfl⟩ := hy
      obtain ⟨i, x, hx, hxy⟩ := hCmem hyC
      have hmem : H 1 u ∈ (E' i.1).chart '' Metric.closedBall (0 : ThreeSpace) 1 := by
        rw [← hxy]
        exact ⟨x, hx, rfl⟩
      rw [himg i.1 i.2] at hmem
      obtain ⟨v, hv, hvEq⟩ := hmem
      have hvu : v = u := (H 1).injective hvEq
      have hu' : u ∈ (E i.1).chart '' Metric.closedBall (0 : ThreeSpace) 1 := by
        rw [← hvu]
        exact hv
      exact Set.disjoint_left.mp (hdisj a i.1 (fun heq => ha (heq ▸ i.2))) hu hu'
    have hdisjBb : Disjoint ((E' a).chart '' Metric.closedBall (0 : ThreeSpace) 1) C := by
      rw [Set.disjoint_left]
      intro y hy hyC
      obtain ⟨i, x, hx, hxy⟩ := hCmem hyC
      exact Set.disjoint_left.mp (hdisj' a i.1 (fun heq => ha (heq ▸ i.2))) hy (by
        rw [← hxy]
        exact ⟨x, hx, rfl⟩)
    obtain ⟨J, K', hK', hKC, hJ0, hJc, hJi, hKfix', hKfixi', hJmatch⟩ :=
      h U Ba (E' a) C hC hdisjBa hdisjBb
    refine ⟨ambientIsotopyConcat H J, K ∪ K', ambientIsotopyConcat_zero H J hH0 hJ0,
      contMDiff_ambientIsotopyConcat H J hHc hJc,
      contMDiff_ambientIsotopyConcat_symm H J hHi hJi, hK.union hK', ?_, ?_, ?_⟩
    · intro t x hx
      exact ambientIsotopyConcat_apply_eq_of_notMem H J hKfix hKfix' hx
    · intro t x hx
      exact ambientIsotopyConcat_symm_apply_eq_of_notMem H J hKfixi hKfixi' hx
    · intro i hi x hx
      rw [Finset.mem_insert] at hi
      rcases hi with hia | hi
      · rw [hia]
        change J (Real.smoothTransition 1) (H (Real.smoothTransition 1) ((E a).chart x)) =
          (E' a).chart x
        rw [Real.smoothTransition.one, ← ballChartComp_chart_apply (E a) (H 1) x, hJmatch x hx]
      · change J (Real.smoothTransition 1) (H (Real.smoothTransition 1) ((E i).chart x)) =
          (E' i).chart x
        rw [Real.smoothTransition.one, hmatch i hi x hx]
        exact hKfix' 1 (fun hmem => Set.disjoint_left.mp hKC hmem (hCmem' i hi hx))

theorem ballEmbeddingAmbientIsotopic_of_ballChartStraighteningAwayFromCompact
    (h : ballChartStraighteningAwayFromCompact.{u}) {ι : Type u} [Finite ι] {U : Type u}
    [TopologicalSpace U] [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    (o : ManifoldOrientation ThreeModel U 3) (e e' : ι → OrientedBallEmbedding U o)
    (he : ∀ i j, i ≠ j →
      Disjoint ((e i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
        ((e j).chart '' Metric.closedBall (0 : ThreeSpace) 1))
    (he' : ∀ i j, i ≠ j →
      Disjoint ((e' i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
        ((e' j).chart '' Metric.closedBall (0 : ThreeSpace) 1)) :
    BallEmbeddingAmbientIsotopic ι U o e e' := by
  let s : Finset ι := Set.finite_univ.toFinset
  have hs : ∀ i, i ∈ s := fun i => by simp [s]
  let E : ι → BallChart 3 (𝓡 3) U :=
    fun i => ⟨(e i).chart, (e i).closedBall_subset_source⟩
  let E' : ι → BallChart 3 (𝓡 3) U :=
    fun i => ⟨(e' i).chart, (e' i).closedBall_subset_source⟩
  have hE : ∀ i, (E i).chart = (e i).chart := fun _ => rfl
  have hE' : ∀ i, (E' i).chart = (e' i).chart := fun _ => rfl
  have hdisj : ∀ i j, i ≠ j →
      Disjoint ((E i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
        ((E j).chart '' Metric.closedBall (0 : ThreeSpace) 1) := by
    intro i j hij
    rw [hE i, hE j]
    exact he i j hij
  have hdisj' : ∀ i j, i ≠ j →
      Disjoint ((E' i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
        ((E' j).chart '' Metric.closedBall (0 : ThreeSpace) 1) := by
    intro i j hij
    rw [hE' i, hE' j]
    exact he' i j hij
  obtain ⟨H, K, hH0, hHc, hHi, hK, hKfix, hKfixi, hmatch⟩ :=
    exists_ambientIsotopy_matching_finset h E E' hdisj hdisj' s
  refine ⟨H, hH0, hHc, hHi, K, hK, hKfix, hKfixi, 1, by norm_num, le_rfl, fun i x hx => ?_⟩
  exact hmatch i (hs i) x hx

theorem ballEmbeddingIsotopy_of_ballChartStraighteningAwayFromCompact
    (h : ballChartStraighteningAwayFromCompact.{u}) : ballEmbeddingIsotopy.{u} := by
  rw [ballEmbeddingIsotopy_iff_ambientIsotopic]
  intro ι _ U _ _ _ _ _ o e e' he he'
  exact ballEmbeddingAmbientIsotopic_of_ballChartStraighteningAwayFromCompact h o e e' he he'


theorem ballChartIsotopicAwayFromCompact_self {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] (b : BallChart 3 (𝓡 3) U) :
    ballChartIsotopicAwayFromCompact b b ∅ := by
  refine ⟨fun _ => Diffeomorph.refl ThreeModel U ∞, ∅, isCompact_empty, by simp, rfl,
    contMDiff_snd, contMDiff_snd, ?_, ?_, ?_⟩
  · intro t x hx
    rfl
  · intro t x hx
    rfl
  · intro x hx
    rfl

theorem ballChartIsotopicAwayFromCompact_affine {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] [T2Space U]
    (c : BallChart 3 (𝓡 3) U) (hr : 0 < Real.exp (-1))
    (hs : ‖(0 : ThreeSpace)‖ + 2 * Real.exp (-1) ≤ 2) :
    ballChartIsotopicAwayFromCompact c (c.affine 0 (Real.exp (-1)) hr hs) ∅ := by
  obtain ⟨J, hJc, hJi, hJ0, hJrad, K, hK, -, -, hKfix⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_diffeomorphs_contracting_embedded_closedBall
      (φ := c.chart) (r := 2) (by norm_num) c.closedBall_subset_source isOpen_univ
      (subset_univ _)
  refine ⟨J, K, hK, by simp, hJ0, hJc, hJi, (fun t x hx => (hKfix t x hx).1),
    (fun t x hx => (hKfix t x hx).2), fun x hx => ?_⟩
  rw [BallChart.affine_apply c 0 (Real.exp (-1)) hr hs x, zero_add]
  exact hJrad 1 x zero_le_one (Metric.closedBall_subset_closedBall (by norm_num) hx)


theorem not_ballEmbeddingAmbientIsotopy : ¬ ballEmbeddingAmbientIsotopy.{u} := by
  intro h
  let M : DifferentialGeometry.Topology.ClosedOrientedManifold.{u} 3 :=
    DifferentialGeometry.Topology.standardThreeSphereLift.{u}.toClosedOrientedManifold
  let c : DifferentialGeometry.Topology.OrientedBallChart M :=
    DifferentialGeometry.Topology.orientedBallChart
      DifferentialGeometry.Topology.standardThreeSphereLift.{u}
  set s : ThreeSpace := (3 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with hsdef
  set s' : ThreeSpace := (3 / 2 : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) with hs'def
  set z : ThreeSpace := (7 / 5 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with hzdef
  set x : ThreeSpace := (-(2 / 5) : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with hxdef
  have hnorm : ‖s‖ = 3 / 2 := by
    rw [hsdef, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    simp
  have hnorm' : ‖s'‖ = 3 / 2 := by
    rw [hs'def, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    simp
  have hznorm : ‖z‖ = 7 / 5 := by
    rw [hzdef, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 5)]
    simp
  have hxnorm : ‖x‖ = 2 / 5 := by
    rw [hxdef, norm_smul]
    simp
  have hr : (0 : ℝ) < 1 / 4 := by norm_num
  have hs : ‖s‖ + 2 * (1 / 4 : ℝ) ≤ 2 := by rw [hnorm]; norm_num
  have hs' : ‖s'‖ + 2 * (1 / 4 : ℝ) ≤ 2 := by rw [hnorm']; norm_num
  have hbig : 1 + (1 / 4 : ℝ) < ‖s‖ := by rw [hnorm]; norm_num
  have hbig' : 1 + (1 / 4 : ℝ) < ‖s'‖ := by rw [hnorm']; norm_num
  let d : DifferentialGeometry.Topology.OrientedBallChart M := c.affine s (1 / 4) hr hs
  let d' : DifferentialGeometry.Topology.OrientedBallChart M := c.affine s' (1 / 4) hr hs'
  let eFin : Fin 2 → OrientedBallEmbedding M.Carrier M.orientation :=
    fun i => if i = 0 then OrientedBallEmbedding.ofOrientedBallChart c
      else OrientedBallEmbedding.ofOrientedBallChart d
  let eFin' : Fin 2 → OrientedBallEmbedding M.Carrier M.orientation :=
    fun i => if i = 0 then OrientedBallEmbedding.ofOrientedBallChart c
      else OrientedBallEmbedding.ofOrientedBallChart d'
  let e : ULift.{u, 0} (Fin 2) → OrientedBallEmbedding M.Carrier M.orientation :=
    fun i => eFin i.down
  let e' : ULift.{u, 0} (Fin 2) → OrientedBallEmbedding M.Carrier M.orientation :=
    fun i => eFin' i.down
  have hchartc : (OrientedBallEmbedding.ofOrientedBallChart c).chart = c.chart := rfl
  have hchartd : (OrientedBallEmbedding.ofOrientedBallChart d).chart = d.chart := rfl
  have hchartd' : (OrientedBallEmbedding.ofOrientedBallChart d').chart = d'.chart := rfl
  have hdisjc : Disjoint (c.chart '' Metric.closedBall (0 : ThreeSpace) 1)
      (d.chart '' Metric.closedBall (0 : ThreeSpace) 1) :=
    disjoint_chart_image_closedBall_affine c s (1 / 4) hr hs hbig
  have hdisjc' : Disjoint (c.chart '' Metric.closedBall (0 : ThreeSpace) 1)
      (d'.chart '' Metric.closedBall (0 : ThreeSpace) 1) :=
    disjoint_chart_image_closedBall_affine c s' (1 / 4) hr hs' hbig'
  have he0 : eFin 0 = OrientedBallEmbedding.ofOrientedBallChart c := by simp [eFin]
  have he1 : eFin 1 = OrientedBallEmbedding.ofOrientedBallChart d := by simp [eFin]
  have he0' : eFin' 0 = OrientedBallEmbedding.ofOrientedBallChart c := by simp [eFin']
  have he1' : eFin' 1 = OrientedBallEmbedding.ofOrientedBallChart d' := by simp [eFin']
  have hdisjFin : Pairwise fun i j : Fin 2 =>
      Disjoint ((eFin i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
        ((eFin j).chart '' Metric.closedBall (0 : ThreeSpace) 1) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa [he0, he1, hchartc, hchartd] using hdisjc
    · simpa [he0, he1, hchartc, hchartd] using hdisjc.symm
    · exact absurd rfl hij
  have hdisjFin' : Pairwise fun i j : Fin 2 =>
      Disjoint ((eFin' i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
        ((eFin' j).chart '' Metric.closedBall (0 : ThreeSpace) 1) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa [he0', he1', hchartc, hchartd'] using hdisjc'
    · simpa [he0', he1', hchartc, hchartd'] using hdisjc'.symm
    · exact absurd rfl hij
  have hdisj : Pairwise fun i j : ULift.{u, 0} (Fin 2) =>
      Disjoint ((e i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
        ((e j).chart '' Metric.closedBall (0 : ThreeSpace) 1) :=
    fun i j hij => hdisjFin (i := i.down) (j := j.down) fun hd => hij (ULift.down_injective hd)
  have hdisj' : Pairwise fun i j : ULift.{u, 0} (Fin 2) =>
      Disjoint ((e' i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
        ((e' j).chart '' Metric.closedBall (0 : ThreeSpace) 1) :=
    fun i j hij => hdisjFin' (i := i.down) (j := j.down) fun hd => hij (ULift.down_injective hd)
  obtain ⟨H, -, -, -, -, K, -, -, -, hball⟩ :=
    h (ULift.{u, 0} (Fin 2)) M.Carrier M.orientation e e' hdisj hdisj'
  have he1e : e (ULift.up 1) = OrientedBallEmbedding.ofOrientedBallChart d := by
    simp [e, eFin]
  have he0e : e (ULift.up 0) = OrientedBallEmbedding.ofOrientedBallChart c := by
    simp [e, eFin]
  have he1'e : e' (ULift.up 1) = OrientedBallEmbedding.ofOrientedBallChart d' := by
    simp [e', eFin']
  have he0'e : e' (ULift.up 0) = OrientedBallEmbedding.ofOrientedBallChart c := by
    simp [e', eFin']
  have hz2 : z ∈ Metric.closedBall (0 : ThreeSpace) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right, hznorm]
    norm_num
  have hx2 : x ∈ Metric.closedBall (0 : ThreeSpace) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right, hxnorm]
    norm_num
  have hvec : s + (1 / 4 : ℝ) • x = z := by
    rw [hsdef, hxdef, hzdef]
    simp only [smul_smul, ← add_smul]
    norm_num
  have hsame : (e (ULift.up 1)).chart x = (e (ULift.up 0)).chart z := by
    rw [he1e, he0e, hchartd, hchartc,
      DifferentialGeometry.Topology.OrientedBallChart.affine_apply c s (1 / 4) hr hs x, hvec]
  have hEq : (e' (ULift.up 1)).chart x = (e' (ULift.up 0)).chart z := by
    have h1 := hball (ULift.up 1) x hx2
    have h0 := hball (ULift.up 0) z hz2
    rw [hsame] at h1
    exact h1.symm.trans h0
  have hsrc : s' + (1 / 4 : ℝ) • x ∈ c.chart.source := by
    apply c.closedBall_subset_source
    rw [Metric.mem_closedBall, dist_zero_right]
    have hquarter : ‖(1 / 4 : ℝ) • x‖ = (1 / 4) * ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    calc ‖s' + (1 / 4 : ℝ) • x‖ ≤ ‖s'‖ + ‖(1 / 4 : ℝ) • x‖ := norm_add_le _ _
      _ = ‖s'‖ + (1 / 4) * ‖x‖ := by rw [hquarter]
      _ ≤ 3 / 2 + (1 / 4) * (2 / 5) := by rw [hnorm', hxnorm]
      _ ≤ 2 := by norm_num
  have hsrc0 : z ∈ c.chart.source := by
    apply c.closedBall_subset_source
    rw [Metric.mem_closedBall, dist_zero_right, hznorm]
    norm_num
  rw [he1'e, he0'e, hchartd', hchartc,
    DifferentialGeometry.Topology.OrientedBallChart.affine_apply c s' (1 / 4) hr hs' x] at hEq
  have hvec' : s' + (1 / 4 : ℝ) • x = z :=
    c.chart.toPartialEquiv.injOn hsrc hsrc0 hEq
  have hne : s' + (1 / 4 : ℝ) • x ≠ z := by
    intro hcontra
    have hc := congrArg (fun y : ThreeSpace => y 1) hcontra
    rw [hs'def, hxdef, hzdef] at hc
    simp at hc
  exact hne hvec'

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/BallEmbeddingFamilyStraightening.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/OrientedBallChartStraightening.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Metric Filter Topology
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology (BallChart)

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

def OrientedBallEmbedding.toBallChart {U : Type u} [TopologicalSpace U] [ChartedSpace ThreeSpace U]
    [IsManifold ThreeModel ∞ U] {o : ManifoldOrientation ThreeModel U 3}
    (e : OrientedBallEmbedding U o) : BallChart 3 (𝓡 3) U where
  chart := e.chart
  closedBall_subset_source := e.closedBall_subset_source

theorem OrientedBallEmbedding.comp_chart_apply {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    {o : ManifoldOrientation ThreeModel U 3} (e : OrientedBallEmbedding U o)
    (Φ : Diffeomorph ThreeModel ThreeModel U U ∞) (x : ThreeSpace) :
    (e.chart.trans Φ.toPartialDiffeomorph) x = Φ (e.chart x) := by
  change (e.chart.toOpenPartialHomeomorph.trans
    Φ.toPartialDiffeomorph.toOpenPartialHomeomorph) x = Φ (e.chart x)
  rw [OpenPartialHomeomorph.trans_apply]
  rfl

theorem OrientedBallEmbedding.preserves_orientation_comp {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    {o : ManifoldOrientation ThreeModel U 3} (e : OrientedBallEmbedding U o)
    (Φ : Diffeomorph ThreeModel ThreeModel U U ∞) (hΦ : Φ.preservesOrientation o o) :
    ∀ x, ∀ hx : x ∈ (e.chart.trans Φ.toPartialDiffeomorph).source,
      Orientation.map (Fin 3)
        (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
          (PartialDiffeomorph.isLocalDiffeomorphAt ThreeModel ThreeModel ∞
            (e.chart.trans Φ.toPartialDiffeomorph) hx) (by simp)).toLinearEquiv
        (((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map
          (NormedSpace.fromTangentSpace x).symm.toLinearEquiv).orientation) =
      o.orientation ((e.chart.trans Φ.toPartialDiffeomorph) x) := by
  intro x hx
  have hxsrc : x ∈ e.chart.source := by
    change x ∈ (e.chart.toOpenPartialHomeomorph.trans
      Φ.toPartialDiffeomorph.toOpenPartialHomeomorph).source at hx
    rw [OpenPartialHomeomorph.trans_source] at hx
    exact hx.1
  let A : TangentSpace ThreeModel x ≃ₗ[ℝ] TangentSpace ThreeModel (e.chart x) :=
    (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
      (PartialDiffeomorph.isLocalDiffeomorphAt ThreeModel ThreeModel ∞ e.chart hxsrc)
      (by simp)).toLinearEquiv
  let B : TangentSpace ThreeModel (e.chart x) ≃ₗ[ℝ]
      TangentSpace ThreeModel (Φ (e.chart x)) :=
    (Φ.mfderivToContinuousLinearEquiv (by simp) (e.chart x)).toLinearEquiv
  have hchain := mfderiv_comp (x := x)
    (f := fun y : ThreeSpace => e.chart y) (g := fun y : U => Φ y)
    (Φ.mdifferentiable (by simp) (e.chart x))
    (PartialDiffeomorph.mdifferentiableAt e.chart (by simp) hxsrc)
  have hchain' : mfderiv ThreeModel ThreeModel (fun y : ThreeSpace => Φ (e.chart y)) x =
      (mfderiv ThreeModel ThreeModel (fun y : U => Φ y) (e.chart x)).comp
        (mfderiv ThreeModel ThreeModel (fun y : ThreeSpace => e.chart y) x) := hchain
  have hL : (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
        (PartialDiffeomorph.isLocalDiffeomorphAt ThreeModel ThreeModel ∞
          (e.chart.trans Φ.toPartialDiffeomorph) hx) (by simp)).toLinearEquiv = A.trans B := by
    apply LinearEquiv.ext
    intro v
    change mfderiv ThreeModel ThreeModel (fun y : ThreeSpace => Φ (e.chart y)) x v = B (A v)
    have hA : A v = mfderiv ThreeModel ThreeModel (fun y : ThreeSpace => e.chart y) x v := rfl
    change mfderiv ThreeModel ThreeModel (fun y : ThreeSpace => Φ (e.chart y)) x v =
      (mfderiv ThreeModel ThreeModel (fun y : U => Φ y) (e.chart x)) (A v)
    rw [hA, DFunLike.congr_fun hchain' v, ContinuousLinearMap.comp_apply]
  have hpres := e.preserves_orientation x hxsrc
  change Orientation.map (Fin 3) A
      (((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map
        (NormedSpace.fromTangentSpace x).symm.toLinearEquiv).orientation) =
    o.orientation (e.chart x) at hpres
  rw [hL, OrientedBallEmbedding.comp_chart_apply e Φ x,
    ← DifferentialGeometry.VectorBundle.map_orientation_trans_between A B, hpres,
    hΦ (e.chart x)]

theorem OrientedBallEmbedding.isCompact_closedBall_image {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    {o : ManifoldOrientation ThreeModel U 3} (e : OrientedBallEmbedding U o) :
    IsCompact (e.chart '' Metric.closedBall (0 : ThreeSpace) 1) :=
  e.toBallChart.isCompact_closedBall_image

def OrientedBallEmbedding.comp {U : Type u} [TopologicalSpace U] [ChartedSpace ThreeSpace U]
    [IsManifold ThreeModel ∞ U] {o : ManifoldOrientation ThreeModel U 3}
    (e : OrientedBallEmbedding U o) (Φ : Diffeomorph ThreeModel ThreeModel U U ∞)
    (hΦ : Φ.preservesOrientation o o) : OrientedBallEmbedding U o where
  chart := e.chart.trans Φ.toPartialDiffeomorph
  closedBall_subset_source := fun _ hx => ⟨e.closedBall_subset_source hx, trivial⟩
  preserves_orientation := e.preserves_orientation_comp Φ hΦ

def orientedBallChartIsotopicAwayFromCompact {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    (o : ManifoldOrientation ThreeModel U 3) (b b' : OrientedBallEmbedding U o) (C : Set U) :
    Prop :=
  ∃ (J : ℝ → Diffeomorph ThreeModel ThreeModel U U ∞) (K : Set U),
    IsCompact K ∧ Disjoint K C ∧ J 0 = Diffeomorph.refl ThreeModel U ∞ ∧
    ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞ (fun q : ℝ × U => J q.1 q.2) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
      (fun q : ℝ × U => (J q.1).symm q.2) ∧
    (∀ t, Set.EqOn (J t) (id : U → U) Kᶜ) ∧
    (∀ t, Set.EqOn (J t).symm (id : U → U) Kᶜ) ∧
    ∀ x ∈ Metric.closedBall (0 : ThreeSpace) 1, J 1 (b.chart x) = b'.chart x

def orientedBallChartStraighteningAwayFromCompact : Prop :=
  ∀ (U : Type u) [TopologicalSpace U] [ChartedSpace ThreeSpace U]
    [IsManifold ThreeModel ∞ U] [T2Space U] [ConnectedSpace U]
    (o : ManifoldOrientation ThreeModel U 3) (b b' : OrientedBallEmbedding U o) (C : Set U),
    IsCompact C →
    Disjoint (b.chart '' Metric.closedBall (0 : ThreeSpace) 1) C →
    Disjoint (b'.chart '' Metric.closedBall (0 : ThreeSpace) 1) C →
    orientedBallChartIsotopicAwayFromCompact o b b' C

def isotopyPreservesOrientation : Prop :=
  ∀ (U : Type u) [TopologicalSpace U] [ChartedSpace ThreeSpace U]
    [IsManifold ThreeModel ∞ U] [T2Space U] [ConnectedSpace U]
    (o : ManifoldOrientation ThreeModel U 3)
    (J : ℝ → Diffeomorph ThreeModel ThreeModel U U ∞),
    J 0 = Diffeomorph.refl ThreeModel U ∞ →
    ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞ (fun q : ℝ × U => J q.1 q.2) →
    ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
      (fun q : ℝ × U => (J q.1).symm q.2) →
    (J 1).preservesOrientation o o

private def orientedIsotopyConcat {U : Type u} [TopologicalSpace U] [ChartedSpace ThreeSpace U]
    (J J' : ℝ → Diffeomorph ThreeModel ThreeModel U U ∞) :
    ℝ → Diffeomorph ThreeModel ThreeModel U U ∞ :=
  fun t => (J (Real.smoothTransition t)).trans (J' (Real.smoothTransition t))

private lemma orientedIsotopyConcat_zero {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] (J J' : ℝ → Diffeomorph ThreeModel ThreeModel U U ∞)
    (hJ : J 0 = Diffeomorph.refl ThreeModel U ∞)
    (hJ' : J' 0 = Diffeomorph.refl ThreeModel U ∞) :
    orientedIsotopyConcat J J' 0 = Diffeomorph.refl ThreeModel U ∞ := by
  change (J (Real.smoothTransition 0)).trans (J' (Real.smoothTransition 0)) = _
  rw [Real.smoothTransition.zero, hJ, hJ', Diffeomorph.refl_trans]

private lemma contMDiff_orientedIsotopyConcat {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] (J J' : ℝ → Diffeomorph ThreeModel ThreeModel U U ∞)
    (hJ : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞ (fun q : ℝ × U => J q.1 q.2))
    (hJ' : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
      (fun q : ℝ × U => J' q.1 q.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
      (fun q : ℝ × U => orientedIsotopyConcat J J' q.1 q.2) := by
  have hσ : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × U => Real.smoothTransition q.1) :=
    (Real.smoothTransition.contDiff.contMDiff).comp contMDiff_fst
  have h₁ : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
      (fun q : ℝ × U => J (Real.smoothTransition q.1) q.2) :=
    hJ.comp (hσ.prodMk contMDiff_snd)
  have h₂ : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
      (fun q : ℝ × U => J' (Real.smoothTransition q.1) (J (Real.smoothTransition q.1) q.2)) :=
    hJ'.comp (hσ.prodMk h₁)
  exact h₂

private lemma contMDiff_orientedIsotopyConcat_symm {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] (J J' : ℝ → Diffeomorph ThreeModel ThreeModel U U ∞)
    (hJ : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
      (fun q : ℝ × U => (J q.1).symm q.2))
    (hJ' : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
      (fun q : ℝ × U => (J' q.1).symm q.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
      (fun q : ℝ × U => (orientedIsotopyConcat J J' q.1).symm q.2) := by
  have hσ : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × U => Real.smoothTransition q.1) :=
    (Real.smoothTransition.contDiff.contMDiff).comp contMDiff_fst
  have h₁ : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
      (fun q : ℝ × U => (J' (Real.smoothTransition q.1)).symm q.2) :=
    hJ'.comp (hσ.prodMk contMDiff_snd)
  have h₂ : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
      (fun q : ℝ × U => (J (Real.smoothTransition q.1)).symm
        ((J' (Real.smoothTransition q.1)).symm q.2)) :=
    hJ.comp (hσ.prodMk h₁)
  exact h₂

private lemma orientedIsotopyConcat_apply_eq_of_notMem {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] (J J' : ℝ → Diffeomorph ThreeModel ThreeModel U U ∞)
    {K K' : Set U} (hJ : ∀ t, Set.EqOn (J t) (id : U → U) Kᶜ)
    (hJ' : ∀ t, Set.EqOn (J' t) (id : U → U) K'ᶜ) {t : ℝ} {x : U}
    (hx : x ∉ K ∪ K') : orientedIsotopyConcat J J' t x = x := by
  have hxK : x ∉ K := fun h => hx (Or.inl h)
  have hxK' : x ∉ K' := fun h => hx (Or.inr h)
  have h1 : J (Real.smoothTransition t) x = x := hJ _ hxK
  have h2 : J' (Real.smoothTransition t) x = x := hJ' _ hxK'
  change J' (Real.smoothTransition t) (J (Real.smoothTransition t) x) = x
  rw [h1, h2]

private lemma orientedIsotopyConcat_symm_apply_eq_of_notMem {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] (J J' : ℝ → Diffeomorph ThreeModel ThreeModel U U ∞)
    {K K' : Set U} (hJ : ∀ t, Set.EqOn (J t).symm (id : U → U) Kᶜ)
    (hJ' : ∀ t, Set.EqOn (J' t).symm (id : U → U) K'ᶜ) {t : ℝ} {x : U}
    (hx : x ∉ K ∪ K') : (orientedIsotopyConcat J J' t).symm x = x := by
  have hxK : x ∉ K := fun h => hx (Or.inl h)
  have hxK' : x ∉ K' := fun h => hx (Or.inr h)
  have h1 : (J' (Real.smoothTransition t)).symm x = x := hJ' _ hxK'
  have h2 : (J (Real.smoothTransition t)).symm x = x := hJ _ hxK
  change (J (Real.smoothTransition t)).symm ((J' (Real.smoothTransition t)).symm x) = x
  rw [h1, h2]

private lemma orientedIsotopyConcat_one_preservesOrientation {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    {o : ManifoldOrientation ThreeModel U 3}
    (J J' : ℝ → Diffeomorph ThreeModel ThreeModel U U ∞)
    (hJ : (J 1).preservesOrientation o o) (hJ' : (J' 1).preservesOrientation o o) :
    (orientedIsotopyConcat J J' 1).preservesOrientation o o := by
  change ((J (Real.smoothTransition 1)).trans (J' (Real.smoothTransition 1))).preservesOrientation
    o o
  rw [Real.smoothTransition.one]
  exact Diffeomorph.preservesOrientation_trans hJ hJ'

private lemma exists_orientedAmbientIsotopy_matching_finset
    (h : orientedBallChartStraighteningAwayFromCompact.{u})
    (horient : isotopyPreservesOrientation.{u})
    {ι : Type u} {U : Type u}
    [TopologicalSpace U] [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    [T2Space U] [ConnectedSpace U] (o : ManifoldOrientation ThreeModel U 3)
    (E E' : ι → OrientedBallEmbedding U o)
    (hdisj : ∀ i j, i ≠ j →
      Disjoint ((E i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
        ((E j).chart '' Metric.closedBall (0 : ThreeSpace) 1))
    (hdisj' : ∀ i j, i ≠ j →
      Disjoint ((E' i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
        ((E' j).chart '' Metric.closedBall (0 : ThreeSpace) 1))
    (l : Finset ι) :
    ∃ (H : ℝ → Diffeomorph ThreeModel ThreeModel U U ∞) (K : Set U),
      H 0 = Diffeomorph.refl ThreeModel U ∞ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞ (fun q : ℝ × U => H q.1 q.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
        (fun q : ℝ × U => (H q.1).symm q.2) ∧
      IsCompact K ∧
      (∀ t, Set.EqOn (H t) (id : U → U) Kᶜ) ∧
      (∀ t, Set.EqOn (H t).symm (id : U → U) Kᶜ) ∧
      (H 1).preservesOrientation o o ∧
      ∀ i ∈ l, ∀ x ∈ Metric.closedBall (0 : ThreeSpace) 1,
        H 1 ((E i).chart x) = (E' i).chart x := by
  classical
  revert E E'
  refine Finset.induction_on l ?_ ?_
  · intro E E' hdisj hdisj'
    exact ⟨fun _ => Diffeomorph.refl ThreeModel U ∞, ∅, rfl, contMDiff_snd, contMDiff_snd,
      isCompact_empty, (fun _ _ _ => rfl), (fun _ _ _ => rfl),
      Diffeomorph.preservesOrientation_refl o, fun i hi => by simp at hi⟩
  · intro a l ha ih E E' hdisj hdisj'
    obtain ⟨H, K, hH0, hHc, hHi, hK, hKfix, hKfixi, hH1o, hmatch⟩ := ih E E' hdisj hdisj'
    let Ba : OrientedBallEmbedding U o := (E a).comp (H 1) hH1o
    let C : Set U := ⋃ i : {i : ι // i ∈ l},
      (E' i.1).chart '' Metric.closedBall (0 : ThreeSpace) 1
    have hC : IsCompact C := by
      change IsCompact (⋃ i : {i : ι // i ∈ l},
        (E' i.1).chart '' Metric.closedBall (0 : ThreeSpace) 1)
      exact @isCompact_iUnion U _ {i : ι // i ∈ l}
        (fun i => (E' i.1).chart '' Metric.closedBall (0 : ThreeSpace) 1)
        (Finset.finite_toSet l).to_subtype (fun i => (E' i.1).isCompact_closedBall_image)
    have hCmem {y : U} (hy : y ∈ C) :
        ∃ i : {i : ι // i ∈ l}, ∃ x ∈ Metric.closedBall (0 : ThreeSpace) 1,
          (E' i.1).chart x = y := by
      simpa only [C, Set.mem_iUnion, Set.mem_image] using hy
    have hCmem' (i : ι) (hi : i ∈ l) {x : ThreeSpace}
        (hx : x ∈ Metric.closedBall (0 : ThreeSpace) 1) : (E' i).chart x ∈ C := by
      simp only [C, Set.mem_iUnion, Set.mem_image]
      exact ⟨⟨i, hi⟩, x, hx, rfl⟩
    have himg (i : ι) (hi : i ∈ l) :
        (E' i).chart '' Metric.closedBall (0 : ThreeSpace) 1 =
          H 1 '' ((E i).chart '' Metric.closedBall (0 : ThreeSpace) 1) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(E i).chart x, ⟨x, hx, rfl⟩, hmatch i hi x hx⟩
      · rintro ⟨z, ⟨x, hx, rfl⟩, hzy⟩
        exact ⟨x, hx, (hmatch i hi x hx).symm.trans hzy⟩
    have hBa : Ba.chart '' Metric.closedBall (0 : ThreeSpace) 1 =
        H 1 '' ((E a).chart '' Metric.closedBall (0 : ThreeSpace) 1) := by
      have hfun : (Ba.chart : ThreeSpace → U) = ⇑(H 1) ∘ ⇑((E a).chart) :=
        funext fun x => OrientedBallEmbedding.comp_chart_apply (E a) (H 1) x
      rw [hfun, Set.image_comp]
    have hdisjBa : Disjoint (Ba.chart '' Metric.closedBall (0 : ThreeSpace) 1) C := by
      rw [hBa, Set.disjoint_left]
      intro y hy hyC
      obtain ⟨u, hu, rfl⟩ := hy
      obtain ⟨i, x, hx, hxy⟩ := hCmem hyC
      have hmem : H 1 u ∈ (E' i.1).chart '' Metric.closedBall (0 : ThreeSpace) 1 := by
        rw [← hxy]
        exact ⟨x, hx, rfl⟩
      rw [himg i.1 i.2] at hmem
      obtain ⟨v, hv, hvEq⟩ := hmem
      have hvu : v = u := (H 1).injective hvEq
      have hu' : u ∈ (E i.1).chart '' Metric.closedBall (0 : ThreeSpace) 1 := by
        rw [← hvu]
        exact hv
      exact Set.disjoint_left.mp (hdisj a i.1 (fun heq => ha (heq ▸ i.2))) hu hu'
    have hdisjBb : Disjoint ((E' a).chart '' Metric.closedBall (0 : ThreeSpace) 1) C := by
      rw [Set.disjoint_left]
      intro y hy hyC
      obtain ⟨i, x, hx, hxy⟩ := hCmem hyC
      exact Set.disjoint_left.mp (hdisj' a i.1 (fun heq => ha (heq ▸ i.2))) hy (by
        rw [← hxy]
        exact ⟨x, hx, rfl⟩)
    obtain ⟨J, K', hK', hKC, hJ0, hJc, hJi, hKfix', hKfixi', hJmatch⟩ :=
      h U o Ba (E' a) C hC hdisjBa hdisjBb
    have hJ1o : (J 1).preservesOrientation o o := horient U o J hJ0 hJc hJi
    refine ⟨orientedIsotopyConcat H J, K ∪ K',
      orientedIsotopyConcat_zero H J hH0 hJ0,
      contMDiff_orientedIsotopyConcat H J hHc hJc,
      contMDiff_orientedIsotopyConcat_symm H J hHi hJi, hK.union hK', ?_, ?_,
      orientedIsotopyConcat_one_preservesOrientation H J hH1o hJ1o, ?_⟩
    · intro t x hx
      exact orientedIsotopyConcat_apply_eq_of_notMem H J hKfix hKfix' hx
    · intro t x hx
      exact orientedIsotopyConcat_symm_apply_eq_of_notMem H J hKfixi hKfixi' hx
    · intro i hi x hx
      rw [Finset.mem_insert] at hi
      rcases hi with hia | hi
      · rw [hia]
        change J (Real.smoothTransition 1) (H (Real.smoothTransition 1) ((E a).chart x)) =
          (E' a).chart x
        rw [Real.smoothTransition.one]
        exact hJmatch x hx
      · change J (Real.smoothTransition 1) (H (Real.smoothTransition 1) ((E i).chart x)) =
          (E' i).chart x
        rw [Real.smoothTransition.one, hmatch i hi x hx]
        exact hKfix' 1 (fun hmem => Set.disjoint_left.mp hKC hmem (hCmem' i hi hx))

theorem ballEmbeddingAmbientIsotopic_of_orientedBallChartStraighteningAwayFromCompact
    (h : orientedBallChartStraighteningAwayFromCompact.{u})
    (horient : isotopyPreservesOrientation.{u})
    {ι : Type u} [Finite ι]
    {U : Type u} [TopologicalSpace U] [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    [T2Space U] [ConnectedSpace U] (o : ManifoldOrientation ThreeModel U 3)
    (e e' : ι → OrientedBallEmbedding U o)
    (he : ∀ i j, i ≠ j →
      Disjoint ((e i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
        ((e j).chart '' Metric.closedBall (0 : ThreeSpace) 1))
    (he' : ∀ i j, i ≠ j →
      Disjoint ((e' i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
        ((e' j).chart '' Metric.closedBall (0 : ThreeSpace) 1)) :
    BallEmbeddingAmbientIsotopic ι U o e e' := by
  let s : Finset ι := Set.finite_univ.toFinset
  have hs : ∀ i, i ∈ s := fun i => by simp [s]
  obtain ⟨H, K, hH0, hHc, hHi, hK, hKfix, hKfixi, -, hmatch⟩ :=
    exists_orientedAmbientIsotopy_matching_finset h horient o e e' he he' s
  exact ⟨H, hH0, hHc, hHi, K, hK, hKfix, hKfixi, 1, by norm_num, le_rfl,
    fun i x hx => hmatch i (hs i) x hx⟩

theorem ballEmbeddingIsotopy_of_orientedBallChartStraighteningAwayFromCompact
    (h : orientedBallChartStraighteningAwayFromCompact.{u})
    (horient : isotopyPreservesOrientation.{u}) :
    ballEmbeddingIsotopy.{u} := by
  rw [ballEmbeddingIsotopy_iff_ambientIsotopic]
  intro ι _ U _ _ _ _ _ o e e' he he'
  exact ballEmbeddingAmbientIsotopic_of_orientedBallChartStraighteningAwayFromCompact
    h horient o e e' he he'

private theorem exists_notMem_of_isCompact_threeSpace {K : Set ThreeSpace} (hK : IsCompact K) :
    ∃ x₀ : ThreeSpace, x₀ ∉ K := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ThreeSpace)).mp hK.isBounded
  refine ⟨EuclideanSpace.single (0 : Fin 3) (|r| + 1), fun hmem => ?_⟩
  have hle : ‖EuclideanSpace.single (0 : Fin 3) (|r| + 1)‖ ≤ r := by
    have h1 := hr hmem
    rwa [Metric.mem_closedBall, dist_zero_right] at h1
  rw [PiLp.norm_single, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < |r| + 1)] at hle
  linarith [le_abs_self r]

private def negModelDiffeomorph : Diffeomorph ThreeModel ThreeModel ThreeSpace ThreeSpace ∞ where
  toEquiv := Equiv.neg ThreeSpace
  contMDiff_toFun := by
    rw [contMDiff_iff_contDiff]
    exact contDiff_neg
  contMDiff_invFun := by
    rw [contMDiff_iff_contDiff]
    exact contDiff_neg

private def identityBallChart : BallChart 3 (𝓡 3) ThreeSpace where
  chart := (Diffeomorph.refl ThreeModel ThreeSpace ∞).toPartialDiffeomorph
  closedBall_subset_source := fun _ _ => trivial

private def negBallChart : BallChart 3 (𝓡 3) ThreeSpace where
  chart := negModelDiffeomorph.toPartialDiffeomorph
  closedBall_subset_source := fun _ _ => trivial

private def negLinearEquiv : ThreeSpace ≃ₗ[ℝ] ThreeSpace where
  toFun := fun y => -y
  invFun := fun y => -y
  left_inv := by intro y; simp
  right_inv := by intro y; simp
  map_add' := by intro a b; rw [neg_add, add_comm]
  map_smul' := by intro c y; simp

private theorem det_negLinearEquiv :
    LinearMap.det ((negLinearEquiv : ThreeSpace →ₗ[ℝ] ThreeSpace)) = -1 := by
  have h : (negLinearEquiv : ThreeSpace →ₗ[ℝ] ThreeSpace) =
      (-1 : ThreeSpace →ₗ[ℝ] ThreeSpace) := LinearMap.ext fun _ => rfl
  rw [h, ← neg_one_smul ℝ (1 : ThreeSpace →ₗ[ℝ] ThreeSpace), LinearMap.det_smul]
  norm_num

theorem not_ballChartStraighteningAwayFromCompact :
    ¬ ballChartStraighteningAwayFromCompact.{0} := by
  intro h
  obtain ⟨J, K, hK, -, hJ0, hJc, hJi, hKfix, hKfixi, hmatch0⟩ :=
    h ThreeSpace identityBallChart negBallChart ∅
      isCompact_empty (by simp) (by simp)
  have hmatch : ∀ x ∈ Metric.closedBall (0 : ThreeSpace) 1, J 1 x = -x :=
    fun x hx => hmatch0 x hx
  obtain ⟨x₀, hx₀⟩ := exists_notMem_of_isCompact_threeSpace hK
  let o : ManifoldOrientation ThreeModel ThreeSpace 3 :=
    Classical.choice
      (DifferentialGeometry.Topology.Manifold.exists_manifoldOrientation_of_simply_connected
        (E := ThreeSpace) (M := ThreeSpace) (n := 3) (by simp))
  have hpres : (J 1).preservesOrientation o o := by
    refine Diffeomorph.preservesOrientation_of_eq_at (J 1) o o x₀ ?_
    have hmem : Kᶜ ∈ 𝓝 x₀ := hK.isClosed.isOpen_compl.mem_nhds hx₀
    have hev : (J 1) =ᶠ[𝓝 x₀] (id : ThreeSpace → ThreeSpace) :=
      Filter.eventuallyEq_of_mem hmem fun y hy => hKfix 1 hy
    have hder : ((J 1).mfderivToContinuousLinearEquiv (by simp) x₀).toLinearEquiv =
        LinearEquiv.refl ℝ (TangentSpace ThreeModel x₀) := by
      refine LinearEquiv.ext fun v => ?_
      change mfderiv ThreeModel ThreeModel (fun y : ThreeSpace => (J 1) y) x₀ v = v
      rw [Filter.EventuallyEq.mfderiv_eq hev, mfderiv_eq_fderiv, fderiv_id]
      exact ContinuousLinearMap.id_apply v
    rw [hder]
    change Orientation.map (Fin 3) (LinearEquiv.refl ℝ ThreeSpace) (o.orientation x₀) =
      o.orientation ((J 1) x₀)
    rw [Orientation.map_refl, hKfix 1 hx₀]
    rfl
  have h0 : (J 1) 0 = 0 := by
    simpa using hmatch 0 (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1))
  have hev0 : (J 1) =ᶠ[𝓝 (0 : ThreeSpace)] (fun y : ThreeSpace => -y) :=
    Filter.eventuallyEq_of_mem (Metric.closedBall_mem_nhds (0 : ThreeSpace) (by norm_num))
      fun y hy => hmatch y hy
  have hL : ((J 1).mfderivToContinuousLinearEquiv (by simp) (0 : ThreeSpace)).toLinearEquiv =
      negLinearEquiv := by
    apply LinearEquiv.ext
    intro v
    change mfderiv ThreeModel ThreeModel (fun y : ThreeSpace => (J 1) y) 0 v = -v
    rw [Filter.EventuallyEq.mfderiv_eq hev0, mfderiv_eq_fderiv, fderiv_fun_neg,
      show fderiv ℝ (fun y : ThreeSpace => y) 0 = ContinuousLinearMap.id ℝ ThreeSpace
        from fderiv_id]
    rfl
  have hpres0 := hpres 0
  rw [h0] at hpres0
  rw [hL] at hpres0
  have hcard : Fintype.card (Fin 3) =
      Module.finrank ℝ (TangentSpace ThreeModel (0 : ThreeSpace)) := by
    change Fintype.card (Fin 3) = Module.finrank ℝ ThreeSpace
    simp
  have hpos := (Orientation.map_eq_iff_det_pos (o.orientation 0) negLinearEquiv hcard).mp hpres0
  change 0 < LinearMap.det ((negLinearEquiv : ThreeSpace →ₗ[ℝ] ThreeSpace)) at hpos
  rw [det_negLinearEquiv] at hpos
  norm_num at hpos

theorem orientedBallChartIsotopicAwayFromCompact_self {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    {o : ManifoldOrientation ThreeModel U 3} (b : OrientedBallEmbedding U o) (C : Set U) :
    orientedBallChartIsotopicAwayFromCompact o b b C :=
  ⟨fun _ => Diffeomorph.refl ThreeModel U ∞, ∅, isCompact_empty, by simp, rfl,
    contMDiff_snd, contMDiff_snd, (fun _ _ _ => rfl), (fun _ _ _ => rfl), fun _ _ => rfl⟩

theorem orientedBallChartIsotopicAwayFromCompact_of_eqOn_closedBall {U : Type u}
    [TopologicalSpace U] [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    {o : ManifoldOrientation ThreeModel U 3} (b b' : OrientedBallEmbedding U o) (C : Set U)
    (h : ∀ x ∈ Metric.closedBall (0 : ThreeSpace) 1, b'.chart x = b.chart x) :
    orientedBallChartIsotopicAwayFromCompact o b b' C :=
  ⟨fun _ => Diffeomorph.refl ThreeModel U ∞, ∅, isCompact_empty, by simp, rfl,
    contMDiff_snd, contMDiff_snd, (fun _ _ _ => rfl), (fun _ _ _ => rfl),
    fun x hx => by rw [Diffeomorph.coe_refl, id_eq, h x hx]⟩

theorem ballChartIsotopicAwayFromCompact_of_orientedBallChartIsotopicAwayFromCompact
    {U : Type u} [TopologicalSpace U] [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    {o : ManifoldOrientation ThreeModel U 3} {b b' : OrientedBallEmbedding U o} {C : Set U}
    (h : orientedBallChartIsotopicAwayFromCompact o b b' C) :
    ballChartIsotopicAwayFromCompact b.toBallChart b'.toBallChart C := by
  obtain ⟨J, K, hK, hKC, hJ0, hJc, hJi, hfix, hfixi, hmatch⟩ := h
  exact ⟨J, K, hK, hKC, hJ0, hJc, hJi, hfix, hfixi, hmatch⟩

theorem orientedBallChartStraighteningAwayFromCompact_hypotheses_satisfiable {U : Type u}
    [TopologicalSpace U] [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    (o : ManifoldOrientation ThreeModel U 3)
    (b : OrientedBallEmbedding U o) :
    ∃ (b' : OrientedBallEmbedding U o) (C : Set U), IsCompact C ∧
      Disjoint (b.chart '' Metric.closedBall (0 : ThreeSpace) 1) C ∧
      Disjoint (b'.chart '' Metric.closedBall (0 : ThreeSpace) 1) C ∧
      orientedBallChartIsotopicAwayFromCompact o b b' C :=
  ⟨b, ∅, isCompact_empty, by simp, by simp,
    orientedBallChartIsotopicAwayFromCompact_self b ∅⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

theorem isotopyPreservesOrientation_satisfiable {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    (o : ManifoldOrientation ThreeModel U 3) :
    ∃ J : ℝ → Diffeomorph ThreeModel ThreeModel U U ∞,
      J 0 = Diffeomorph.refl ThreeModel U ∞ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞ (fun q : ℝ × U => J q.1 q.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
        (fun q : ℝ × U => (J q.1).symm q.2) ∧
      (J 1).preservesOrientation o o :=
  ⟨fun _ => Diffeomorph.refl ThreeModel U ∞, rfl, contMDiff_snd, contMDiff_snd,
    Diffeomorph.preservesOrientation_refl o⟩

theorem isotopyPreservesOrientation_of_eqOn_compl_of_isCompact {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U] [T2Space U] [PreconnectedSpace U]
    {o : ManifoldOrientation ThreeModel U 3} (J : ℝ → Diffeomorph ThreeModel ThreeModel U U ∞)
    {K : Set U} (hK : IsCompact K) (hne : (Kᶜ).Nonempty)
    (hfix : ∀ t, Set.EqOn (J t) (id : U → U) Kᶜ) :
    ∀ t, (J t).preservesOrientation o o := by
  obtain ⟨x, hx⟩ := hne
  have hmem : Kᶜ ∈ 𝓝 x := hK.isClosed.isOpen_compl.mem_nhds hx
  intro t
  refine Diffeomorph.preservesOrientation_of_eventuallyEq_id (x₀ := x) (J t) ?_
  exact Filter.eventuallyEq_of_mem hmem fun y hy => hfix t hy

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/OrientedBallChartStraightening.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/BallChartStraightening.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Metric Filter Topology
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology (BallChart)

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

theorem ballChartIsotopicAwayFromCompact_of_modelIsotopy {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] [T2Space U]
    (b b' : BallChart 3 (𝓡 3) U) (C : Set U)
    (D : ℝ → Diffeomorph ThreeModel ThreeModel ThreeSpace ThreeSpace ∞)
    (hDc : ContDiff ℝ ∞ (fun q : ℝ × ThreeSpace => D q.1 q.2))
    (hDi : ContDiff ℝ ∞ (fun q : ℝ × ThreeSpace => (D q.1).symm q.2))
    (hD0 : D 0 = Diffeomorph.refl ThreeModel ThreeSpace ∞)
    {K : Set ThreeSpace} (hK : IsCompact K) (hKt : K ⊆ b'.chart.source)
    (hKfix : ∀ t z, z ∉ K → D t z = z ∧ (D t).symm z = z)
    (havoid : Disjoint (b'.chart '' K) C)
    (hover : b.chart '' Metric.closedBall (0 : ThreeSpace) 1 ⊆ b'.chart.target)
    (hact : ∀ x ∈ Metric.closedBall (0 : ThreeSpace) 1,
      D 1 (b'.chart.symm (b.chart x)) = x) :
    ballChartIsotopicAwayFromCompact b b' C := by
  obtain ⟨J, hJc, hJi, hJe, hKc, -, hKfixU⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_diffeomorph_extension_of_partial_chart_family
      (P := ℝ) b'.chart.symm.toOpenPartialHomeomorph b'.chart.contMDiffOn_invFun
      b'.chart.contMDiffOn_toFun D hDc hDi hK hKt hKfix
  have hset : (b'.chart.symm.toOpenPartialHomeomorph.symm : OpenPartialHomeomorph ThreeSpace U) '' K
      = b'.chart '' K := rfl
  have hJ0 : J 0 = Diffeomorph.refl ThreeModel U ∞ := by
    apply Diffeomorph.ext
    intro y
    rw [(hJe 0 y).1]
    by_cases hy : y ∈ b'.chart.symm.toOpenPartialHomeomorph.source
    · have h1 : DifferentialGeometry.Topology.Manifold.extendChartById
            b'.chart.symm.toOpenPartialHomeomorph (D 0) y
          = b'.chart.symm.toOpenPartialHomeomorph.symm
            (b'.chart.symm.toOpenPartialHomeomorph y) := by
        rw [hD0]
        exact ite_eq_left hy
      rw [h1, OpenPartialHomeomorph.left_inv _ hy]
      simp only [Diffeomorph.coe_refl, id_eq]
    · have h2 : DifferentialGeometry.Topology.Manifold.extendChartById
            b'.chart.symm.toOpenPartialHomeomorph (D 0) y = y := by
        rw [hD0]
        exact ite_eq_right hy
      rw [h2]
      rfl
  refine ⟨J, b'.chart.symm.toOpenPartialHomeomorph.symm '' K, hKc, ?_, hJ0, hJc, hJi, ?_, ?_,
    ?_⟩
  · rw [hset]
    exact havoid
  · intro t x hx
    exact (hKfixU t x hx).1
  · intro t x hx
    exact (hKfixU t x hx).2
  · intro x hx
    rw [(hJe 1 (b.chart x)).1,
      DifferentialGeometry.Topology.extendChartById_chartSymm_of_target b' (D 1)
        (hover ⟨x, hx, rfl⟩),
      hact x hx]

theorem ballChartIsotopicAwayFromCompact_of_matching_refl {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] [T2Space U]
    (b b' : BallChart 3 (𝓡 3) U) (C : Set U)
    (hover : b.chart '' Metric.closedBall (0 : ThreeSpace) 1 ⊆ b'.chart.target)
    (hpoint : ∀ x ∈ Metric.closedBall (0 : ThreeSpace) 1, b'.chart.symm (b.chart x) = x) :
    ballChartIsotopicAwayFromCompact b b' C := by
  refine ballChartIsotopicAwayFromCompact_of_modelIsotopy b b' C
    (fun _ => Diffeomorph.refl ThreeModel ThreeSpace ∞) contDiff_snd contDiff_snd rfl
    isCompact_empty (by simp) (fun _ _ _ => ⟨rfl, rfl⟩) (by simp) hover ?_
  intro x hx
  simpa only [Diffeomorph.coe_refl, id_eq] using hpoint x hx

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BallChartStraightening.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/ManifoldIsotopyExtension.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Metric Filter Topology
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology (BallChart)

namespace DifferentialGeometry.Topology.Manifold

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def modelScaleDiffeomorph (n : ℕ) (s : ℝ) (hs : s ≠ 0) :
    Diffeomorph 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) (Euc n) (Euc n) ∞ where
  toEquiv :=
    { toFun := fun x => s • x
      invFun := fun x => s⁻¹ • x
      left_inv := fun x => by simp only [smul_smul, inv_mul_cancel₀ hs, one_smul]
      right_inv := fun x => by simp only [smul_smul, mul_inv_cancel₀ hs, one_smul] }
  contMDiff_toFun := (contDiff_const_smul s).contMDiff
  contMDiff_invFun := (contDiff_const_smul s⁻¹).contMDiff

private theorem modelScaleDiffeomorph_apply (n : ℕ) (s : ℝ) (hs : s ≠ 0) (x : Euc n) :
    modelScaleDiffeomorph n s hs x = s • x := rfl

private theorem det_comp_clm {n : ℕ} (f g : Euc n →L[ℝ] Euc n) :
    (f.comp g).det = f.det * g.det := by
  have hcoe : (((f.comp g : Euc n →L[ℝ] Euc n)) : Euc n →ₗ[ℝ] Euc n)
      = ((f : Euc n →ₗ[ℝ] Euc n)).comp (g : Euc n →ₗ[ℝ] Euc n) :=
    LinearMap.ext fun x => rfl
  change LinearMap.det ((f.comp g : Euc n →L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n)
      = LinearMap.det (f : Euc n →ₗ[ℝ] Euc n) * LinearMap.det (g : Euc n →ₗ[ℝ] Euc n)
  rw [hcoe, LinearMap.det_comp]

private theorem det_smul_one_clm {n : ℕ} (c : ℝ) :
    (c • (1 : Euc n →L[ℝ] Euc n)).det = c ^ n := by
  change LinearMap.det (c • (1 : Euc n →ₗ[ℝ] Euc n)) = c ^ n
  rw [LinearMap.det_smul,
    show LinearMap.det (1 : Euc n →ₗ[ℝ] Euc n) = (1 : ℝ) from map_one _, mul_one,
    show Module.finrank ℝ (Euc n) = n from by simp]

theorem exists_isotopy_eqOn_closedBall_of_partialDiffeomorphs_of_subset_of_radius {n : ℕ}
    (φ₀ φ₁ : PartialDiffeomorph 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) (Euc n) (Euc n) ∞)
    {ρ : ℝ} (hρ : 0 < ρ)
    (h₀ : closedBall (0 : Euc n) ρ ⊆ φ₀.source)
    (h₁ : closedBall (0 : Euc n) ρ ⊆ φ₁.source)
    {V : Set (Euc n)} (hV : IsOpen V)
    (hV₀ : φ₀ '' closedBall (0 : Euc n) ρ ⊆ V)
    (hV₁ : φ₁ '' closedBall (0 : Euc n) ρ ⊆ V)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • φ₀ 0 + t • φ₁ 0 ∈ V)
    (hori : 0 < (fderiv ℝ (φ₀ : Euc n → Euc n) 0).det *
      (fderiv ℝ (φ₁ : Euc n → Euc n) 0).det) :
    ∃ J : ℝ → Diffeomorph 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) (Euc n) (Euc n) ∞,
      ContDiff ℝ ∞ (fun q : ℝ × Euc n => J q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × Euc n => (J q.1).symm q.2) ∧
      J 0 = Diffeomorph.refl 𝓘(ℝ, Euc n) (Euc n) ∞ ∧
      (∀ x ∈ closedBall (0 : Euc n) ρ, J 1 (φ₀ x) = φ₁ x) ∧
      ∃ K : Set (Euc n), IsCompact K ∧ K ⊆ V ∧
        ∀ t y, y ∉ K → J t y = y ∧ (J t).symm y = y := by
  have hcpos : (0 : ℝ) < ρ / 2 := by linarith
  have hcne : ρ / 2 ≠ 0 := ne_of_gt hcpos
  let σ : PartialDiffeomorph 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) (Euc n) (Euc n) ∞ :=
    (modelScaleDiffeomorph n (ρ / 2) hcne).toPartialDiffeomorph
  have hσcoe : (σ : Euc n → Euc n) = fun y => (ρ / 2) • y := rfl
  have hσ0 : σ (0 : Euc n) = 0 := by
    rw [hσcoe]
    simp
  have hsmul_mem : ∀ y : Euc n, ‖y‖ ≤ 2 → ‖(ρ / 2) • y‖ ≤ ρ := by
    intro y hy
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcpos]
    have h := mul_le_mul_of_nonneg_left hy hcpos.le
    linarith
  have hφ₀diff : DifferentiableAt ℝ (φ₀ : Euc n → Euc n) (0 : Euc n) :=
    (φ₀.contMDiffOn_toFun.contDiffOn.contDiffAt
      (φ₀.open_source.mem_nhds (h₀ (mem_closedBall_self hρ.le)))).differentiableAt (by simp)
  have hφ₁diff : DifferentiableAt ℝ (φ₁ : Euc n → Euc n) (0 : Euc n) :=
    (φ₁.contMDiffOn_toFun.contDiffOn.contDiffAt
      (φ₁.open_source.mem_nhds (h₁ (mem_closedBall_self hρ.le)))).differentiableAt (by simp)
  have hσdiff : DifferentiableAt ℝ (fun y : Euc n => (ρ / 2) • y) (0 : Euc n) :=
    (ContinuousLinearMap.hasFDerivAt ((ρ / 2) • (1 : Euc n →L[ℝ] Euc n))
      (x := (0 : Euc n))).differentiableAt
  have hσfderiv : fderiv ℝ (fun y : Euc n => (ρ / 2) • y) (0 : Euc n)
      = (ρ / 2) • (1 : Euc n →L[ℝ] Euc n) :=
    (ContinuousLinearMap.hasFDerivAt ((ρ / 2) • (1 : Euc n →L[ℝ] Euc n))
      (x := (0 : Euc n))).fderiv
  have hdetσ : (fderiv ℝ (fun y : Euc n => (ρ / 2) • y) 0).det = (ρ / 2) ^ n := by
    rw [hσfderiv, det_smul_one_clm]
  have hφ₀diff' : DifferentiableAt ℝ (φ₀ : Euc n → Euc n) ((ρ / 2) • (0 : Euc n)) := by
    rw [smul_zero]
    exact hφ₀diff
  have hφ₁diff' : DifferentiableAt ℝ (φ₁ : Euc n → Euc n) ((ρ / 2) • (0 : Euc n)) := by
    rw [smul_zero]
    exact hφ₁diff
  have hchain₀ : fderiv ℝ ((σ.trans φ₀ : PartialDiffeomorph _ _ _ _ _) : Euc n → Euc n) 0
      = (fderiv ℝ (φ₀ : Euc n → Euc n) 0).comp
        (fderiv ℝ (fun y : Euc n => (ρ / 2) • y) 0) := by
    have hcoe : ((σ.trans φ₀ : PartialDiffeomorph _ _ _ _ _) : Euc n → Euc n)
        = fun y : Euc n => φ₀ ((ρ / 2) • y) := rfl
    rw [hcoe]
    have h := fderiv_comp (x := (0 : Euc n)) hφ₀diff' hσdiff
    simpa only [Function.comp_def, smul_zero] using h
  have hchain₁ : fderiv ℝ ((σ.trans φ₁ : PartialDiffeomorph _ _ _ _ _) : Euc n → Euc n) 0
      = (fderiv ℝ (φ₁ : Euc n → Euc n) 0).comp
        (fderiv ℝ (fun y : Euc n => (ρ / 2) • y) 0) := by
    have hcoe : ((σ.trans φ₁ : PartialDiffeomorph _ _ _ _ _) : Euc n → Euc n)
        = fun y : Euc n => φ₁ ((ρ / 2) • y) := rfl
    rw [hcoe]
    have h := fderiv_comp (x := (0 : Euc n)) hφ₁diff' hσdiff
    simpa only [Function.comp_def, smul_zero] using h
  have hdet₀ : (fderiv ℝ (((σ.trans φ₀ : PartialDiffeomorph _ _ _ _ _) :
        Euc n → Euc n)) 0).det
      = (fderiv ℝ (φ₀ : Euc n → Euc n) 0).det * (ρ / 2) ^ n := by
    rw [hchain₀, det_comp_clm, hdetσ]
  have hdet₁ : (fderiv ℝ (((σ.trans φ₁ : PartialDiffeomorph _ _ _ _ _) :
        Euc n → Euc n)) 0).det
      = (fderiv ℝ (φ₁ : Euc n → Euc n) 0).det * (ρ / 2) ^ n := by
    rw [hchain₁, det_comp_clm, hdetσ]
  have hpow : (0 : ℝ) < ((ρ / 2) ^ n) * ((ρ / 2) ^ n) := by positivity
  have hori' : 0 < (fderiv ℝ ((σ.trans φ₀ : PartialDiffeomorph _ _ _ _ _) :
        Euc n → Euc n) 0).det *
      (fderiv ℝ ((σ.trans φ₁ : PartialDiffeomorph _ _ _ _ _) : Euc n → Euc n) 0).det := by
    rw [hdet₀, hdet₁]
    nlinarith [hori, hpow]
  have h₀' : closedBall (0 : Euc n) 2 ⊆ (σ.trans φ₀).source := by
    intro y hy
    rw [PartialDiffeomorph.trans_source]
    refine ⟨mem_univ y, ?_⟩
    have hy' : ‖y‖ ≤ 2 := by simpa [mem_closedBall_zero_iff] using hy
    exact h₀ (by simpa [hσcoe, mem_closedBall_zero_iff] using hsmul_mem y hy')
  have h₁' : closedBall (0 : Euc n) 2 ⊆ (σ.trans φ₁).source := by
    intro y hy
    rw [PartialDiffeomorph.trans_source]
    refine ⟨mem_univ y, ?_⟩
    have hy' : ‖y‖ ≤ 2 := by simpa [mem_closedBall_zero_iff] using hy
    exact h₁ (by simpa [hσcoe, mem_closedBall_zero_iff] using hsmul_mem y hy')
  have hV₀' : (σ.trans φ₀) '' closedBall (0 : Euc n) 2 ⊆ V := by
    rintro y ⟨x, hx, rfl⟩
    refine hV₀ ⟨(ρ / 2) • x, ?_, rfl⟩
    have hx' : ‖x‖ ≤ 2 := by simpa [mem_closedBall_zero_iff] using hx
    simpa [mem_closedBall_zero_iff] using hsmul_mem x hx'
  have hV₁' : (σ.trans φ₁) '' closedBall (0 : Euc n) 2 ⊆ V := by
    rintro y ⟨x, hx, rfl⟩
    refine hV₁ ⟨(ρ / 2) • x, ?_, rfl⟩
    have hx' : ‖x‖ ≤ 2 := by simpa [mem_closedBall_zero_iff] using hx
    simpa [mem_closedBall_zero_iff] using hsmul_mem x hx'
  have hseg' : ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • (σ.trans φ₀) 0 + t • (σ.trans φ₁) 0 ∈ V := by
    intro t ht
    have h0 : (σ.trans φ₀) 0 = φ₀ 0 := by
      rw [PartialDiffeomorph.trans_apply, hσ0]
    have h1 : (σ.trans φ₁) 0 = φ₁ 0 := by
      rw [PartialDiffeomorph.trans_apply, hσ0]
    rw [h0, h1]
    exact hseg t ht
  obtain ⟨J, hJc, hJi, hJ0, hJact, K, hKc, hKV, hKfix⟩ :=
    exists_isotopy_eqOn_closedBall_of_partialDiffeomorphs_of_subset
      (σ.trans φ₀) (σ.trans φ₁) h₀' h₁' hV hV₀' hV₁' hseg' hori'
  refine ⟨J, hJc, hJi, hJ0, ?_, K, hKc, hKV, hKfix⟩
  intro x hx
  have hx' : ‖x‖ ≤ ρ := by simpa [mem_closedBall_zero_iff] using hx
  have hσinv : (ρ / 2) • ((ρ / 2)⁻¹ • x) = x := by
    exact smul_inv_smul₀ hcne x
  have hzmem : ‖(ρ / 2)⁻¹ • x‖ ≤ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcpos)]
    rw [inv_mul_le_iff₀ hcpos]
    linarith
  have h := hJact ((ρ / 2)⁻¹ • x) (by simpa [mem_closedBall_zero_iff] using hzmem)
  have hcoe₀ : ((σ.trans φ₀ : PartialDiffeomorph _ _ _ _ _) : Euc n → Euc n)
      = fun y : Euc n => φ₀ ((ρ / 2) • y) := rfl
  have hcoe₁ : ((σ.trans φ₁ : PartialDiffeomorph _ _ _ _ _) : Euc n → Euc n)
      = fun y : Euc n => φ₁ ((ρ / 2) • y) := rfl
  rw [hcoe₀, hcoe₁] at h
  simpa only [hσinv] using h

end DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Topology.Manifold
  (exists_isotopy_eqOn_closedBall_of_partialDiffeomorphs_of_subset_of_radius) in
theorem exists_isotopy_eqOn_closedBall_of_partialDiffeomorphs_of_subset_of_radius_satisfiable :
    ∃ (φ : PartialDiffeomorph ThreeModel ThreeModel ThreeSpace ThreeSpace ∞)
      (J : ℝ → Diffeomorph ThreeModel ThreeModel ThreeSpace ThreeSpace ∞),
      Metric.closedBall (0 : ThreeSpace) 1 ⊆ φ.source ∧
      (∀ x ∈ Metric.closedBall (0 : ThreeSpace) 1, J 1 (φ x) = φ x) ∧
      ∃ K : Set ThreeSpace, IsCompact K ∧ K ⊆ Set.univ ∧
        ∀ t y, y ∉ K → J t y = y ∧ (J t).symm y = y := by
  have hcoe : ((Diffeomorph.refl ThreeModel ThreeSpace ∞).toPartialDiffeomorph :
      ThreeSpace → ThreeSpace) = id := rfl
  have hdet : (fderiv ℝ ((Diffeomorph.refl ThreeModel ThreeSpace ∞).toPartialDiffeomorph :
      ThreeSpace → ThreeSpace) 0).det = 1 := by
    rw [hcoe, fderiv_id]
    change LinearMap.det (1 : ThreeSpace →ₗ[ℝ] ThreeSpace) = 1
    exact map_one _
  obtain ⟨J, -, -, -, hJact, K, hKc, hKV, hKfix⟩ :=
    exists_isotopy_eqOn_closedBall_of_partialDiffeomorphs_of_subset_of_radius
      (ρ := 1)
      (Diffeomorph.refl ThreeModel ThreeSpace ∞).toPartialDiffeomorph
      (Diffeomorph.refl ThreeModel ThreeSpace ∞).toPartialDiffeomorph
      (by norm_num) (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
      isOpen_univ (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
      (fun _ _ => mem_univ _) (by rw [hdet]; norm_num)
  exact ⟨(Diffeomorph.refl ThreeModel ThreeSpace ∞).toPartialDiffeomorph, J,
    (fun _ _ => mem_univ _), hJact, K, hKc, hKV, hKfix⟩

def ballChartIsotopicAwayFromCompactOnClosedBall {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] (b b' : BallChart 3 (𝓡 3) U) (C : Set U) (ρ : ℝ) : Prop :=
  ∃ (J : ℝ → Diffeomorph ThreeModel ThreeModel U U ∞) (K : Set U),
    IsCompact K ∧ Disjoint K C ∧ J 0 = Diffeomorph.refl ThreeModel U ∞ ∧
    ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞ (fun q : ℝ × U => J q.1 q.2) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
      (fun q : ℝ × U => (J q.1).symm q.2) ∧
    (∀ t, Set.EqOn (J t) (id : U → U) Kᶜ) ∧
    (∀ t, Set.EqOn (J t).symm (id : U → U) Kᶜ) ∧
    ∀ x ∈ Metric.closedBall (0 : ThreeSpace) ρ, J 1 (b.chart x) = b'.chart x

theorem ballChartIsotopicAwayFromCompactOnClosedBall_of_modelIsotopy {U : Type u}
    [TopologicalSpace U] [ChartedSpace ThreeSpace U] [T2Space U]
    (b b' : BallChart 3 (𝓡 3) U) (C : Set U) (ρ : ℝ)
    (D : ℝ → Diffeomorph ThreeModel ThreeModel ThreeSpace ThreeSpace ∞)
    (hDc : ContDiff ℝ ∞ (fun q : ℝ × ThreeSpace => D q.1 q.2))
    (hDi : ContDiff ℝ ∞ (fun q : ℝ × ThreeSpace => (D q.1).symm q.2))
    (hD0 : D 0 = Diffeomorph.refl ThreeModel ThreeSpace ∞)
    {K : Set ThreeSpace} (hK : IsCompact K) (hKt : K ⊆ b'.chart.source)
    (hKfix : ∀ t z, z ∉ K → D t z = z ∧ (D t).symm z = z)
    (havoid : Disjoint (b'.chart '' K) C)
    (hover : b.chart '' Metric.closedBall (0 : ThreeSpace) ρ ⊆ b'.chart.target)
    (hact : ∀ x ∈ Metric.closedBall (0 : ThreeSpace) ρ,
      D 1 (b'.chart.symm (b.chart x)) = x) :
    ballChartIsotopicAwayFromCompactOnClosedBall b b' C ρ := by
  obtain ⟨J, hJc, hJi, hJe, hKc, -, hKfixU⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_diffeomorph_extension_of_partial_chart_family
      (P := ℝ) b'.chart.symm.toOpenPartialHomeomorph b'.chart.contMDiffOn_invFun
      b'.chart.contMDiffOn_toFun D hDc hDi hK hKt hKfix
  have hset : (b'.chart.symm.toOpenPartialHomeomorph.symm : OpenPartialHomeomorph ThreeSpace U) '' K
      = b'.chart '' K := rfl
  have hJ0 : J 0 = Diffeomorph.refl ThreeModel U ∞ := by
    apply Diffeomorph.ext
    intro y
    rw [(hJe 0 y).1]
    by_cases hy : y ∈ b'.chart.symm.toOpenPartialHomeomorph.source
    · have h1 : DifferentialGeometry.Topology.Manifold.extendChartById
            b'.chart.symm.toOpenPartialHomeomorph (D 0) y
          = b'.chart.symm.toOpenPartialHomeomorph.symm
            (b'.chart.symm.toOpenPartialHomeomorph y) := by
        rw [hD0]
        exact ite_eq_left hy
      rw [h1, OpenPartialHomeomorph.left_inv _ hy]
      simp only [Diffeomorph.coe_refl, id_eq]
    · have h2 : DifferentialGeometry.Topology.Manifold.extendChartById
            b'.chart.symm.toOpenPartialHomeomorph (D 0) y = y := by
        rw [hD0]
        exact ite_eq_right hy
      rw [h2]
      rfl
  refine ⟨J, b'.chart.symm.toOpenPartialHomeomorph.symm '' K, hKc, ?_, hJ0, hJc, hJi, ?_, ?_,
    ?_⟩
  · rw [hset]
    exact havoid
  · intro t x hx
    exact (hKfixU t x hx).1
  · intro t x hx
    exact (hKfixU t x hx).2
  · intro x hx
    rw [(hJe 1 (b.chart x)).1,
      DifferentialGeometry.Topology.extendChartById_chartSymm_of_target b' (D 1)
        (hover ⟨x, hx, rfl⟩),
      hact x hx]

open DifferentialGeometry.Topology.Manifold in
theorem ballChartIsotopicAwayFromCompactOnClosedBall_of_closedBallComparison_and_tube
    {U : Type u} [TopologicalSpace U] [ChartedSpace ThreeSpace U]
    [T2Space U] (b b' : BallChart 3 (𝓡 3) U) (C : Set U) {ρ : ℝ} (hρ : 0 < ρ)
    (hsrc : Metric.closedBall (0 : ThreeSpace) ρ ⊆ b.chart.source)
    (hsrc' : Metric.closedBall (0 : ThreeSpace) ρ ⊆ b'.chart.source)
    (hC : IsCompact C)
    (hcmp : b.chart '' Metric.closedBall (0 : ThreeSpace) ρ ⊆ b'.chart.target)
    (hdisj : Disjoint (b.chart '' Metric.closedBall (0 : ThreeSpace) ρ) C)
    (hdisj' : Disjoint (b'.chart '' Metric.closedBall (0 : ThreeSpace) ρ) C)
    (hdet : 0 < (fderiv ℝ (fun x : ThreeSpace => b'.chart.symm (b.chart x)) 0).det)
    (htube : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) • (b'.chart.symm (b.chart 0)) + t • (0 : ThreeSpace)
        ∈ b'.chart.source ∩ b'.chart ⁻¹' Cᶜ) :
    ballChartIsotopicAwayFromCompactOnClosedBall b b' C ρ := by
  classical
  let ψ : PartialDiffeomorph ThreeModel ThreeModel ThreeSpace ThreeSpace ∞ :=
    b.chart.trans b'.chart.symm
  have hψcoe : (ψ : ThreeSpace → ThreeSpace)
      = fun y : ThreeSpace => b'.chart.symm (b.chart y) := rfl
  have hψ0 : ψ (0 : ThreeSpace) = b'.chart.symm (b.chart 0) := rfl
  have hψsrc : Metric.closedBall (0 : ThreeSpace) ρ ⊆ ψ.source := by
    intro y hy
    rw [PartialDiffeomorph.trans_source]
    exact ⟨hsrc hy, hcmp ⟨y, hy, rfl⟩⟩
  have hψcont : ContinuousOn (fun y : ThreeSpace => b'.chart.symm (b.chart y))
      (Metric.closedBall (0 : ThreeSpace) ρ) := by
    refine (b'.chart.symm.contMDiffOn_toFun.continuousOn).comp ?_ fun x hx => ?_
    · exact b.chart.contMDiffOn_toFun.continuousOn.mono fun x hx => hsrc hx
    · exact hcmp ⟨x, hx, rfl⟩
  have hsegcont : Continuous fun t : ℝ =>
      (1 - t) • (b'.chart.symm (b.chart 0)) + t • (0 : ThreeSpace) := by fun_prop
  let A : Set ThreeSpace := Metric.closedBall (0 : ThreeSpace) ρ ∪
    (fun y : ThreeSpace => b'.chart.symm (b.chart y)) '' Metric.closedBall (0 : ThreeSpace) ρ ∪
    (fun t : ℝ => (1 - t) • (b'.chart.symm (b.chart 0)) + t • (0 : ThreeSpace)) ''
      Set.Icc (0 : ℝ) 1
  have hAc : IsCompact A := by
    have h1 : IsCompact ((fun y : ThreeSpace => b'.chart.symm (b.chart y)) ''
        Metric.closedBall (0 : ThreeSpace) ρ) :=
      (isCompact_closedBall (0 : ThreeSpace) ρ).image_of_continuousOn hψcont
    have h2 : IsCompact ((fun t : ℝ =>
        (1 - t) • (b'.chart.symm (b.chart 0)) + t • (0 : ThreeSpace)) '' Set.Icc (0 : ℝ) 1) :=
      isCompact_Icc.image hsegcont
    exact ((isCompact_closedBall (0 : ThreeSpace) ρ).union h1).union h2
  have hAW : A ⊆ b'.chart.source ∩ b'.chart ⁻¹' Cᶜ := by
    rintro z ((hz1 | hz2) | hz3)
    · exact ⟨hsrc' hz1, Set.disjoint_left.mp hdisj' ⟨z, hz1, rfl⟩⟩
    · obtain ⟨y, hy, rfl⟩ := hz2
      have hytgt : b.chart y ∈ b'.chart.target := hcmp ⟨y, hy, rfl⟩
      refine ⟨PartialEquiv.map_target b'.chart.toPartialEquiv hytgt, ?_⟩
      simpa only [Set.mem_preimage] using by
        rw [PartialDiffeomorph.apply_symm_apply b'.chart hytgt]
        exact Set.disjoint_left.mp hdisj ⟨y, hy, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := hz3
      exact htube t ht
  obtain ⟨δ, hδpos, hδsub⟩ := hAc.exists_cthickening_subset_open
    (b'.chart.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage b'.chart.open_source
      hC.isClosed.isOpen_compl) hAW
  have hVW : Metric.thickening δ A ⊆ b'.chart.source ∩ b'.chart ⁻¹' Cᶜ :=
    fun z hz => hδsub (Metric.thickening_subset_cthickening δ A hz)
  have hAV : A ⊆ Metric.thickening δ A := Metric.self_subset_thickening hδpos A
  have hVA : Metric.closedBall (0 : ThreeSpace) ρ ⊆ Metric.thickening δ A :=
    fun z hz => hAV (Or.inl (Or.inl hz))
  let φ₁ : PartialDiffeomorph ThreeModel ThreeModel ThreeSpace ThreeSpace ∞ :=
    (Diffeomorph.refl ThreeModel ThreeSpace ∞).toPartialDiffeomorph
  have hφ₁coe : (φ₁ : ThreeSpace → ThreeSpace) = id := rfl
  have hφ₁src : Metric.closedBall (0 : ThreeSpace) ρ ⊆ φ₁.source := fun _ _ => mem_univ _
  have hVψ : ψ '' Metric.closedBall (0 : ThreeSpace) ρ ⊆ Metric.thickening δ A :=
    fun z ⟨y, hy, hzy⟩ => hAV (Or.inl (Or.inr ⟨y, hy, hzy⟩))
  have hVid : φ₁ '' Metric.closedBall (0 : ThreeSpace) ρ ⊆ Metric.thickening δ A :=
    fun z ⟨y, hy, hzy⟩ => hzy ▸ hVA hy
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) • ψ 0 + t • φ₁ 0 ∈ Metric.thickening δ A := by
    intro t ht
    have h0 : ψ (0 : ThreeSpace) = b'.chart.symm (b.chart 0) := rfl
    have h1 : φ₁ (0 : ThreeSpace) = 0 := rfl
    rw [h0, h1]
    exact hAV (Or.inr ⟨t, ht, rfl⟩)
  have hdetid : (fderiv ℝ (φ₁ : ThreeSpace → ThreeSpace) 0).det = 1 := by
    rw [hφ₁coe, fderiv_id]
    change LinearMap.det (1 : ThreeSpace →ₗ[ℝ] ThreeSpace) = 1
    exact map_one _
  have hori : 0 < (fderiv ℝ (ψ : ThreeSpace → ThreeSpace) 0).det *
      (fderiv ℝ (φ₁ : ThreeSpace → ThreeSpace) 0).det := by
    rw [hdetid, mul_one]
    rwa [hψcoe]
  obtain ⟨M, hMc, hMi, hM0, hMact, KM, hKMc, hKMV, hKMfix⟩ :=
    exists_isotopy_eqOn_closedBall_of_partialDiffeomorphs_of_subset_of_radius
      ψ φ₁ hρ hψsrc hφ₁src Metric.isOpen_thickening hVψ hVid hseg hori
  refine ballChartIsotopicAwayFromCompactOnClosedBall_of_modelIsotopy b b' C ρ M hMc hMi hM0
    hKMc (fun z hz => (hVW (hKMV hz)).1) hKMfix ?_ hcmp ?_
  · rw [Set.disjoint_left]
    rintro z ⟨k, hk, rfl⟩ hzC
    exact (hVW (hKMV hk)).2 hzC
  · intro x hx
    exact hMact x hx

theorem orientedBallChartIsotopicAwayFromCompact_of_centerComparison_and_tube
    {U : Type u} [TopologicalSpace U] [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    [T2Space U] (o : ManifoldOrientation ThreeModel U 3) (b b' : OrientedBallEmbedding U o)
    (C : Set U)
    (hC : IsCompact C)
    (hdisj : Disjoint (b.chart '' Metric.closedBall (0 : ThreeSpace) 1) C)
    (hdisj' : Disjoint (b'.chart '' Metric.closedBall (0 : ThreeSpace) 1) C)
    (hcenter : b.chart 0 ∈ b'.chart.target)
    (hdet : 0 < (fderiv ℝ (fun x : ThreeSpace => b'.chart.symm (b.chart x)) 0).det)
    (htube : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) • (b'.chart.symm (b.chart 0)) + t • (0 : ThreeSpace)
        ∈ b'.chart.source ∩ b'.chart ⁻¹' Cᶜ) :
    orientedBallChartIsotopicAwayFromCompact o b b' C := by
  classical
  have h0src : (0 : ThreeSpace) ∈ b.chart.source :=
    b.closedBall_subset_source (Metric.mem_closedBall_self (by norm_num))
  have hcontb : ContinuousAt (b.chart : ThreeSpace → U) (0 : ThreeSpace) :=
    b.chart.contMDiffOn_toFun.continuousOn.continuousAt (b.chart.open_source.mem_nhds h0src)
  obtain ⟨ε₀, hε₀pos, hε₀sub⟩ :=
    Metric.mem_nhds_iff.mp (hcontb (b'.chart.open_target.mem_nhds hcenter))
  set ε : ℝ := min ε₀ 1 / 2 with hεdef
  have hεpos : 0 < ε := by
    rw [hεdef]
    have : (0 : ℝ) < min ε₀ 1 := lt_min hε₀pos (by norm_num)
    linarith
  have hεlt : ε < ε₀ := by
    rw [hεdef]
    have hle : min ε₀ 1 ≤ ε₀ := min_le_left _ _
    linarith
  have hεle : ε ≤ 1 := by
    rw [hεdef]
    have := min_le_right ε₀ (1 : ℝ)
    linarith
  have hεcmp : b.chart '' Metric.closedBall (0 : ThreeSpace) ε ⊆ b'.chart.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact hε₀sub (Metric.closedBall_subset_ball hεlt hx)
  have hVbopen : IsOpen (b.chart.target ∩ Cᶜ) :=
    b.chart.open_target.inter hC.isClosed.isOpen_compl
  have hbVb : b.chart '' Metric.closedBall (0 : ThreeSpace) 1 ⊆ b.chart.target ∩ Cᶜ :=
    fun z ⟨x, hx, hzx⟩ =>
      ⟨hzx ▸ PartialEquiv.map_source b.chart.toPartialEquiv
          (b.closedBall_subset_source (Metric.closedBall_subset_closedBall (by norm_num) hx)),
        Set.disjoint_left.mp hdisj ⟨x, hx, hzx⟩⟩
  have hVdopen : IsOpen (b'.chart.target ∩ Cᶜ) :=
    b'.chart.open_target.inter hC.isClosed.isOpen_compl
  have hdVd : b'.chart '' Metric.closedBall (0 : ThreeSpace) 1 ⊆ b'.chart.target ∩ Cᶜ :=
    fun z ⟨x, hx, hzx⟩ =>
      ⟨hzx ▸ PartialEquiv.map_source b'.chart.toPartialEquiv
          (b'.closedBall_subset_source (Metric.closedBall_subset_closedBall (by norm_num) hx)),
        Set.disjoint_left.mp hdisj' ⟨x, hx, hzx⟩⟩
  obtain ⟨A, hAc, hAi, hA0, hArad, KA, hKAc, hKAV, -, hKAfix⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_diffeomorphs_contracting_embedded_closedBall
      b.chart (r := 1) (by norm_num)
      (fun z hz => b.closedBall_subset_source
        (Metric.closedBall_subset_closedBall (by norm_num) hz))
      hVbopen hbVb
  obtain ⟨Df, hDfc, hDfi, hDf0, hDfrad, KD, hKDc, hKDV, -, hKDfix⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_diffeomorphs_contracting_embedded_closedBall
      b'.chart (r := 1) (by norm_num)
      (fun z hz => b'.closedBall_subset_source
        (Metric.closedBall_subset_closedBall (by norm_num) hz))
      hVdopen hdVd
  set s : ℝ := max 0 (Real.log (2 / ε)) with hsdef
  have hsnn : 0 ≤ s := le_max_left _ _
  have hexple : Real.exp (-s) ≤ ε / 2 := by
    have h1 : Real.log (2 / ε) ≤ s := le_max_right _ _
    have h2 : Real.exp (-s) ≤ Real.exp (-(Real.log (2 / ε))) := Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp (-(Real.log (2 / ε))) = ε / 2 := by
      have h4 : -(Real.log (2 / ε)) = Real.log (ε / 2) := by
        rw [Real.log_div (by norm_num : (2 : ℝ) ≠ 0) hεpos.ne',
          Real.log_div hεpos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
        ring
      rw [h4, Real.exp_log (by positivity : (0 : ℝ) < ε / 2)]
    linarith [h2, h3.le, h3.ge]
  set ρ : ℝ := Real.exp (-s) with hρdef
  have hρpos : 0 < ρ := by
    rw [hρdef]
    exact Real.exp_pos _
  have hρε : ρ ≤ ε := by
    have := hexple
    linarith
  have hρ1 : ρ ≤ 1 := by
    have := hexple
    linarith
  have hsrcρ : Metric.closedBall (0 : ThreeSpace) ρ ⊆ b.chart.source := fun z hz =>
    b.closedBall_subset_source (Metric.closedBall_subset_closedBall (by linarith) hz)
  have hsrcρ' : Metric.closedBall (0 : ThreeSpace) ρ ⊆ b'.chart.source := fun z hz =>
    b'.closedBall_subset_source (Metric.closedBall_subset_closedBall (by linarith) hz)
  have hcmpρ : b.chart '' Metric.closedBall (0 : ThreeSpace) ρ ⊆ b'.chart.target :=
    fun z ⟨x, hx, hzx⟩ =>
      hεcmp ⟨x, Metric.closedBall_subset_closedBall hρε hx, hzx⟩
  have hdisjρ : Disjoint (b.chart '' Metric.closedBall (0 : ThreeSpace) ρ) C :=
    hdisj.mono_left (Set.image_mono (Metric.closedBall_subset_closedBall hρ1))
  have hdisjρ' : Disjoint (b'.chart '' Metric.closedBall (0 : ThreeSpace) ρ) C :=
    hdisj'.mono_left (Set.image_mono (Metric.closedBall_subset_closedBall hρ1))
  obtain ⟨G, KG, hKGc, hKGdisj, hG0, hGc, hGi, hGfix, hGfixi, hGact⟩ :=
    ballChartIsotopicAwayFromCompactOnClosedBall_of_closedBallComparison_and_tube
      b.toBallChart b'.toBallChart C hρpos hsrcρ hsrcρ' hC hcmpρ hdisjρ hdisjρ' hdet htube
  set E : ℝ → Diffeomorph ThreeModel ThreeModel U U ∞ := fun t => A (t * s) with hEdef
  set Fm : ℝ → Diffeomorph ThreeModel ThreeModel U U ∞ :=
    fun t => (Df (t * s)).symm with hFdef
  set J : ℝ → Diffeomorph ThreeModel ThreeModel U U ∞ :=
    fun t => (E t).trans ((G t).trans (Fm t)) with hJdef
  have hJapply : ∀ t y, J t y = Fm t (G t (E t y)) := fun t y => rfl
  have hJ0 : J 0 = Diffeomorph.refl ThreeModel U ∞ := by
    apply Diffeomorph.ext
    intro y
    rw [hJapply, hEdef, hFdef]
    simp only [zero_mul, hA0, hG0, Diffeomorph.coe_refl, id_eq, hDf0]
    rfl
  have hJc : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
      (fun q : ℝ × U => J q.1 q.2) := by
    have hm : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) (𝓘(ℝ, ℝ).prod ThreeModel) ∞
        (fun q : ℝ × U => (q.1 * s, q.2)) :=
      (contMDiff_fst.mul contMDiff_const).prodMk contMDiff_snd
    have hEc : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
        (fun q : ℝ × U => E q.1 q.2) := by
      have h := hAc.comp hm
      have he : (fun q : ℝ × U => E q.1 q.2) = fun q : ℝ × U => A (q.1 * s) q.2 := by
        funext q
        rw [hEdef]
      rw [he]
      exact h
    have hFc : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
        (fun q : ℝ × U => Fm q.1 q.2) := by
      have h := hDfi.comp hm
      have he : (fun q : ℝ × U => Fm q.1 q.2) =
          fun q : ℝ × U => (Df (q.1 * s)).symm q.2 := by
        funext q
        rw [hFdef]
      rw [he]
      exact h
    have hm1 : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) (𝓘(ℝ, ℝ).prod ThreeModel) ∞
        (fun q : ℝ × U => (q.1, E q.1 q.2)) := contMDiff_fst.prodMk hEc
    have hinner : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
        (fun q : ℝ × U => G q.1 (E q.1 q.2)) := hGc.comp hm1
    have hm2 : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) (𝓘(ℝ, ℝ).prod ThreeModel) ∞
        (fun q : ℝ × U => (q.1, G q.1 (E q.1 q.2))) := contMDiff_fst.prodMk hinner
    have h := hFc.comp hm2
    have he : (fun q : ℝ × U => J q.1 q.2) =
        fun q : ℝ × U => Fm q.1 (G q.1 (E q.1 q.2)) := by
      funext q
      exact hJapply q.1 q.2
    rw [he]
    exact h
  have hJsymm : ∀ t y, (J t).symm y = (E t).symm ((G t).symm ((Fm t).symm y)) := by
    intro t y
    have h : J t ((E t).symm ((G t).symm ((Fm t).symm y))) = y := by
      rw [hJapply]
      rw [Diffeomorph.apply_symm_apply, Diffeomorph.apply_symm_apply,
        Diffeomorph.apply_symm_apply]
    have hs := Diffeomorph.symm_apply_apply (J t) ((E t).symm ((G t).symm ((Fm t).symm y)))
    rw [h] at hs
    exact hs
  have hJi : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
      (fun q : ℝ × U => (J q.1).symm q.2) := by
    have hm : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) (𝓘(ℝ, ℝ).prod ThreeModel) ∞
        (fun q : ℝ × U => (q.1 * s, q.2)) :=
      (contMDiff_fst.mul contMDiff_const).prodMk contMDiff_snd
    have hEi : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
        (fun q : ℝ × U => (E q.1).symm q.2) := by
      have h := hAi.comp hm
      have he : (fun q : ℝ × U => (E q.1).symm q.2) =
          fun q : ℝ × U => (A (q.1 * s)).symm q.2 := by
        funext q
        rw [hEdef]
      rw [he]
      exact h
    have hFi : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
        (fun q : ℝ × U => (Fm q.1).symm q.2) := by
      have h := hDfc.comp hm
      have he : (fun q : ℝ × U => (Fm q.1).symm q.2) =
          fun q : ℝ × U => Df (q.1 * s) q.2 := by
        funext q
        rw [hFdef]
        rfl
      rw [he]
      exact h
    have hm1 : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) (𝓘(ℝ, ℝ).prod ThreeModel) ∞
        (fun q : ℝ × U => (q.1, (Fm q.1).symm q.2)) := contMDiff_fst.prodMk hFi
    have hinner : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
        (fun q : ℝ × U => (G q.1).symm ((Fm q.1).symm q.2)) := hGi.comp hm1
    have hm2 : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) (𝓘(ℝ, ℝ).prod ThreeModel) ∞
        (fun q : ℝ × U => (q.1, (G q.1).symm ((Fm q.1).symm q.2))) :=
      contMDiff_fst.prodMk hinner
    have h := hEi.comp hm2
    have he : (fun q : ℝ × U => (J q.1).symm q.2) =
        fun q : ℝ × U => (E q.1).symm ((G q.1).symm ((Fm q.1).symm q.2)) := by
      funext q
      exact hJsymm q.1 q.2
    rw [he]
    exact h
  have hfixJ : ∀ t, Set.EqOn (J t) (id : U → U) (KA ∪ KG ∪ KD)ᶜ := by
    intro t z hz
    have hzA : z ∉ KA := fun h => hz (Or.inl (Or.inl h))
    have hzG : z ∉ KG := fun h => hz (Or.inl (Or.inr h))
    have hzD : z ∉ KD := fun h => hz (Or.inr h)
    have hE : E t z = z := by
      rw [hEdef]
      exact (hKAfix (t * s) z hzA).1
    have hF : Fm t z = z := by
      rw [hFdef]
      exact (hKDfix (t * s) z hzD).2
    have hG : G t z = z := hGfix t hzG
    change J t z = z
    rw [hJapply, hE, hG, hF]
  have hfixJi : ∀ t, Set.EqOn (J t).symm (id : U → U) (KA ∪ KG ∪ KD)ᶜ := by
    intro t z hz
    have hzA : z ∉ KA := fun h => hz (Or.inl (Or.inl h))
    have hzG : z ∉ KG := fun h => hz (Or.inl (Or.inr h))
    have hzD : z ∉ KD := fun h => hz (Or.inr h)
    have hE : (E t).symm z = z := by
      rw [hEdef]
      exact (hKAfix (t * s) z hzA).2
    have hF : (Fm t).symm z = z := by
      rw [hFdef]
      exact (hKDfix (t * s) z hzD).1
    have hG : (G t).symm z = z := hGfixi t hzG
    change (J t).symm z = z
    rw [hJsymm t z, hF, hG, hE]
  have hJact : ∀ x ∈ Metric.closedBall (0 : ThreeSpace) 1, J 1 (b.chart x) = b'.chart x := by
    intro x hx
    have hx1 : ‖x‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hx
    have hexp1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hsnn)
    have hxA : E 1 (b.chart x) = b.chart (Real.exp (-s) • x) := by
      rw [hEdef]
      simp only [one_mul]
      exact hArad s x hsnn hx
    have hmem : Real.exp (-s) • x ∈ Metric.closedBall (0 : ThreeSpace) ρ := by
      rw [hρdef, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      nlinarith [hx1, Real.exp_pos (-s), norm_nonneg x]
    have hFm : Fm 1 (b'.chart (Real.exp (-s) • x)) = b'.chart x := by
      rw [hFdef]
      simp only [one_mul]
      have hD : Df s (b'.chart x) = b'.chart (Real.exp (-s) • x) := hDfrad s x hsnn hx
      rw [← hD, Diffeomorph.symm_apply_apply]
    have hG : G 1 (b.chart (Real.exp (-s) • x)) = b'.chart (Real.exp (-s) • x) := hGact _ hmem
    rw [hJapply, hxA, hG, hFm]
  have hKdisj : Disjoint (KA ∪ KG ∪ KD) C := by
    rw [Set.disjoint_left]
    rintro z ((hzA | hzG) | hzD) hzC
    · exact (hKAV hzA).2 hzC
    · exact Set.disjoint_left.mp hKGdisj hzG hzC
    · exact (hKDV hzD).2 hzC
  exact ⟨J, KA ∪ KG ∪ KD, (hKAc.union hKGc).union hKDc, hKdisj, hJ0, hJc, hJi, hfixJ, hfixJi,
    hJact⟩

theorem orientedBallChartIsotopicAwayFromCompact_centerComparison_hypotheses_satisfiable
    {U : Type u} [TopologicalSpace U] [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    (o : ManifoldOrientation ThreeModel U 3) (b : OrientedBallEmbedding U o) :
    ∃ (b' : OrientedBallEmbedding U o) (C : Set U), IsCompact C ∧
      b.chart '' Metric.closedBall (0 : ThreeSpace) 1 ⊆ b'.chart.target ∧
      Disjoint (b.chart '' Metric.closedBall (0 : ThreeSpace) 1) C ∧
      Disjoint (b'.chart '' Metric.closedBall (0 : ThreeSpace) 1) C ∧
      b.chart 0 ∈ b'.chart.target ∧
      0 < (fderiv ℝ (fun x : ThreeSpace => b'.chart.symm (b.chart x)) 0).det ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - t) • (b'.chart.symm (b.chart 0)) + t • (0 : ThreeSpace)
          ∈ b'.chart.source ∩ b'.chart ⁻¹' Cᶜ) ∧
      orientedBallChartIsotopicAwayFromCompact o b b' C := by
  have h0src : (0 : ThreeSpace) ∈ b.chart.source :=
    b.closedBall_subset_source (Metric.mem_closedBall_self (by norm_num))
  have hbimg : b.chart '' Metric.closedBall (0 : ThreeSpace) 1 ⊆ b.chart.target :=
    fun z ⟨x, hx, hzx⟩ =>
      hzx ▸ PartialEquiv.map_source b.chart.toPartialEquiv
        (b.closedBall_subset_source (Metric.closedBall_subset_closedBall (by norm_num) hx))
  have hev : (fun x : ThreeSpace => b.chart.symm (b.chart x)) =ᶠ[𝓝 (0 : ThreeSpace)] id := by
    filter_upwards [b.chart.open_source.mem_nhds h0src] with y hy
    exact PartialDiffeomorph.symm_apply_apply b.chart hy
  have hdet : 0 < (fderiv ℝ (fun x : ThreeSpace => b.chart.symm (b.chart x)) 0).det := by
    rw [Filter.EventuallyEq.fderiv_eq hev, fderiv_id]
    change (0 : ℝ) < LinearMap.det (1 : ThreeSpace →ₗ[ℝ] ThreeSpace)
    rw [map_one]
    norm_num
  have hsymm : b.chart.symm (b.chart 0) = 0 := PartialDiffeomorph.symm_apply_apply b.chart h0src
  have hcenter : b.chart 0 ∈ b.chart.target :=
    PartialEquiv.map_source b.chart.toPartialEquiv h0src
  exact ⟨b, ∅, isCompact_empty, hbimg, by simp, by simp,
    hcenter, hdet,
    fun t _ => by
      rw [hsymm]
      simp only [smul_zero, zero_add]
      exact ⟨h0src, by simp⟩,
    orientedBallChartIsotopicAwayFromCompact_self b ∅⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/ManifoldIsotopyExtension.lean ======
