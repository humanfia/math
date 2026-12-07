-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/BackwardScalarExterior.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/RecenteredFarField.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/RecenteredScalarBound.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/BackwardScalarBound.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Neck.BallComplement
import Submission.DG.Geometry.Curvature.ScalarControlsRm
import Submission.DG.Geometry.Curvature.DimensionThree.CurvatureOperator.Nonnegative
import Submission.DG.Geometry.Curvature.Bounds.RicciUpper
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FarSpatialNeck
import Submission.DG.Geometry.Neck.SeparatingSphere
import Submission.DG.Geometry.Neck.SpatialDiameter
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RecenteredScalarBoundReduction
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornBarriersRadialNesting
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NormalizedSourceComparison
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.LocalPropagation
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RoundModelCoveringBall
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornBoundedCurvatureFrontier
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Regularity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornStructure
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BackwardFiniteHorizon
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalSliceScalarTransfer

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/BackwardScalarExterior.lean ======
section


set_option autoImplicit false
noncomputable section
open Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem TerminalLimit.exists_uniform_pathConnected_ball_complement
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} (L : TerminalLimit X) :
    ∃ r : ℝ, 0 < r ∧ ∀ p : L.space.M,
      IsPathConnected (riemannianBallOf L.space.metric p r)ᶜ := by
  obtain ⟨Q₀, hQ₀⟩ := L.scalar_bound
  let Q := max Q₀ 0
  have hbound : ∀ x : L.space.M,
      Tensor0SBundle.normSq0S L.space.metric x 4 (metricRm04At L.space.metric x) ≤
        100 ^ 2 * Q ^ 2 := by
    intro x
    have hop : metricAlgebraicCurvatureTensorAt L.space.metric x ∈
        algebraicCurvatureOperatorNonnegativeCone := by
      apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff_sectional
        L.space.metric x (by simp [ThreeSpace])).mpr
      intro v w
      have hvec : (fun i => ![v, w, w, v] i) = vec4 (I := I3) v w w v := by
        funext i
        fin_cases i <;> simp [vec4]
      simpa only [zero_mul, metricRm04StandardAt_apply, hvec] using
        L.nonnegative x (mem_univ x) v w
    have hnorm := normSq_metricRm04_le_scalar_sq_of_curvatureOperator_nonnegative
      L.space.metric x (by simp [ThreeSpace]) hop
    have hR0 := metricScalarAt_nonnegative_of_curvatureOperator_nonnegative L.space.metric x hop
    have hRQ : metricScalarAt L.space.metric x ≤ Q := (hQ₀ x).trans (le_max_left _ _)
    exact hnorm.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hR0 hRQ 2) (by positivity))
  obtain ⟨kappa', hkappa', hnc⟩ := L.noncollapse
  exact exists_uniform_pathConnected_ball_complement_of_metricNoncollapsed hkappa' (by positivity)
    L.space L.complete L.connected hnc hbound

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end

set_option autoImplicit false
noncomputable section
open Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

private theorem sectional_nonnegative_of_secLower_zero
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold I3 ∞ M] (g : SmoothRiemannianMetric I3 M)
    (h : SecLower g 0 univ) : DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature g := by
  apply (DifferentialGeometry.Geometry.hasNonnegativeSectionalCurvature_iff g).mpr
  intro x v w
  have hvec : (fun i => ![v, w, w, v] i) = vec4 (I := I3) v w w v := by
    funext i
    fin_cases i <;> simp [vec4]
  simpa only [zero_mul, metricRm04StandardAt_apply, hvec] using h x (mem_univ x) v w

theorem exists_uniform_scalar_bound_outside_terminal_ball (kappa : ℝ) :
    ∃ epsStar : ℝ, 0 < epsStar ∧
      ∀ {eps sigma : ℝ} {Phi : ℝ → ℝ}, eps ≤ epsStar →
        ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X),
          ¬ CompactSpace L.space.M → ∀ (A : ℝ), 0 ≤ A → ∀ p : L.space.M,
          ∃ R C : ℝ, 0 < R ∧ 0 < C ∧
            ∀ (J : RealTimeInterval) (B : BackwardExtension L J) s, s ∈ J.carrier →
              (∀ x y : L.space.M,
                metricDistance L.space.metric x y ≤ metricDistance (B.solution.base.metric s) x y ∧
                metricDistance (B.solution.base.metric s) x y ≤ metricDistance L.space.metric x y + A) →
              ∀ y : L.space.M, R < metricDistance L.space.metric p y →
                B.solution.scalar s y ≤ C := by
  obtain ⟨eta0, heta0, hsep⟩ := exists_far_spatialNeck_unbounded_separated_component_of_nonnegative.{u}
  let alpha := min (eta0 / 4) (1 / 64)
  have halpha : 0 < alpha := lt_min (by positivity) (by norm_num)
  have hsmall : alpha < 1 / 32 := (min_le_right _ _).trans_lt (by norm_num)
  have htol : 2 * alpha ≤ eta0 := by
    have h := min_le_left (eta0 / 4) (1 / 64 : ℝ)
    change alpha ≤ eta0 / 4 at h
    linarith
  obtain ⟨epsStar, hepsStar, hneck⟩ := exists_far_spatialNeck_of_backwardExtension.{u}
    kappa halpha hsmall
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps sigma Phi heps X L hnoncompact A hA p
  let _ : ConnectedSpace L.space.M := L.connected
  let _ : NoncompactSpace L.space.M := ⟨fun h => hnoncompact (isCompact_univ_iff.mp h)⟩
  let _ : EMetricSpace L.space.M := L.space.emetricSpace
  have hfinite (x y : L.space.M) : edist x y ≠ ⊤ := riemannianEDistOf_ne_top L.space.metric x y
  let _ : MetricSpace L.space.M := EMetricSpace.toMetricSpace hfinite
  have hdist (x y : L.space.M) : dist x y = metricDistance L.space.metric x y := rfl
  obtain ⟨r, hr, hball⟩ := L.exists_uniform_pathConnected_ball_complement
  have hcomplete0 : RiemannianMetricComplete L.space.metric := ⟨L.complete.complete⟩
  have hsec0 := sectional_nonnegative_of_secLower_zero L.space.metric L.nonnegative
  obtain ⟨Rn, hRn, hcenter⟩ := hneck heps X L hnoncompact A hA p
  obtain ⟨Rs, Cs, hRs, hCs, hseparate⟩ := hsep L.space.M L.space.metric hcomplete0 hsec0 p A hA
  obtain ⟨Cd, hCd, hdiam⟩ := exists_uniform_spatial_neck_core_diameter (M := L.space.M)
  let R := max Rn (max Rs r) + 1
  let C := max 4 (max Cs ((Cd / r) ^ 2)) + 1
  have hR : 0 < R := by dsimp [R]; linarith [le_max_left Rn (max Rs r)]
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨R, C, hR, hC, ?_⟩
  intro J B s hs herror y hy
  by_contra hnot
  have hqbig : max 4 (max Cs ((Cd / r) ^ 2)) < B.solution.scalar s y := by
    dsimp [C] at hnot
    linarith
  have hq4 : 4 < B.solution.scalar s y := (le_max_left _ _).trans_lt hqbig
  have hqCs : Cs < B.solution.scalar s y :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hqbig
  have hqscale : (Cd / r) ^ 2 < B.solution.scalar s y :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hqbig
  have hyrn : Rn < metricDistance L.space.metric p y := by
    dsimp [R] at hy
    linarith [le_max_left Rn (max Rs r)]
  have hyrs : Rs < metricDistance L.space.metric p y := by
    dsimp [R] at hy
    linarith [(le_max_left Rs r).trans (le_max_right Rn (max Rs r))]
  have hyr : r < metricDistance L.space.metric p y := by
    dsimp [R] at hy
    linarith [(le_max_right Rs r).trans (le_max_right Rn (max Rs r))]
  have habs : ∀ x z : L.space.M,
      |metricDistance (B.solution.base.metric s) x z - metricDistance L.space.metric x z| ≤ A := by
    intro x z
    rw [abs_of_nonneg (sub_nonneg.mpr (herror x z).1)]
    linarith [(herror x z).2]
  obtain ⟨nk⟩ := hcenter J B s hs habs y hyrn hq4
  have hdiamr : Cd / Real.sqrt (B.solution.scalar s y) < r := by
    have hq : 0 < B.solution.scalar s y := by linarith
    have hroot := Real.sq_sqrt hq.le
    have hdiv : 0 ≤ Cd / r := div_nonneg hCd.le hr.le
    have hlt : Cd / r < Real.sqrt (B.solution.scalar s y) := by
      nlinarith [Real.sqrt_nonneg (B.solution.scalar s y)]
    have hcross := (div_lt_iff₀ hr).mp hlt
    apply (div_lt_iff₀ (Real.sqrt_pos.mpr hq)).mpr
    nlinarith
  let S := nk.map '' (univ ×ˢ ({0} : Set ℝ))
  have hcentral : S ⊆ riemannianBallOf L.space.metric y r := by
    intro w hw
    have hycore : y ∈ nk.map '' (univ ×ˢ Icc (-10 : ℝ) 10) :=
      ⟨(nk.center, 0), ⟨mem_univ _, by norm_num⟩, nk.center_eq⟩
    have hwcore : w ∈ nk.map '' (univ ×ˢ Icc (-10 : ℝ) 10) := by
      obtain ⟨u, hu, rfl⟩ := hw
      exact ⟨u, ⟨hu.1, by rw [show u.2 = 0 from hu.2]; norm_num⟩, rfl⟩
    have hd := (herror y w).1.trans_lt
      ((hdiam (B.solution.base.metric s) (2 * alpha) y nk y hycore w hwcore).trans_lt hdiamr)
    change riemannianEDistOf L.space.metric y w < ENNReal.ofReal r
    rw [← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top _ _ _)]
    exact ENNReal.ofReal_lt_ofReal_iff hr |>.mpr hd
  have hp : p ∈ (riemannianBallOf L.space.metric y r)ᶜ := by
    intro hmem
    have hsmall := ENNReal.toReal_lt_of_lt_ofReal hmem
    change metricDistance L.space.metric y p < r at hsmall
    rw [show metricDistance L.space.metric y p = metricDistance L.space.metric p y from
      by simp only [metricDistance, riemannianEDistOf_comm]] at hsmall
    linarith
  have hcomplete : RiemannianMetricComplete (B.solution.base.metric s) := ⟨(B.complete s hs).complete⟩
  have hsec := sectional_nonnegative_of_secLower_zero (B.solution.base.metric s) (B.nonnegative s hs)
  obtain ⟨z, hzfar, hzcomp⟩ := hseparate (B.solution.base.metric s) hcomplete hsec
    (2 * alpha) y nk htol habs hyrs hqCs (metricDistance L.space.metric p y + r)
  have hz : z ∈ (riemannianBallOf L.space.metric y r)ᶜ := by
    intro hmem
    have hsmall := ENNReal.toReal_lt_of_lt_ofReal hmem
    change metricDistance L.space.metric y z < r at hsmall
    have htri := dist_triangle p y z
    rw [hdist, hdist, hdist] at htri
    linarith
  have hcomponent : (riemannianBallOf L.space.metric y r)ᶜ ⊆ connectedComponentIn Sᶜ p :=
    (hball y).isConnected.isPreconnected.subset_connectedComponentIn hp
      (compl_subset_compl.mpr hcentral)
  exact hzcomp (hcomponent hz)

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/BackwardScalarExterior.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/RecenteredFarField.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open Bundle
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

section Bookkeeping

theorem parabolicTime_mem_backwardCarrier {Hd s B u : ℝ} (hB : 0 < B)
    (hs0 : s ≤ 0)
    (hlo : -(B * (2 * Hd + s)) ≤ u) (hhi : u ≤ 0) :
    DifferentialGeometry.PDE.RicciFlow.parabolicTime s B u ∈ Set.Icc (-(2 * Hd)) 0 := by
  constructor
  · have h1 : -(2 * Hd + s) ≤ u / B := by
      rw [le_div_iff₀ hB]
      nlinarith [hlo]
    dsimp only [DifferentialGeometry.PDE.RicciFlow.parabolicTime]
    linarith
  · have h1 : u / B ≤ 0 := div_nonpos_of_nonpos_of_nonneg hhi hB.le
    dsimp only [DifferentialGeometry.PDE.RicciFlow.parabolicTime]
    linarith

theorem parabolicTime_mem_backwardRegular {Hd s B u : ℝ} (hB : 0 < B)
    (hs0 : s ≤ 0) (hlo : -(B * (2 * Hd + s)) < u) (hhi : u < 0) :
    DifferentialGeometry.PDE.RicciFlow.parabolicTime s B u ∈ Set.Ioo (-(2 * Hd)) 0 := by
  constructor
  · have h1 : -(2 * Hd + s) < u / B := by
      rw [lt_div_iff₀ hB]
      nlinarith [hlo]
    dsimp only [DifferentialGeometry.PDE.RicciFlow.parabolicTime]
    linarith
  · have h1 : u / B < 0 := div_neg_of_neg_of_pos hhi hB
    dsimp only [DifferentialGeometry.PDE.RicciFlow.parabolicTime]
    linarith

theorem sqrt_mul_renormalizedScale {B scale sigma : ℝ} (hB : 0 ≤ B) :
    Real.sqrt (B * scale) * sigma = Real.sqrt B * (Real.sqrt scale * sigma) := by
  rw [Real.sqrt_mul hB]
  ring

end Bookkeeping

section Crossing

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_scalar_eq_of_metricDistance_le {M : Type u}
    [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
    [T2Space M] [PreconnectedSpace M]
    {D : RealTimeInterval}
    {S : DifferentialGeometry.PDE.RicciFlow.SolutionOn (I := I3) (M := M) D}
    {s : ℝ} {z y : M} {A B D₀ : ℝ}
    (hA : S.scalar s z ≤ A) (hAB : A < B) (hBy : B ≤ S.scalar s y)
    (hD₀ : 0 ≤ D₀) (hd : metricDistance (S.base.metric s) z y ≤ D₀) :
    ∃ w : M, S.scalar s w = B ∧
      metricDistance (S.base.metric s) z w ≤ D₀ + 1 ∧
      metricDistance (S.base.metric s) w y ≤ D₀ + 1 := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace I3 : M → Type _) :=
    ⟨(S.base.metric s).toRiemannianMetric⟩
  have hgfin : DifferentialGeometry.riemannianEDistOf (I := I3) (S.base.metric s) z y ≠ ⊤ :=
    DifferentialGeometry.riemannianEDistOf_ne_top (I := I3) (S.base.metric s) z y
  have hball : y ∈ riemannianClosedBallOf (I := I3) (S.base.metric s) z D₀ :=
    (ENNReal.le_ofReal_iff_toReal_le hgfin hD₀).mpr hd
  obtain ⟨gam, hsm, hg0, hg1, hlen⟩ :=
    exists_path_lintegral_speed_lt_of_mem_closedBall (I := I3) (S.base.metric s) hD₀
      one_pos hball
  have hcont : ContinuousOn (fun u : ℝ => S.scalar s (gam u)) (Set.Icc 0 1) :=
    (((DifferentialGeometry.PDE.RicciFlow.scalarSmoothOfSolution (I := I3) S s).continuous).comp
      hsm.continuous).continuousOn
  have hmem : B ∈ Set.Icc ((fun u : ℝ => S.scalar s (gam u)) 0)
      ((fun u : ℝ => S.scalar s (gam u)) 1) := by
    constructor
    · change S.scalar s (gam 0) ≤ B
      rw [hg0]
      exact le_of_lt (lt_of_le_of_lt hA hAB)
    · change B ≤ S.scalar s (gam 1)
      rw [hg1]
      exact hBy
  obtain ⟨u₀, hu₀, hval⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
  have hval' : S.scalar s (gam u₀) = B := hval
  have hpl : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      metricDistance (S.base.metric s) (gam a) (gam b) ≤ D₀ + 1 := by
    intro a b ha hab hb1
    have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc ha hb1
    have hmono : (∫⁻ tau in Set.Icc a b, ENNReal.ofReal (Real.sqrt
          ((S.base.metric s).inner (gam tau)
            (mfderiv 𝓘(ℝ, ℝ) I3 gam tau
              (DifferentialGeometry.Analysis.Calculus.realTangentOne tau))
            (mfderiv 𝓘(ℝ, ℝ) I3 gam tau
              (DifferentialGeometry.Analysis.Calculus.realTangentOne tau))))) ≤
        ∫⁻ tau in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt
          ((S.base.metric s).inner (gam tau)
            (mfderiv 𝓘(ℝ, ℝ) I3 gam tau
              (DifferentialGeometry.Analysis.Calculus.realTangentOne tau))
            (mfderiv 𝓘(ℝ, ℝ) I3 gam tau
              (DifferentialGeometry.Analysis.Calculus.realTangentOne tau)))) :=
      MeasureTheory.lintegral_mono_set hsub
    have hlenab : (∫⁻ tau in Set.Icc a b, ENNReal.ofReal (Real.sqrt
          ((S.base.metric s).inner (gam tau)
            (mfderiv 𝓘(ℝ, ℝ) I3 gam tau
              (DifferentialGeometry.Analysis.Calculus.realTangentOne tau))
            (mfderiv 𝓘(ℝ, ℝ) I3 gam tau
              (DifferentialGeometry.Analysis.Calculus.realTangentOne tau))))) <
        ENNReal.ofReal (D₀ + 1) := lt_of_le_of_lt hmono hlen
    have hpl : Manifold.pathELength I3 gam a b ≤ ENNReal.ofReal (D₀ + 1) := by
      rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
      refine le_trans (le_of_eq ?_) hlenab.le
      refine MeasureTheory.lintegral_congr fun tau => ?_
      rw [← ofReal_norm, norm_eq_sqrt_real_inner]
      congr 2
    have hed : DifferentialGeometry.riemannianEDistOf (I := I3) (S.base.metric s) (gam a)
        (gam b) ≤ Manifold.pathELength I3 gam a b := by
      exact Manifold.riemannianEDist_le_pathELength (I := I3) (γ := gam) (a := a) (b := b)
        (hsm.contMDiffOn.mono (Set.subset_univ _)) rfl rfl hab
    have := ENNReal.toReal_mono (show (ENNReal.ofReal (D₀ + 1)) ≠ ⊤ by simp)
      (le_trans hed hpl)
    simpa only [metricDistance,
      ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ D₀ + 1)] using this
  refine ⟨gam u₀, hval', ?_, ?_⟩
  · have := hpl 0 u₀ le_rfl hu₀.1 hu₀.2
    simpa only [hg0] using this
  · simpa only [hg1] using hpl u₀ 1 hu₀.1 hu₀.2 le_rfl

end Crossing

section Renormalization

def RecenteredAnchorEscapeData (eps kappa sigma : ℝ) (Phi : ℝ → ℝ) (A D : ℝ)
    (X : ℕ → NormalizedSequence.{u} eps kappa sigma Phi) : Prop :=
  ∀ n : ℕ, ∃ i : ℕ, n ≤ i ∧ n ≤ (X n).depth i ∧ n ≤ (X n).scale i ∧
    ∃ s : ℝ, s ∈ Set.Icc (-((X n).depth i / 2)) 0 ∧
      ∃ z w y : ((X n).term i).M,
        ((X n).term i).S.scalar s z ≤ A ∧
        ((X n).term i).S.scalar s w = max (A + 1) 3 ∧
        (n : ℝ) + 1 ≤ ((X n).term i).S.scalar s y ∧
        metricDistance (((X n).term i).S.base.metric s) z w ≤ D ∧
        metricDistance (((X n).term i).S.base.metric s) w y ≤ D

def RecenteredAnchorEscape (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∀ eps A D : ℝ, 0 < eps → 0 < A → 0 ≤ D →
    ∀ X : ℕ → NormalizedSequence.{u} eps kappa sigma Phi,
      RecenteredAnchorEscapeData eps kappa sigma Phi A D X →
        ∃ X' : NormalizedSequence.{u} eps kappa sigma Phi, ¬ BoundedAtDistance X'

end Renormalization

section Producer

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem recenteredAnchorEscape {kappa sigma : ℝ} {Phi : ℝ → ℝ} :
    RecenteredAnchorEscape.{u} kappa sigma Phi := by
  intro eps A D heps hA hD X hX
  classical
  let B : ℝ := max (A + 1) 3
  have hB3 : 3 ≤ B := le_max_right _ _
  have hBpos : 0 < B := by linarith
  have hAle : A < B := by
    have h1 : A + 1 ≤ B := le_max_left _ _
    linarith
  choose i hi hdep hsca s hs z w y hz hw hy hzw hwy using hX
  have hdepth_pos : ∀ n, 0 < (X n).depth (i n) := fun n => (X n).depth_pos (i n)
  have hdepth_buf : ∀ n, eps⁻¹ ≤ (X n).depth (i n) := fun n => (X n).depth_buffer (i n)
  have hslow : ∀ n, -((X n).depth (i n) / 2) ≤ s n := fun n => (hs n).1
  have hs0 : ∀ n, s n ≤ 0 := fun n => (hs n).2
  have hmem : ∀ n, s n ∈ ((X n).interval (i n)).carrier := fun n => by
    rw [(X n).carrier_eq (i n)]
    exact ⟨by linarith [hdepth_pos n, hslow n], hs0 n⟩
  let depthFn : ℕ → ℝ := fun n => max eps⁻¹ (n : ℝ)
  have depthFn_pos : ∀ n, 0 < depthFn n := fun n =>
    lt_of_lt_of_le (inv_pos.mpr heps) (le_max_left _ _)
  have depthFn_ge : ∀ n, eps⁻¹ ≤ depthFn n := fun n => le_max_left _ _
  have depthFn_le : ∀ n, depthFn n ≤ B * ((X n).depth (i n) + s n) := by
    intro n
    have hd := hdepth_pos n
    have hb := hdepth_buf n
    have hge : (X n).depth (i n) / 2 ≤ (X n).depth (i n) + s n := by linarith [hslow n]
    have hstep1 : eps⁻¹ ≤ B * ((X n).depth (i n) + s n) := by
      have h2 : eps⁻¹ / 2 ≤ (X n).depth (i n) + s n := by linarith
      have h3 : 3 * (eps⁻¹ / 2) ≤ B * ((X n).depth (i n) + s n) := by nlinarith
      have h4 : eps⁻¹ ≤ 3 * (eps⁻¹ / 2) := by linarith [inv_pos.mpr heps]
      linarith
    have hstep2 : (n : ℝ) ≤ B * ((X n).depth (i n) + s n) := by nlinarith [hdep n, hge]
    exact max_le hstep1 hstep2
  let Dfun : ℕ → RealTimeInterval := fun n =>
    RealTimeInterval.closed (-(2 * depthFn n)) 0 (by have := depthFn_pos n; linarith)
  have hcarSub : ∀ n, (Dfun n).carrier ⊆
      (DifferentialGeometry.PDE.RicciFlow.parabolicInterval ((X n).interval (i n)) (s n) B
        (hmem n)).carrier := by
    intro n u hu
    have h2 : u ∈ Set.Icc (-(2 * depthFn n)) 0 := hu
    have hle : -(B * (2 * (X n).depth (i n) + s n)) ≤ u := by
      have h1 : 2 * depthFn n ≤ B * (2 * (X n).depth (i n) + s n) := by
        nlinarith [depthFn_le n, hs0 n, hBpos]
      linarith [h2.1]
    rw [DifferentialGeometry.PDE.RicciFlow.parabolicInterval_carrier,
      (X n).carrier_eq (i n)]
    exact parabolicTime_mem_backwardCarrier hBpos (hs0 n) hle h2.2
  have hregSub : ∀ n, (Dfun n).regular ⊆
      (DifferentialGeometry.PDE.RicciFlow.parabolicInterval ((X n).interval (i n)) (s n) B
        (hmem n)).regular := by
    intro n u hu
    have h2 : u ∈ Set.Ioo (-(2 * depthFn n)) 0 := hu
    have hle : -(B * (2 * (X n).depth (i n) + s n)) < u := by
      have h1 : 2 * depthFn n ≤ B * (2 * (X n).depth (i n) + s n) := by
        nlinarith [depthFn_le n, hs0 n, hBpos]
      linarith [h2.1]
    rw [DifferentialGeometry.PDE.RicciFlow.parabolicInterval_regular,
      (X n).regular_eq (i n)]
    exact parabolicTime_mem_backwardRegular hBpos (hs0 n) hle h2.2
  have depthFn_tendsto : Filter.Tendsto depthFn Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n => le_max_right _ _) tendsto_natCast_atTop_atTop
  have scaleFn_pos : ∀ n, 0 < B * (X n).scale (i n) := fun n =>
    mul_pos hBpos ((X n).scale_pos (i n))
  have scaleFn_tendsto : Filter.Tendsto (fun n => B * (X n).scale (i n))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    nlinarith [hsca n, hB3]
  let termFn : ∀ n, PointedFlowData.{u, 0, 0} I3 (Dfun n) := fun n => {
    M := ((X n).term (i n)).M
    topology := ((X n).term (i n)).topology
    charted := ((X n).term (i n)).charted
    smooth := ((X n).term (i n)).smooth
    sigmaCompact := ((X n).term (i n)).sigmaCompact
    t2 := ((X n).term (i n)).t2
    t2TangentBundle := ((X n).term (i n)).t2TangentBundle
    basepoint := w n
    S := (DifferentialGeometry.PDE.RicciFlow.parabolicSolution ((X n).term (i n)).S (s n) B
      hBpos (hmem n)).timeRestrict (Dfun n)
    isSolution := isSolutionOn_timeRestrict
      (DifferentialGeometry.PDE.RicciFlow.parabolicSolution_isSolutionOn
        (((X n).term (i n)).S) ((X n).term (i n)).isSolution (s n) B hBpos (hmem n))
      (hcarSub n) (hregSub n) }
  let X' : NormalizedSequence.{u} eps kappa sigma Phi := {
    interval := Dfun
    term := termFn
    depth := depthFn
    scale := fun n => B * (X n).scale (i n)
    depth_pos := depthFn_pos
    depth_buffer := depthFn_ge
    scale_pos := scaleFn_pos
    depth_tendsto := depthFn_tendsto
    scale_tendsto := scaleFn_tendsto
    carrier_eq := fun n => rfl
    regular_eq := fun n => rfl
    connected := fun n => (X n).connected (i n)
    orientation := fun n => (X n).orientation (i n)
    complete := fun n t ht => by
      have htpar : DifferentialGeometry.PDE.RicciFlow.parabolicTime (s n) B t ∈
          ((X n).interval (i n)).carrier := hcarSub n ht
      have hcomp := MetricComplete.complete_of_lower
        (((X n).term (i n)).atTime (DifferentialGeometry.PDE.RicciFlow.parabolicTime (s n) B t))
        ((X n).complete (i n) (DifferentialGeometry.PDE.RicciFlow.parabolicTime (s n) B t) htpar)
        (scaleMetric B hBpos (((X n).term (i n)).atTime
          (DifferentialGeometry.PDE.RicciFlow.parabolicTime (s n) B t)).metric)
        B hBpos (fun x v => le_of_eq (by simp))
      exact hcomp
    source_bound := fun n => by
      obtain ⟨C, hC⟩ := (X n).source_bound (i n)
      refine ⟨(B⁻¹) ^ 2 * C, fun t ht x => ?_⟩
      have hpr := DifferentialGeometry.PDE.RicciFlow.parabolicRmNormSq ((X n).term (i n)).S
        (s n) B hBpos (hmem n) t x
      have hb := hC (DifferentialGeometry.PDE.RicciFlow.parabolicTime (s n) B t) (hcarSub n ht) x
      have hnn : (0 : ℝ) ≤ (B⁻¹) ^ 2 := by positivity
      exact le_trans (le_of_eq hpr) (mul_le_mul_of_nonneg_left hb hnn)
    base_one := fun n => by
      change (DifferentialGeometry.PDE.RicciFlow.parabolicSolution ((X n).term (i n)).S (s n) B
        hBpos (hmem n)).scalar 0 (w n) = 1
      rw [DifferentialGeometry.PDE.RicciFlow.parabolicSolution_scalar]
      simp only [DifferentialGeometry.PDE.RicciFlow.parabolicTime_zero, hw n]
      exact inv_mul_cancel₀ hBpos.ne'
    noncollapse := fun n => by
      have hpara := parabolicallyKappaNoncollapsedBelowScale_parabolicSolution
        (((X n).term (i n)).S) (s n) B hBpos (hmem n) _
        (Real.sqrt ((X n).scale (i n)) * sigma) ((X n).noncollapse (i n))
      have hres := parabolicallyKappaNoncollapsedBelowScale_timeRestrict (S := _) (D' := Dfun n)
        (hcarSub n) hpara
      rw [← sqrt_mul_renormalizedScale hBpos.le] at hres
      exact hres
    pinching := fun n u hu x => by
      have hpara := DifferentialGeometry.PDE.RicciFlow.Perelman.phiAlmostNonnegative_paraSolution
        (((X n).term (i n)).S) hBpos (hmem n) ((X n).pinching (i n))
      have hres := hpara u (hcarSub n hu) x
      rwa [rescalePinchingFunction_rescale] at hres
    higher_good := fun n u hu x hx => by
      have hx' : 2 ≤ (DifferentialGeometry.PDE.RicciFlow.parabolicSolution ((X n).term (i n)).S
          (s n) B hBpos (hmem n)).scalar u x := hx
      have hyQ : 2 * B ≤ ((X n).term (i n)).S.scalar
          (DifferentialGeometry.PDE.RicciFlow.parabolicTime (s n) B u) x := by
        have hsc : 2 ≤ (DifferentialGeometry.PDE.RicciFlow.parabolicSolution ((X n).term (i n)).S
            (s n) B hBpos (hmem n)).scalar u x := hx'
        rw [DifferentialGeometry.PDE.RicciFlow.parabolicSolution_scalar] at hsc
        have hmul := mul_le_mul_of_nonneg_right hsc hBpos.le
        have heq : (B⁻¹ * ((X n).term (i n)).S.scalar
            (DifferentialGeometry.PDE.RicciFlow.parabolicTime (s n) B u) x) * B =
            ((X n).term (i n)).S.scalar
              (DifferentialGeometry.PDE.RicciFlow.parabolicTime (s n) B u) x := by
          field_simp
        rwa [heq] at hmul
      have hyB : 2 ≤ ((X n).term (i n)).S.scalar
          (DifferentialGeometry.PDE.RicciFlow.parabolicTime (s n) B u) x := by linarith
      have hwin : DifferentialGeometry.PDE.RicciFlow.parabolicTime (s n) B u ∈
          Set.Icc (-((X n).depth (i n))) 0 := by
        have hle : -(B * ((X n).depth (i n) + s n)) ≤ u := by
          have h1 := depthFn_le n
          linarith [hu.1]
        refine ⟨?_, ?_⟩
        · have h1 : -((X n).depth (i n) + s n) ≤ u / B := by
            rw [le_div_iff₀ hBpos]
            nlinarith [hle]
          dsimp only [DifferentialGeometry.PDE.RicciFlow.parabolicTime]
          linarith
        · have h1 : u / B ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu.2 hBpos.le
          dsimp only [DifferentialGeometry.PDE.RicciFlow.parabolicTime]
          linarith [h1, hs0 n]
      have hsrc := (X n).higher_good (i n)
        (DifferentialGeometry.PDE.RicciFlow.parabolicTime (s n) B u) hwin x hyB
      have hres := (orientedWitness_paraSolution_iff (((X n).term (i n)).S)
        ((X n).orientation (i n)) hBpos (hmem n) u x eps kappa).mpr hsrc
      refine orientedWitness_timeRestrict (Dfun n) (S := _) ?_ ?_ hres
      · exact ⟨by have := depthFn_pos n; linarith [hu.1], hu.2⟩
      · intro v hv
        have hsmall : (eps * 2)⁻¹ ≤ depthFn n := by
          have h1 : (eps * 2)⁻¹ ≤ eps⁻¹ := by
            rw [inv_le_inv₀ (by positivity) heps]
            linarith
          linarith [depthFn_ge n]
        have h2 : (eps * (DifferentialGeometry.PDE.RicciFlow.parabolicSolution
            ((X n).term (i n)).S (s n) B hBpos (hmem n)).scalar u x)⁻¹ ≤ depthFn n := by
          have h3 : eps * 2 ≤ eps * (DifferentialGeometry.PDE.RicciFlow.parabolicSolution
              ((X n).term (i n)).S (s n) B hBpos (hmem n)).scalar u x :=
            mul_le_mul_of_nonneg_left hx' heps.le
          have h4 : (eps * (DifferentialGeometry.PDE.RicciFlow.parabolicSolution
              ((X n).term (i n)).S (s n) B hBpos (hmem n)).scalar u x)⁻¹ ≤ (eps * 2)⁻¹ := by
            have hpos : (0 : ℝ) < eps * (DifferentialGeometry.PDE.RicciFlow.parabolicSolution
                ((X n).term (i n)).S (s n) B hBpos (hmem n)).scalar u x :=
              mul_pos heps (lt_of_lt_of_le (by norm_num) hx')
            rw [inv_le_inv₀ hpos (mul_pos heps (by norm_num))]
            exact h3
          exact le_trans h4 hsmall
        exact ⟨by linarith [hv.1, h2, hu.1], by linarith [hv.2, hu.2]⟩ }
  refine ⟨X', ?_⟩
  intro hbd
  obtain ⟨C, hC⟩ := hbd (Real.sqrt B * D + 1) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt (B * (C + 1) + 1)
  have hdist : metricDistance ((termFn n).S.base.metric 0) (termFn n).basepoint (y n) ≤
      Real.sqrt B * D + 1 := by
    change metricDistance ((DifferentialGeometry.PDE.RicciFlow.parabolicSolution
      ((X n).term (i n)).S (s n) B hBpos (hmem n)).base.metric 0) (w n) (y n) ≤
        Real.sqrt B * D + 1
    rw [DifferentialGeometry.PDE.RicciFlow.parabolicSolution_metric]
    simp only [DifferentialGeometry.PDE.RicciFlow.parabolicTime_zero]
    rw [metricDistance_scaleMetric]
    nlinarith [Real.sqrt_nonneg B, hwy n]
  have hscal : C < (termFn n).S.scalar 0 (y n) := by
    change C < (DifferentialGeometry.PDE.RicciFlow.parabolicSolution ((X n).term (i n)).S
      (s n) B hBpos (hmem n)).scalar 0 (y n)
    rw [DifferentialGeometry.PDE.RicciFlow.parabolicSolution_scalar]
    simp only [DifferentialGeometry.PDE.RicciFlow.parabolicTime_zero]
    have h1 : B⁻¹ * ((n : ℝ) + 1) ≤ B⁻¹ * ((X n).term (i n)).S.scalar (s n) (y n) :=
      mul_le_mul_of_nonneg_left (hy n) (inv_nonneg.mpr hBpos.le)
    have h2 : C + 1 ≤ B⁻¹ * ((n : ℝ) + 1) := by
      rw [le_inv_mul_iff₀ hBpos]
      nlinarith
    linarith
  exact absurd (hC n (y n) hdist) (not_le.mpr hscal)

end Producer

section Reduction

theorem recenteredScalarBoundBeyondRadius_of_boundedAtDistanceShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hshell : BoundedAtDistanceShell.{u} kappa sigma Phi) :
    RecenteredScalarBoundBeyondRadius.{u} kappa sigma Phi 1 := by
  obtain ⟨eS, heS, hshell⟩ := hshell
  refine ⟨min eS 1, lt_min heS one_pos, fun eps heps hle A D hA hD _hrad => ?_⟩
  have hleS : eps ≤ eS := le_trans hle (min_le_left _ _)
  have hAB : A < max (A + 1) 3 := by
    have h1 : A + 1 ≤ max (A + 1) 3 := le_max_left _ _
    linarith
  by_contra hno
  push Not at hno
  have hdata : ∀ n : ℕ, ∃ (X : NormalizedSequence.{u} eps kappa sigma Phi) (i : ℕ)
      (s : ℝ) (z y : (X.term i).M),
      n ≤ i ∧ n ≤ X.depth i ∧ n ≤ X.scale i ∧
      s ∈ Set.Icc (-(X.depth i / 2)) 0 ∧
      (X.term i).S.scalar s z ≤ A ∧
      metricDistance ((X.term i).S.base.metric s) z y ≤ D ∧
      max ((n : ℝ) + 1) (max (A + 1) 3) < (X.term i).S.scalar s y := by
    intro n
    obtain ⟨X, hX⟩ := hno (max ((n : ℝ) + 1) (max (A + 1) 3))
    have hev : ∀ᶠ i in Filter.atTop,
        n ≤ i ∧ n ≤ X.depth i ∧ n ≤ X.scale i := by
      filter_upwards [Filter.eventually_ge_atTop (n : ℕ),
        X.depth_tendsto.eventually_ge_atTop (n : ℝ),
        X.scale_tendsto.eventually_ge_atTop (n : ℝ)] with i h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨i, hi, h1, h2, h3⟩ := (hX.and_eventually hev).exists
    obtain ⟨s, hsmem, z, y, hz, hd, hcs⟩ := hi
    exact ⟨X, i, s, z, y, h1, h2, h3, hsmem, hz, hd, hcs⟩
  choose Xf iF sF zF yF hge_i hge_d hge_c hsmem hz hd hycs using hdata
  have hesc := recenteredAnchorEscape (kappa := kappa) (sigma := sigma) (Phi := Phi)
    eps A (D + 1) heps hA (by linarith) Xf ?_
  · obtain ⟨X', hX'⟩ := hesc
    exact hX' (hshell eps heps hleS X')
  · intro n
    have : PreconnectedSpace ((Xf n).term (iF n)).M :=
      ((Xf n).connected (iF n)).toPreconnectedSpace
    obtain ⟨w, hw, hzw, hwy⟩ := exists_scalar_eq_of_metricDistance_le
      (S := ((Xf n).term (iF n)).S) (s := sF n) (A := A) (B := max (A + 1) 3) (D₀ := D)
      (hz n) hAB (le_of_lt (lt_of_le_of_lt (le_max_right _ _) (hycs n))) hD (hd n)
    exact ⟨iF n, hge_i n, hge_d n, hge_c n, sF n, hsmem n, zF n, w, yF n,
      hz n, hw,
      le_of_lt (lt_of_le_of_lt (le_max_left ((n : ℝ) + 1) (max (A + 1) 3)) (hycs n)),
      hzw, hwy⟩

end Reduction

section ConeExclusion

theorem recenteredScalarBoundBeyondRadius_of_coneExclusion
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hesc : CurvatureEscapeRealization.{u} kappa sigma Phi)
    (hconstruction : ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps →
      eps ≤ epsStar → ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
        Nonempty (FiniteControlledRadius X) → Nonempty (RealizedFiniteHorn X.toFlowSequence))
    (hcone : FiniteHornConeLimitProducer.{u} kappa sigma Phi) :
    RecenteredScalarBoundBeyondRadius.{u} kappa sigma Phi 1 :=
  recenteredScalarBoundBeyondRadius_of_boundedAtDistanceShell
    (boundedAtDistance_of_curvatureEscapeRealization_of_finiteHornConstruction_of_coneLimitProducer
      hesc hconstruction hcone)

theorem recentered_source_bound_of_boundedAtDistanceShell
    {kappa sigma c : ℝ} {Phi : ℝ → ℝ}
    (hsigma : 0 < sigma) (hPhi : AdmissiblePinchingFunction Phi) (hc : 0 < c)
    (hlocal : TerminalLocalPropagationBound.{u} kappa c)
    (hshell : BoundedAtDistanceShell.{u} kappa sigma Phi) :
    RecenteredSourceBound.{u} kappa sigma Phi :=
  recentered_source_bound_of_canonical_beyondRadius hsigma hPhi hc hlocal
    (recenteredScalarBoundBeyondRadius_of_boundedAtDistanceShell hshell)

end ConeExclusion

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/RecenteredFarField.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/RecenteredScalarBound.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}





theorem recentered_source_bound {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hkappa : 0 < kappa) (hsigma : 0 < sigma) (hPhi : AdmissiblePinchingFunction Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ A D : ℝ, 0 ≤ D → ∃ C : ℝ,
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ᶠ i in Filter.atTop,
          ∀ s ∈ Set.Icc (-(X.depth i / 2)) 0, ∀ z y : (X.term i).M,
            (X.term i).S.scalar s z ≤ A →
            metricDistance ((X.term i).S.base.metric s) z y ≤ D →
              (X.term i).S.scalar s y ≤ C := by
  obtain ⟨epsBound, hBound, hbounded⟩ := exists_boundedAtDistance.{u} hkappa
  have hshell : BoundedAtDistanceShell.{u} kappa sigma Phi :=
    ⟨epsBound, hBound, fun eps heps hle X => hbounded eps heps hle sigma hsigma Phi hPhi X⟩
  obtain ⟨epsLocal, c, C, hLocal, hc, _, hprop⟩ :=
    canonical_neighborhood_local_propagation.{u} hkappa
  have hlocal : TerminalLocalPropagationBound.{u} kappa c := by
    refine ⟨epsLocal, hLocal, ?_⟩
    intro eps heps hle sigma hsigma Phi hPhi X
    filter_upwards [hprop eps heps hle sigma hsigma Phi hPhi X] with i hi
    intro s hs z
    exact ⟨(hi s hs z).1, fun y v hv => ((hi s hs z).2 y v hv).2.1⟩
  exact recentered_source_bound_of_boundedAtDistanceShell hsigma hPhi hc hlocal hshell


end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/RecenteredScalarBound.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/BackwardScalarBound.lean ======
section


set_option autoImplicit false
noncomputable section
open Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_uniform_backward_scalar_bound_on_finite_horizon
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hkappa : 0 < kappa) (hsigma : 0 < sigma) (hPhi : AdmissiblePinchingFunction Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X) (T : ℝ),
        ∃ C : ℝ, ∀ (a : ℝ) (ha : a < 0), T ≤ a →
          ∀ B : BackwardExtension L (RealTimeInterval.closed a 0 ha.le),
            ∀ t ∈ Icc a 0, ∀ x : L.space.M, B.solution.scalar t x ≤ C := by
  obtain ⟨epsF, hepsF, hfar⟩ := exists_uniform_scalar_bound_outside_terminal_ball.{u} kappa
  obtain ⟨epsS, hepsS, hprop⟩ := uniform_moving_slice_propagation_of_recenteredSourceBound
    (recentered_source_bound hkappa hsigma hPhi)
  refine ⟨min epsF epsS, lt_min hepsF hepsS, ?_⟩
  intro eps heps hle X L T
  classical
  by_cases hcompact : CompactSpace L.space.M
  · let _ : CompactSpace L.space.M := hcompact
    obtain ⟨D, hD, hgeometry⟩ := exists_uniform_scalar_bounded_point_and_diameter_of_compact L T
    obtain ⟨C, hC⟩ := hprop eps heps (hle.trans (min_le_right _ _)) 1 D hD
    refine ⟨C, ?_⟩
    intro a ha hTa B t ht x
    obtain ⟨⟨z, hz⟩, hdiam⟩ := hgeometry a ha hTa B t ht
    exact hC X L _ B t ht z x hz (hdiam z x)
  · let _ : ConnectedSpace L.space.M := L.connected
    let _ : EMetricSpace L.space.M := L.space.emetricSpace
    have hfinite (x y : L.space.M) : edist x y ≠ ⊤ := riemannianEDistOf_ne_top L.space.metric x y
    let _ : MetricSpace L.space.M := EMetricSpace.toMetricSpace hfinite
    have hdist (x y : L.space.M) : dist x y = metricDistance L.space.metric x y := rfl
    obtain ⟨Q₀, hQ₀⟩ := L.scalar_bound
    let Q := max Q₀ 0
    have hQ : 0 ≤ Q := le_max_right _ _
    have hterminal : ∀ x : L.space.M, metricScalarAt L.space.metric x ≤ Q :=
      fun x => (hQ₀ x).trans (le_max_left _ _)
    let A := (20 / 3 : ℝ) * Real.sqrt (2 * (-T) * Q) * Real.sqrt (-T)
    have hA : 0 ≤ A := by dsimp [A]; positivity
    let p := L.space.basepoint
    obtain ⟨R, Cfar, hR, _hCfar, hCfar⟩ :=
      hfar (hle.trans (min_le_left _ _)) X L hcompact A hA p
    have hescape : ∃ z : L.space.M, R < metricDistance L.space.metric p z := by
      by_contra! hbound
      have hball : (univ : Set L.space.M) ⊆ riemannianClosedBallOf L.space.metric p R := by
        intro z _
        exact (ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top _ _ _) hR.le).mpr (hbound z)
      have hcomplete : RiemannianMetricComplete L.space.metric := ⟨L.complete.complete⟩
      have hcomp := (RiemannianMetricComplete.closedEBall_isCompact hcomplete p R).of_isClosed_subset isClosed_univ hball
      exact hcompact (isCompact_univ_iff.mp hcomp)
    obtain ⟨z, hz⟩ := hescape
    let D := metricDistance L.space.metric z p + R + A
    have hD : 0 ≤ D := by dsimp [D, metricDistance]; positivity
    obtain ⟨Ccore, hCcore⟩ := hprop eps heps (hle.trans (min_le_right _ _)) Cfar D hD
    refine ⟨max Cfar Ccore, ?_⟩
    intro a ha hTa B t ht x
    have herror : ∀ y w : L.space.M,
        metricDistance L.space.metric y w ≤ metricDistance (B.solution.base.metric t) y w ∧
        metricDistance (B.solution.base.metric t) y w ≤ metricDistance L.space.metric y w + A := by
      intro y w
      have h := B.metricDistance_sub_terminal_le_of_left_endpoint_ge ha hTa hQ hterminal ht y w
      dsimp [A]
      constructor <;> linarith
    by_cases hx : R < metricDistance L.space.metric p x
    · exact (hCfar _ B t ht herror x hx).trans (le_max_left _ _)
    · have hRx : metricDistance L.space.metric p x ≤ R := le_of_not_gt hx
      have hzx : metricDistance (B.solution.base.metric t) z x ≤ D := by
        have htri := dist_triangle z p x
        rw [hdist, hdist, hdist] at htri
        have hd := (herror z x).2
        dsimp [D]
        linarith
      exact (hCcore X L _ B t ht z x (hCfar _ B t ht herror z hz) hzx).trans
        (le_max_right _ _)

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/BackwardScalarBound.lean ======
