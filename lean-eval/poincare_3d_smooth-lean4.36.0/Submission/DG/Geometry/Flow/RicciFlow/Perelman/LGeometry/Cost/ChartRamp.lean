-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Ray/InitialVector/FixedEndpoint.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/MinimizerBound.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/RampBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/ChartRamp.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Ray.InitialVector.VariableEndpoint
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Continuity.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.CutLocus.Minimizer.Domain
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Chart.LocalMinimality

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Ray/InitialVector/FixedEndpoint.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Set
open scoped Manifold ContDiff Topology

open DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
variable {D : RealTimeInterval}

omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
theorem isBounded_range_initialVector_of_lRegularizedAction_le_fixed_parameter
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real) (x : M)
    (Z : Nat → TangentSpace I x) (B A : Real) (hB : 0 < B)
    (hslab : Set.Icc (T - B ^ 2) T ⊆ D.regular)
    (hdom : ∀ n, B ∈ lRegularizedDomain S T x (Z n))
    (hact : ∀ n,
      lRegularizedAction S T (lRegularizedCurve S T x (Z n)) 0 B ≤ A) :
    Bornology.IsBounded (Set.range Z) := by
  exact isBounded_range_initialVector_of_lRegularizedAction_le
    (I := I) S hS T x Z (fun _ ↦ B) B B A hB
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hslab hdom hact

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Ray/InitialVector/FixedEndpoint.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/MinimizerBound.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Function MeasureTheory Set
open scoped ContDiff Manifold Topology Interval

open DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] in
theorem lCost_ray_near
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : Real) (x : M) (Z : TangentSpace I x) (b : Real)
    (hb0 : 0 < b) (hb : b ∈ lRegularizedDomain S T x Z)
    (A : Real)
    (hA : lRegularizedAction S T (lRegularizedCurve S T x Z) 0 b < A)
    (q : Nat → M)
    (hq : Tendsto q atTop (nhds (lRegularizedCurve S T x Z b))) :
    ∀ᶠ n in atTop, lCost S T x (q n) (b ^ 2) < A := by
  obtain ⟨rho, hrho, hrho_id, _hrho_deriv, hrho_range⟩ :=
    exists_lRegularizedDomain_smoothClamp S T x Z hb0 hb
  let z : E := Z
  let gamma : Real → M := fun s ↦ lRegularizedCurve S T x Z (rho s)
  have hrhoM : ContMDiff (modelWithCornersSelf Real Real)
      (modelWithCornersSelf Real Real) ∞ rho :=
    contMDiff_iff_contDiff.mpr hrho
  have hpair : ContMDiff (modelWithCornersSelf Real Real)
      ((modelWithCornersSelf Real E).prod
        (modelWithCornersSelf Real Real)) ∞
      (fun s : Real ↦ (z, rho s)) :=
    contMDiff_const.prodMk hrhoM
  have hgammaInf : ContMDiff (modelWithCornersSelf Real Real) I ∞ gamma := by
    rw [← contMDiffOn_univ]
    change ContMDiffOn (modelWithCornersSelf Real Real) I ∞
      (fun s ↦ lRegularizedCurve S T x Z (rho s)) univ
    exact (lRegularizedCurve_smoothOn S hS T x).comp hpair.contMDiffOn
      (fun s _hs ↦ by
        change rho s ∈ lRegularizedDomain S T x Z
        exact hrho_range s)
  have hgamma : ContMDiff (modelWithCornersSelf Real Real) I 1 gamma :=
    hgammaInf.of_le (by norm_num)
  have heq : EqOn gamma (lRegularizedCurve S T x Z) (Icc (0 : Real) b) := by
    intro s hs
    exact congrArg (lRegularizedCurve S T x Z) (hrho_id hs)
  have hreg : ∀ s ∈ Icc (0 : Real) b, T - s ^ 2 ∈ D.regular := by
    intro s hs
    exact lRegularizedDomain_regularity S T x Z
      (lRegularizedDomain_segment S T x Z hb hs.1 hs.2)
  have htime : Icc (T - b ^ 2) T ⊆ D.carrier := by
    intro r hr
    have hnonneg : 0 ≤ T - r := by linarith [hr.2]
    have hle : T - r ≤ b ^ 2 := by linarith [hr.1]
    have hsqrt : Real.sqrt (T - r) ∈ Icc (0 : Real) b := by
      refine ⟨Real.sqrt_nonneg _, ?_⟩
      calc
        Real.sqrt (T - r) ≤ Real.sqrt (b ^ 2) := Real.sqrt_le_sqrt hle
        _ = b := by rw [Real.sqrt_sq_eq_abs, abs_of_pos hb0]
    have hregR := hreg (Real.sqrt (T - r)) hsqrt
    have heqR : T - (Real.sqrt (T - r)) ^ 2 = r := by
      rw [Real.sq_sqrt hnonneg]
      ring
    exact D.regular_subset (by simpa only [heqR] using hregR)
  have hback : ∀ s ∈ Icc (0 : Real) b,
      T - s ^ 2 ∈ Icc (T - b ^ 2) T := by
    intro s hs
    have hsq : s ^ 2 ≤ b ^ 2 :=
      (sq_le_sq₀ hs.1 hb0.le).2 hs.2
    exact ⟨by linarith, by nlinarith [sq_nonneg s]⟩
  have hact : lRegularizedAction S T gamma 0 b =
      lRegularizedAction S T (lRegularizedCurve S T x Z) 0 b := by
    apply lRegularizedAction_congr (I := I) S T gamma (lRegularizedCurve S T x Z) 0 b
    intro s hs
    apply heq
    have hs' : s ∈ Ioo (0 : Real) b := by
      simpa only [uIoo_of_le hb0.le] using hs
    exact ⟨hs'.1.le, hs'.2.le⟩
  have hrho0 : rho 0 = 0 := by
    simpa only [id_eq] using hrho_id ⟨le_rfl, hb0.le⟩
  have hrhob : rho b = b := by
    simpa only [id_eq] using hrho_id ⟨hb0.le, le_rfl⟩
  have hback' : ∀ s ∈ Icc (0 : Real) (Real.sqrt (b ^ 2)),
      T - s ^ 2 ∈ Icc (T - b ^ 2) T := by
    simpa only [Real.sqrt_sq_eq_abs, abs_of_pos hb0] using hback
  have hreg' : ∀ s ∈ Icc (0 : Real) (Real.sqrt (b ^ 2)),
      T - s ^ 2 ∈ D.regular := by
    simpa only [Real.sqrt_sq_eq_abs, abs_of_pos hb0] using hreg
  have hA' : lRegularizedAction S T gamma 0 (Real.sqrt (b ^ 2)) < A := by
    rw [Real.sqrt_sq_eq_abs, abs_of_pos hb0, hact]
    exact hA
  exact lCost_lt_event (I := I) S hS T (T - b ^ 2) T (b ^ 2)
    (sq_pos_of_pos hb0) htime hback' x (lRegularizedCurve S T x Z b) gamma hgamma
    (by simp only [gamma, hrho0, lRegularizedCurve_zero])
    (by simp only [gamma, Real.sqrt_sq_eq_abs, abs_of_pos hb0, hrhob])
    hreg' A hA' q hq

theorem lMinimizingVector_end_bdd
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : Real) (x : M) (Z : TangentSpace I x) (b : Real)
    (hb0 : 0 < b) (hb : b ∈ lRegularizedDomain S T x Z)
    (W : Nat → TangentSpace I x)
    (hmin : ∀ n, (W n, b ^ 2) ∈ lMinDomain S T x)
    (hend : Tendsto (fun n ↦ lExp S T x (W n) (b ^ 2)) atTop
      (nhds (lRegularizedCurve S T x Z b))) :
    Bornology.IsBounded (Set.range W) := by
  let act : Nat → Real := fun n ↦
    lRegularizedAction S T (lRegularizedCurve S T x (W n)) 0 b
  let A : Real := lRegularizedAction S T (lRegularizedCurve S T x Z) 0 b + 1
  have hA : lRegularizedAction S T (lRegularizedCurve S T x Z) 0 b < A := by
    dsimp only [A]
    linarith
  have hcost : ∀ᶠ n in atTop,
      lCost S T x (lExp S T x (W n) (b ^ 2)) (b ^ 2) < A :=
    lCost_ray_near (I := I) S hS T x Z b hb0 hb A hA
      (fun n ↦ lExp S T x (W n) (b ^ 2)) hend
  obtain ⟨N, hN⟩ := eventually_atTop.1 hcost
  have hactEq (n : Nat) : act n =
      lCost S T x (lExp S T x (W n) (b ^ 2)) (b ^ 2) := by
    have hminEq := ((mem_lMinDomain S T x (W n) (b ^ 2)).1 (hmin n)).2
    calc
      act n = lLength S T
          (squareRootReparametrization (lRegularizedCurve S T x (W n))) 0 (b ^ 2) := by
        simpa only [act, Real.sqrt_sq_eq_abs, abs_of_pos hb0] using
          (lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T (lRegularizedCurve S T x (W n))
            (b ^ 2) (sq_nonneg b)).symm
      _ = lCost S T x (lExp S T x (W n) (b ^ 2)) (b ^ 2) := by
        rw [show squareRootReparametrization (lRegularizedCurve S T x (W n)) =
          (fun r ↦ lRegularizedCurve S T x (W n) (Real.sqrt r)) by rfl]
        exact hminEq
  let A' : Real := max A 0 + ∑ i ∈ Finset.range N, |act i|
  have hact (n : Nat) : act n ≤ A' := by
    by_cases hn : n < N
    · have habs : |act n| ≤ ∑ i ∈ Finset.range N, |act i| := by
        exact Finset.single_le_sum
          (fun i hi ↦ abs_nonneg (act i)) (Finset.mem_range.mpr hn)
      calc
        act n ≤ |act n| := le_abs_self (act n)
        _ ≤ ∑ i ∈ Finset.range N, |act i| := habs
        _ ≤ A' := by
          dsimp only [A']
          exact le_add_of_nonneg_left (le_max_right A 0)
    · have hn' : N ≤ n := Nat.le_of_not_gt hn
      have hlt : act n < A := by
        rw [hactEq n]
        exact hN n hn'
      calc
        act n ≤ A := hlt.le
        _ ≤ max A 0 := le_max_left A 0
        _ ≤ A' := by
          dsimp only [A']
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ abs_nonneg (act i))
  have hslab : Icc (T - b ^ 2) T ⊆ D.regular := by
    intro r hr
    have hnonneg : 0 ≤ T - r := by linarith [hr.2]
    have hle : T - r ≤ b ^ 2 := by linarith [hr.1]
    have hsqrt : Real.sqrt (T - r) ∈ Icc (0 : Real) b := by
      refine ⟨Real.sqrt_nonneg _, ?_⟩
      calc
        Real.sqrt (T - r) ≤ Real.sqrt (b ^ 2) := Real.sqrt_le_sqrt hle
        _ = b := by rw [Real.sqrt_sq_eq_abs, abs_of_pos hb0]
    have hreg := lRegularizedDomain_regularity S T x Z
      (lRegularizedDomain_segment S T x Z hb hsqrt.1 hsqrt.2)
    have heq : T - (Real.sqrt (T - r)) ^ 2 = r := by
      rw [Real.sq_sqrt hnonneg]
      ring
    simpa only [heq] using hreg
  have hdom (n : Nat) : b ∈ lRegularizedDomain S T x (W n) := by
    have hpos := ((mem_lMinDomain S T x (W n) (b ^ 2)).1 (hmin n)).1
    have hdata := (mem_lExpPosDom S T x (W n) (b ^ 2)).1 hpos
    simpa only [Real.sqrt_sq_eq_abs, abs_of_pos hb0] using hdata.2.2
  apply isBounded_range_initialVector_of_lRegularizedAction_le_fixed_parameter (I := I) S hS T x W b A' hb0 hslab hdom
  intro n
  simpa only [act] using hact n

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/MinimizerBound.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/RampBounds.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle MeasureTheory Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : RealTimeInterval}

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem rayLag_cont
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : Real) (x : M) :
    ContinuousOn
      (fun q : E × Real ↦
        lRegularizedLagrangian S T (fun s ↦ lRegularizedCurve S T x q.1 s) q.2)
      (lRegularizedJointDom S T x) := by
  let J := 𝓘(Real, E).prod 𝓘(Real, Real)
  let U := lRegularizedJointDom S T x
  let F : E × Real → M := fun q ↦ lRegularizedCurve S T x q.1 q.2
  have hUopen : IsOpen U := lRegularizedJointDom_open S hS T x
  have hF : ContMDiffOn J I ∞ F U := by
    simpa only [J, F, U] using lRegularizedCurve_smoothOn S hS T x
  have htm :=
    hF.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hUopen.uniqueMDiffOn
  have hunit : ContMDiff J J.tangent ∞
      (fun q : E × Real ↦
        (TotalSpace.mk' (E × Real) q ((0 : E), (1 : Real)) :
          TangentBundle J (E × Real))) := by
    have hE : ContMDiff 𝓘(Real, E) 𝓘(Real, E).tangent ∞
        (fun z : E ↦
          (TotalSpace.mk' E z (0 : E) : TangentBundle 𝓘(Real, E) E)) :=
      (contMDiff_vectorSpace_iff_contDiff
        (V := fun _ : E ↦ (0 : E))).mpr contDiff_const
    have hR : ContMDiff 𝓘(Real, Real) 𝓘(Real, Real).tangent ∞
        (fun r : Real ↦
          (TotalSpace.mk' Real r (1 : Real) :
            TangentBundle 𝓘(Real, Real) Real)) :=
      (contMDiff_vectorSpace_iff_contDiff
        (V := fun _ : Real ↦ (1 : Real))).mpr contDiff_const
    have hpair := (hE.comp contMDiff_fst).prodMk (hR.comp contMDiff_snd)
    have hsymm : ContMDiff
        (𝓘(Real, E).tangent.prod 𝓘(Real, Real).tangent) J.tangent ∞
        ((equivTangentBundleProd 𝓘(Real, E) E
          𝓘(Real, Real) Real).symm) :=
      contMDiff_equivTangentBundleProd_symm
    have h := hsymm.comp hpair
    change ContMDiff J J.tangent ∞
      (fun q : E × Real ↦
        (TotalSpace.mk' (E × Real) q ((0 : E), (1 : Real)) :
          TangentBundle J (E × Real))) at h
    exact h
  have hvelSmooth : ContMDiffOn J I.tangent ∞
      (fun q : E × Real ↦
        (TotalSpace.mk' E (E := fun y : M ↦ TangentSpace I y)
          (F q) (lVelocity (I := I) (fun s ↦ F (q.1, s)) q.2) :
            TangentBundle I M)) U := by
    have hcomp : ContMDiffOn J I.tangent ∞
        (fun q : E × Real ↦
          tangentMapWithin J I F U
            (TotalSpace.mk' (E × Real) q ((0 : E), (1 : Real)))) U :=
      htm.comp (hunit.contMDiffOn (s := U)) (fun _ hq ↦ hq)
    refine hcomp.congr ?_
    intro q hq
    have hwithin : mfderivWithin J I F U q = mfderiv J I F q :=
      mfderivWithin_of_isOpen hUopen hq
    have hdiff : MDifferentiableAt J I F q :=
      ((hF q hq).contMDiffAt (hUopen.mem_nhds hq)).mdifferentiableAt (by simp)
    have hsplit := mfderiv_prod_eq_add_apply
      (I := 𝓘(Real, E)) (I' := 𝓘(Real, Real)) (I'' := I)
      (f := F) (p := q) (v := ((0 : E), (1 : Real))) hdiff
    have hzero : mfderiv 𝓘(Real, E) I
        (fun z : E ↦ F (z, q.2)) q.1 (0 : E) = 0 := map_zero _
    rw [hzero, zero_add] at hsplit
    have hjoint : mfderiv J I F q ((0 : E), (1 : Real)) =
        lVelocity (I := I) (fun s ↦ F (q.1, s)) q.2 := by
      simpa only [lVelocity] using hsplit
    change TotalSpace.mk' E (E := fun y : M ↦ TangentSpace I y)
        (F q) (lVelocity (I := I) (fun s ↦ F (q.1, s)) q.2) =
      tangentMapWithin J I F U
        (TotalSpace.mk' (E × Real) q ((0 : E), (1 : Real)))
    simp only [tangentMapWithin, hwithin, hjoint]
  let P := {q : E × Real // q ∈ U}
  let timeLift : P → {t : Real // t ∈ D.carrier} := fun q ↦
    ⟨T - q.1.2 ^ 2, D.regular_subset
      (lRegularizedDomain_regularity S T x q.1.1 q.2)⟩
  let velocityLift : P → TangentBundle I M := fun q ↦
    ⟨F q.1, lVelocity (I := I) (fun s ↦ F (q.1.1, s)) q.1.2⟩
  have htime : Continuous timeLift :=
    ((continuous_const.sub
      ((continuous_snd.comp continuous_subtype_val).pow 2)).subtype_mk _)
  have hvel : Continuous velocityLift := by
    have hvelOn := hvelSmooth.continuousOn
    rw [continuousOn_iff_continuous_domRestrict] at hvelOn
    change Continuous velocityLift at hvelOn
    exact hvelOn
  have hbase : Continuous (fun q : P ↦ F q.1) := by
    have hbaseOn := hF.continuousOn
    rw [continuousOn_iff_continuous_domRestrict] at hbaseOn
    change Continuous (fun q : P ↦ F q.1) at hbaseOn
    exact hbaseOn
  have hquad :=
    metricTimeBundleQuad_cont_of_metricFamilySmoothOn
      (I := I) (M := M) S.family.metric hS.smoothMetric
      (K := D.carrier) (fun _ ht ↦ ht)
  have hkin0 := hquad.comp (htime.prodMk hvel)
  have hkin : Continuous (fun q : P ↦
      (S.base.metric (T - q.1.2 ^ 2)).inner (F q.1)
        (lVelocity (I := I) (fun s ↦ F (q.1.1, s)) q.1.2)
        (lVelocity (I := I) (fun s ↦ F (q.1.1, s)) q.1.2)) := by
    change Continuous (fun q : P ↦
      (S.base.metric (T - q.1.2 ^ 2)).inner (F q.1)
        (lVelocity (I := I) (fun s ↦ F (q.1.1, s)) q.1.2)
        (lVelocity (I := I) (fun s ↦ F (q.1.1, s)) q.1.2)) at hkin0
    exact hkin0
  let hSc : ScalarSTContOn (I := I) (M := M) S := ⟨hS.scalarCont⟩
  have hscalar := hSc.continuous_subtype.comp (htime.prodMk hbase)
  have hlag : Continuous (fun q : P ↦
      (1 / 2 : Real) *
          (S.base.metric (T - q.1.2 ^ 2)).inner (F q.1)
            (lVelocity (I := I) (fun s ↦ F (q.1.1, s)) q.1.2)
            (lVelocity (I := I) (fun s ↦ F (q.1.1, s)) q.1.2) +
        2 * q.1.2 ^ 2 * S.scalar (T - q.1.2 ^ 2) (F q.1)) :=
    continuous_const.mul hkin |>.add
      ((continuous_const.mul
        ((continuous_snd.comp continuous_subtype_val).pow 2)).mul hscalar)
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun q : P ↦
    (1 / 2 : Real) *
        (S.base.metric (T - q.1.2 ^ 2)).inner (F q.1)
          (lVelocity (I := I) (fun s ↦ F (q.1.1, s)) q.1.2)
          (lVelocity (I := I) (fun s ↦ F (q.1.1, s)) q.1.2) +
      2 * q.1.2 ^ 2 * S.scalar (T - q.1.2 ^ 2) (F q.1))
  exact hlag

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lRayTail_bound
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : Real) (x : M) {K : Set E} {a b : Real}
    (hK : IsCompact K)
    (hdom : K ×ˢ Icc a b ⊆ lRegularizedJointDom S T x) :
    ∃ C : Real, 0 ≤ C ∧ ∀ Z ∈ K, ∀ c ∈ Icc a b,
      |lRegularizedAction S T (lRegularizedCurve S T x Z) c b| ≤ C * (b - c) := by
  let Q : Set (E × Real) := K ×ˢ Icc a b
  let lag : E × Real → Real := fun q ↦
    lRegularizedLagrangian S T (fun s ↦ lRegularizedCurve S T x q.1 s) q.2
  have hQ : IsCompact Q := hK.prod isCompact_Icc
  have hcont : ContinuousOn lag Q := by
    exact (rayLag_cont (I := I) S hS T x).mono hdom
  obtain ⟨C₀, hC₀⟩ := hQ.exists_bound_of_continuousOn hcont
  let C : Real := max C₀ 0
  refine ⟨C, le_max_right C₀ 0, ?_⟩
  intro Z hZ c hc
  have hcb : c ≤ b := hc.2
  have hsub : Icc c b ⊆ Icc a b := by
    intro s hs
    exact ⟨hc.1.trans hs.1, hs.2⟩
  have hlagBound : ∀ s ∈ Icc c b, |lag (Z, s)| ≤ C := by
    intro s hs
    exact (hC₀ (Z, s) ⟨hZ, hsub hs⟩).trans (le_max_left C₀ 0)
  have hnorm :
      ‖∫ s in c..b, lag (Z, s)‖ ≤ C * |b - c| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    have hsIcc : s ∈ Icc c b := by
      simpa only [uIcc_of_le hcb] using uIoc_subset_uIcc hs
    simpa only [Real.norm_eq_abs] using hlagBound s hsIcc
  simpa only [lRegularizedAction, lag, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hcb)]
    using hnorm

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lRayTail_bdd
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : Real) (x : M) (Z : Nat → E) {a b : Real}
    (hZ : Bornology.IsBounded (range Z))
    (hdom : closure (range Z) ×ˢ Icc a b ⊆ lRegularizedJointDom S T x) :
    ∃ C : Real, 0 ≤ C ∧ ∀ n, ∀ c ∈ Icc a b,
      |lRegularizedAction S T (lRegularizedCurve S T x (Z n)) c b| ≤ C * (b - c) := by
  obtain ⟨C, hC, hall⟩ := lRayTail_bound (I := I) S hS T x
    hZ.isCompact_closure hdom
  refine ⟨C, hC, ?_⟩
  intro n c hc
  exact hall (Z n) (subset_closure ⟨n, rfl⟩) c hc

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/RampBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/ChartRamp.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter MeasureTheory Set
open scoped ContDiff Manifold Topology NNReal

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}

noncomputable def lChartRamp (y z : E) {L : Real} (hL : 0 ≤ L) : timeH1 E L :=
  timeH1.ofContDiffOn hL
    (fun r : Real ↦ y + (r / L) • (z - y))
    ((contDiff_const.add
      ((contDiff_id.div_const L).smul contDiff_const)).contDiffOn)

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [CompactSpace M] in
theorem lRamp_apply (y z : E) {L r : Real} (hL : 0 ≤ L)
    (hr : r ∈ Icc (0 : Real) L) :
    (lChartRamp y z hL).toFun r = y + (r / L) • (z - y) := by
  exact timeH1.toFun_ofContDiffOn hL _ _ hr

omit [NeZero (Module.finrank Real E)] in
omit [FiniteDimensional ℝ E] in
theorem lRamp_deriv {y z : E} {L : Real} (hL : 0 < L) :
    (lChartRamp y z hL.le).deriv =ᵐ[timeMeasure L]
      fun _ ↦ (1 / L) • (z - y) := by
  filter_upwards [timeH1.deriv_ofContDiffOn hL.le
    (fun r : Real ↦ y + (r / L) • (z - y)) _] with r hr
  have hr' : (lChartRamp y z hL.le).deriv r =
      deriv (fun s : Real ↦ y + (s / L) • (z - y)) r := by
    simpa only [lChartRamp] using hr
  rw [hr']
  change deriv (fun s : Real ↦ y + (id s / L) • (z - y)) r =
    (1 / L) • (z - y)
  simpa only [one_div] using
    ((hasDerivAt_id r).div_const L |>.smul_const (z - y) |>.const_add y).deriv

omit [NeZero (Module.finrank Real E)] in
theorem lRamp_start {y z : E} {L : Real} (hL : 0 ≤ L) :
    (lChartRamp y z hL).toFun 0 = y := by
  rw [lRamp_apply (y := y) (z := z) hL ⟨le_rfl, hL⟩,
    zero_div, zero_smul, add_zero]

omit [NeZero (Module.finrank Real E)] in
theorem lRamp_end {y z : E} {L : Real} (hL : 0 < L) :
    (lChartRamp y z hL.le).toFun L = z := by
  rw [lRamp_apply (y := y) (z := z) hL.le ⟨hL.le, le_rfl⟩,
    div_self hL.ne', one_smul]
  abel

omit [NeZero (Module.finrank Real E)] in
theorem lRamp_mapsTo {K : Set E} (hK : Convex Real K) {y z : E}
    {L : Real} (hL : 0 ≤ L)
    (hy : y ∈ K) (hz : z ∈ K) :
    MapsTo (lChartRamp y z hL).toFun (Icc (0 : Real) L) K := by
  intro r hr
  by_cases hL0 : L = 0
  · subst L
    have hr0 : r = 0 := le_antisymm (by simpa using hr.2) hr.1
    rw [lRamp_apply (y := y) (z := z) (le_refl 0) hr,
      hr0, zero_div, zero_smul, add_zero]
    exact hy
  · rw [lRamp_apply (y := y) (z := z) hL hr]
    let t : Real := r / L
    have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    have ht : t ∈ Icc (0 : Real) 1 := by
      exact ⟨div_nonneg hr.1 hLpos.le, (div_le_one hLpos).2 hr.2⟩
    simpa only [t, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      add_comm] using hK.lineMap_mem hy hz ht

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [CompactSpace M] in
theorem lRampAct_bound
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T a : Real) (p : M) {y z : E} {L : Real} (hL : 0 < L)
    (hreg : ∀ r ∈ Icc (0 : Real) L,
      T - (a + r) ^ 2 ∈ D.regular)
    (htar : MapsTo (lChartRamp y z hL.le).toFun
      (Icc (0 : Real) L) (interior (extChartAt I p).target))
    (Cg Cs : Real)
    (hgram : ∀ r ∈ Icc (0 : Real) L,
      ‖chartGramOp (I := I) S.family p
        (T - (a + r) ^ 2, (lChartRamp y z hL.le).toFun r)‖ ≤ Cg)
    (hscalar : ∀ r ∈ Icc (0 : Real) L,
      |2 * (a + r) ^ 2 * S.scalar (T - (a + r) ^ 2)
        ((extChartAt I p).symm ((lChartRamp y z hL.le).toFun r))| ≤ Cs) :
    lChartAction S T a p (lChartRamp y z hL.le) ≤
      (Cg / 2) * (‖z - y‖ ^ 2 / L) + Cs * L := by
  let u : timeH1 E L := lChartRamp y z hL.le
  let v : E := (1 / L) • (z - y)
  let τ : Real → Real := fun r ↦ T - (a + r) ^ 2
  let A : Real → E →L[Real] E := fun r ↦
    chartGramOp (I := I) S.family p (τ r, u.toFun r)
  let kin : Real → Real := fun r ↦
    (1 / 2 : Real) * inner Real (A r v) v
  let pot : Real → Real := fun r ↦
    2 * (a + r) ^ 2 * S.scalar (τ r)
      ((extChartAt I p).symm (u.toFun r))
  have hvnorm : ‖v‖ = ‖z - y‖ / L := by
    rw [show v = (1 / L) • (z - y) by rfl, norm_smul,
      Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hL)]
    rw [one_div, inv_mul_eq_div]
  have huDer : u.deriv =ᵐ[timeMeasure L] fun _ ↦ v := by
    simpa only [u, v] using lRamp_deriv (y := y) (z := z) hL
  have hτc : ContinuousOn τ (Icc (0 : Real) L) := by
    exact continuousOn_const.sub
      ((continuousOn_const.add continuousOn_id).pow 2)
  let J : Set Real := τ '' Icc (0 : Real) L
  let K : Set E := u.toFun '' Icc (0 : Real) L
  have hJreg : J ⊆ D.regular := by
    rintro _ ⟨r, hr, rfl⟩
    exact hreg r hr
  have hKchart : K ⊆ interior (extChartAt I p).target := by
    rintro _ ⟨r, hr, rfl⟩
    exact htar (by simpa only [u] using hr)
  have hpair : ContinuousOn (fun r ↦ (τ r, u.toFun r))
      (Icc (0 : Real) L) := hτc.prodMk u.continuousOn_toFun
  have hAcont : ContinuousOn A (Icc (0 : Real) L) := by
    exact (chartGramOp_cont (I := I) hS.smoothMetric hJreg p hKchart).comp
      hpair (fun r hr ↦ ⟨⟨r, hr, rfl⟩, ⟨r, hr, rfl⟩⟩)
  have hkinCont : ContinuousOn kin (Icc (0 : Real) L) := by
    exact continuousOn_const.mul
      ((hAcont.clm_apply continuousOn_const).inner continuousOn_const)
  have hkinInt : IntervalIntegrable kin volume 0 L :=
    ContinuousOn.intervalIntegrable_of_Icc hL.le hkinCont
  let hSc : ScalarSTContOn (I := I) (M := M) S := ⟨hS.scalarCont⟩
  have hinv : ContinuousOn
      (fun r ↦ (extChartAt I p).symm (u.toFun r)) (Icc (0 : Real) L) :=
    (continuousOn_extChartAt_symm (I := I) p).comp
      u.continuousOn_toFun (fun r hr ↦
        (interior_subset (s := (extChartAt I p).target)) (hKchart ⟨r, hr, rfl⟩))
  have hscalarCont : ContinuousOn (fun r ↦
      S.scalar (τ r) ((extChartAt I p).symm (u.toFun r)))
      (Icc (0 : Real) L) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let τ' : Icc (0 : Real) L → {q : Real // q ∈ D.carrier} := fun r ↦
      ⟨τ r.1, D.regular_subset (hJreg ⟨r.1, r.2, rfl⟩)⟩
    have hτ' : Continuous τ' := continuous_induced_rng.mpr hτc.domRestrict
    have hc := hSc.continuous_subtype.comp (hτ'.prodMk hinv.domRestrict)
    change Continuous
      ((fun q : {t : Real // t ∈ D.carrier} × M ↦
        S.scalar q.1.1 q.2) ∘ fun r : Icc (0 : Real) L ↦
          (τ' r, (extChartAt I p).symm (u.toFun r)))
    exact hc
  have hpotCont : ContinuousOn pot (Icc (0 : Real) L) := by
    exact (continuous_const.mul
      ((continuous_const.add continuous_id).pow 2)).continuousOn.mul hscalarCont
  have hpotInt : IntervalIntegrable pot volume 0 L :=
    ContinuousOn.intervalIntegrable_of_Icc hL.le hpotCont
  have huDer' : u.deriv =ᵐ[volume.restrict (uIoc (0 : Real) L)]
      fun _ ↦ v := by
    have hm := huDer.filter_mono
      (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
    simpa only [timeMeasure, uIoc_of_le hL.le,
      restrict_Ioc_eq_restrict_Icc] using hm
  have hact : lChartAction S T a p u =
      (∫ r in (0 : Real)..L, kin r) + ∫ r in (0 : Real)..L, pot r := by
    unfold lChartAction lChartLagrangian
    rw [intervalIntegral.integral_add]
    · congr 1
      · apply intervalIntegral.integral_congr_ae_restrict
        filter_upwards [huDer'] with r hr
        rw [hr]
        simp only [kin, A, τ, smul_apply,
          real_inner_smul_left]
    · exact hkinInt.congr_ae (by
        filter_upwards [huDer'] with r hr
        rw [hr]
        simp only [kin, A, τ, smul_apply,
          real_inner_smul_left])
    · exact hpotInt
  have hkinLe : ∀ r ∈ Icc (0 : Real) L,
      kin r ≤ Cg / 2 * (‖z - y‖ / L) ^ 2 := by
    intro r hr
    have hA := hgram r hr
    have hinner : inner Real (A r v) v ≤
        Cg * (‖z - y‖ / L) ^ 2 := by
      calc
        inner Real (A r v) v ≤ ‖A r v‖ * ‖v‖ := real_inner_le_norm _ _
        _ ≤ (‖A r‖ * ‖v‖) * ‖v‖ := by
          gcongr
          exact (A r).le_opNorm v
        _ ≤ Cg * (‖z - y‖ / L) ^ 2 := by
          rw [hvnorm]
          have hnorm : 0 ≤ ‖z - y‖ / L :=
            div_nonneg (norm_nonneg _) hL.le
          calc
            ‖A r‖ * (‖z - y‖ / L) * (‖z - y‖ / L) ≤
                Cg * (‖z - y‖ / L) * (‖z - y‖ / L) := by
              gcongr
            _ = Cg * (‖z - y‖ / L) ^ 2 := by ring
    dsimp only [kin]
    nlinarith
  have hpotLe : ∀ r ∈ Icc (0 : Real) L, pot r ≤ Cs := by
    intro r hr
    exact (le_abs_self (pot r)).trans
      (by simpa only [pot, τ, u] using hscalar r hr)
  have hkinBound : (∫ r in (0 : Real)..L, kin r) ≤
      (Cg / 2 * (‖z - y‖ / L) ^ 2) * L := by
    have hconst : IntervalIntegrable
        (fun _ : Real ↦ Cg / 2 * (‖z - y‖ / L) ^ 2) volume 0 L :=
      intervalIntegrable_const
    have hm := intervalIntegral.integral_mono_on hL.le hkinInt hconst hkinLe
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_comm L] using hm
  have hpotBound : (∫ r in (0 : Real)..L, pot r) ≤ Cs * L := by
    have hconst : IntervalIntegrable (fun _ : Real ↦ Cs) volume 0 L :=
      intervalIntegrable_const
    have hm := intervalIntegral.integral_mono_on hL.le hpotInt hconst hpotLe
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_comm L] using hm
  rw [show lChartAction S T a p (lChartRamp y z hL.le) = lChartAction S T a p u by rfl,
    hact]
  calc
    (∫ r in (0 : Real)..L, kin r) + ∫ r in (0 : Real)..L, pot r ≤
        (Cg / 2 * (‖z - y‖ / L) ^ 2) * L + Cs * L :=
      add_le_add hkinBound hpotBound
    _ = (Cg / 2) * (‖z - y‖ ^ 2 / L) + Cs * L := by
      field_simp

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [CompactSpace M] in
theorem lRampAct_linear
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T a : Real) (p : M) {y z : E} {L : Real} (hL : 0 < L)
    (hreg : ∀ r ∈ Icc (0 : Real) L,
      T - (a + r) ^ 2 ∈ D.regular)
    (htar : MapsTo (lChartRamp y z hL.le).toFun
      (Icc (0 : Real) L) (interior (extChartAt I p).target))
    (Cg Cs V : Real) (hCg : 0 ≤ Cg) (hV : 0 ≤ V)
    (hdisp : ‖z - y‖ ≤ V * L)
    (hgram : ∀ r ∈ Icc (0 : Real) L,
      ‖chartGramOp (I := I) S.family p
        (T - (a + r) ^ 2, (lChartRamp y z hL.le).toFun r)‖ ≤ Cg)
    (hscalar : ∀ r ∈ Icc (0 : Real) L,
      |2 * (a + r) ^ 2 * S.scalar (T - (a + r) ^ 2)
        ((extChartAt I p).symm ((lChartRamp y z hL.le).toFun r))| ≤ Cs) :
    lChartAction S T a p (lChartRamp y z hL.le) ≤
      (Cg / 2 * V ^ 2 + Cs) * L := by
  have hbase := lRampAct_bound (I := I) S hS T a p hL hreg htar Cg Cs
    hgram hscalar
  have hratio0 : 0 ≤ ‖z - y‖ / L :=
    div_nonneg (norm_nonneg _) hL.le
  have hratio : ‖z - y‖ / L ≤ V := by
    exact (div_le_iff₀ hL).2 hdisp
  have hsq : (‖z - y‖ / L) ^ 2 ≤ V ^ 2 :=
    (sq_le_sq₀ hratio0 hV).2 hratio
  calc
    lChartAction S T a p (lChartRamp y z hL.le) ≤
        Cg / 2 * (‖z - y‖ ^ 2 / L) + Cs * L := hbase
    _ = (Cg / 2 * (‖z - y‖ / L) ^ 2 + Cs) * L := by
      field_simp
    _ ≤ (Cg / 2 * V ^ 2 + Cs) * L := by
      gcongr

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] in
theorem lRampAct_slab
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : Real) (p : M) {A B : Real}
    (hreg : ∀ s ∈ Icc A B, T - s ^ 2 ∈ D.regular)
    {K : Set E} (hKc : IsCompact K)
    (hKchart : K ⊆ interior (extChartAt I p).target) :
    ∃ Cg Cs : Real, 0 ≤ Cg ∧ 0 ≤ Cs ∧
      ∀ {a L : Real} {y z : E} (hL : 0 < L),
        (∀ r ∈ Icc (0 : Real) L, a + r ∈ Icc A B) →
        MapsTo (lChartRamp y z hL.le).toFun (Icc (0 : Real) L) K →
        lChartAction S T a p (lChartRamp y z hL.le) ≤
          (Cg / 2) * (‖z - y‖ ^ 2 / L) + Cs * L := by
  let τ : Real → Real := fun s ↦ T - s ^ 2
  let J : Set Real := τ '' Icc A B
  have hτc : ContinuousOn τ (Icc A B) :=
    (continuous_const.fun_sub (continuous_id.fun_pow 2)).continuousOn
  have hJc : IsCompact J := isCompact_Icc.image_of_continuousOn hτc
  have hJreg : J ⊆ D.regular := by
    rintro _ ⟨s, hs, rfl⟩
    exact hreg s hs
  obtain ⟨Cg, hCg⟩ := chartGramOp_bound (I := I) hS.smoothMetric hJreg hJc p
    hKchart hKc
  let P : Real → M → Real := fun s x ↦
    2 * s ^ 2 * S.scalar (T - s ^ 2) x
  have hpair : ContinuousOn
      (fun q : Real × M ↦ (T - q.1 ^ 2, q.2))
      (Icc A B ×ˢ (univ : Set M)) :=
    (continuous_const.sub (continuous_fst.pow 2)).continuousOn.prodMk
      continuous_snd.continuousOn
  have hmaps : MapsTo
      (fun q : Real × M ↦ (T - q.1 ^ 2, q.2))
      (Icc A B ×ˢ (univ : Set M)) (D.carrier ×ˢ (univ : Set M)) := by
    intro q hq
    exact ⟨D.regular_subset (hreg q.1 hq.1), mem_univ _⟩
  let hSc : ScalarSTContOn (I := I) (M := M) S := ⟨hS.scalarCont⟩
  have hscalar : ContinuousOn
      (fun q : Real × M ↦ S.scalar (T - q.1 ^ 2) q.2)
      (Icc A B ×ˢ (univ : Set M)) := by
    simpa only [Function.comp_def] using
      hSc.scalar_continuousOn.comp hpair hmaps
  have hP : ContinuousOn (fun q : Real × M ↦ P q.1 q.2)
      (Icc A B ×ˢ (univ : Set M)) := by
    exact ((continuous_const.mul (continuous_fst.pow 2)).continuousOn.mul hscalar)
  obtain ⟨Cs0, hCs0⟩ :=
    (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set M))).exists_bound_of_continuousOn hP
  let Cs : Real := max Cs0 0
  refine ⟨Cg, Cs, NNReal.coe_nonneg Cg, le_max_right _ _, ?_⟩
  intro a L y z hL htime hrange
  apply lRampAct_bound (I := I) S hS T a p hL
  · intro r hr
    exact hreg (a + r) (htime r hr)
  · intro r hr
    exact hKchart (hrange hr)
  · intro r hr
    exact hCg (T - (a + r) ^ 2, (lChartRamp y z hL.le).toFun r)
      ⟨⟨a + r, htime r hr, rfl⟩, hrange hr⟩
  · intro r hr
    have hb := hCs0
      (a + r, (extChartAt I p).symm ((lChartRamp y z hL.le).toFun r))
      ⟨htime r hr, mem_univ _⟩
    rw [Real.norm_eq_abs] at hb
    exact hb.trans (le_max_left Cs0 0)

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/ChartRamp.lean ======
