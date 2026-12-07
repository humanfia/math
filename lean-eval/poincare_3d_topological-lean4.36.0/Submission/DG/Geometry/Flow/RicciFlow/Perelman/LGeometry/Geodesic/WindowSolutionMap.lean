-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Geodesic/ClosedStartPhase.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Geodesic/ClosedStartCurve.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Geodesic/WindowSolutionMap.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.ExponentialMap
import Submission.DG.Geometry.Flow.RicciFlow.Solution.ChartCurvatureRegularity
import Submission.DG.Analysis.Calculus.SmoothExtension.HalfSpace
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.Congruence

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Geodesic/ClosedStartPhase.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Set Filter
open scoped Manifold ContDiff Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Analysis.ODE.Flow
open DifferentialGeometry.Tensor.Coordinates (extChartAt_source_eq_chartAt_source
  trivializationAt_baseSet_eq_chartAt_source)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D D₁ D₂ : RealTimeInterval}

theorem lPhaseField_contDiffOn_of_jointContMDiffOn (S : SolutionOn (I := I) (M := M) D)
    {J : Set ℝ}
    (hmetric : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (⟨q.2, (S.base.metric q.1).inner q.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set M)))
    (T : ℝ) (x0 : M) :
    ContDiffOn ℝ ∞ (Function.uncurry (lPhaseField S T x0))
      {p : ℝ × (E × E) | T - p.1 ^ 2 ∈ J ∧ p.2.1 ∈ interior (extChartAt I x0).target} := by
  classical
  intro q hq
  let Ω : Set (ℝ × (E × E)) :=
    {p | T - p.1 ^ 2 ∈ J ∧ p.2.1 ∈ interior (extChartAt I x0).target}
  let V : Set (ℝ × E) := J ×ˢ interior (extChartAt I x0).target
  let base : ℝ × (E × E) → ℝ × E := fun p => (T - p.1 ^ 2, p.2.1)
  have hG := S.chartGramFamilySmoothWithinOn_of_jointContMDiffOn hmetric x0
  have hbase : ContDiffWithinAt ℝ ∞ base Ω q :=
    ((contDiff_const.sub (contDiff_fst.pow 2)).prodMk contDiff_snd.fst).contDiffWithinAt
  have hmaps : MapsTo base Ω V := fun p hp => ⟨hp.1, hp.2⟩
  have hbq : base q ∈ V := hmaps hq
  have hcomp : ∀ F : ℝ × E → ℝ, ContDiffWithinAt ℝ ∞ F V (base q) →
      ContDiffWithinAt ℝ ∞ (fun p => F (base p)) Ω q := fun F h => h.comp q hbase hmaps
  let christ : ℝ × (E × E) → E := fun p =>
    ∑ k : Fin (Module.finrank ℝ E),
      (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartChristoffel (I := I) (S.base.metric (T - p.1 ^ 2)) x0 i j k p.2.1 *
            chartCoord (E := E) i p.2.2 * chartCoord (E := E) j p.2.2) •
        DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k
  let gradC : ℝ × (E × E) → E := fun p =>
    ∑ i : Fin (Module.finrank ℝ E),
      (∑ j : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) (S.base.metric (T - p.1 ^ 2)) x0 i j p.2.1 *
          (let x := (extChartAt I x0).symm p.2.1
           mvfderiv (I := I) (S.scalar (T - p.1 ^ 2)) x
             (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x0 j x))) •
        DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i
  let ricC : ℝ × (E × E) → E := fun p =>
    ∑ i : Fin (Module.finrank ℝ E),
      (∑ j : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) (S.base.metric (T - p.1 ^ 2)) x0 i j p.2.1 *
          ∑ k : Fin (Module.finrank ℝ E),
            chartCoord (E := E) k p.2.2 *
              (let x := (extChartAt I x0).symm p.2.1
               S.ricciAt (T - p.1 ^ 2) x
                 (vec2 (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x0 k x)
                   (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x0 j x)))) •
        DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i
  let rhs : ℝ × (E × E) → E × E := fun p =>
    (p.2.2, -christ p + ((2 * p.1 ^ 2) • gradC p - (4 * p.1) • ricC p))
  have hinv (i j : Fin (Module.finrank ℝ E)) : ContDiffWithinAt ℝ ∞
      (fun p : ℝ × (E × E) =>
        chartInvGramOnE (I := I) (S.base.metric (T - p.1 ^ 2)) x0 i j p.2.1) Ω q :=
    hcomp (fun r => chartInvGramOnE (I := I) (S.base.metric r.1) x0 i j r.2)
      (chartInvGramOnE_contDiffWithinAt S.base.metric x0 hG i j hbq.1 hbq.2)
  have hchrist (i j k : Fin (Module.finrank ℝ E)) : ContDiffWithinAt ℝ ∞
      (fun p : ℝ × (E × E) =>
        chartChristoffel (I := I) (S.base.metric (T - p.1 ^ 2)) x0 i j k p.2.1) Ω q :=
    hcomp (fun r => chartChristoffel (I := I) (S.base.metric r.1) x0 i j k r.2)
      (chartChristoffel_contDiffWithinAt S.base.metric x0 hG i j k hbq.1 hbq.2)
  have hcoord (i : Fin (Module.finrank ℝ E)) :
      ContDiffWithinAt ℝ ∞ (fun p : ℝ × (E × E) => chartCoord (E := E) i p.2.2) Ω q := by
    simpa only [chartCoordCLM_apply, Function.comp_def] using
      ((chartCoordCLM (E := E) i).contDiff.comp
        (contDiff_snd.snd : ContDiff ℝ ∞ (fun p : ℝ × (E × E) => p.2.2))).contDiffWithinAt
  have hscalar (j : Fin (Module.finrank ℝ E)) : ContDiffWithinAt ℝ ∞
      (fun p : ℝ × (E × E) =>
        let x := (extChartAt I x0).symm p.2.1
        mvfderiv (I := I) (S.scalar (T - p.1 ^ 2)) x
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x0 j x)) Ω q :=
    hcomp _ ((S.chartScalarDeriv_contDiffOn_of_jointContMDiffOn hmetric x0 j) (base q) hbq)
  have hric (k j : Fin (Module.finrank ℝ E)) : ContDiffWithinAt ℝ ∞
      (fun p : ℝ × (E × E) =>
        let x := (extChartAt I x0).symm p.2.1
        S.ricciAt (T - p.1 ^ 2) x
          (vec2 (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x0 k x)
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x0 j x))) Ω q :=
    hcomp _ ((S.chartRicci_contDiffOn_of_jointContMDiffOn hmetric x0 k j) (base q) hbq)
  have hchristC : ContDiffWithinAt ℝ ∞ christ Ω q := by
    refine ContDiffWithinAt.sum fun k _ => ?_
    exact (ContDiffWithinAt.sum fun i _ => ContDiffWithinAt.sum fun j _ =>
      ((hchrist i j k).mul (hcoord i)).mul (hcoord j)).smul contDiffWithinAt_const
  have hgradC : ContDiffWithinAt ℝ ∞ gradC Ω q := by
    refine ContDiffWithinAt.sum fun i _ => ?_
    exact (ContDiffWithinAt.sum fun j _ => (hinv i j).mul (hscalar j)).smul
      contDiffWithinAt_const
  have hricC : ContDiffWithinAt ℝ ∞ ricC Ω q := by
    refine ContDiffWithinAt.sum fun i _ => ?_
    exact (ContDiffWithinAt.sum fun j _ => (hinv i j).mul
      (ContDiffWithinAt.sum fun k _ => (hcoord k).mul (hric k j))).smul contDiffWithinAt_const
  have hrhs : ContDiffWithinAt ℝ ∞ rhs Ω q := by
    have hs : ContDiffWithinAt ℝ ∞ (fun p : ℝ × (E × E) => p.1) Ω q := contDiffWithinAt_fst
    have hforce : ContDiffWithinAt ℝ ∞
        (fun p : ℝ × (E × E) => (2 * p.1 ^ 2) • gradC p - (4 * p.1) • ricC p) Ω q :=
      (((contDiffWithinAt_const (c := (2 : ℝ))).mul (hs.pow 2)).smul hgradC).sub
        (((contDiffWithinAt_const (c := (4 : ℝ))).mul hs).smul hricC)
    exact contDiffWithinAt_snd.snd.prodMk (hchristC.neg.add hforce)
  have heq : ∀ p ∈ Ω, Function.uncurry (lPhaseField S T x0) p = rhs p := by
    intro p hp
    let t := T - p.1 ^ 2
    let x := (extChartAt I x0).symm p.2.1
    let g := S.family.metric t
    let A := trivFromE (I := I) x0 x p.2.2
    have hxtarget : p.2.1 ∈ (extChartAt I x0).target := interior_subset hp.2
    have hxsrc : x ∈ (chartAt H x0).source := by
      have hxext : x ∈ (extChartAt I x0).source :=
        (extChartAt I x0).map_target hxtarget
      rwa [extChartAt_source_eq_chartAt_source (I := I)] at hxext
    have hxbase : x ∈ (trivializationAt E (TangentSpace I) x0).baseSet := by
      rwa [trivializationAt_baseSet_eq_chartAt_source]
    have hchrist_eq :
        chartChristoffelContraction (I := I) g x0 p.2.2 p.2.2 p.2.1 =
          christ p := by
      rfl
    have hgrad_eq :
        trivToE (I := I) x0 x
            (gradientFun (I := I) g (S.scalar t) x) = gradC p := by
      let cv : ∀ y : M, TangentSpace I y →ₗ[Real] Real := fun y =>
        (mfderiv I 𝓘(Real, Real) (S.scalar t) y).toLinearMap
      have hsharp := trivToE_metricSharp (I := I) g x0 cv hxbase
      change trivToE (I := I) x0 x (metricSharp (I := I) g x (cv x)) = _
      rw [hsharp]
      simp only [gradC, cv, t, g, x, chartInvGramOnE_def,
        DifferentialGeometry.mvfderiv_real_eq_mfderiv]
      refine Finset.sum_congr rfl ?_
      intro i _
      congr 1
    have hric_comp (j : Fin (Module.finrank Real E)) :
        ricciTensor (I := I) g x A
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x0 j x) =
          ∑ k : Fin (Module.finrank Real E),
            chartCoord (E := E) k p.2.2 *
              S.ricciAt t x
                (vec2 (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x0 k x)
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber
                    (I := I) x0 j x)) := by
      have hA : A = ∑ k : Fin (Module.finrank Real E),
          chartCoord (E := E) k p.2.2 •
            DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x0 k x := by
        have hcoordA : trivToE (I := I) x0 x A = p.2.2 := by
          exact trivToE_trivFromE (I := I) x0 hxbase p.2.2
        have hrec := chartBasisVecFiber_recompose (I := I) x0 hxbase A
        rw [hcoordA] at hrec
        simpa only [chartCoord_def] using hrec
      rw [hA, map_sum, sum_apply]
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [map_smul, smul_apply, smul_eq_mul]
      congr 1
      exact (metricRicciAt_apply_eq_ricciTensor (I := I) g x
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x0 k x)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x0 j x)).symm
    have hric_eq :
        trivToE (I := I) x0 x
            (metricSharp (I := I) g x
              ((ricciTensor (I := I) g x A).toLinearMap)) = ricC p := by
      let cv : ∀ y : M, TangentSpace I y →ₗ[Real] Real := fun y =>
        (ricciTensor (I := I) g y
          (trivFromE (I := I) x0 y p.2.2)).toLinearMap
      have hsharp := trivToE_metricSharp (I := I) g x0 cv hxbase
      change trivToE (I := I) x0 x (metricSharp (I := I) g x (cv x)) = _
      rw [hsharp]
      simp only [ricC, cv, t, g, x, chartInvGramOnE_def]
      refine Finset.sum_congr rfl ?_
      intro i _
      congr 1
      refine Finset.sum_congr rfl ?_
      intro j _
      change chartInvGramMatrix (I := I) g x0 x i j *
          ricciTensor (I := I) g x A
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x0 j x) =
        chartInvGramMatrix (I := I) g x0 x i j *
          ∑ k : Fin (Module.finrank Real E),
            chartCoord (E := E) k p.2.2 *
              S.ricciAt t x
                (vec2 (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x0 k x)
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x0 j x))
      rw [hric_comp j]
    have haccel_eq :
        trivToE (I := I) x0 x (lRegularizedAccel S T p.1 x A) =
          (2 * p.1 ^ 2) • gradC p - (4 * p.1) • ricC p := by
      change trivToE (I := I) x0 x
        ((2 * p.1 ^ 2) • gradientFun (I := I) g (S.scalar t) x -
          (4 * p.1) • metricSharp (I := I) g x
            ((ricciTensor (I := I) g x A).toLinearMap)) = _
      rw [map_sub, map_smul, map_smul, hgrad_eq, hric_eq]
    change lPhaseField S T x0 p.1 p.2 = rhs p
    simp only [lPhaseField, rhs]
    apply Prod.ext
    · rfl
    change
      -chartChristoffelContraction (I := I)
          (S.base.metric (T - p.1 ^ 2)) x0 p.2.2 p.2.2 p.2.1 +
          trivToE (I := I) x0 x (lRegularizedAccel S T p.1 x A) =
        -christ p + ((2 * p.1 ^ 2) • gradC p - (4 * p.1) • ricC p)
    rw [show chartChristoffelContraction (I := I)
        (S.base.metric (T - p.1 ^ 2)) x0 p.2.2 p.2.2 p.2.1 = christ p by
          simpa only [SolutionOn.family_metric, t, g] using hchrist_eq]
    rw [haccel_eq]
  exact hrhs.congr heq (heq q hq)

theorem lPhaseField_contDiffAt_of_jointContMDiffOn (S : SolutionOn (I := I) (M := M) D)
    {J : Set ℝ} (hJ : IsOpen J)
    (hmetric : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (⟨q.2, (S.base.metric q.1).inner q.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set M)))
    (T : ℝ) (x0 : M) {s : ℝ} {z : E × E} (ht : T - s ^ 2 ∈ J)
    (hz : z.1 ∈ interior (extChartAt I x0).target) :
    ContDiffAt ℝ ∞ (Function.uncurry (lPhaseField S T x0)) (s, z) := by
  have hopen : IsOpen {p : ℝ × (E × E) |
      T - p.1 ^ 2 ∈ J ∧ p.2.1 ∈ interior (extChartAt I x0).target} :=
    (hJ.preimage (continuous_const.sub (continuous_fst.pow 2))).inter
      (isOpen_interior.preimage continuous_snd.fst)
  exact (lPhaseField_contDiffOn_of_jointContMDiffOn S hmetric T x0).contDiffAt
    (hopen.mem_nhds ⟨ht, hz⟩)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem lPhaseField_congr {S₁ : SolutionOn (I := I) (M := M) D₁}
    {S₂ : SolutionOn (I := I) (M := M) D₂} {T s : ℝ}
    (h : S₁.base.metric (T - s ^ 2) = S₂.base.metric (T - s ^ 2)) (x0 : M) :
    lPhaseField S₁ T x0 s = lPhaseField S₂ T x0 s := by
  have hscalar : S₁.base.scalar (T - s ^ 2) = S₂.base.scalar (T - s ^ 2) := by
    unfold SolutionFamily.scalar
    rw [h]
  have hacc : lRegularizedAccel S₁ T s = lRegularizedAccel S₂ T s := by
    funext x A
    simp only [lRegularizedAccel, SolutionOn.scalar, h, hscalar]
  funext z
  simp only [lPhaseField, h, hacc]

theorem exists_lPhaseFlow_of_start (S : SolutionOn (I := I) (M := M) D) {a c : ℝ} (hac : a < c)
    (hmetric : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (⟨q.2, (S.base.metric q.1).inner q.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Ico a c ×ˢ (univ : Set M)))
    {T s0 : ℝ} (hs0 : 0 < s0) (hstart : T - s0 ^ 2 = a) (x0 : M) (z0 : E × E)
    (hz0 : z0.1 ∈ interior (extChartAt I x0).target) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ W : Set (ℝ × (E × E)), IsOpen W ∧ (s0, z0) ∈ W ∧
      W ⊆ Ioo (s0 - ε) (s0 + ε) ×ˢ univ ∧
      ∃ Ψ : (ℝ × (E × E)) × ℝ → E × E,
        (∀ p ∈ W, Ψ (p, p.1) = p.2) ∧
        ContDiffOn ℝ ∞ Ψ (W ×ˢ Ioo (s0 - ε) (s0 + ε)) ∧
        ∀ p ∈ W, ∀ s ∈ Ioc (s0 - ε) s0,
          HasDerivAt (fun r => Ψ (p, r)) (lPhaseField S T x0 s (Ψ (p, s))) s ∧
            T - s ^ 2 ∈ Ico a c ∧ (Ψ (p, s)).1 ∈ interior (extChartAt I x0).target := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let Ω : Set (ℝ × (E × E)) :=
    {p | T - p.1 ^ 2 ∈ Ico a c ∧ p.2.1 ∈ interior (extChartAt I x0).target}
  have hF : ContDiffOn ℝ ∞ (Function.uncurry (lPhaseField S T x0)) Ω :=
    lPhaseField_contDiffOn_of_jointContMDiffOn S hmetric T x0
  let refl : ℝ × (E × E) → ℝ × (E × E) := fun q => (-q.1, q.2)
  have hrefl : ContDiff ℝ ∞ refl := contDiff_fst.neg.prodMk contDiff_snd
  let f : ℝ × (E × E) → E × E := Function.uncurry (lPhaseField S T x0) ∘ refl
  let U : Set (ℝ × (E × E)) :=
    {q | q.1 < 0 ∧ T - q.1 ^ 2 < c ∧ q.2.1 ∈ interior (extChartAt I x0).target}
  have hUopen : IsOpen U :=
    (isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt (continuous_const.sub (continuous_fst.pow 2)) continuous_const).inter
        (isOpen_interior.preimage continuous_snd.fst))
  have hU0 : ((-s0, z0) : ℝ × (E × E)) ∈ U :=
    ⟨by linarith, by rw [neg_sq, hstart]; exact hac, hz0⟩
  have hf : ContDiffOn ℝ ∞ f ((Ici (-s0) ×ˢ univ) ∩ U) := by
    refine hF.comp hrefl.contDiffOn ?_
    rintro q ⟨⟨hq1, -⟩, hqneg, hqc, hqz⟩
    have hq1' : -s0 ≤ q.1 := hq1
    have hsq : q.1 ^ 2 ≤ s0 ^ 2 := by nlinarith
    refine ⟨⟨?_, ?_⟩, hqz⟩
    · change a ≤ T - (-q.1) ^ 2
      rw [neg_sq]
      linarith
    · change T - (-q.1) ^ 2 < c
      rw [neg_sq]
      exact hqc
  obtain ⟨G, hG, hGf⟩ := ContDiffOn.exists_contDiff_extension_Ici_prod_nhdsWithin hf hUopen hU0
  let vf : ℝ × (E × E) → ℝ × (E × E) := fun p => ((1 : ℝ), G (refl p))
  have hvf : ContDiff ℝ ∞ vf := contDiff_const.prodMk (hG.comp hrefl)
  let p0 : ℝ × (E × E) := (s0, z0)
  let P : ℝ × (E × E) → Prop := fun p =>
    (p.1 ≤ s0 → G (refl p) = lPhaseField S T x0 p.1 p.2) ∧ 0 < p.1 ∧ T - p.1 ^ 2 < c ∧
      p.2.1 ∈ interior (extChartAt I x0).target
  have hP : ∀ᶠ p in 𝓝 p0, P p := by
    have hext : ∀ᶠ q in 𝓝 ((-s0, z0) : ℝ × (E × E)),
        q ∈ Ici (-s0) ×ˢ (univ : Set (E × E)) → G q = f q :=
      eventually_nhdsWithin_iff.mp hGf
    have hext' : ∀ᶠ p in 𝓝 p0,
        refl p ∈ Ici (-s0) ×ˢ (univ : Set (E × E)) → G (refl p) = f (refl p) :=
      (hrefl.continuous.tendsto p0).eventually hext
    have hpos : ∀ᶠ p in 𝓝 p0, 0 < p.1 :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds (show (0 : ℝ) < p0.1 from hs0)
    have hc0 : T - p0.1 ^ 2 < c := by
      change T - s0 ^ 2 < c
      rw [hstart]
      exact hac
    have hlt : ∀ᶠ p in 𝓝 p0, T - p.1 ^ 2 < c :=
      (isOpen_lt (continuous_const.sub (continuous_fst.pow 2)) continuous_const).mem_nhds hc0
    have hint : ∀ᶠ p in 𝓝 p0, p.2.1 ∈ interior (extChartAt I x0).target :=
      (isOpen_interior.preimage continuous_snd.fst).mem_nhds hz0
    filter_upwards [hext', hpos, hlt, hint] with p hpe hpp hpl hpi
    refine ⟨fun hle => ?_, hpp, hpl, hpi⟩
    have hmem : refl p ∈ Ici (-s0) ×ˢ (univ : Set (E × E)) :=
      ⟨show -s0 ≤ -p.1 by linarith, mem_univ _⟩
    rw [hpe hmem]
    change lPhaseField S T x0 (-(-p.1)) p.2 = lPhaseField S T x0 p.1 p.2
    rw [neg_neg]
  obtain ⟨ε₀, hε₀, hlocal⟩ := exists_flow_on isOpen_univ hvf.contDiffOn isCompact_singleton
    (subset_univ _)
  obtain ⟨W₀, hW₀, hp0W₀, Ψ₀, hΨ₀0, hΨ₀sm, hΨ₀d, -⟩ := hlocal p0 (mem_singleton p0)
  have hbox : IsOpen (W₀ ×ˢ Ioo (-ε₀) ε₀) := hW₀.prod isOpen_Ioo
  have hcont : ContinuousAt Ψ₀ (p0, 0) :=
    hΨ₀sm.continuousOn.continuousAt
      (hbox.mem_nhds ⟨hp0W₀, ⟨by linarith, by linarith⟩⟩)
  have hPΨ : ∀ᶠ x in 𝓝 (p0, (0 : ℝ)), P (Ψ₀ x) := by
    have h := hΨ₀0 p0 hp0W₀
    exact hcont.eventually (by rw [h]; exact hP)
  rw [nhds_prod_eq] at hPΨ
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := Filter.eventually_prod_iff.mp hPΨ
  obtain ⟨t, htsub, htopen, hp0t⟩ := mem_nhds_iff.mp hpa
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.mp hpb
  let ε : ℝ := min ε₀ δ / 2
  have hε : 0 < ε := by positivity
  have hεε₀ : 2 * ε ≤ ε₀ := by
    have := min_le_left ε₀ δ
    simp only [ε]
    linarith
  have hεδ : 2 * ε ≤ δ := by
    have := min_le_right ε₀ δ
    simp only [ε]
    linarith
  have htime : ∀ q ∈ W₀, ∀ r ∈ Ioo (-ε₀) ε₀, (Ψ₀ (q, r)).1 = q.1 + r := by
    intro q hq
    have hzero : (0 : ℝ) ∈ Ioo (-ε₀) ε₀ := ⟨by linarith, hε₀⟩
    let phi : ℝ → ℝ := fun r => (Ψ₀ (q, r)).1 - q.1
    have hphi : ∀ r ∈ Ioo (-ε₀) ε₀, HasDerivAt phi 1 r := by
      intro r hr
      have hfst := hasFDerivAt_fst.comp_hasDerivAt r (hΨ₀d q hq r hr)
      simpa [phi, vf, Function.comp_def] using hfst.sub_const q.1
    have hphi0 : phi 0 = 0 := by
      simp only [phi, hΨ₀0 q hq, sub_self]
    intro r hr
    have h := DifferentialGeometry.Analysis.ODE.hasDerivAt_one_eq_self_on_Ioo
      phi hzero hphi hphi0 r hr
    simp only [phi] at h
    linarith
  let W : Set (ℝ × (E × E)) := (t ∩ W₀) ∩ Ioo (s0 - ε) (s0 + ε) ×ˢ univ
  have hWsub : W ⊆ Ioo (s0 - ε) (s0 + ε) ×ˢ univ := fun _ hp => hp.2
  have hrel : ∀ p ∈ W, ∀ s ∈ Ioo (s0 - ε) (s0 + ε), s - p.1 ∈ Ioo (-ε₀) ε₀ ∧
      dist (s - p.1) 0 < δ := by
    intro p hp s hs
    have h1 := hp.2.1
    have hlt : |s - p.1| < 2 * ε := by
      rw [abs_lt]
      constructor <;> linarith [h1.1, h1.2, hs.1, hs.2]
    refine ⟨⟨by linarith [neg_abs_le (s - p.1)], by linarith [le_abs_self (s - p.1)]⟩, ?_⟩
    rw [Real.dist_eq, sub_zero]
    linarith
  refine ⟨ε, hε, W, (htopen.inter hW₀).inter (isOpen_Ioo.prod isOpen_univ),
    ⟨⟨hp0t, hp0W₀⟩, ⟨by linarith, by linarith⟩, mem_univ _⟩, hWsub,
    fun q => (Ψ₀ (q.1, q.2 - q.1.1)).2, ?_, ?_, ?_⟩
  · intro p hp
    simp only [sub_self, hΨ₀0 p hp.1.2]
  · have hlift : ContDiff ℝ ∞ (fun q : (ℝ × (E × E)) × ℝ => (q.1, q.2 - q.1.1)) :=
      contDiff_fst.prodMk (contDiff_snd.sub contDiff_fst.fst)
    have hmaps : MapsTo (fun q : (ℝ × (E × E)) × ℝ => (q.1, q.2 - q.1.1))
        (W ×ˢ Ioo (s0 - ε) (s0 + ε)) (W₀ ×ˢ Ioo (-ε₀) ε₀) :=
      fun q hq => ⟨hq.1.1.2, (hrel q.1 hq.1 q.2 hq.2).1⟩
    exact (hΨ₀sm.comp hlift.contDiffOn hmaps).snd
  · intro p hp s hs
    have hs' : s ∈ Ioo (s0 - ε) (s0 + ε) := ⟨hs.1, by linarith [hs.2]⟩
    obtain ⟨hr, hrδ⟩ := hrel p hp s hs'
    have hPs : P (Ψ₀ (p, s - p.1)) := hab (htsub hp.1.1) (hδb hrδ)
    have hts : (Ψ₀ (p, s - p.1)).1 = s := by
      rw [htime p hp.1.2 _ hr]
      ring
    obtain ⟨hPeq, hPpos, hPlt, hPint⟩ := hPs
    rw [hts] at hPeq hPpos hPlt
    refine ⟨?_, ⟨?_, hPlt⟩, hPint⟩
    · have hd := (hΨ₀d p hp.1.2 _ hr).comp_sub_const s p.1
      have hsnd := hasFDerivAt_snd.comp_hasDerivAt s hd
      have hval : (vf (Ψ₀ (p, s - p.1))).2 = lPhaseField S T x0 s (Ψ₀ (p, s - p.1)).2 := by
        change G (refl (Ψ₀ (p, s - p.1))) = _
        rw [hPeq hs.2]
      simpa [Function.comp_def, hval] using hsnd
    · have hsq : s ^ 2 ≤ s0 ^ 2 := by nlinarith [hs.2]
      linarith

theorem exists_lPhaseAt_of_start (S : SolutionOn (I := I) (M := M) D) {a c : ℝ} (hac : a < c)
    (hmetric : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (⟨q.2, (S.base.metric q.1).inner q.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Ico a c ×ˢ (univ : Set M)))
    {T s0 : ℝ} (hs0 : 0 < s0) (hstart : T - s0 ^ 2 = a) (x0 : M) (z0 : E × E)
    (hz0 : z0.1 ∈ interior (extChartAt I x0).target) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ U : Set (E × E), IsOpen U ∧ z0 ∈ U ∧
      ∃ Φ : (E × E) × ℝ → E × E,
        (∀ z ∈ U, Φ (z, s0) = z) ∧
        ContDiffOn ℝ ∞ Φ (U ×ˢ Ioo (s0 - ε) (s0 + ε)) ∧
        ∀ z ∈ U, ∀ s ∈ Ioc (s0 - ε) s0,
          HasDerivAt (fun r => Φ (z, r)) (lPhaseField S T x0 s (Φ (z, s))) s ∧
            T - s ^ 2 ∈ Ico a c ∧ (Φ (z, s)).1 ∈ interior (extChartAt I x0).target := by
  obtain ⟨ε, hε, W, hW, hp0, -, Ψ, hΨ0, hΨsm, hΨd⟩ :=
    exists_lPhaseFlow_of_start S hac hmetric hs0 hstart x0 z0 hz0
  let U : Set (E × E) := (fun z => (s0, z)) ⁻¹' W
  have hlift : ContDiff ℝ ∞ (fun q : (E × E) × ℝ => (((s0, q.1) : ℝ × (E × E)), q.2)) :=
    (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
  refine ⟨ε, hε, U, hW.preimage (continuous_const.prodMk continuous_id), hp0,
    fun q => Ψ ((s0, q.1), q.2), fun z hz => hΨ0 (s0, z) hz, ?_,
    fun z hz s hs => hΨd (s0, z) hz s hs⟩
  exact hΨsm.comp hlift.contDiffOn (fun q hq => ⟨hq.1, hq.2⟩)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem isLRegularizedCurveOn_transfer {S₁ : SolutionOn (I := I) (M := M) D₁}
    {S₂ : SolutionOn (I := I) (M := M) D₂} {T : ℝ} {alpha : ℝ → M} {J : Set ℝ} {x : M}
    {Z : TangentSpace I x} (h : IsLRegularizedCurveOn S₁ T alpha J x Z)
    (hreg : ∀ s ∈ J, T - s ^ 2 ∈ D₂.regular)
    (hmetric : ∀ s ∈ J, S₁.base.metric (T - s ^ 2) = S₂.base.metric (T - s ^ 2)) :
    IsLRegularizedCurveOn S₂ T alpha J x Z := by
  refine ⟨h.1, h.2.1, fun s hs => ?_⟩
  obtain ⟨-, hdiff, hrep, hacc⟩ := h.2.2 s hs
  have hscalar : S₁.base.scalar (T - s ^ 2) = S₂.base.scalar (T - s ^ 2) := by
    unfold SolutionFamily.scalar
    rw [hmetric s hs]
  have hA : lRegularizedAccel S₁ T s = lRegularizedAccel S₂ T s := by
    funext y A
    simp only [lRegularizedAccel, SolutionOn.scalar, hmetric s hs, hscalar]
  refine ⟨hreg s hs, hdiff, hrep, ?_⟩
  rw [← hmetric s hs, ← hA]
  exact hacc

theorem lRegularizedDomain_subset_of_metric_eq {S₁ : SolutionOn (I := I) (M := M) D₁}
    {S₂ : SolutionOn (I := I) (M := M) D₂} {T : ℝ} (hreg : D₁.regular ⊆ D₂.regular)
    (hmetric : ∀ t ∈ D₁.regular, S₁.base.metric t = S₂.base.metric t)
    (x : M) (Z : TangentSpace I x) :
    lRegularizedDomain S₁ T x Z ⊆ lRegularizedDomain S₂ T x Z := by
  rintro s ⟨alpha, J, hJ, hJc, h0, hs, halpha⟩
  exact ⟨alpha, J, hJ, hJc, h0, hs, isLRegularizedCurveOn_transfer halpha
    (fun r hr => hreg (halpha.2.2 r hr).1)
    (fun r hr => hmetric _ (halpha.2.2 r hr).1)⟩

theorem lRegularizedCurve_eqOn_of_metric_eq {S₁ : SolutionOn (I := I) (M := M) D₁}
    {S₂ : SolutionOn (I := I) (M := M) D₂} (hS₁ : IsSolutionOn S₁) {T : ℝ}
    (hreg : D₁.regular ⊆ D₂.regular)
    (hmetric : ∀ t ∈ D₁.regular, S₁.base.metric t = S₂.base.metric t)
    (x : M) (Z : TangentSpace I x) :
    EqOn (lRegularizedCurve S₁ T x Z) (lRegularizedCurve S₂ T x Z)
      (lRegularizedDomain S₁ T x Z) := by
  intro s hs
  have hs₂ : s ∈ lRegularizedDomain S₂ T x Z :=
    lRegularizedDomain_subset_of_metric_eq hreg hmetric x Z hs
  obtain ⟨J₁, hJ₁, hJ₁c, h0J₁, hsJ₁, halpha⟩ := lRegularizedChosen_spec S₁ T x Z hs
  obtain ⟨J₂, hJ₂, hJ₂c, h0J₂, hsJ₂, hbeta⟩ := lRegularizedChosen_spec S₂ T x Z hs₂
  have hKc : IsPreconnected (J₁ ∩ J₂) := by
    rw [isPreconnected_iff_ordConnected] at hJ₁c hJ₂c ⊢
    exact hJ₁c.inter hJ₂c
  have hbeta₁ : IsLRegularizedCurveOn S₁ T (lRegularizedChosen S₂ T x Z hs₂) (J₁ ∩ J₂) x Z :=
    isLRegularizedCurveOn_transfer
      ⟨hbeta.1, hbeta.2.1, fun r hr => hbeta.2.2 r hr.2⟩
      (fun r hr => (halpha.2.2 r hr.1).1)
      (fun r hr => (hmetric _ (halpha.2.2 r hr.1).1).symm)
  rw [lRegularizedCurve_of_mem hs, lRegularizedCurve_of_mem hs₂]
  exact lRegularizedCurve_eqOn_of_initial_data S₁ hS₁ T hJ₁ hJ₁c h0J₁ (hJ₁.inter hJ₂) hKc
    ⟨h0J₁, h0J₂⟩ halpha hbeta₁ ⟨hsJ₁, hsJ₁, hsJ₂⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Geodesic/ClosedStartPhase.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Geodesic/ClosedStartCurve.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Set Filter
open scoped Manifold ContDiff Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem isLRegularizedGeodesicOn_lPhaseCurve (S : SolutionOn (I := I) (M := M) D)
    (T : ℝ) (x0 : M) {z : ℝ → E × E} {K : Set ℝ} (hK : IsOpen K)
    (hz : ∀ s ∈ K, HasDerivAt z (lPhaseField S T x0 s (z s)) s ∧ T - s ^ 2 ∈ D.regular ∧
      (z s).1 ∈ interior (extChartAt I x0).target) :
    IsLRegularizedGeodesicOn S T (lPhaseCurve (I := I) x0 z) K := by
  have hq : ∀ s ∈ K, HasDerivAt (fun r : ℝ => (z r).1) (z s).2 s := fun s hs => by
    simpa [lPhaseField, Function.comp_def] using
      hasFDerivAt_fst.comp_hasDerivAt s (hz s hs).1
  have hvel : EqOn (fun s => lVelocity (I := I) (lPhaseCurve (I := I) x0 z) s)
      (lPhaseVelocity (I := I) x0 z) K := fun s hs =>
    lPhase_velocity (I := I) x0 z s (hq s hs) (hz s hs).2.2
  intro s hs
  obtain ⟨hzs, hreg, hint⟩ := hz s hs
  have hv : HasDerivAt (fun r : ℝ => (z r).2) (lPhaseField S T x0 s (z s)).2 s := by
    simpa [Function.comp_def] using hasFDerivAt_snd.comp_hasDerivAt s hzs
  have hfield : (fun r => lVelocity (I := I) (lPhaseCurve (I := I) x0 z) r) =ᶠ[𝓝 s]
      lPhaseVelocity (I := I) x0 z := hvel.eventuallyEq_of_mem (hK.mem_nhds hs)
  refine ⟨hreg, lPhaseCurve_mdiff (I := I) x0 z s (hq s hs).differentiableAt hint, ?_, ?_⟩
  · exact (lPhaseVelocity_diff (I := I) x0 z s (hq s hs).differentiableAt
      hv.differentiableAt hint).congr_of_eventuallyEq
      (chartRepAt_eventuallyEq_of_eventuallyEq (I := I) (lPhaseCurve (I := I) x0 z) hfield)
  · calc
      covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) (lPhaseCurve (I := I) x0 z)
          (fun r => lVelocity (I := I) (lPhaseCurve (I := I) x0 z) r) s =
        covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) (lPhaseCurve (I := I) x0 z)
          (lPhaseVelocity (I := I) x0 z) s :=
        covDerivAlong_congr_of_eventuallyEq (I := I) _ _ hfield
      _ = lRegularizedAccel S T s (lPhaseCurve (I := I) x0 z s)
          (lPhaseVelocity (I := I) x0 z s) := lPhase_accel S T x0 z s hzs hint
      _ = _ := by rw [hfield.eq_of_nhds]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem contDiffAt_chartSeed {α : E × ℝ → M} {Z0 : E} {s0 : ℝ} (x0 : M)
    (hsrc : α (Z0, s0) ∈ (chartAt H x0).source)
    (hα : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) I ∞ α (Z0, s0)) :
    ContDiffAt ℝ ∞ (fun Z : E => (extChartAt I x0 (α (Z, s0)),
      fderiv ℝ (fun s : ℝ => extChartAt I x0 (α (Z, s))) s0 (1 : ℝ))) Z0 := by
  let F : E × ℝ → E := fun p => extChartAt I x0 (α p)
  have hF : ContDiffAt ℝ ∞ F (Z0, s0) := by
    have h := (contMDiffAt_extChartAt' (I := I) hsrc).comp (Z0, s0) hα
    rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact h
  have hincl : ContDiffAt ℝ ∞ (fun Z : E => (Z, s0)) Z0 :=
    contDiffAt_id.prodMk contDiffAt_const
  have hpos : ContDiffAt ℝ ∞ (fun Z : E => F (Z, s0)) Z0 := by
    simpa only [Function.comp_def] using hF.comp Z0 hincl
  exact hpos.prodMk ((hF.fderiv contDiffAt_const (by simp)).clm_apply contDiffAt_const)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem continuousAt_lVelocity_lift {c : ℝ → M} {s0 : ℝ}
    (hc : ∀ᶠ s in 𝓝 s0, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ c s) :
    ContinuousAt (fun s => (TotalSpace.mk' E (c s) (lVelocity (I := I) c s) :
      TangentBundle I M)) s0 := by
  have hc0 := hc.self_of_nhds
  have hsrc : ∀ᶠ s in 𝓝 s0, c s ∈ (chartAt H (c s0)).source :=
    hc0.continuousAt.preimage_mem_nhds
      ((chartAt H (c s0)).open_source.mem_nhds (mem_chart_source H (c s0)))
  let F : ℝ → E := fun s => extChartAt I (c s0) (c s)
  have hF : ContDiffAt ℝ ∞ F s0 :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_extChartAt' (I := I) (mem_chart_source H (c s0))).comp s0 hc0)
  have hdF : DifferentiableAt ℝ (fun s => fderiv ℝ F s (1 : ℝ)) s0 :=
    ((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt
      (by simp)
  have hV : DifferentiableAt ℝ
      (chartRepAt (I := I) c (fun s => lVelocity (I := I) c s) s0) s0 := by
    refine hdF.congr_of_eventuallyEq ?_
    filter_upwards [hsrc, hc] with s hs hcs
    exact (lPhaseSeed_velocity (I := I) (c s0) (hcs.mdifferentiableAt (by simp)) hs).symm
  exact continuousWithinAt_univ _ _ |>.mp
    (sectionAlongCurve_continuousWithinAt_totalSpace (I := I) c _ (mem_univ s0)
      hc0.continuousAt.continuousWithinAt hV)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_lRegularizedFamily_of_start (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) {a c : ℝ} (hac : a < c)
    (hmetric : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (⟨q.2, (S.base.metric q.1).inner q.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Ico a c ×ˢ (univ : Set M)))
    {T v : ℝ} (hv : 0 < v) (hstart : T - v ^ 2 = a) (x : M) {Z0 : TangentSpace I x}
    (hdom : Ico 0 v ⊆ lRegularizedDomain S T x Z0) {ξ : TangentBundle I M}
    (hlim : Tendsto (fun s => (TotalSpace.mk' E (lRegularizedCurve S T x Z0 s)
      (lVelocity (I := I) (lRegularizedCurve S T x Z0) s) : TangentBundle I M))
      (𝓝[<] v) (𝓝 ξ)) :
    ∃ V : Set E, IsOpen V ∧ Z0 ∈ V ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ β : E × ℝ → M,
      ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) I ∞ β (V ×ˢ Ioo (v - δ) (v + δ)) ∧
      ∀ Z ∈ V, Ico 0 v ⊆ lRegularizedDomain S T x Z ∧
        EqOn (fun s => β (Z, s)) (lRegularizedCurve S T x Z) (Ioo (v - δ) v) := by
  classical
  let γ : ℝ → M := lRegularizedCurve S T x Z0
  let x0 : M := ξ.proj
  let e := trivializationAt E (TangentSpace I) x0
  let z0 : E × E := (extChartAt I x0 x0, (e ξ).2)
  have hξ : ξ ∈ e.source := by
    rw [e.mem_source]
    exact FiberBundle.mem_baseSet_trivializationAt' x0
  have hz0 : z0.1 ∈ interior (extChartAt I x0).target := by
    rw [(isOpen_extChartAt_target (I := I) x0).interior_eq]
    exact mem_extChartAt_target (I := I) x0
  let st : ℝ → E × E := fun s =>
    (extChartAt I x0 (γ s), trivToE (I := I) x0 (γ s) (lVelocity (I := I) γ s))
  have hlim' := (e.tendsto_nhds_iff hξ).mp hlim
  have hproj : Tendsto γ (𝓝[<] v) (𝓝 x0) := hlim'.1
  have hbase : ∀ᶠ s in 𝓝[<] v, γ s ∈ (chartAt H x0).source :=
    hproj.eventually ((chartAt H x0).open_source.mem_nhds (mem_chart_source H x0))
  have hst : Tendsto st (𝓝[<] v) (𝓝 z0) := by
    refine ((continuousAt_extChartAt (I := I) x0).tendsto.comp hproj).prodMk_nhds ?_
    refine hlim'.2.congr' ?_
    filter_upwards [hbase] with s hs
    have hsb : γ s ∈ e.baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hs
    exact (e.continuousLinearMapAt_apply_of_mem (R := ℝ) hsb _).symm
  obtain ⟨ε, hε, W, hWo, hvW, -, Ψ, hΨ0, hΨsm, hΨd⟩ :=
    exists_lPhaseFlow_of_start S hac hmetric hv hstart x0 z0 hz0
  have hlt : max (v - ε / 2) (v / 2) < v := max_lt (by linarith) (by linarith)
  have hpair : Tendsto (fun s => (s, st s)) (𝓝[<] v) (𝓝 (v, z0)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk_nhds hst
  obtain ⟨s₁, hW1, hsrc1, hs₁⟩ := ((hpair.eventually (hWo.mem_nhds hvW)).and
    (hbase.and (Ioo_mem_nhdsLT hlt))).exists
  have hmax1 := le_max_left (v - ε / 2) (v / 2)
  have hmax2 := le_max_right (v - ε / 2) (v / 2)
  have hs₁pos : 0 < s₁ := by linarith [hs₁.1]
  have hs₁v : s₁ < v := hs₁.2
  have hregs : ∀ s, 0 ≤ s → s < v → T - s ^ 2 ∈ D.regular := fun s h0 h1 =>
    lRegularizedDomain_regularity S T x Z0 (hdom ⟨h0, h1⟩)
  obtain ⟨J, hJo, hJc, h0J, hs₁J, hch⟩ :=
    lRegularizedChosen_spec S T x Z0 (hdom ⟨hs₁pos.le, hs₁v⟩)
  obtain ⟨V, hVo, hZ0V, K, hKo, hKc, h0K, hs₁K, α, hα, hcurves⟩ :=
    lRegularizedFamily_extend S hS T hJo hJc h0J hs₁J hch
  have hγα : EqOn γ (fun s => α (Z0, s)) K :=
    lRegularizedCurve_eqOn S hS T hKo hKc h0K (hcurves Z0 hZ0V)
  have hαs₁ : α (Z0, s₁) = γ s₁ := (hγα hs₁K).symm
  have hsrcα : α (Z0, s₁) ∈ (chartAt H x0).source := hαs₁ ▸ hsrc1
  let sd : E → E × E := fun Z => (extChartAt I x0 (α (Z, s₁)),
    fderiv ℝ (fun s : ℝ => extChartAt I x0 (α (Z, s))) s₁ (1 : ℝ))
  have hseed0 : sd Z0 = st s₁ := by
    have hgerm : (fun s => α (Z0, s)) =ᶠ[𝓝 s₁] γ :=
      hγα.symm.eventuallyEq_of_mem (hKo.mem_nhds hs₁K)
    have hvel : lVelocity (I := I) (fun s => α (Z0, s)) s₁ = lVelocity (I := I) γ s₁ := by
      simp only [lVelocity]
      rw [hgerm.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := I)]
      rfl
    have h := lPhaseSeed_velocity (I := I) x0 ((hcurves Z0 hZ0V).2.2 s₁ hs₁K).2.1 hsrcα
    simp only [sd, st, h, hvel]
    rw [hαs₁]
  let U : Set (E × E) := {z | (s₁, z) ∈ W}
  have hUo : IsOpen U := hWo.preimage (continuous_const.prodMk continuous_id)
  have hseedU : sd Z0 ∈ U := by
    change (s₁, sd Z0) ∈ W
    rw [hseed0]
    exact hW1
  let L : Set ℝ := Ioo (s₁ - (v - s₁)) (s₁ + (v - s₁))
  have hwin : ∀ s ∈ L, s ∈ Ioc (v - ε) v ∧ 0 < s ∧ s < v := fun s hs =>
    ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by linarith [hs.1], by linarith [hs.2]⟩
  have hs₁L : s₁ ∈ L := ⟨by linarith, by linarith⟩
  let Φ : (E × E) × ℝ → E × E := fun q => Ψ ((s₁, q.1), q.2)
  have hlift : ContDiff ℝ ∞ (fun q : (E × E) × ℝ => (((s₁, q.1) : ℝ × (E × E)), q.2)) :=
    (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
  have hΦsm : ContDiffOn ℝ ∞ Φ (U ×ˢ L) :=
    hΨsm.comp hlift.contDiffOn fun q hq =>
      ⟨hq.1, ⟨(hwin q.2 hq.2).1.1, by linarith [(hwin q.2 hq.2).1.2]⟩⟩
  obtain ⟨W₁, hW₁o, hZ0W₁, hW₁V, β₁, -, hβ₁⟩ :=
    lRegularizedFamily_step_of S hS T x x0 hVo hZ0V hKo hKc h0K hs₁K hα hcurves hsrcα
      (v - s₁) (by linarith) hUo hseedU Φ (fun z hz => hΨ0 (s₁, z) hz) hΦsm
      (fun z hz s hs => (hΨd (s₁, z) hz s (hwin s hs).1).1)
      (fun q hq => ⟨hregs q.2 (hwin q.2 hq.2).2.1.le (hwin q.2 hq.2).2.2,
        (hΨd (s₁, q.1) hq.1 q.2 (hwin q.2 hq.2).1).2.2⟩)
  let Kf : Set ℝ := K ∪ L
  have hKfo : IsOpen Kf := hKo.union isOpen_Ioo
  have hKfc : IsPreconnected Kf := hKc.union s₁ hs₁K hs₁L isPreconnected_Ioo
  have h0Kf : (0 : ℝ) ∈ Kf := Or.inl h0K
  have hs₁Kf : s₁ ∈ Kf := Or.inl hs₁K
  have hαAt : ∀ Z ∈ V, ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) I ∞ α (Z, s₁) := fun Z hZ =>
    (hα (Z, s₁) ⟨hZ, hs₁K⟩).contMDiffAt ((hVo.prod hKo).mem_nhds ⟨hZ, hs₁K⟩)
  have hposC : ContinuousOn (fun Z : E => α (Z, s₁)) V := fun Z hZ =>
    ((hαAt Z hZ).comp Z (contMDiffAt_id.prodMk contMDiffAt_const)).continuousAt
      |>.continuousWithinAt
  let V₀ : Set E := V ∩ (fun Z : E => α (Z, s₁)) ⁻¹' (chartAt H x0).source
  have hV₀o : IsOpen V₀ := hposC.isOpen_inter_preimage hVo (chartAt H x0).open_source
  have hsd : ContDiffOn ℝ ∞ sd V₀ := fun Z hZ =>
    (contDiffAt_chartSeed x0 hZ.2 (hαAt Z hZ.1)).contDiffWithinAt
  let V₁ : Set E := (V₀ ∩ sd ⁻¹' U) ∩ W₁
  have hV₁o : IsOpen V₁ := (hsd.continuousOn.isOpen_inter_preimage hV₀o hUo).inter hW₁o
  have hZ0V₁ : Z0 ∈ V₁ := ⟨⟨⟨hZ0V, hsrcα⟩, hseedU⟩, hZ0W₁⟩
  let ph : E × ℝ → E × E := fun p => Ψ ((s₁, sd p.1), p.2)
  have hph : ContDiffOn ℝ ∞ ph (V₁ ×ˢ Ioo (v - ε) (v + ε)) := by
    have hin : ContDiffOn ℝ ∞ (fun p : E × ℝ => (((s₁, sd p.1) : ℝ × (E × E)), p.2))
        (V₁ ×ˢ Ioo (v - ε) (v + ε)) :=
      ((contDiffOn_const.prodMk (hsd.comp (s := V₁ ×ˢ Ioo (v - ε) (v + ε)) contDiffOn_fst fun p hp => hp.1.1.1)).prodMk
        contDiffOn_snd)
    exact hΨsm.comp hin fun p hp => ⟨hp.1.1.2, hp.2⟩
  let η : E × ℝ → M := fun p => (extChartAt I x0).symm (ph p).1
  have hint0 : (ph (Z0, v)).1 ∈ interior (extChartAt I x0).target :=
    (hΨd (s₁, sd Z0) hseedU v ⟨by linarith, le_rfl⟩).2.2
  have hphC : ContinuousAt ph (Z0, v) := hph.continuousOn.continuousAt
    ((hV₁o.prod isOpen_Ioo).mem_nhds ⟨hZ0V₁, ⟨by linarith, by linarith⟩⟩)
  have hN : {p : E × ℝ | (ph p).1 ∈ interior (extChartAt I x0).target} ∩
      (V₁ ×ˢ Ioo (v - ε) (v + ε)) ∈ 𝓝 (Z0, v) :=
    inter_mem ((continuousAt_fst.comp hphC).preimage_mem_nhds
      (isOpen_interior.mem_nhds hint0))
      ((hV₁o.prod isOpen_Ioo).mem_nhds ⟨hZ0V₁, ⟨by linarith, by linarith⟩⟩)
  obtain ⟨u, hu, t, ht, hut⟩ := mem_nhds_prod_iff.mp hN
  obtain ⟨V₂, hV₂u, hV₂o, hZ0V₂⟩ := mem_nhds_iff.mp hu
  obtain ⟨δ', hδ', hball⟩ := Metric.mem_nhds_iff.mp ht
  let δ : ℝ := min δ' (v - s₁)
  have hδ : 0 < δ := lt_min hδ' (by linarith)
  have hδs₁ : δ ≤ v - s₁ := min_le_right _ _
  have hbox : ∀ p ∈ V₂ ×ˢ Ioo (v - δ) (v + δ),
      (ph p).1 ∈ interior (extChartAt I x0).target ∧ p ∈ V₁ ×ˢ Ioo (v - ε) (v + ε) := by
    rintro ⟨Z, s⟩ ⟨hZ, hs⟩
    refine hut ⟨hV₂u hZ, hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have := min_le_left δ' (v - s₁)
    constructor <;> linarith [hs.1, hs.2]
  refine ⟨V₂, hV₂o, hZ0V₂, δ, hδ, η, ?_, ?_⟩
  · have hphMD : ContMDiffOn 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E) ∞ (fun p => (ph p).1)
        (V₂ ×ˢ Ioo (v - δ) (v + δ)) :=
      (hph.mono fun p hp => (hbox p hp).2).fst.contMDiffOn
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hphMD
    refine (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x0).comp hphMD ?_
    intro p hp
    exact (interior_subset (hbox p hp).1 : (ph p).1 ∈ (extChartAt I x0).target)
  intro Z hZ
  have hZ₁ : Z ∈ V₁ := (hbox (Z, v) ⟨hZ, ⟨by linarith, by linarith⟩⟩).2.1
  have hcurveZ := hβ₁ Z hZ₁.2
  refine ⟨fun s hs => ⟨fun r => β₁ (Z, r), Kf, hKfo, hKfc, h0Kf, ?_, hcurveZ⟩, ?_⟩
  · by_cases h : s ≤ s₁
    · exact Or.inl ((isPreconnected_iff_ordConnected.mp hKc).out h0K hs₁K ⟨hs.1, h⟩)
    · exact Or.inr ⟨by linarith [not_le.mp h], by linarith [hs.2]⟩
  let z : ℝ → E × E := fun s => ph (Z, s)
  have hsdU : sd Z ∈ U := hZ₁.1.2
  have hηreg : IsLRegularizedGeodesicOn S T (lPhaseCurve (I := I) x0 z) L :=
    isLRegularizedGeodesicOn_lPhaseCurve S T x0 isOpen_Ioo fun s hs =>
      ⟨(hΨd (s₁, sd Z) hsdU s (hwin s hs).1).1,
        hregs s (hwin s hs).2.1.le (hwin s hs).2.2,
        (hΨd (s₁, sd Z) hsdU s (hwin s hs).1).2.2⟩
  have hsrcZ : α (Z, s₁) ∈ (chartAt H x0).source := hZ₁.1.1.2
  have hzs₁ : z s₁ = sd Z := hΨ0 (s₁, sd Z) hsdU
  have hηs₁ : lPhaseCurve (I := I) x0 z s₁ = α (Z, s₁) := by
    change (extChartAt I x0).symm (z s₁).1 = α (Z, s₁)
    rw [hzs₁]
    apply (extChartAt I x0).left_inv
    rw [extChartAt_source]
    exact hsrcZ
  have hαβ : EqOn (fun s => α (Z, s)) (fun s => β₁ (Z, s)) (K ∩ Kf) :=
    lRegularizedCurve_eqOn_of_initial_data S hS T hKo hKc h0K hKfo hKfc h0Kf
      (hcurves Z hZ₁.1.1.1) hcurveZ
  have hαβg : (fun s => α (Z, s)) =ᶠ[𝓝 s₁] fun s => β₁ (Z, s) :=
    hαβ.eventuallyEq_of_mem ((hKo.inter hKfo).mem_nhds ⟨hs₁K, hs₁Kf⟩)
  have hvelαβ : lVelocity (I := I) (fun s => β₁ (Z, s)) s₁ =
      lVelocity (I := I) (fun s => α (Z, s)) s₁ := by
    simp only [lVelocity]
    rw [hαβg.symm.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := I)]
    rfl
  have hvelη : lVelocity (I := I) (lPhaseCurve (I := I) x0 z) s₁ =
      lVelocity (I := I) (fun s => α (Z, s)) s₁ := by
    have hq : HasDerivAt (fun r : ℝ => (z r).1) (z s₁).2 s₁ := by
      simpa [lPhaseField, Function.comp_def] using hasFDerivAt_fst.comp_hasDerivAt s₁
        (hΨd (s₁, sd Z) hsdU s₁ (hwin s₁ hs₁L).1).1
    rw [lPhase_velocity (I := I) x0 z s₁ hq (hΨd (s₁, sd Z) hsdU s₁ (hwin s₁ hs₁L).1).2.2]
    have hbaseZ : α (Z, s₁) ∈ (trivializationAt E (TangentSpace I) x0).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hsrcZ
    have hseedZ : (sd Z).2 = trivToE (I := I) x0 (α (Z, s₁))
        (lVelocity (I := I) (fun s => α (Z, s)) s₁) :=
      lPhaseSeed_velocity (I := I) x0 ((hcurves Z hZ₁.1.1.1).2.2 s₁ hs₁K).2.1 hsrcZ
    change trivFromE (I := I) x0 (lPhaseCurve (I := I) x0 z s₁) (z s₁).2 = _
    rw [hηs₁, hzs₁, hseedZ]
    exact trivFromE_trivToE (I := I) x0 hbaseZ _
  have hβη : EqOn (fun s => β₁ (Z, s)) (lPhaseCurve (I := I) x0 z) (Kf ∩ L) :=
    lRegularizedSolution_eqOn S hS T hKfo hKfc hs₁Kf isOpen_Ioo isPreconnected_Ioo hs₁L
      hcurveZ.2.2 hηreg (by rw [hηs₁]; exact (hαβ ⟨hs₁K, hs₁Kf⟩).symm)
      (by rw [hvelαβ, hvelη])
  intro s hs
  have hsL : s ∈ L := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsKf : s ∈ Kf := Or.inr hsL
  calc η (Z, s) = β₁ (Z, s) := (hβη ⟨hsKf, hsL⟩).symm
    _ = lRegularizedCurve S T x Z s :=
      (lRegularizedCurve_eqOn S hS T hKfo hKfc h0Kf hcurveZ hsKf).symm

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
theorem tendsto_lVelocity_lift_of_family {c : ℝ → M} {β : ℝ → M} {v δ : ℝ} (hδ : 0 < δ)
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ β (Ioo (v - δ) (v + δ)))
    (heq : EqOn β c (Ioo (v - δ) v)) :
    Tendsto (fun s => (TotalSpace.mk' E (c s) (lVelocity (I := I) c s) : TangentBundle I M))
      (𝓝[<] v) (𝓝 (TotalSpace.mk' E (β v) (lVelocity (I := I) β v))) := by
  have hvI : v ∈ Ioo (v - δ) (v + δ) := ⟨by linarith, by linarith⟩
  have hcont := continuousAt_lVelocity_lift (I := I) (c := β) (s0 := v)
    (by
      filter_upwards [isOpen_Ioo.mem_nhds hvI] with s hs
      exact (hβ s hs).contMDiffAt (isOpen_Ioo.mem_nhds hs))
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show v - δ < v by linarith)] with s hs
  have hgerm : β =ᶠ[𝓝 s] c := heq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs)
  have hvel : lVelocity (I := I) β s = lVelocity (I := I) c s := by
    simp only [lVelocity]
    rw [hgerm.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := I)]
    rfl
  change TotalSpace.mk' E (β s) (lVelocity (I := I) β s) =
    TotalSpace.mk' E (c s) (lVelocity (I := I) c s)
  rw [hvel, heq hs]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem isOpen_setOf_tendsto_lRegularizedCurve_of_start (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) {a c : ℝ} (hac : a < c)
    (hmetric : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (⟨q.2, (S.base.metric q.1).inner q.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Ico a c ×ˢ (univ : Set M)))
    {T v : ℝ} (hv : 0 < v) (hstart : T - v ^ 2 = a) (x : M) :
    IsOpen {Z : E | Ico 0 v ⊆ lRegularizedDomain S T x Z ∧ ∃ ξ : TangentBundle I M,
      Tendsto (fun s => (TotalSpace.mk' E (lRegularizedCurve S T x Z s)
        (lVelocity (I := I) (lRegularizedCurve S T x Z) s) : TangentBundle I M))
        (𝓝[<] v) (𝓝 ξ)} := by
  rw [isOpen_iff_mem_nhds]
  rintro Z0 ⟨hdom, ξ, hlim⟩
  obtain ⟨V, hVo, hZ0V, δ, hδ, β, hβ, hfam⟩ :=
    exists_lRegularizedFamily_of_start S hS hac hmetric hv hstart x hdom hlim
  refine mem_of_superset (hVo.mem_nhds hZ0V) fun Z hZ => ⟨(hfam Z hZ).1, _,
    tendsto_lVelocity_lift_of_family hδ ?_ (hfam Z hZ).2⟩
  have hsec : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞ (fun s : ℝ => (Z, s)) :=
    contMDiff_const.prodMk contMDiff_id
  exact hβ.comp hsec.contMDiffOn fun s hs => ⟨hZ, hs⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Geodesic/ClosedStartCurve.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Geodesic/WindowSolutionMap.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Set Filter
open scoped Manifold ContDiff Topology

open DifferentialGeometry.Analysis.ODE.Flow (exists_flow_on)
open DifferentialGeometry.Geometry.Curvature (RealTimeInterval)
open DifferentialGeometry.Geometry.Connection (trivToE trivFromE trivToE_trivFromE
  trivFromE_trivToE)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

private theorem hasDerivAt_lPhase_fst (S : SolutionOn (I := I) (M := M) D) (T : ℝ) (x0 : M)
    {z : ℝ → E × E} {s : ℝ} (h : HasDerivAt z (lPhaseField S T x0 s (z s)) s) :
    HasDerivAt (fun r => (z r).1) (z s).2 s := by
  simpa [lPhaseField, Function.comp_def] using hasFDerivAt_fst.comp_hasDerivAt s h

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem differentiableAt_extChartAt_transition {x0 x1 : M} {y : E}
    (hy : y ∈ (extChartAt I x0).target)
    (hsrc : (extChartAt I x0).symm y ∈ (extChartAt I x1).source) :
    DifferentiableAt ℝ (extChartAt I x1 ∘ (extChartAt I x0).symm) y := by
  have h := contDiffWithinAt_ext_coord_change (I := I) (n := ∞) x1 x0 (y := y) ⟨hy, hsrc⟩
  rw [I.range_eq_univ, contDiffWithinAt_univ] at h
  exact h.differentiableAt (by simp)
omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem eqOn_of_lPhaseCurve_eqOn (x0 : M) {z z' : ℝ → E × E} {U : Set ℝ}
    (hU : IsOpen U)
    (hz : ∀ s ∈ U, HasDerivAt (fun r => (z r).1) (z s).2 s ∧
      (z s).1 ∈ interior (extChartAt I x0).target)
    (hz' : ∀ s ∈ U, HasDerivAt (fun r => (z' r).1) (z' s).2 s ∧
      (z' s).1 ∈ interior (extChartAt I x0).target)
    (h : EqOn (lPhaseCurve (I := I) x0 z) (lPhaseCurve (I := I) x0 z') U) :
    EqOn z z' U := by
  have h1 : EqOn (fun r => (z r).1) (fun r => (z' r).1) U := by
    intro s hs
    have e := congrArg (extChartAt I x0) (h hs)
    simp only [lPhaseCurve] at e
    rwa [(extChartAt I x0).right_inv (interior_subset (hz s hs).2),
      (extChartAt I x0).right_inv (interior_subset (hz' s hs).2)] at e
  intro s hs
  have hd' := (hz' s hs).1.congr_of_eventuallyEq (h1.eventuallyEq_of_mem (hU.mem_nhds hs))
  exact Prod.ext (h1 hs) ((hz s hs).1.unique hd')

theorem exists_lPhaseFlow_of_regular (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : ℝ) (x0 : M) {s0 : ℝ} (z0 : E × E)
    (hT : T - s0 ^ 2 ∈ D.regular) (hz0 : z0.1 ∈ interior (extChartAt I x0).target) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ W : Set (ℝ × (E × E)), IsOpen W ∧ (s0, z0) ∈ W ∧
      W ⊆ Ioo (s0 - ε) (s0 + ε) ×ˢ univ ∧
      ∃ Ψ : (ℝ × (E × E)) × ℝ → E × E,
        (∀ p ∈ W, Ψ (p, p.1) = p.2) ∧
        ContDiffOn ℝ ∞ Ψ (W ×ˢ Ioo (s0 - ε) (s0 + ε)) ∧
        ∀ p ∈ W, ∀ s ∈ Ioo (s0 - ε) (s0 + ε),
          HasDerivAt (fun r => Ψ (p, r)) (lPhaseField S T x0 s (Ψ (p, s))) s ∧
            T - s ^ 2 ∈ D.regular ∧ (Ψ (p, s)).1 ∈ interior (extChartAt I x0).target := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let Ω : Set (ℝ × (E × E)) :=
    {p | T - p.1 ^ 2 ∈ D.regular ∧ p.2.1 ∈ interior (extChartAt I x0).target}
  have hΩ : IsOpen Ω :=
    (D.regular_isOpen.preimage (continuous_const.sub (continuous_fst.pow 2))).inter
      (isOpen_interior.preimage continuous_snd.fst)
  let vf : ℝ × (E × E) → ℝ × (E × E) := fun p => ((1 : ℝ), lPhaseField S T x0 p.1 p.2)
  have hvf : ContDiffOn ℝ ∞ vf Ω := by
    intro p hp
    change ContDiffWithinAt ℝ ∞
      (fun q : ℝ × (E × E) => ((1 : ℝ), Function.uncurry (lPhaseField S T x0) q)) Ω p
    exact (contDiffAt_const.prodMk (lPhaseField_smoothAt S hS T x0 hp.1 hp.2)).contDiffWithinAt
  let p0 : ℝ × (E × E) := (s0, z0)
  have hp0 : p0 ∈ Ω := ⟨hT, hz0⟩
  obtain ⟨ε₀, hε₀, hlocal⟩ :=
    exists_flow_on hΩ hvf isCompact_singleton (singleton_subset_iff.mpr hp0)
  obtain ⟨W₀, hW₀, hp0W₀, Ψ₀, hΨ₀0, hΨ₀sm, hΨ₀d, hΨ₀m⟩ := hlocal p0 (mem_singleton p0)
  have htime : ∀ q ∈ W₀, ∀ r ∈ Ioo (-ε₀) ε₀, (Ψ₀ (q, r)).1 = q.1 + r := by
    intro q hq
    have hzero : (0 : ℝ) ∈ Ioo (-ε₀) ε₀ := ⟨by linarith, hε₀⟩
    let phi : ℝ → ℝ := fun r => (Ψ₀ (q, r)).1 - q.1
    have hphi : ∀ r ∈ Ioo (-ε₀) ε₀, HasDerivAt phi 1 r := by
      intro r hr
      have hfst := hasFDerivAt_fst.comp_hasDerivAt r (hΨ₀d q hq r hr)
      simpa [phi, vf, Function.comp_def] using hfst.sub_const q.1
    have hphi0 : phi 0 = 0 := by
      simp only [phi, hΨ₀0 q hq, sub_self]
    intro r hr
    have h := DifferentialGeometry.Analysis.ODE.hasDerivAt_one_eq_self_on_Ioo
      phi hzero hphi hphi0 r hr
    simp only [phi] at h
    linarith
  let W : Set (ℝ × (E × E)) := W₀ ∩ Ioo (s0 - ε₀ / 2) (s0 + ε₀ / 2) ×ˢ univ
  have hrel : ∀ p ∈ W, ∀ s ∈ Ioo (s0 - ε₀ / 2) (s0 + ε₀ / 2), s - p.1 ∈ Ioo (-ε₀) ε₀ := by
    intro p hp s hs
    have h1 := hp.2.1
    constructor <;> linarith [h1.1, h1.2, hs.1, hs.2]
  refine ⟨ε₀ / 2, by positivity, W, hW₀.inter (isOpen_Ioo.prod isOpen_univ),
    ⟨hp0W₀, ⟨by linarith, by linarith⟩, mem_univ _⟩, inter_subset_right,
    fun q => (Ψ₀ (q.1, q.2 - q.1.1)).2, ?_, ?_, ?_⟩
  · intro p hp
    simp only [sub_self, hΨ₀0 p hp.1]
  · have hlift : ContDiff ℝ ∞ (fun q : (ℝ × (E × E)) × ℝ => (q.1, q.2 - q.1.1)) :=
      contDiff_fst.prodMk (contDiff_snd.sub contDiff_fst.fst)
    have hmaps : MapsTo (fun q : (ℝ × (E × E)) × ℝ => (q.1, q.2 - q.1.1))
        (W ×ˢ Ioo (s0 - ε₀ / 2) (s0 + ε₀ / 2)) (W₀ ×ˢ Ioo (-ε₀) ε₀) :=
      fun q hq => ⟨hq.1.1, hrel q.1 hq.1 q.2 hq.2⟩
    exact (hΨ₀sm.comp hlift.contDiffOn hmaps).snd
  · intro p hp s hs
    have hr := hrel p hp s hs
    have hts : (Ψ₀ (p, s - p.1)).1 = s := by
      rw [htime p hp.1 _ hr]
      ring
    obtain ⟨hm1, hm2⟩ : Ψ₀ (p, s - p.1) ∈ Ω := hΨ₀m ⟨hp.1, hr⟩
    rw [hts] at hm1
    refine ⟨?_, hm1, hm2⟩
    have hd := (hΨ₀d p hp.1 _ hr).comp_sub_const s p.1
    have hsnd := hasFDerivAt_snd.comp_hasDerivAt s hd
    have hval : (vf (Ψ₀ (p, s - p.1))).2 = lPhaseField S T x0 s (Ψ₀ (p, s - p.1)).2 := by
      change lPhaseField S T x0 (Ψ₀ (p, s - p.1)).1 _ = _
      rw [hts]
    simpa [Function.comp_def, hval] using hsnd

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem isLRegularizedGeodesicOn_lRegularizedCurve (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : ℝ) (x : M) (Z : TangentSpace I x) :
    IsLRegularizedGeodesicOn S T (lRegularizedCurve S T x Z) (lRegularizedDomain S T x Z) := by
  intro r hr
  obtain ⟨J, hJ, hJc, h0J, hrJ, hα⟩ := lRegularizedChosen_spec S T x Z hr
  have heq := lRegularizedCurve_eqOn S hS T hJ hJc h0J hα
  have hone : IsLRegularizedGeodesicOn S T (lRegularizedChosen S T x Z hr) {r} := by
    intro s hs
    rw [mem_singleton_iff.mp hs]
    exact hα.2.2 r hrJ
  refine hone.congr_of_eventuallyEq (fun s hs => ?_) r rfl
  rw [mem_singleton_iff.mp hs]
  exact heq.eventuallyEq_of_mem (hJ.mem_nhds hrJ)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem eqOn_lPhaseCurve_of_isLRegularizedGeodesicOn (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : ℝ) (x0 : M) {α : ℝ → M} {J K : Set ℝ}
    (hJ : IsOpen J) (hJc : IsPreconnected J) (hα : IsLRegularizedGeodesicOn S T α J)
    {z : ℝ → E × E} (hK : IsOpen K) (hKc : IsPreconnected K)
    (hz : ∀ s ∈ K, HasDerivAt z (lPhaseField S T x0 s (z s)) s ∧ T - s ^ 2 ∈ D.regular ∧
      (z s).1 ∈ interior (extChartAt I x0).target)
    {s₁ : ℝ} (hs₁J : s₁ ∈ J) (hs₁K : s₁ ∈ K) (hsrc : α s₁ ∈ (chartAt H x0).source)
    (hzs₁ : z s₁ = (extChartAt I x0 (α s₁),
      trivToE (I := I) x0 (α s₁) (lVelocity (I := I) α s₁))) :
    EqOn α (lPhaseCurve (I := I) x0 z) (J ∩ K) := by
  have hq := hasDerivAt_lPhase_fst S T x0 (hz s₁ hs₁K).1
  have hpos : α s₁ = lPhaseCurve (I := I) x0 z s₁ := by
    change α s₁ = (extChartAt I x0).symm (z s₁).1
    rw [hzs₁]
    refine ((extChartAt I x0).left_inv ?_).symm
    rw [extChartAt_source]
    exact hsrc
  have hbase : α s₁ ∈ (trivializationAt E (TangentSpace I) x0).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hsrc
  have hvel : lVelocity (I := I) α s₁ = lVelocity (I := I) (lPhaseCurve (I := I) x0 z) s₁ := by
    rw [lPhase_velocity (I := I) x0 z s₁ hq (hz s₁ hs₁K).2.2]
    change _ = trivFromE (I := I) x0 (lPhaseCurve (I := I) x0 z s₁) (z s₁).2
    rw [← hpos, hzs₁]
    exact (trivFromE_trivToE (I := I) x0 hbase _).symm
  exact lRegularizedSolution_eqOn S hS T hJ hJc hs₁J hK hKc hs₁K hα
    (isLRegularizedGeodesicOn_lPhaseCurve S T x0 hK hz) hpos hvel

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem eqOn_lRegularizedCurve_lPhaseCurve (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : ℝ) (x0 : M) {x : M} {Z : TangentSpace I x}
    {z : ℝ → E × E} {K : Set ℝ} (hK : IsOpen K) (hKc : IsPreconnected K)
    (hz : ∀ s ∈ K, HasDerivAt z (lPhaseField S T x0 s (z s)) s ∧ T - s ^ 2 ∈ D.regular ∧
      (z s).1 ∈ interior (extChartAt I x0).target)
    {s₁ : ℝ} (hs₁ : s₁ ∈ lRegularizedDomain S T x Z) (hs₁K : s₁ ∈ K)
    (hsrc : lRegularizedCurve S T x Z s₁ ∈ (chartAt H x0).source)
    (hzs₁ : z s₁ = (extChartAt I x0 (lRegularizedCurve S T x Z s₁),
      trivToE (I := I) x0 (lRegularizedCurve S T x Z s₁)
        (lVelocity (I := I) (lRegularizedCurve S T x Z) s₁))) :
    EqOn (lRegularizedCurve S T x Z) (lPhaseCurve (I := I) x0 z)
      (lRegularizedDomain S T x Z ∩ K) :=
  eqOn_lPhaseCurve_of_isLRegularizedGeodesicOn S hS T x0 (lRegularizedDomain_isOpen S T x Z)
    (lRegularizedDomain_preconn S T x Z) (isLRegularizedGeodesicOn_lRegularizedCurve S hS T x Z)
    hK hKc hz hs₁ hs₁K hsrc hzs₁

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem eqOn_lRegularizedCurve_lPhaseCurve_of_initial (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) {T : ℝ} (hT : T ∈ D.regular) (x0 : M) {x : M}
    {Z : TangentSpace I x} {z : ℝ → E × E} {K : Set ℝ} (hK : IsOpen K) (hKc : IsPreconnected K)
    (hz : ∀ s ∈ K, HasDerivAt z (lPhaseField S T x0 s (z s)) s ∧ T - s ^ 2 ∈ D.regular ∧
      (z s).1 ∈ interior (extChartAt I x0).target)
    (h0K : (0 : ℝ) ∈ K) (hsrc : x ∈ (chartAt H x0).source)
    (hz0 : z 0 = (extChartAt I x0 x, trivToE (I := I) x0 x ((2 : ℝ) • Z))) :
    EqOn (lRegularizedCurve S T x Z) (lPhaseCurve (I := I) x0 z)
      (lRegularizedDomain S T x Z ∩ K) := by
  refine eqOn_lRegularizedCurve_lPhaseCurve S hS T x0 hK hKc hz
    (zero_mem_lRegularizedDomain S hS T x Z hT) h0K (by rw [lRegularizedCurve_zero]; exact hsrc) ?_
  rw [hz0, lRegularizedCurve_velocity_zero S hS T x Z hT, lRegularizedCurve_zero]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem lPhaseState_eqOn (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : ℝ) (x0 : M) {z z' : ℝ → E × E} {K K' : Set ℝ} (hK : IsOpen K) (hKc : IsPreconnected K)
    (hz : ∀ s ∈ K, HasDerivAt z (lPhaseField S T x0 s (z s)) s ∧ T - s ^ 2 ∈ D.regular ∧
      (z s).1 ∈ interior (extChartAt I x0).target)
    (hK' : IsOpen K') (hKc' : IsPreconnected K')
    (hz' : ∀ s ∈ K', HasDerivAt z' (lPhaseField S T x0 s (z' s)) s ∧ T - s ^ 2 ∈ D.regular ∧
      (z' s).1 ∈ interior (extChartAt I x0).target)
    {s₁ : ℝ} (hs₁K : s₁ ∈ K) (hs₁K' : s₁ ∈ K') (h : z s₁ = z' s₁) :
    EqOn z z' (K ∩ K') := by
  have hq' := hasDerivAt_lPhase_fst S T x0 (hz' s₁ hs₁K').1
  have hint' := (hz' s₁ hs₁K').2.2
  have htgt := interior_subset hint'
  have hsrc : lPhaseCurve (I := I) x0 z' s₁ ∈ (chartAt H x0).source := by
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I x0).map_target htgt
  have hbase : lPhaseCurve (I := I) x0 z' s₁ ∈
      (trivializationAt E (TangentSpace I) x0).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hsrc
  have hzs₁ : z s₁ = (extChartAt I x0 (lPhaseCurve (I := I) x0 z' s₁),
      trivToE (I := I) x0 (lPhaseCurve (I := I) x0 z' s₁)
        (lVelocity (I := I) (lPhaseCurve (I := I) x0 z') s₁)) := by
    rw [h]
    refine Prod.ext ((extChartAt I x0).right_inv htgt).symm ?_
    rw [lPhase_velocity (I := I) x0 z' s₁ hq' hint']
    exact (trivToE_trivFromE (I := I) x0 hbase _).symm
  have hc := eqOn_lPhaseCurve_of_isLRegularizedGeodesicOn S hS T x0 hK' hKc'
    (isLRegularizedGeodesicOn_lPhaseCurve S T x0 hK' hz') hK hKc hz hs₁K' hs₁K hsrc hzs₁
  exact eqOn_of_lPhaseCurve_eqOn x0 (hK.inter hK')
    (fun s hs => ⟨hasDerivAt_lPhase_fst S T x0 (hz s hs.1).1, (hz s hs.1).2.2⟩)
    (fun s hs => ⟨hasDerivAt_lPhase_fst S T x0 (hz' s hs.2).1, (hz' s hs.2).2.2⟩)
    (fun s hs => (hc ⟨hs.2, hs.1⟩).symm)

theorem lPhaseFlow_comp_eqOn (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : ℝ) (x0 : M) {W₁ W₂ : Set (ℝ × (E × E))}
    {L₁ L₂ : Set ℝ} (hL₁ : IsOpen L₁) (hL₁c : IsPreconnected L₁) (hL₂ : IsOpen L₂)
    (hL₂c : IsPreconnected L₂) {Ψ₁ Ψ₂ : (ℝ × (E × E)) × ℝ → E × E}
    (hΨ₁d : ∀ p ∈ W₁, ∀ s ∈ L₁,
      HasDerivAt (fun r => Ψ₁ (p, r)) (lPhaseField S T x0 s (Ψ₁ (p, s))) s ∧
        T - s ^ 2 ∈ D.regular ∧ (Ψ₁ (p, s)).1 ∈ interior (extChartAt I x0).target)
    (hΨ₂0 : ∀ q ∈ W₂, Ψ₂ (q, q.1) = q.2)
    (hΨ₂d : ∀ q ∈ W₂, ∀ s ∈ L₂,
      HasDerivAt (fun r => Ψ₂ (q, r)) (lPhaseField S T x0 s (Ψ₂ (q, s))) s ∧
        T - s ^ 2 ∈ D.regular ∧ (Ψ₂ (q, s)).1 ∈ interior (extChartAt I x0).target)
    {p : ℝ × (E × E)} (hp : p ∈ W₁) {s₁ : ℝ} (hs₁ : s₁ ∈ L₁ ∩ L₂)
    (hq : (s₁, Ψ₁ (p, s₁)) ∈ W₂) :
    EqOn (fun s => Ψ₂ ((s₁, Ψ₁ (p, s₁)), s)) (fun s => Ψ₁ (p, s)) (L₁ ∩ L₂) := by
  have h := lPhaseState_eqOn S hS T x0 hL₂ hL₂c (hΨ₂d _ hq) hL₁ hL₁c (hΨ₁d p hp) hs₁.2 hs₁.1
    (hΨ₂0 _ hq)
  exact fun s hs => h ⟨hs.2, hs.1⟩

theorem exists_lPhaseFlow_union (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : ℝ) (x0 : M) {W₁ W₂ : Set (ℝ × (E × E))}
    (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) {L₁ L₂ : Set ℝ} (hL₁ : IsOpen L₁)
    (hL₁c : IsPreconnected L₁) (hL₂ : IsOpen L₂) (hL₂c : IsPreconnected L₂)
    {Ψ₁ Ψ₂ : (ℝ × (E × E)) × ℝ → E × E} (hΨ₁sm : ContDiffOn ℝ ∞ Ψ₁ (W₁ ×ˢ L₁))
    (hΨ₁d : ∀ p ∈ W₁, ∀ s ∈ L₁,
      HasDerivAt (fun r => Ψ₁ (p, r)) (lPhaseField S T x0 s (Ψ₁ (p, s))) s ∧
        T - s ^ 2 ∈ D.regular ∧ (Ψ₁ (p, s)).1 ∈ interior (extChartAt I x0).target)
    (hΨ₂0 : ∀ q ∈ W₂, Ψ₂ (q, q.1) = q.2) (hΨ₂sm : ContDiffOn ℝ ∞ Ψ₂ (W₂ ×ˢ L₂))
    (hΨ₂d : ∀ q ∈ W₂, ∀ s ∈ L₂,
      HasDerivAt (fun r => Ψ₂ (q, r)) (lPhaseField S T x0 s (Ψ₂ (q, s))) s ∧
        T - s ^ 2 ∈ D.regular ∧ (Ψ₂ (q, s)).1 ∈ interior (extChartAt I x0).target)
    {s₁ : ℝ} (hs₁ : s₁ ∈ L₁ ∩ L₂) :
    IsOpen {p | p ∈ W₁ ∧ (s₁, Ψ₁ (p, s₁)) ∈ W₂} ∧
      ∃ Ψ : (ℝ × (E × E)) × ℝ → E × E,
        ContDiffOn ℝ ∞ Ψ ({p | p ∈ W₁ ∧ (s₁, Ψ₁ (p, s₁)) ∈ W₂} ×ˢ (L₁ ∪ L₂)) ∧
        ∀ p ∈ W₁, (s₁, Ψ₁ (p, s₁)) ∈ W₂ →
          (∀ s ∈ L₁, Ψ (p, s) = Ψ₁ (p, s)) ∧
          (∀ s ∈ L₂, Ψ (p, s) = Ψ₂ ((s₁, Ψ₁ (p, s₁)), s)) ∧
          ∀ s ∈ L₁ ∪ L₂,
            HasDerivAt (fun r => Ψ (p, r)) (lPhaseField S T x0 s (Ψ (p, s))) s ∧
              T - s ^ 2 ∈ D.regular ∧ (Ψ (p, s)).1 ∈ interior (extChartAt I x0).target := by
  classical
  let W : Set (ℝ × (E × E)) := {p | p ∈ W₁ ∧ (s₁, Ψ₁ (p, s₁)) ∈ W₂}
  let a : ℝ × (E × E) → ℝ × (E × E) := fun p => (s₁, Ψ₁ (p, s₁))
  have ha : ContDiffOn ℝ ∞ a W₁ :=
    contDiffOn_const.prodMk
      (hΨ₁sm.comp (contDiffOn_id.prodMk contDiffOn_const) fun p hp => ⟨hp, hs₁.1⟩)
  have hWo : IsOpen W := ha.continuousOn.isOpen_inter_preimage hW₁ hW₂
  let Ψ : (ℝ × (E × E)) × ℝ → E × E := fun q => if q.2 ∈ L₁ then Ψ₁ q else Ψ₂ (a q.1, q.2)
  have h1 : ∀ q : (ℝ × (E × E)) × ℝ, q.2 ∈ L₁ → Ψ q = Ψ₁ q := fun q hq => ite_eq_left hq
  have h2 : ∀ q : (ℝ × (E × E)) × ℝ, q.1 ∈ W → q.2 ∈ L₂ → Ψ q = Ψ₂ (a q.1, q.2) := by
    intro q hq hq2
    by_cases h : q.2 ∈ L₁
    · rw [h1 q h]
      exact (lPhaseFlow_comp_eqOn S hS T x0 hL₁ hL₁c hL₂ hL₂c hΨ₁d hΨ₂0 hΨ₂d hq.1 hs₁ hq.2
        ⟨h, hq2⟩).symm
    · exact ite_eq_right h
  have hG : ContDiffOn ℝ ∞ (fun q : (ℝ × (E × E)) × ℝ => Ψ₂ (a q.1, q.2)) (W ×ˢ L₂) :=
    hΨ₂sm.comp ((ha.comp (s := W ×ˢ L₂) contDiffOn_fst fun q hq => hq.1.1).prodMk contDiffOn_snd)
      fun q hq => ⟨hq.1.2, hq.2⟩
  have hA : ContDiffOn ℝ ∞ Ψ (W ×ˢ L₁) :=
    (hΨ₁sm.mono (prod_mono (s₁ := W) (fun p hp => hp.1) subset_rfl)).congr fun q hq => h1 q hq.2
  have hB : ContDiffOn ℝ ∞ Ψ (W ×ˢ L₂) := hG.congr fun q hq => h2 q hq.1 hq.2
  refine ⟨hWo, Ψ, ?_, ?_⟩
  · intro q hq
    rcases hq.2 with h | h
    · exact ((hA q ⟨hq.1, h⟩).contDiffAt ((hWo.prod hL₁).mem_nhds ⟨hq.1, h⟩)).contDiffWithinAt
    · exact ((hB q ⟨hq.1, h⟩).contDiffAt ((hWo.prod hL₂).mem_nhds ⟨hq.1, h⟩)).contDiffWithinAt
  intro p hp₁ hp₂
  have hp : p ∈ W := ⟨hp₁, hp₂⟩
  refine ⟨fun s hs => h1 (p, s) hs, fun s hs => h2 (p, s) hp hs, ?_⟩
  intro s hs
  rcases hs with h | h
  · obtain ⟨hd, hreg, hint⟩ := hΨ₁d p hp₁ s h
    have heq : (fun r => Ψ (p, r)) =ᶠ[𝓝 s] fun r => Ψ₁ (p, r) :=
      eventuallyEq_of_mem (hL₁.mem_nhds h) fun r hr => h1 (p, r) hr
    rw [h1 (p, s) h]
    exact ⟨hd.congr_of_eventuallyEq heq, hreg, hint⟩
  · obtain ⟨hd, hreg, hint⟩ := hΨ₂d (a p) hp₂ s h
    have heq : (fun r => Ψ (p, r)) =ᶠ[𝓝 s] fun r => Ψ₂ (a p, r) :=
      eventuallyEq_of_mem (hL₂.mem_nhds h) fun r hr => h2 (p, r) hp hr
    rw [h2 (p, s) hp h]
    exact ⟨hd.congr_of_eventuallyEq heq, hreg, hint⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem contDiffOn_extChartAt_coordChange_prod_fderiv (x0 x1 : M) :
    ContDiffOn ℝ ∞ (fun z : E × E => (extChartAt I x1 ((extChartAt I x0).symm z.1),
      fderiv ℝ (extChartAt I x1 ∘ (extChartAt I x0).symm) z.1 z.2))
      {z | z.1 ∈ (extChartAt I x0).target ∧
        (extChartAt I x0).symm z.1 ∈ (extChartAt I x1).source} := by
  let O : Set E :=
    {y | y ∈ (extChartAt I x0).target ∧ (extChartAt I x0).symm y ∈ (extChartAt I x1).source}
  have hO : IsOpen O :=
    (continuousOn_extChartAt_symm x0).isOpen_inter_preimage (isOpen_extChartAt_target x0)
      (isOpen_extChartAt_source x1)
  have hφ : ContDiffOn ℝ ∞ (extChartAt I x1 ∘ (extChartAt I x0).symm) O :=
    (contDiffOn_ext_coord_change (I := I) (n := ∞) x1 x0).mono fun y hy => ⟨hy.1, hy.2⟩
  have hmaps : MapsTo (Prod.fst : E × E → E)
      {z | z.1 ∈ (extChartAt I x0).target ∧
        (extChartAt I x0).symm z.1 ∈ (extChartAt I x1).source} O := fun z hz => hz
  exact (hφ.comp contDiffOn_fst hmaps).prodMk
    (((hφ.fderiv_of_isOpen hO (by simp)).comp contDiffOn_fst hmaps).clm_apply contDiffOn_snd)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem eqOn_lPhaseCurve_of_coordChange (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : ℝ) {x0 x1 : M} {z₀ z₁ : ℝ → E × E} {K₀ K₁ : Set ℝ}
    (hK₀ : IsOpen K₀) (hK₀c : IsPreconnected K₀)
    (hz₀ : ∀ s ∈ K₀, HasDerivAt z₀ (lPhaseField S T x0 s (z₀ s)) s ∧ T - s ^ 2 ∈ D.regular ∧
      (z₀ s).1 ∈ interior (extChartAt I x0).target)
    (hK₁ : IsOpen K₁) (hK₁c : IsPreconnected K₁)
    (hz₁ : ∀ s ∈ K₁, HasDerivAt z₁ (lPhaseField S T x1 s (z₁ s)) s ∧ T - s ^ 2 ∈ D.regular ∧
      (z₁ s).1 ∈ interior (extChartAt I x1).target)
    {s₁ : ℝ} (hs₁₀ : s₁ ∈ K₀) (hs₁₁ : s₁ ∈ K₁)
    (hsrc : (extChartAt I x0).symm (z₀ s₁).1 ∈ (extChartAt I x1).source)
    (h : z₁ s₁ = (extChartAt I x1 ((extChartAt I x0).symm (z₀ s₁).1),
      fderiv ℝ (extChartAt I x1 ∘ (extChartAt I x0).symm) (z₀ s₁).1 (z₀ s₁).2)) :
    EqOn (lPhaseCurve (I := I) x0 z₀) (lPhaseCurve (I := I) x1 z₁) (K₀ ∩ K₁) := by
  have hq₀ := hasDerivAt_lPhase_fst S T x0 (hz₀ s₁ hs₁₀).1
  have hy₀ : (z₀ s₁).1 ∈ (extChartAt I x0).target := interior_subset (hz₀ s₁ hs₁₀).2.2
  have hφd := differentiableAt_extChartAt_transition hy₀ hsrc
  let w : ℝ → E × E := fun r => (extChartAt I x1 ((extChartAt I x0).symm (z₀ r).1),
    fderiv ℝ (extChartAt I x1 ∘ (extChartAt I x0).symm) (z₀ r).1 (z₀ r).2)
  have hw : w s₁ = z₁ s₁ := h.symm
  have hwq : HasDerivAt (fun r => (w r).1) (w s₁).2 s₁ := by
    have h := hφd.hasFDerivAt.comp_hasDerivAt s₁ hq₀
    exact h
  have hwint : (w s₁).1 ∈ interior (extChartAt I x1).target := by
    rw [hw]
    exact (hz₁ s₁ hs₁₁).2.2
  have hgerm : lPhaseCurve (I := I) x0 z₀ =ᶠ[𝓝 s₁] lPhaseCurve (I := I) x1 w := by
    have hc : ContinuousAt (fun r => (extChartAt I x0).symm (z₀ r).1) s₁ :=
      ContinuousAt.comp (g := (extChartAt I x0).symm) (f := fun r => (z₀ r).1)
        (continuousAt_extChartAt_symm'' hy₀) hq₀.continuousAt
    filter_upwards [hc.preimage_mem_nhds ((isOpen_extChartAt_source x1).mem_nhds hsrc)]
      with r hr
    exact ((extChartAt I x1).left_inv hr).symm
  have hpos : lPhaseCurve (I := I) x0 z₀ s₁ = lPhaseCurve (I := I) x1 z₁ s₁ :=
    hgerm.eq_of_nhds.trans (congrArg (fun q : E × E => (extChartAt I x1).symm q.1) hw)
  have hvel : lVelocity (I := I) (lPhaseCurve (I := I) x0 z₀) s₁ =
      lVelocity (I := I) (lPhaseCurve (I := I) x1 z₁) s₁ := by
    have h1 : lVelocity (I := I) (lPhaseCurve (I := I) x0 z₀) s₁ =
        lVelocity (I := I) (lPhaseCurve (I := I) x1 w) s₁ := by
      simp only [lVelocity]
      rw [hgerm.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := I)]
      rfl
    have h2 : lVelocity (I := I) (lPhaseCurve (I := I) x1 w) s₁ =
        lVelocity (I := I) (lPhaseCurve (I := I) x1 z₁) s₁ := by
      rw [lPhase_velocity (I := I) x1 w s₁ hwq hwint, lPhase_velocity (I := I) x1 z₁ s₁
        (hasDerivAt_lPhase_fst S T x1 (hz₁ s₁ hs₁₁).1) (hz₁ s₁ hs₁₁).2.2]
      change trivFromE (I := I) x1 ((extChartAt I x1).symm (w s₁).1) (w s₁).2 =
        trivFromE (I := I) x1 ((extChartAt I x1).symm (z₁ s₁).1) (z₁ s₁).2
      rw [hw]
    exact h1.trans h2
  exact lRegularizedSolution_eqOn S hS T hK₀ hK₀c hs₁₀ hK₁ hK₁c hs₁₁
    (isLRegularizedGeodesicOn_lPhaseCurve S T x0 hK₀ hz₀)
    (isLRegularizedGeodesicOn_lPhaseCurve S T x1 hK₁ hz₁) hpos hvel

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem lPhaseState_eq_coordChange (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : ℝ) {x0 x1 : M} {z₀ z₁ : ℝ → E × E} {K₀ K₁ : Set ℝ}
    (hK₀ : IsOpen K₀) (hK₀c : IsPreconnected K₀)
    (hz₀ : ∀ s ∈ K₀, HasDerivAt z₀ (lPhaseField S T x0 s (z₀ s)) s ∧ T - s ^ 2 ∈ D.regular ∧
      (z₀ s).1 ∈ interior (extChartAt I x0).target)
    (hK₁ : IsOpen K₁) (hK₁c : IsPreconnected K₁)
    (hz₁ : ∀ s ∈ K₁, HasDerivAt z₁ (lPhaseField S T x1 s (z₁ s)) s ∧ T - s ^ 2 ∈ D.regular ∧
      (z₁ s).1 ∈ interior (extChartAt I x1).target)
    {s₁ : ℝ} (hs₁₀ : s₁ ∈ K₀) (hs₁₁ : s₁ ∈ K₁)
    (hsrc : (extChartAt I x0).symm (z₀ s₁).1 ∈ (extChartAt I x1).source)
    (h : z₁ s₁ = (extChartAt I x1 ((extChartAt I x0).symm (z₀ s₁).1),
      fderiv ℝ (extChartAt I x1 ∘ (extChartAt I x0).symm) (z₀ s₁).1 (z₀ s₁).2)) :
    ∀ s ∈ K₀ ∩ K₁, (extChartAt I x0).symm (z₀ s).1 ∈ (extChartAt I x1).source ∧
      z₁ s = (extChartAt I x1 ((extChartAt I x0).symm (z₀ s).1),
        fderiv ℝ (extChartAt I x1 ∘ (extChartAt I x0).symm) (z₀ s).1 (z₀ s).2) := by
  have hc := eqOn_lPhaseCurve_of_coordChange S hS T hK₀ hK₀c hz₀ hK₁ hK₁c hz₁ hs₁₀ hs₁₁ hsrc h
  have hsrcAll : ∀ s ∈ K₀ ∩ K₁,
      (extChartAt I x0).symm (z₀ s).1 ∈ (extChartAt I x1).source := by
    intro s hs
    have e : (extChartAt I x0).symm (z₀ s).1 = (extChartAt I x1).symm (z₁ s).1 := hc hs
    rw [e]
    exact (extChartAt I x1).map_target (interior_subset (hz₁ s hs.2).2.2)
  have hfst : ∀ s ∈ K₀ ∩ K₁,
      (z₁ s).1 = extChartAt I x1 ((extChartAt I x0).symm (z₀ s).1) := by
    intro s hs
    have e : (extChartAt I x0).symm (z₀ s).1 = (extChartAt I x1).symm (z₁ s).1 := hc hs
    rw [e, (extChartAt I x1).right_inv (interior_subset (hz₁ s hs.2).2.2)]
  intro s hs
  refine ⟨hsrcAll s hs, Prod.ext (hfst s hs) ?_⟩
  have hd := (differentiableAt_extChartAt_transition (interior_subset (hz₀ s hs.1).2.2)
    (hsrcAll s hs)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_lPhase_fst S T x0 (hz₀ s hs.1).1)
  have heq : (fun r => (z₁ r).1) =ᶠ[𝓝 s]
      ((extChartAt I x1 ∘ (extChartAt I x0).symm) ∘ fun r => (z₀ r).1) :=
    eventuallyEq_of_mem ((hK₀.inter hK₁).mem_nhds hs) fun r hr => hfst r hr
  exact (hasDerivAt_lPhase_fst S T x1 (hz₁ s hs.2).1).unique (hd.congr_of_eventuallyEq heq)

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Geodesic/WindowSolutionMap.lean ======
