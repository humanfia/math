-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Metric/LocalFrameInverse.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Solution/Restriction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Metric.InverseSmooth

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Metric/LocalFrameInverse.lean ======
section

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle

open scoped Manifold ContDiff BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]

section Components

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
variable {n : WithTop ℕ∞} {u : Set M}

noncomputable def localFrameInv
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx → (x : M) → TangentSpace I x)
    (hframe : IsLocalFrameOn I E n frame u) :
    Real → DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx :=
  by
    classical
    exact fun t x i j =>
      if hx : x ∈ u then
        basisInvMetric (I := I) (M := M) (S.family.metric t) x
          (hframe.toBasisAt hx) i j
      else 0

omit [Fintype Idx] [DecidableEq Idx] in
omit [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem localFrameInv_of_mem
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx → (x : M) → TangentSpace I x)
    (hframe : IsLocalFrameOn I E n frame u)
    {x : M} (hx : x ∈ u) (t : Real) (i j : Idx) :
    localFrameInv (I := I) S frame hframe t x i j =
      basisInvMetric (I := I) (M := M) (S.family.metric t) x
        (hframe.toBasisAt hx) i j := by
  simp [localFrameInv, hx]

omit [SigmaCompactSpace M] [T2Space M] in
theorem localFrameInv_real
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx → (x : M) → TangentSpace I x)
    (hframe : IsLocalFrameOn I E n frame u) :
    InvMetricLocal (I := I) S (localFrameInv (I := I) S frame hframe) frame u := by
  intro t x hx i j
  have hreal :=
    basisInvMetric_isInverse (I := I) (M := M) (g := S.family.metric t) (x := x)
      (basis := hframe.toBasisAt hx)
  simpa [metricCompInFrame, localFrameInv_of_mem (I := I) S frame hframe hx,
    hframe.toBasisAt_coe] using hreal i j

omit [SigmaCompactSpace M] [T2Space M] in
private theorem frameGram_time
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx → (x : M) → TangentSpace I x)
    {K : Set Real} (x : M)
    (hmetric : ∀ i j : Idx, ContDiffOn Real ∞
      (fun t : Real => metricCompInFrame (I := I) S frame t x i j) K) :
    ContDiffOn Real ∞
      (fun t : Real => frameGramCLM (I := I) S frame (t, x)) K := by
  classical
  unfold frameGramCLM
  apply ContDiffOn.sum
  intro i _hi
  apply ContDiffOn.sum
  intro j _hj
  exact (hmetric i j).smul contDiffOn_const

omit [Fintype Idx] [DecidableEq Idx] in
omit [SigmaCompactSpace M] [T2Space M] in
theorem localFrameInv_time
    [Finite Idx]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx → (x : M) → TangentSpace I x)
    (hframe : IsLocalFrameOn I E n frame u)
    {K : Set Real}
    (hmetric : ∀ x : M, x ∈ u → ∀ i j : Idx, ContDiffOn Real ∞
      (fun t : Real => metricCompInFrame (I := I) S frame t x i j) K)
    (x : M) (i j : Idx) :
    ContDiffOn Real ∞
      (fun t : Real => localFrameInv (I := I) S frame hframe t x i j) K := by
  classical
  let := Fintype.ofFinite Idx
  by_cases hx : x ∈ u
  · have hgram := frameGram_time (I := I) S frame x (hmetric x hx)
    have hinvSmooth : ContDiffOn Real ∞
        (fun t : Real => ContinuousLinearMap.inverse
          (frameGramCLM (I := I) S frame (t, x))) K := by
      intro t ht
      have hinv :=
        frameGramCLM_isInvertible_at (I := I) S
          (localFrameInv (I := I) S frame hframe) frame (t, x)
          (fun a b => (localFrameInv_real (I := I) S frame hframe t x hx a b).1)
          (fun a b => (localFrameInv_real (I := I) S frame hframe t x hx a b).2)
      have hinvAt : ContDiffAt Real ∞ ContinuousLinearMap.inverse
          (frameGramCLM (I := I) S frame (t, x)) :=
        hinv.contDiffAt_map_inverse
      simpa [Function.comp_def] using
        hinvAt.comp_contDiffWithinAt t (hgram t ht)
    have happ : ContDiffOn Real ∞
        (fun t : Real => ContinuousLinearMap.inverse
          (frameGramCLM (I := I) S frame (t, x)) (Pi.single j 1)) K :=
      hinvSmooth.clm_apply contDiffOn_const
    have hcoord : ContDiffOn Real ∞
        (fun t : Real => ContinuousLinearMap.inverse
          (frameGramCLM (I := I) S frame (t, x)) (Pi.single j 1) i) K :=
      (contDiffOn_const (c := LinearMap.toContinuousLinearMap
        (LinearMap.proj (R := Real) (φ := fun _ : Idx => Real) i))).clm_apply happ
    refine hcoord.congr ?_
    intro t _ht
    rw [frameGInvCLM_eq_inverse_at (I := I) S
      (localFrameInv (I := I) S frame hframe) frame (t, x)
      (fun a b => (localFrameInv_real (I := I) S frame hframe t x hx a b).1)
      (fun a b => (localFrameInv_real (I := I) S frame hframe t x hx a b).2)]
    simpa using
      (sum_mul_pi_single (Idx := Idx)
        (fun k => localFrameInv (I := I) S frame hframe t x i k) j).symm
  · simpa [localFrameInv, hx] using
      (contDiffOn_const (c := (0 : Real)) :
        ContDiffOn Real ∞ (fun _ : Real => (0 : Real)) K)

noncomputable def localFrameInvDt
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx → (x : M) → TangentSpace I x)
    (hframe : IsLocalFrameOn I E n frame u) :
    Real → M → Idx → Idx → Real :=
  fun t x i j => derivWithin
    (fun s : Real => localFrameInv (I := I) S frame hframe s x i j)
    D.carrier t

omit [SigmaCompactSpace M] [T2Space M] in
theorem localFrameTimeRegularity
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx → (x : M) → TangentSpace I x)
    (hframe : IsLocalFrameOn I E n frame u)
    (hmetric : ∀ x : M, x ∈ u → ∀ i j : Idx, ContDiffOn Real ∞
      (fun t : Real => metricCompInFrame (I := I) S frame t x i j) D.carrier)
    (hunique : ∀ t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
      UniqueDiffWithinAt Real D.carrier (t : Real)) :
    MetricFrameTimeRegularityInFrameOnLocal
      (I := I) S (localFrameInv (I := I) S frame hframe)
      (localFrameInvDt (I := I) S frame hframe) frame u where
  metricSmooth := hmetric
  nondegenerateGram := localFrameInv_real (I := I) S frame hframe
  inverseMetricDerivative := by
    intro t x _hx i j
    have hdiff :=
      (localFrameInv_time (I := I) S frame hframe hmetric x i j).differentiableOn
        (by simp) (t : Real) (D.regular_subset t.2)
    simpa [localFrameInvDt] using hdiff.hasDerivWithinAt
  uniqueTimeDerivatives := hunique

end Components

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Metric/LocalFrameInverse.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Solution/Restriction.lean ======
section


open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

namespace SolutionOn

def timeRestrict
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (D' : DifferentialGeometry.Geometry.Curvature.RealTimeInterval) :
    SolutionOn (I := I) (M := M) D' where
  base := S.base

omit [FiniteDimensional Real E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem timeRestrict_base
    {D D' : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) :
    (S.timeRestrict D').base = S.base := by
  rfl

omit [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem timeRestrict_metric
    {D D' : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    (S.timeRestrict D').family.metric t = S.family.metric t := by
  rfl

end SolutionOn

omit [SigmaCompactSpace M] in
theorem isSolutionOn_timeRestrict
    {D D' : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    (hS : IsSolutionOn (I := I) S)
    (hcar : D'.carrier ⊆ D.carrier)
    (hreg : D'.regular ⊆ D.regular) :
    IsSolutionOn (I := I) (S.timeRestrict D') where
  smoothMetric := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x X Y
      simpa [SolutionOn.timeRestrict, SolutionOn.family] using
        (hS.smoothMetric.coeff x X Y).mono hreg
    · intro x X Y
      simpa [SolutionOn.timeRestrict, SolutionOn.family] using
        (hS.smoothMetric.coeff_cont x X Y).mono hcar
    · simpa [SolutionOn.timeRestrict, SolutionOn.family] using
        DifferentialGeometry.Geometry.Curvature.tensor0SFamilyContinuousOnSet.mono
          (I := I) (M := M) hS.smoothMetric.metricTensor_cont hcar
    · intro Idx _ frame u hframe i j
      simpa [SolutionOn.timeRestrict, SolutionOn.family] using
        (hS.smoothMetric.frameCompSmooth frame hframe i j).mono
          (Set.prod_mono hreg Set.Subset.rfl)
  smoothConnection := by
    intro t
    let t' : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.FlowTime D :=
      ⟨(t : Real), hcar t.2⟩
    simpa [t', SolutionOn.timeRestrict, SolutionOn.family,
      DifferentialGeometry.Geometry.Curvature.MetricConnectionFamilyOn.connectionAt] using
      hS.smoothConnection t'
  equation := by
    intro t x X Y
    let t' : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D :=
      ⟨(t : Real), hreg t.2⟩
    simpa [t', MetricVariationEquationOn, SolutionOn.timeRestrict, SolutionOn.family,
      SolutionOn.ricciAt, RicciAtFamily.toTensorField] using
      (hS.equation t' x X Y).mono hcar
  scalarCont := by
    simpa [SolutionOn.timeRestrict, SolutionOn.scalar] using
      hS.scalarCont.mono (Set.prod_mono hcar Set.Subset.rfl)
  scalarTime := by
    intro K t ht hK x
    simpa [SolutionOn.timeRestrict, SolutionOn.scalar] using
      hS.scalarTime ht (fun s hs => hcar (hK hs)) x
  ricciCont := by
    simpa [SolutionOn.timeRestrict, SolutionOn.ricci] using
      DifferentialGeometry.Geometry.Curvature.tensor0SFamilyContinuousOnSet.mono
        (I := I) (M := M) hS.ricciCont hcar
  rm04Cont := by
    simpa [SolutionOn.timeRestrict] using
      DifferentialGeometry.Geometry.Curvature.tensor0SFamilyContinuousOnSet.mono
        (I := I) (M := M) hS.rm04Cont hcar
  ricciNormSpace := by
    intro t ht x
    change MDiffAt (ricciNorm (I := I) S t) x
    exact hS.ricciNormSpace t (hcar ht) x
  ricciNormGrad := by
    intro t ht x
    have h := hS.ricciNormGrad t (hcar ht) x
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

omit [SigmaCompactSpace M] in
theorem isSolutionOn_tailRestrict
    {alpha t₀ omega : Real} {hαω : alpha < omega}
    {S : SolutionOn (I := I) (M := M)
      (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen alpha omega hαω)}
    (hS : IsSolutionOn (I := I) S)
    (hαt₀ : alpha < t₀) (ht₀ω : t₀ < omega) :
    IsSolutionOn (I := I)
      (S.timeRestrict
        (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen t₀ omega ht₀ω)) := by
  apply isSolutionOn_timeRestrict (I := I) hS
  · intro t ht
    exact ⟨le_of_lt (lt_of_lt_of_le hαt₀ ht.1), ht.2⟩
  · intro t ht
    exact ⟨lt_trans hαt₀ ht.1, ht.2⟩

omit [SigmaCompactSpace M] in
theorem tailFrameTimeRegularity
    [IsManifold I 1 M] {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {n : WithTop ℕ∞} {u : Set M}
    {alpha t₀ omega : Real} {hαω : alpha < omega}
    {S : SolutionOn (I := I) (M := M)
      (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen alpha omega hαω)}
    (hS : IsSolutionOn (I := I) S)
    (hαt₀ : alpha < t₀) (ht₀ω : t₀ < omega)
    (frame : Idx → (x : M) → TangentSpace I x)
    (hframe : IsLocalFrameOn I E n frame u) :
    MetricFrameTimeRegularityInFrameOnLocal
      (I := I)
      (S.timeRestrict
        (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen t₀ omega ht₀ω))
      (localFrameInv (I := I)
        (S.timeRestrict
          (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen t₀ omega ht₀ω))
        frame hframe)
      (localFrameInvDt (I := I)
        (S.timeRestrict
          (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen t₀ omega ht₀ω))
        frame hframe)
      frame u := by
  apply localFrameTimeRegularity (I := I)
  · intro x _hx i j
    have hsmooth := hS.smoothMetric.coeff x (frame i x) (frame j x)
    have hsub :
        (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen t₀ omega ht₀ω).carrier
          ⊆
          (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen alpha omega
            hαω).regular := by
      intro t ht
      exact ⟨lt_of_lt_of_le hαt₀ ht.1, ht.2⟩
    simpa [metricCompInFrame, SolutionOn.timeRestrict, SolutionOn.family] using
      hsmooth.mono hsub
  · intro t
    exact (uniqueDiffOn_Ico t₀ omega).uniqueDiffWithinAt
      ((DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen t₀ omega
        ht₀ω).regular_subset t.2)

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Solution/Restriction.lean ======
