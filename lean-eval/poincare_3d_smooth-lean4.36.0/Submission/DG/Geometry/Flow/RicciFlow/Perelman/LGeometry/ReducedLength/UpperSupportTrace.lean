-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Hamilton/LinearCutoffIndex.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/UpperSupport/EndpointGradient.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/UpperSupport/GradientIndex.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/UpperSupport/HamiltonGradientTrace.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/UpperSupport/GradientEnergy.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedLength/UpperSupportTrace.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.AdaptedCutoffTrace
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Hamilton.TraceIntegral
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.Regularized
import Submission.DG.Bundle.Section
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.UpperSupport.Action
import Submission.DG.Geometry.Operator.Scalar.Calculus
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.UpperSupport.Hessian
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Ray.AdaptedFrame
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedLength.Defs

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Hamilton/LinearCutoffIndex.lean ======
section



noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open scoped BigOperators Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
  [TopologicalSpace H] {I : ModelWithCorners Real E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

theorem lRegularizedIndex_trace_linear_cutoff_eq_hamilton
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : Real) (x : M) (Z : TangentSpace I x) (a b : Real)
    (ha : 0 < a) (hab : a < b) (hbdom : b ∈ lRegularizedDomain S T x Z)
    (P : Fin (Module.finrank Real E) →
      ∀ s, TangentSpace I (lRegularizedCurve S T x Z s))
    {Omega : Set Real} (hOmega : IsOpen Omega)
    (hsegment : Icc (0 : Real) b ⊆ Omega)
    (hPsm : ∀ i, ContMDiffOn 𝓘(Real, Real) I.tangent (2 : Nat)
      (fun s : Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (lRegularizedCurve S T x Z s) (P i s) : TangentBundle I M)) Omega)
    (hDP : ∀ i, IsLAdapted S T (lRegularizedCurve S T x Z) (P i) (Icc a b))
    (hON : ∀ i j,
      (S.base.metric (T - b ^ 2)).inner (lRegularizedCurve S T x Z b)
        (P i b) (P j b) = if i = j then 1 else 0) :
    2 * (∑ i : Fin (Module.finrank Real E),
      lRegularizedIndex S T (lRegularizedCurve S T x Z)
        (fun s ↦ ((s - a) / (b - a)) • P i s)
        (fun s ↦ ((s - a) / (b - a)) • P i s) a b) =
      (Module.finrank Real E : Real) / (b - a) -
        2 * b * S.scalar (T - b ^ 2) (lRegularizedCurve S T x Z b) -
        lKTail S T (lRegularizedCurve S T x Z) a b / (b - a) ^ 2 := by
  let gamma : Real → M := lRegularizedCurve S T x Z
  let chi : Real → Real := fun s ↦ (s - a) / (b - a)
  have hb : 0 < b := ha.trans hab
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular := by
    intro s hs
    exact lRegularizedDomain_regularity S T x Z
      (lRegularizedDomain_segment S T x Z hbdom (ha.le.trans hs.1) hs.2)
  have hgeo := lRegularizedCurve_isLRegularizedCurveOn (I := I) S hS T x Z hb hbdom
  have hgamma : ∀ s ∈ Icc a b, MDifferentiableAt 𝓘(Real, Real) I gamma s := by
    intro s hs
    apply (hgeo.2.2 s ?_).2.1
    rw [uIcc_of_le hb.le]
    exact ⟨ha.le.trans hs.1, hs.2⟩
  have hPdiff : ∀ i s, s ∈ Icc a b →
      DifferentiableAt Real (chartRepAt (I := I) gamma (P i) s) s := by
    intro i s hs
    apply differentiableAt_chartRepAt_of_contMDiffAt_two
    exact ((hPsm i s (hsegment ⟨ha.le.trans hs.1, hs.2⟩)).contMDiffAt
      (hOmega.mem_nhds (hsegment ⟨ha.le.trans hs.1, hs.2⟩)))
  have hchi : ContMDiff 𝓘(Real, Real) 𝓘(Real, Real) (2 : Nat) chi :=
    (contMDiff_id.sub contMDiff_const).div_const (b - a)
  have hWsm : ∀ i, ContMDiffOn 𝓘(Real, Real) I.tangent (2 : Nat)
      (fun s : Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (gamma s) (chi s • P i s) : TangentBundle I M)) Omega :=
    fun i ↦ hchi.contMDiffOn.smul_bundle (hPsm i)
  have hIint : ∀ i, IntervalIntegrable
      (lRegularizedIndexIntegrand S T gamma
        (fun s ↦ chi s • P i s) (fun s ↦ chi s • P i s)) volume a b := by
    intro i
    apply intervalIntegrable_lRegularizedIndexIntegrand_of_contMDiffOn
      (I := I) S hS T a b gamma _ _ hOmega
    · intro s hs
      rw [uIcc_of_le hab.le] at hs
      exact hsegment ⟨ha.le.trans hs.1, hs.2⟩
    · exact hWsm i
    · exact hWsm i
    · intro s hs
      exact hreg s (by simpa only [uIcc_of_le hab.le] using hs)
  have hHamBase : IntervalIntegrable (lHamSq S T gamma) volume a b := by
    apply (lRayHam_int (I := I) S hS T x Z hb hbdom).mono_set
    rw [uIcc_of_le hab.le, uIcc_of_le hb.le]
    exact Icc_subset_Icc ha.le le_rfl
  have hweight : ContinuousOn (fun s ↦ (chi s / s) ^ 2) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact (hchi.continuous.continuousOn.div (s := Icc a b) continuousOn_id
      (fun s hs ↦ ne_of_gt (ha.trans_le hs.1))).pow 2
  have hHam : IntervalIntegrable
      (fun s ↦ (chi s / s) ^ 2 * lHamSq S T gamma s) volume a b :=
    hHamBase.continuousOn_mul hweight
  have hderiv : ∀ s ∈ Icc a b, HasDerivAt chi (1 / (b - a)) s := by
    intro s _
    exact ((hasDerivAt_id s).sub_const a).div_const (b - a)
  have henergy : IntervalIntegrable (fun _ : Real ↦ (1 / (b - a)) ^ 2) volume a b :=
    intervalIntegrable_const
  have htrace := lRegularizedIndex_trace_smul_function (I := I)
    S hS T gamma P chi (fun _ ↦ 1 / (b - a)) a b ha hab.le
    hderiv hreg hgamma hPdiff hDP hON hIint henergy hHam
  have henergyEq : (∫ _s in a..b, (1 / (b - a)) ^ 2) = 1 / (b - a) := by
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    field_simp [hba]
  have hHamEq : 2 * (∫ s in a..b, (chi s / s) ^ 2 * lHamSq S T gamma s) =
      lKTail S T gamma a b / (b - a) ^ 2 := by
    have heq : (∫ s in a..b, (chi s / s) ^ 2 * lHamSq S T gamma s) =
        (∫ s in a..b, ((s - a) / s) ^ 2 * lHamSq S T gamma s) / (b - a) ^ 2 := by
      rw [← intervalIntegral.integral_div]
      apply intervalIntegral.integral_congr
      intro s hs
      have hs' : s ∈ Icc a b := by simpa only [uIcc_of_le hab.le] using hs
      have hs0 : s ≠ 0 := ne_of_gt (ha.trans_le hs'.1)
      dsimp only [chi]
      field_simp [hba, hs0]
    rw [heq, lKTail]
    ring
  have hchia : chi a = 0 := by simp only [chi, sub_self, zero_div]
  have hchib : chi b = 1 := by simp only [chi, div_self hba]
  change 2 * (∑ i : Fin (Module.finrank Real E),
    lRegularizedIndex S T gamma (fun s ↦ chi s • P i s)
      (fun s ↦ chi s • P i s) a b) = _
  rw [htrace, henergyEq, hchia, hchib]
  simp only [one_pow, zero_pow (by norm_num : (2 : Nat) ≠ 0), mul_one,
    mul_zero]
  linear_combination -hHamEq

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Hamilton/LinearCutoffIndex.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/UpperSupport/EndpointGradient.lean ======
section



noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Filter Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E]
  [NormedSpace Real E] [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {D : RealTimeInterval}

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem hasMFDerivAt_lRegularizedAction_endpointBranch_at
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T a b : Real) (hab : a < b)
    {alpha : E × Real → M} {V : Set E} {K : Set Real} {A0 : E}
    (hVopen : IsOpen V) (hA0V : A0 ∈ V)
    (hKopen : IsOpen K) (hKconn : IsPreconnected K)
    (haK : a ∈ K) (hbK : b ∈ K)
    (hstart : ∀ A ∈ V, alpha (A, a) = alpha (A0, a))
    (halpha : ContMDiffOn
      (𝓘(Real, E).prod 𝓘(Real, Real)) I ∞ alpha (V ×ˢ K))
    (hreg : ∀ q ∈ V ×ˢ K, T - q.2 ^ 2 ∈ D.regular)
    (hEuler : ∀ A ∈ V, ∀ s ∈ Icc a b,
      covDerivAlong (I := I) (S.base.metric (T - s ^ 2))
          (fun r : Real ↦ alpha (A, r))
          (fun r : Real ↦
            lVelocity (I := I) (fun z : Real ↦ alpha (A, z)) r) s =
        lRegularizedAccel S T s (alpha (A, s))
          (lVelocity (I := I) (fun r : Real ↦ alpha (A, r)) s))
    (hinj : Function.Injective fun B : E ↦
      mfderiv 𝓘(Real, E) I (fun A : E ↦ alpha (A, b)) A0 B)
    (y : M)
    (hySource : y ∈
      (Coordinates.isLocalDiffeomorphAt_slice_of_mfderiv_injective
        hVopen hA0V hbK halpha hinj).localInverse.source)
    (hyV : (Coordinates.isLocalDiffeomorphAt_slice_of_mfderiv_injective
      hVopen hA0V hbK halpha hinj).localInverse y ∈ V) :
    HasMFDerivAt I 𝓘(Real, Real)
      (fun q : M ↦ lRegularizedAction S T
        (fun s ↦ alpha
          ((Coordinates.isLocalDiffeomorphAt_slice_of_mfderiv_injective
            hVopen hA0V hbK halpha hinj).localInverse q, s))
        a b) y
      ((S.base.metric (T - b ^ 2)).inner y
        (lVelocity (I := I)
          (fun s : Real ↦ alpha
            ((Coordinates.isLocalDiffeomorphAt_slice_of_mfderiv_injective
              hVopen hA0V hbK halpha hinj).localInverse y, s))
          b)) := by
  let hloc := Coordinates.isLocalDiffeomorphAt_slice_of_mfderiv_injective
    hVopen hA0V hbK halpha hinj
  let A : E := hloc.localInverse y
  let endMap : E → M := fun B ↦ alpha (B, b)
  let act : E → Real := fun B ↦
    lRegularizedAction S T (fun s ↦ alpha (B, s)) a b
  let flat : TangentSpace I (alpha (A, b)) →L[Real] Real :=
    (S.base.metric (T - b ^ 2)).inner (alpha (A, b))
      (lVelocity (I := I) (fun s : Real ↦ alpha (A, s)) b)
  have hright : endMap A = y := hloc.localInverse_right_inv hySource
  have hstartA : ∀ B ∈ V, alpha (B, a) = alpha (A, a) := by
    intro B hBV
    exact (hstart B hBV).trans (hstart A hyV).symm
  have hjoint := hasFDerivAt_lRegularizedAction_family_endpoint
    S hS T a b hab hVopen hyV hKopen
    hKconn haK hbK hstartA halpha hreg (hEuler A hyV)
  have hins : HasFDerivAt (fun B : E ↦ (B, b))
      ((1 : E →L[Real] E).prod (0 : E →L[Real] Real)) A :=
    hasFDerivAt_prodMk_left A b
  have hact : HasFDerivAt act
      (flat.comp (mfderiv 𝓘(Real, E) I endMap A)) A := by
    have h := hjoint.comp A hins
    change HasFDerivAt act _ A at h
    refine h.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro B
    change flat (mfderiv 𝓘(Real, E) I endMap A B) +
        lRegularizedLagrangian S T (fun s : Real ↦ alpha (A, s)) b * 0 =
      flat (mfderiv 𝓘(Real, E) I endMap A B)
    ring
  have hInv : MDifferentiableAt I 𝓘(Real, E) hloc.localInverse y :=
    (hloc.contMDiffOn_localInverse y hySource).contMDiffAt
      (hloc.localInverse_open_source.mem_nhds hySource) |>.mdifferentiableAt (by simp)
  have hEnd : MDifferentiableAt 𝓘(Real, E) I endMap A := by
    have hpair : ContMDiffAt 𝓘(Real, E)
        (𝓘(Real, E).prod 𝓘(Real, Real)) ∞
        (fun B : E ↦ (B, b)) A :=
      contMDiffAt_id.prodMk contMDiffAt_const
    exact ((halpha (A, b) ⟨hyV, hbK⟩).contMDiffAt
      ((hVopen.prod hKopen).mem_nhds ⟨hyV, hbK⟩)).comp A hpair
        |>.mdifferentiableAt (by simp)
  have hcomp := hact.hasMFDerivAt.comp y hInv.hasMFDerivAt
  have hEq : (endMap ∘ hloc.localInverse) =ᶠ[nhds y] id := by
    exact Filter.eventuallyEq_of_mem
      (hloc.localInverse_open_source.mem_nhds hySource)
      (fun q hq ↦ hloc.localInverse_right_inv hq)
  have hchain := mfderiv_comp y hEnd hInv
  have hcancel :
      (mfderiv 𝓘(Real, E) I endMap A).comp
          (mfderiv I 𝓘(Real, E) hloc.localInverse y) =
        (1 : TangentSpace I y →L[Real] TangentSpace I y) := by
    have hd := hEq.mfderiv_eq (I := I) (I' := I)
    have hc := hchain.symm.trans hd
    change (mfderiv 𝓘(Real, E) I endMap A).comp
        (mfderiv I 𝓘(Real, E) hloc.localInverse y) =
      mfderiv I I id y at hc
    rw [mfderiv_id] at hc
    exact hc
  have hderiv :
      (flat.comp (mfderiv 𝓘(Real, E) I endMap A)).comp
          (mfderiv I 𝓘(Real, E) hloc.localInverse y) =
        (S.base.metric (T - b ^ 2)).inner y
          (lVelocity (I := I) (fun s : Real ↦ alpha (A, s)) b) := by
    apply ContinuousLinearMap.ext
    intro Y
    have hc := congrArg
      (fun L : TangentSpace I y →L[Real] TangentSpace I y ↦ L Y) hcancel
    change flat
        (mfderiv 𝓘(Real, E) I endMap A
          (mfderiv I 𝓘(Real, E) hloc.localInverse y Y)) =
      (S.base.metric (T - b ^ 2)).inner y
        (lVelocity (I := I) (fun s : Real ↦ alpha (A, s)) b) Y
    change (S.base.metric (T - b ^ 2)).inner (alpha (A, b))
        (lVelocity (I := I) (fun s : Real ↦ alpha (A, s)) b)
        (mfderiv 𝓘(Real, E) I endMap A
          (mfderiv I 𝓘(Real, E) hloc.localInverse y Y)) = _
    change mfderiv 𝓘(Real, E) I endMap A
        (mfderiv I 𝓘(Real, E) hloc.localInverse y Y) = Y at hc
    change alpha (A, b) = y at hright
    rw [hright]
    exact congrArg
      ((S.base.metric (T - b ^ 2)).inner y
        (lVelocity (I := I) (fun s : Real ↦ alpha (A, s)) b)) hc
  have hout := hcomp.congr_mfderiv hderiv
  change HasMFDerivAt I 𝓘(Real, Real)
    (act ∘ hloc.localInverse) y
    ((S.base.metric (T - b ^ 2)).inner y
      (lVelocity (I := I) (fun s : Real ↦ alpha (A, s)) b)) at hout
  change HasMFDerivAt I 𝓘(Real, Real)
    (act ∘ hloc.localInverse) y
    ((S.base.metric (T - b ^ 2)).inner y
      (lVelocity (I := I) (fun s : Real ↦ alpha (A, s)) b))
  exact hout

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_gradient_lRegularizedAction_endpointBranch
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T a b : Real) (hab : a < b)
    {alpha : E × Real → M} {V : Set E} {K : Set Real} {A0 : E}
    (hVopen : IsOpen V) (hA0V : A0 ∈ V)
    (hKopen : IsOpen K) (hKconn : IsPreconnected K)
    (haK : a ∈ K) (hbK : b ∈ K)
    (hstart : ∀ A ∈ V, alpha (A, a) = alpha (A0, a))
    (halpha : ContMDiffOn
      (𝓘(Real, E).prod 𝓘(Real, Real)) I ∞ alpha (V ×ˢ K))
    (hreg : ∀ q ∈ V ×ˢ K, T - q.2 ^ 2 ∈ D.regular)
    (hEuler : ∀ A ∈ V, ∀ s ∈ Icc a b,
      covDerivAlong (I := I) (S.base.metric (T - s ^ 2))
          (fun r : Real ↦ alpha (A, r))
          (fun r : Real ↦
            lVelocity (I := I) (fun z : Real ↦ alpha (A, z)) r) s =
        lRegularizedAccel S T s (alpha (A, s))
          (lVelocity (I := I) (fun r : Real ↦ alpha (A, r)) s))
    (hinj : Function.Injective fun B : E ↦
      mfderiv 𝓘(Real, E) I (fun A : E ↦ alpha (A, b)) A0 B) :
    let hloc := Coordinates.isLocalDiffeomorphAt_slice_of_mfderiv_injective
      hVopen hA0V hbK halpha hinj
    let branch : M → Real := fun y ↦
      lRegularizedAction S T (fun s ↦ alpha (hloc.localInverse y, s)) a b
    ∃ U : Set M, IsOpen U ∧ alpha (A0, b) ∈ U ∧
      ContMDiffOn I 𝓘(Real, Real) ∞ branch U ∧
      (∀ y ∈ U, y ∈ hloc.localInverse.source) ∧
      (∀ y ∈ U, hloc.localInverse y ∈ V) ∧
      ∀ y ∈ U, gradientFun (I := I) (S.base.metric (T - b ^ 2))
        branch y = lVelocity (I := I)
          (fun s : Real ↦ alpha (hloc.localInverse y, s)) b := by
  dsimp only
  obtain ⟨W, hWopen, hA0W, hWV, hact⟩ :=
    exists_contDiffOn_lRegularizedAction_family
      S hS T a b hab hVopen hA0V hKopen hKconn
      haK hbK halpha hreg
  let hloc := Coordinates.isLocalDiffeomorphAt_slice_of_mfderiv_injective
    hVopen hA0V hbK halpha hinj
  let branch : M → Real := fun y ↦
    lRegularizedAction S T (fun s ↦ alpha (hloc.localInverse y, s)) a b
  let U : Set M := hloc.localInverse.source ∩ hloc.localInverse ⁻¹' W
  have hUopen : IsOpen U :=
    hloc.contMDiffOn_localInverse.continuousOn.isOpen_inter_preimage
      hloc.localInverse_open_source hWopen
  have hinv : hloc.localInverse (alpha (A0, b)) = A0 :=
    hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hyU : alpha (A0, b) ∈ U := by
    refine ⟨hloc.localInverse_mem_source, ?_⟩
    change hloc.localInverse (alpha (A0, b)) ∈ W
    rw [hinv]
    exact hA0W
  have hactM : ContMDiffOn 𝓘(Real, E) 𝓘(Real, Real) ∞
      (fun A : E ↦ lRegularizedAction S T (fun s ↦ alpha (A, s)) a b) W :=
    contMDiffOn_iff_contDiffOn.mpr hact
  have hbranch : ContMDiffOn I 𝓘(Real, Real) ∞ branch U := by
    have hcomp := hactM.comp
      (hloc.contMDiffOn_localInverse.mono inter_subset_left)
      (fun _ hy ↦ hy.2)
    change ContMDiffOn I 𝓘(Real, Real) ∞
      ((fun A : E ↦ lRegularizedAction S T (fun s ↦ alpha (A, s)) a b) ∘
        hloc.localInverse) U
    exact hcomp
  refine ⟨U, hUopen, hyU, hbranch, (fun _ hy ↦ hy.1),
    (fun _ hy ↦ hWV hy.2), ?_⟩
  intro y hy
  apply gradientFun_eq_of_flat
  have hmfd := hasMFDerivAt_lRegularizedAction_endpointBranch_at
    S hS T a b hab hVopen hA0V hKopen
    hKconn haK hbK hstart halpha hreg hEuler hinj y hy.1 (hWV hy.2)
  ext Y
  have hd := congrArg (fun L : TangentSpace I y →L[Real]
    TangentSpace 𝓘(Real, Real) (branch y) ↦ L Y) hmfd.mfderiv
  change mvfderiv (I := I) branch y Y = _
  rw [DifferentialGeometry.mvfderiv_real_eq_mfderiv]
  have hd' := congrArg
    (NormedSpace.fromTangentSpace (𝕜 := Real) (branch y)) hd
  let velocity : TangentSpace I y :=
    lVelocity (I := I) (fun s : Real ↦ alpha (hloc.localInverse y, s)) b
  have hcast :
      ((S.base.metric (T - b ^ 2)).inner y velocity) Y =
        (NormedSpace.fromTangentSpace (𝕜 := Real) (branch y)).symm
          (metricFlatEquiv (I := I) (S.base.metric (T - b ^ 2)) y velocity Y) := by
    rfl
  calc
    _ = (NormedSpace.fromTangentSpace (𝕜 := Real) (branch y))
        (((S.base.metric (T - b ^ 2)).inner y velocity) Y) := hd'
    _ = (NormedSpace.fromTangentSpace (𝕜 := Real) (branch y))
        ((NormedSpace.fromTangentSpace (𝕜 := Real) (branch y)).symm
          (metricFlatEquiv (I := I) (S.base.metric (T - b ^ 2)) y velocity Y)) :=
      congrArg (NormedSpace.fromTangentSpace (𝕜 := Real) (branch y)) hcast
    _ = _ := ContinuousLinearEquiv.apply_symm_apply _ _

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/UpperSupport/EndpointGradient.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/UpperSupport/GradientIndex.lean ======
section



noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Tensor0SBundle

universe uM uEM uHM

variable {EM : Type uEM} [NormedAddCommGroup EM]
  [InnerProductSpace Real EM] [FiniteDimensional Real EM]
  [NeZero (Module.finrank Real EM)]
variable {HM : Type uHM} [TopologicalSpace HM]
variable {IM : ModelWithCorners Real EM HM} [IM.Boundaryless]
variable {MM : Type uM} [PseudoMetricSpace MM] [ChartedSpace HM MM]
  [IsManifold IM ∞ MM] [T2Space MM] [SigmaCompactSpace MM]
variable {DM : RealTimeInterval}

omit [NeZero (Module.finrank ℝ EM)] [SigmaCompactSpace MM] in
theorem exists_contMDiffOn_lCost_upper_support_gradient_hess_le_index
    (S : SolutionOn (I := IM) (M := MM) DM)
    (hS : IsSolutionOn (I := IM) S) (K T : Real) (x : MM)
    {Z : TangentSpace IM x} {tau s0 : Real}
    (hmin : (Z, tau) ∈ lMinDomain (E := EM) (I := IM) S T x)
    (hreg : Icc (T - tau) T ⊆ DM.regular)
    (hRm : ∀ q ∈ Icc (T - tau) T, ∀ z : MM,
      normSq0S (I := IM) (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K)
    (hs00 : 0 < s0) (hs0b : s0 < Real.sqrt tau) :
    ∃ U : Set MM, IsOpen U ∧ lExp S T x Z tau ∈ U ∧
      ∃ F : MM → Real,
        ContMDiffOn IM 𝓘(Real, Real) ∞ F U ∧
          F (lExp S T x Z tau) =
            lCost S T x (lExp S T x Z tau) tau ∧
          (∀ y ∈ U, lCost S T x y tau ≤ F y) ∧
          gradientFun (I := IM) (S.base.metric (T - tau)) F
            (lExp S T x Z tau) =
              lVelocity (I := IM) (lRegularizedCurve S T x Z) (Real.sqrt tau) ∧
          ∀ (W : ∀ s, TangentSpace IM (lRegularizedCurve S T x Z s))
            (Omega : Set Real), IsOpen Omega →
            Icc (0 : Real) (Real.sqrt tau) ⊆ Omega →
            ContMDiffOn 𝓘(Real, Real) IM.tangent (8 : Nat)
              (fun s : Real ↦
                (TotalSpace.mk' EM (E := (TangentSpace IM : MM → Type _))
                  (lRegularizedCurve S T x Z s) (W s) :
                    TangentBundle IM MM)) Omega →
            W s0 = 0 →
            hessFun (I := IM) (S.base.metric (T - tau)) F
                (lExp S T x Z tau) (W (Real.sqrt tau)) (W (Real.sqrt tau)) ≤
              2 * lRegularizedIndex S T (lRegularizedCurve S T x Z) W W
                s0 (Real.sqrt tau) := by
  let gamma : Real → MM := lRegularizedCurve S T x Z
  let b : Real := Real.sqrt tau
  let x0 : MM := gamma s0
  let A0 : TangentSpace IM x0 := lVelocity (I := IM) gamma s0
  have htau : 0 < tau := lMinDomain_pos S T x Z tau hmin
  have hb0 : 0 < b := by
    simpa only [b] using Real.sqrt_pos.2 htau
  have hb2 : b ^ 2 = tau := by
    simpa only [b] using Real.sq_sqrt htau.le
  have hs0b' : s0 < b := by simpa only [b] using hs0b
  obtain ⟨V, hVopen, hA0V, Ktime, hKopen, hKconn, h0K, hs0K,
      hbK, alpha, halpha, hcurves, hinj⟩ :=
    exists_lRegularizedGeodesicFamily_with_injective_endpoint_mfderiv
      (E := EM) (I := IM) S hS K T x hmin hreg hRm
      hs00 hs0b
  have hbdom : b ∈ lRegularizedDomain S T x Z := by
    have hpos : (Z, tau) ∈ lExpPosDom S T x :=
      ((mem_lMinDomain S T x Z tau).1 hmin).1
    simpa only [b] using
      ((mem_lExpPosDom S T x Z tau).1 hpos).2.2
  let J : Set Real := lRegularizedDomain S T x Z
  have hJopen : IsOpen J := by
    simpa only [J] using lRegularizedDomain_isOpen S T x Z
  have hJconn : IsPreconnected J := by
    simpa only [J] using lRegularizedDomain_preconn S T x Z
  have h0J : 0 ∈ J := by
    simpa only [J] using lRegularizedDomain_segment S T x Z hbdom le_rfl hb0.le
  have hs0J : s0 ∈ J := by
    simpa only [J] using
      lRegularizedDomain_segment S T x Z hbdom hs00.le hs0b'.le
  have hbJ : b ∈ J := by simpa only [J] using hbdom
  have hgamma : IsLRegularizedGeodesicOn S T gamma J := by
    intro r hr
    have hrdom : r ∈ lRegularizedDomain S T x Z := by simpa only [J] using hr
    obtain ⟨L, hLopen, hLconn, h0L, hrL, hchosen⟩ :=
      lRegularizedChosen_spec S T x Z hrdom
    have heqOn : Set.EqOn gamma (lRegularizedChosen S T x Z hrdom) L := by
      simpa only [gamma] using
        lRegularizedCurve_eqOn S hS T hLopen hLconn h0L hchosen
    have heq : gamma =ᶠ[nhds r] lRegularizedChosen S T x Z hrdom :=
      heqOn.eventuallyEq_of_mem (hLopen.mem_nhds hrL)
    exact lRegularizedData_congr S T r heq (hchosen.2.2 r hrL)
  have hcenterEq : Set.EqOn (fun r ↦ alpha (A0, r)) gamma
      (Ktime ∩ J) :=
    lRegularizedSolution_eqOn S hS T hKopen hKconn hs0K hJopen hJconn hs0J
      (hcurves A0 hA0V).2.2 hgamma
      (by simpa only [x0] using (hcurves A0 hA0V).1)
      (by simpa only [A0] using (hcurves A0 hA0V).2.1)
  have hsegK : Icc (0 : Real) b ⊆ Ktime :=
    hKconn.ordConnected.out h0K hbK
  have hsegJ : Icc (0 : Real) b ⊆ J :=
    hJconn.ordConnected.out h0J hbJ
  have hcenterEnd : alpha (A0, b) = lExp S T x Z tau := by
    calc
      alpha (A0, b) = gamma b := hcenterEq ⟨hbK, hbJ⟩
      _ = lExp S T x Z tau := by simp only [gamma, b, lExp]
  let hloc := Coordinates.isLocalDiffeomorphAt_slice_of_mfderiv_injective
    hVopen hA0V hbK halpha hinj
  have hregFamily : ∀ q ∈ V ×ˢ Ktime, T - q.2 ^ 2 ∈ DM.regular := by
    intro q hq
    exact ((hcurves q.1 hq.1).2.2 q.2 hq.2).1
  obtain ⟨U0, hU0open, hzU0, F0, hF0smooth, hF0eq⟩ :=
    exists_contMDiffOn_lRegularizedAction_endpointBranch
      S hS T s0 b hs0b' hVopen hA0V hKopen
      hKconn hs0K hbK halpha hregFamily hinj
  rw [hcenterEnd] at hzU0
  let U : Set MM := U0 ∩
    (hloc.localInverse.source ∩ hloc.localInverse ⁻¹' V)
  have hbranchOpen : IsOpen
      (hloc.localInverse.source ∩ hloc.localInverse ⁻¹' V) :=
    hloc.contMDiffOn_localInverse.continuousOn.isOpen_inter_preimage
      hloc.localInverse_open_source hVopen
  have hUopen : IsOpen U := hU0open.inter hbranchOpen
  have hzSource : lExp S T x Z tau ∈ hloc.localInverse.source := by
    rw [← hcenterEnd]
    exact hloc.localInverse_mem_source
  have hinv0 : hloc.localInverse (lExp S T x Z tau) = A0 := by
    rw [← hcenterEnd]
    exact hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hzU : lExp S T x Z tau ∈ U := by
    refine ⟨hzU0, hzSource, ?_⟩
    change hloc.localInverse (lExp S T x Z tau) ∈ V
    rw [hinv0]
    exact hA0V
  let F : MM → Real := fun y ↦ lRegularizedAction S T gamma 0 s0 + F0 y
  have hFsmooth : ContMDiffOn IM 𝓘(Real, Real) ∞ F U := by
    exact contMDiffOn_const.add
      (hF0smooth.mono fun _ hy ↦ hy.1)
  have hregSq : ∀ s ∈ Icc (0 : Real) b,
      T - s ^ 2 ∈ DM.regular := by
    intro s hs
    apply hreg
    rw [← hb2]
    have hs2 : s ^ 2 ≤ b ^ 2 := (sq_le_sq₀ hs.1 hb0.le).2 hs.2
    constructor <;> linarith [sq_nonneg s]
  have hRmSq : ∀ q ∈ Icc (T - b ^ 2) T, ∀ z : MM,
      normSq0S (I := IM) (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K := by
    simpa only [hb2] using hRm
  have hgammaC1 : ContMDiffOn 𝓘(Real, Real) IM 1 gamma
      (Icc (0 : Real) b) := by
    simpa only [gamma] using lRegularizedCurve_c1On S hS T x Z hbdom
  have hheadC1 : ContMDiffOn 𝓘(Real, Real) IM 1 gamma
      (Icc (0 : Real) s0) :=
    hgammaC1.mono fun s hs ↦ ⟨hs.1, hs.2.trans hs0b'.le⟩
  have htailC1 : ContMDiffOn 𝓘(Real, Real) IM 1 gamma
      (Icc s0 b) :=
    hgammaC1.mono fun s hs ↦ ⟨hs00.le.trans hs.1, hs.2⟩
  have hheadInt := intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one
    (I := IM) S hS.smoothMetric
    ⟨hS.scalarCont⟩ T 0 s0 hs00.le gamma hheadC1
    (fun s hs ↦ hregSq s ⟨hs.1, hs.2.trans hs0b'.le⟩)
  have htailInt := intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one
    (I := IM) S hS.smoothMetric
    ⟨hS.scalarCont⟩ T s0 b hs0b'.le gamma htailC1
    (fun s hs ↦ hregSq s ⟨hs00.le.trans hs.1, hs.2⟩)
  have hactionAdd := lRegularizedAction_add (I := IM) S T gamma 0 s0 b
    hheadInt htailInt
  have htailEq : lRegularizedAction S T (fun r ↦ alpha (A0, r)) s0 b =
      lRegularizedAction S T gamma s0 b := by
    apply lRegularizedAction_congr (I := IM) S T
    intro s hs
    have hs' : s ∈ Ioo s0 b := by
      simpa only [uIoo_of_le hs0b'.le] using hs
    have hsI : s ∈ Icc (0 : Real) b :=
      ⟨hs00.le.trans hs'.1.le, hs'.2.le⟩
    exact hcenterEq ⟨hsegK hsI, hsegJ hsI⟩
  have hfullCost : lRegularizedAction S T gamma 0 b =
      lCost S T x (lExp S T x Z tau) tau := by
    have hvec := (mem_lMinDomain S T x Z tau).1 hmin
    calc
      lRegularizedAction S T gamma 0 b =
          lLength S T (squareRootReparametrization gamma) 0 tau := by
        simpa only [gamma, b] using
          (lLength_squareRootReparametrization_eq_lRegularizedAction
            (I := IM) S T gamma tau htau.le).symm
      _ = lCost S T x (lExp S T x Z tau) tau := by
        change lLength S T (squareRootReparametrization (lRegularizedCurve S T x Z)) 0 tau =
          lCost S T x (lRegularizedCurve S T x Z (Real.sqrt tau)) tau
        exact hvec.2
  have hF0center := hF0eq (lExp S T x Z tau) hzU0
  have hFcenter : F (lExp S T x Z tau) =
      lCost S T x (lExp S T x Z tau) tau := by
    rw [show F (lExp S T x Z tau) =
      lRegularizedAction S T gamma 0 s0 + F0 (lExp S T x Z tau) by rfl,
      hF0center]
    simp only [hinv0]
    rw [htailEq, hactionAdd, hfullCost]
  have hstart : ∀ A ∈ V, alpha (A, s0) = alpha (A0, s0) := by
    intro A hA
    exact (hcurves A hA).1.trans (hcurves A0 hA0V).1.symm
  obtain ⟨G, _, hcenterG, _, _, _, hbranchGrad⟩ :=
    exists_gradient_lRegularizedAction_endpointBranch
      (I := IM) S hS T s0 b hs0b' hVopen hA0V hKopen hKconn hs0K hbK
      hstart halpha hregFamily
      (fun A hA s hs ↦ (hcurves A hA).2.2 s (hsegK ⟨hs00.le.trans hs.1, hs.2⟩)
        |>.2.2.2) hinj
  have hgrad0 := hbranchGrad (alpha (A0, b)) hcenterG
  change gradientFun (I := IM) (S.base.metric (T - b ^ 2))
    (fun y ↦ lRegularizedAction S T (fun s ↦ alpha (hloc.localInverse y, s)) s0 b)
    (alpha (A0, b)) = lVelocity (I := IM)
      (fun s ↦ alpha (hloc.localInverse (alpha (A0, b)), s)) b at hgrad0
  rw [hloc.localInverse_left_inv hloc.localInverse_mem_target] at hgrad0
  rw [hb2, hcenterEnd] at hgrad0
  have hcenterGerm : (fun s ↦ alpha (A0, s)) =ᶠ[nhds b] gamma :=
    hcenterEq.eventuallyEq_of_mem ((hKopen.inter hJopen).mem_nhds ⟨hbK, hbJ⟩)
  have hvelocity : lVelocity (I := IM) (fun s ↦ alpha (A0, s)) b =
      lVelocity (I := IM) gamma b := by
    unfold lVelocity
    rw [hcenterGerm.mfderiv_eq (I := 𝓘(Real, Real)) (I' := IM)]
    rfl
  have hF0germ : F0 =ᶠ[nhds (lExp S T x Z tau)]
      (fun y ↦ lRegularizedAction S T
        (fun s ↦ alpha (hloc.localInverse y, s)) s0 b) := by
    filter_upwards [hU0open.mem_nhds hzU0] with y hy
    exact hF0eq y hy
  have hgradF0 : gradientFun (I := IM) (S.base.metric (T - tau)) F0
      (lExp S T x Z tau) = gradientFun (I := IM) (S.base.metric (T - tau))
        (fun y ↦ lRegularizedAction S T
          (fun s ↦ alpha (hloc.localInverse y, s)) s0 b) (lExp S T x Z tau) := by
    have hmv : (mvfderiv (I := IM) F0 (lExp S T x Z tau)).toLinearMap =
        (mvfderiv (I := IM) (fun y ↦ lRegularizedAction S T
          (fun s ↦ alpha (hloc.localInverse y, s)) s0 b) (lExp S T x Z tau)).toLinearMap := by
      apply LinearMap.ext
      intro Y
      change mvfderiv (I := IM) F0 (lExp S T x Z tau) Y =
        mvfderiv (I := IM) (fun y ↦ lRegularizedAction S T
          (fun s ↦ alpha (hloc.localInverse y, s)) s0 b) (lExp S T x Z tau) Y
      rw [DifferentialGeometry.mvfderiv_real_eq_mfderiv,
        DifferentialGeometry.mvfderiv_real_eq_mfderiv,
        hF0germ.mfderiv_eq (I := IM) (I' := 𝓘(Real, Real))]
      rw [hF0germ.self_of_nhds]
      simp [tangentSpaceCast]
    exact congrArg (metricSharp (I := IM) (S.base.metric (T - tau))
      (lExp S T x Z tau)) hmv
  have hF0diff : MDifferentiableAt IM 𝓘(Real, Real) F0 (lExp S T x Z tau) :=
    (hF0smooth (lExp S T x Z tau) hzU0).contMDiffAt (hU0open.mem_nhds hzU0)
      |>.mdifferentiableAt (by simp)
  have hgradF : gradientFun (I := IM) (S.base.metric (T - tau)) F
      (lExp S T x Z tau) = lVelocity (I := IM) gamma b := by
    change gradientFun (I := IM) (S.base.metric (T - tau))
      (fun y ↦ lRegularizedAction S T gamma 0 s0 + F0 y) (lExp S T x Z tau) = _
    rw [gradientFun_add _ mdifferentiableAt_const hF0diff,
      gradientFun_const, zero_add, hgradF0]
    exact hgrad0.trans hvelocity
  refine ⟨U, hUopen, hzU, F, hFsmooth, hFcenter, ?_, hgradF, ?_⟩
  · intro y hy
    have hy0 : y ∈ U0 := hy.1
    have hySource : y ∈ hloc.localInverse.source := hy.2.1
    have hyV : hloc.localInverse y ∈ V := hy.2.2
    let A : EM := hloc.localInverse y
    let beta : Real → MM := fun s ↦ alpha (A, s)
    have hbetaInf : ContMDiffOn 𝓘(Real, Real) IM ∞ beta
        (Icc s0 b) := by
      have hpair : ContMDiff 𝓘(Real, Real)
          (𝓘(Real, EM).prod 𝓘(Real, Real)) ∞
          (fun s : Real ↦ (A, s)) := contMDiff_const.prodMk contMDiff_id
      apply halpha.comp hpair.contMDiffOn
      intro s hs
      exact ⟨by simpa only [A] using hyV,
        hsegK ⟨hs00.le.trans hs.1, hs.2⟩⟩
    have hbeta : ContMDiffOn 𝓘(Real, Real) IM 1 beta
        (Icc s0 b) := hbetaInf.of_le (by norm_num)
    have hnode : gamma s0 = beta s0 := by
      simpa only [beta, A, x0] using
        ((hcurves (hloc.localInverse y) hyV).1).symm
    have hend : beta b = y := by
      simpa only [beta, A, hloc] using
        hloc.localInverse_right_inv hySource
    have hbdd := lRegularizedCosts_bdd_rm (I := IM) S hS K T 0 b
      (by norm_num) hb0.le (by simpa only [hb2] using hreg) hRmSq x y
    have hle := lCost_le_join_bdd (I := IM) S hS T b hb0 x y
      hs00 hs0b' hbdd hregSq gamma beta hheadC1 hbeta hnode
      (by simpa only [gamma] using lRegularizedCurve_zero S T x Z) hend
    have hF0y := hF0eq y hy0
    change lCost S T x y tau ≤
      lRegularizedAction S T gamma 0 s0 + F0 y
    rw [hF0y]
    simpa only [hloc, A, beta, hb2] using hle
  · intro W Omega hOmega hOmegaSegment hW hWa
    let beta : Real → MM := fun s ↦ alpha (A0, s)
    let Wb : ∀ s, TangentSpace IM (beta s) := fun s ↦ (W s : EM)
    let Omega' : Set Real := (Ktime ∩ J) ∩ Omega
    have hOmega' : IsOpen Omega' := (hKopen.inter hJopen).inter hOmega
    have hOmega'Segment : Icc (0 : Real) b ⊆ Omega' := by
      intro s hs
      exact ⟨⟨hsegK hs, hsegJ hs⟩, hOmegaSegment hs⟩
    have hWb : ContMDiffOn 𝓘(Real, Real) IM.tangent (8 : Nat)
        (fun s : Real ↦
          (TotalSpace.mk' EM (E := (TangentSpace IM : MM → Type _))
            (beta s) (Wb s) : TangentBundle IM MM)) Omega' := by
      apply (hW.mono (t := Omega') (fun s hs ↦ hs.2)).congr
      intro s hs
      have heq : beta s = gamma s := hcenterEq hs.1
      change (TotalSpace.mk' EM (beta s) (Wb s) : TangentBundle IM MM) =
        TotalSpace.mk' EM (gamma s) (W s)
      dsimp only [Wb]
      rw [heq]
    have hcenter : ∀ s ∈ Icc (0 : Real) b, beta =ᶠ[nhds s] gamma := by
      intro s hs
      exact hcenterEq.eventuallyEq_of_mem
        ((hKopen.inter hJopen).mem_nhds ⟨hsegK hs, hsegJ hs⟩)
    have hgeo : IsLRegularizedCurveOn S T gamma (uIcc (0 : Real) b) x Z := by
      simpa only [gamma] using
        lRegularizedCurve_isLRegularizedCurveOn (I := IM) S hS T x Z hb0 hbdom
    have hminGamma : ∀ delta : Real → MM,
        ContMDiff 𝓘(Real, Real) IM 1 delta →
        delta 0 = gamma 0 → delta b = gamma b →
        lRegularizedAction S T gamma 0 b ≤ lRegularizedAction S T delta 0 b := by
      intro delta hdelta hd0 hdb
      simpa only [gamma, b] using
        lMinimizingVector_min_rm (I := IM) S hS K T x hmin hreg hRm
          delta hdelta hd0 hdb
    have hWba : Wb s0 = 0 := hWa
    have hhess := hessFun_lRegularizedAction_endpointBranch_le_index
      (I := IM) S hS T s0 b hs00 hs0b' hgeo hminGamma
      hVopen hA0V hKopen hKconn h0K hbK hstart halpha hregFamily
      (fun A hA s hs ↦ (hcurves A hA).2.2 s hs |>.2.2.2)
      hcenter hinj (Wb b) Wb hOmega' hOmega'Segment hWb hWba rfl
    have hindex : lRegularizedIndex S T beta Wb Wb s0 b =
        lRegularizedIndex S T gamma W W s0 b := by
      apply lRegularizedIndex_congr_of_eventuallyEq (I := IM) S T Wb Wb W W s0 b
      · intro s hs
        have hs' : s ∈ Ioo s0 b := by
          simpa only [uIoo_of_le hs0b'.le] using hs
        exact hcenter s ⟨hs00.le.trans hs'.1.le, hs'.2.le⟩
      · exact fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl
      · exact fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl
    have hFhess : hessFun (I := IM) (S.base.metric (T - tau)) F
        (lExp S T x Z tau) =
        hessFun (I := IM) (S.base.metric (T - tau))
          (fun y ↦ lRegularizedAction S T
            (fun s ↦ alpha (hloc.localInverse y, s)) s0 b)
          (lExp S T x Z tau) := by
      exact (DifferentialGeometry.Geometry.Connection.hessFun_add_const
        (I := IM) (S.base.metric (T - tau))
        (lRegularizedAction S T gamma 0 s0) hU0open hF0smooth hzU0).trans
          (hessFun_congr (I := IM) (S.base.metric (T - tau)) hF0germ)
    rw [hFhess]
    change hessFun (I := IM) (S.base.metric (T - tau))
      (fun y ↦ lRegularizedAction S T
        (fun s ↦ alpha (hloc.localInverse y, s)) s0 b)
        (lExp S T x Z tau) (W b) (W b) ≤
      2 * lRegularizedIndex S T gamma W W s0 b
    rw [← hindex]
    change hessFun (I := IM) (S.base.metric (T - b ^ 2))
      (fun y ↦ lRegularizedAction S T
        (fun s ↦ alpha (hloc.localInverse y, s)) s0 b)
        (alpha (A0, b)) (W b) (W b) ≤
      2 * lRegularizedIndex S T beta Wb Wb s0 b at hhess
    rw [hb2, hcenterEnd] at hhess
    exact hhess

omit [NeZero (Module.finrank ℝ EM)] [SigmaCompactSpace MM] in
theorem exists_contMDiffOn_lCost_upper_support_hess_le_index
    (S : SolutionOn (I := IM) (M := MM) DM)
    (hS : IsSolutionOn (I := IM) S) (K T : Real) (x : MM)
    {Z : TangentSpace IM x} {tau s0 : Real}
    (hmin : (Z, tau) ∈ lMinDomain (E := EM) (I := IM) S T x)
    (hreg : Icc (T - tau) T ⊆ DM.regular)
    (hRm : ∀ q ∈ Icc (T - tau) T, ∀ z : MM,
      normSq0S (I := IM) (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K)
    (hs00 : 0 < s0) (hs0b : s0 < Real.sqrt tau) :
    ∃ U : Set MM, IsOpen U ∧ lExp S T x Z tau ∈ U ∧
      ∃ F : MM → Real,
        ContMDiffOn IM 𝓘(Real, Real) ∞ F U ∧
          F (lExp S T x Z tau) =
            lCost S T x (lExp S T x Z tau) tau ∧
          (∀ y ∈ U, lCost S T x y tau ≤ F y) ∧
          ∀ (W : ∀ s, TangentSpace IM (lRegularizedCurve S T x Z s))
            (Omega : Set Real), IsOpen Omega →
            Icc (0 : Real) (Real.sqrt tau) ⊆ Omega →
            ContMDiffOn 𝓘(Real, Real) IM.tangent (8 : Nat)
              (fun s : Real ↦
                (TotalSpace.mk' EM (E := (TangentSpace IM : MM → Type _))
                  (lRegularizedCurve S T x Z s) (W s) :
                    TangentBundle IM MM)) Omega →
            W s0 = 0 →
            hessFun (I := IM) (S.base.metric (T - tau)) F
                (lExp S T x Z tau) (W (Real.sqrt tau)) (W (Real.sqrt tau)) ≤
              2 * lRegularizedIndex S T (lRegularizedCurve S T x Z) W W
                s0 (Real.sqrt tau) := by
  obtain ⟨U, hUopen, hyU, F, hFsm, hcontact, hupper, hgrad, hindex⟩ :=
    exists_contMDiffOn_lCost_upper_support_gradient_hess_le_index
      S hS K T x hmin hreg hRm hs00 hs0b
  exact ⟨U, hUopen, hyU, F, hFsm, hcontact, hupper, hindex⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/UpperSupport/GradientIndex.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/UpperSupport/HamiltonGradientTrace.lean ======
section



noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open scoped BigOperators Manifold ContDiff _root_.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
  [TopologicalSpace H] {I : ModelWithCorners Real E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

theorem exists_contMDiffOn_lCost_upper_support_gradient_hess_trace_le_hamilton
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (K T : Real) (x : M) {Z : TangentSpace I x} {tau a : Real}
    (hmin : (Z, tau) ∈ lMinDomain S T x)
    (hreg : Icc (T - tau) T ⊆ D.regular)
    (hRm : ∀ q ∈ Icc (T - tau) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K)
    (ha : 0 < a) (hab : a < Real.sqrt tau) :
    ∃ (P : Fin (Module.finrank Real E) →
      ∀ s, TangentSpace I (lRegularizedCurve S T x Z s)) (Omega : Set Real),
      IsOpen Omega ∧ Icc (0 : Real) (Real.sqrt tau) ⊆ Omega ∧
      (∀ i, ContMDiffOn 𝓘(Real, Real) I.tangent ∞
        (fun s : Real ↦
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (lRegularizedCurve S T x Z s) (P i s) : TangentBundle I M)) Omega) ∧
      (∀ i, IsLAdapted S T (lRegularizedCurve S T x Z) (P i) Omega) ∧
      (∀ i j, (S.base.metric (T - tau)).inner (lExp S T x Z tau)
        (P i (Real.sqrt tau)) (P j (Real.sqrt tau)) = if i = j then 1 else 0) ∧
      ∃ U : Set M, IsOpen U ∧ lExp S T x Z tau ∈ U ∧
        ∃ F : M → Real, ContMDiffOn I 𝓘(Real, Real) ∞ F U ∧
          F (lExp S T x Z tau) = lCost S T x (lExp S T x Z tau) tau ∧
          (∀ y ∈ U, lCost S T x y tau ≤ F y) ∧
          gradientFun (I := I) (S.base.metric (T - tau)) F
            (lExp S T x Z tau) =
              lVelocity (I := I) (lRegularizedCurve S T x Z) (Real.sqrt tau) ∧
          (∑ i : Fin (Module.finrank Real E),
            hessFun (I := I) (S.base.metric (T - tau)) F (lExp S T x Z tau)
              (P i (Real.sqrt tau)) (P i (Real.sqrt tau))) ≤
            (Module.finrank Real E : Real) / (Real.sqrt tau - a) -
              2 * Real.sqrt tau * S.scalar (T - tau) (lExp S T x Z tau) -
              lKTail S T (lRegularizedCurve S T x Z) a (Real.sqrt tau) /
                (Real.sqrt tau - a) ^ 2 := by
  let b : Real := Real.sqrt tau
  have htau : 0 < tau := lMinDomain_pos S T x Z tau hmin
  have hb : 0 < b := Real.sqrt_pos.mpr htau
  have hb2 : b ^ 2 = tau := Real.sq_sqrt htau.le
  have hab' : a < b := hab
  have hEnd : lRegularizedCurve S T x Z b = lExp S T x Z tau := rfl
  have hbdom : b ∈ lRegularizedDomain S T x Z := by
    have hpos := ((mem_lMinDomain S T x Z tau).mp hmin).1
    exact ((mem_lExpPosDom S T x Z tau).mp hpos).2.2
  obtain ⟨P, Omega, hOmega, hsegment, hPsm, hDP, hON⟩ :=
    exists_lRegularizedCurve_adaptedFrame (I := I) S hS T x hb hbdom
  obtain ⟨U, hUopen, hyU, F, hFsm, hcontact, hupper, hgrad, hcompare⟩ :=
    exists_contMDiffOn_lCost_upper_support_gradient_hess_le_index
      (IM := I) S hS K T x hmin hreg hRm ha hab
  have hP8 : ∀ i, ContMDiffOn 𝓘(Real, Real) I.tangent (8 : Nat)
      (fun s : Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (lRegularizedCurve S T x Z s) (P i s) : TangentBundle I M)) Omega :=
    fun i ↦ (hPsm i).of_le (by decide : (8 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  have htrace := lRegularizedIndex_trace_linear_cutoff_eq_hamilton
    (I := I) S hS T x Z a b ha hab hbdom P hOmega hsegment
    (fun i ↦ (hP8 i).of_le (by decide : (2 : WithTop ℕ∞) ≤ (8 : WithTop ℕ∞)))
    (fun i s hs ↦ hDP i s (hsegment ⟨ha.le.trans hs.1, hs.2⟩)) hON
  have hONtau : ∀ i j, (S.base.metric (T - tau)).inner (lExp S T x Z tau)
      (P i b) (P j b) = if i = j then 1 else 0 := by
    intro i j
    rw [← hEnd, ← hb2]
    exact hON i j
  refine ⟨P, Omega, hOmega, hsegment, hPsm, hDP, hONtau,
    U, hUopen, hyU, F, hFsm, hcontact, hupper, hgrad, ?_⟩
  let W : Fin (Module.finrank Real E) →
      ∀ s, TangentSpace I (lRegularizedCurve S T x Z s) :=
    fun i s ↦ ((s - a) / (b - a)) • P i s
  have hcutoff : ContMDiff 𝓘(Real, Real) 𝓘(Real, Real) (8 : Nat)
      (fun s : Real ↦ (s - a) / (b - a)) :=
    (contMDiff_id.sub contMDiff_const).div_const (b - a)
  have hWsm : ∀ i, ContMDiffOn 𝓘(Real, Real) I.tangent (8 : Nat)
      (fun s : Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (lRegularizedCurve S T x Z s) (W i s) : TangentBundle I M)) Omega :=
    fun i ↦ hcutoff.contMDiffOn.smul_bundle (hP8 i)
  have hWa : ∀ i, W i a = 0 := by
    intro i
    simp only [W, sub_self, zero_div, zero_smul]
  have hWb : ∀ i, W i b = P i b := by
    intro i
    change ((b - a) / (b - a)) • P i b = P i b
    rw [div_self (sub_ne_zero.mpr hab'.ne'), one_smul]
  have hsum : (∑ i : Fin (Module.finrank Real E),
      hessFun (I := I) (S.base.metric (T - tau)) F (lExp S T x Z tau)
        (P i b) (P i b)) ≤
      2 * ∑ i : Fin (Module.finrank Real E),
        lRegularizedIndex S T (lRegularizedCurve S T x Z) (W i) (W i) a b := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi := hcompare (W i) Omega hOmega hsegment (hWsm i) (hWa i)
    change hessFun (I := I) (S.base.metric (T - tau)) F (lExp S T x Z tau)
      (W i b) (W i b) ≤
        2 * lRegularizedIndex S T (lRegularizedCurve S T x Z) (W i) (W i) a b at hi
    rw [hWb i] at hi
    exact hi
  have htrace' : 2 * (∑ i : Fin (Module.finrank Real E),
      lRegularizedIndex S T (lRegularizedCurve S T x Z) (W i) (W i) a b) =
      (Module.finrank Real E : Real) / (b - a) -
        2 * b * S.scalar (T - tau) (lExp S T x Z tau) -
        lKTail S T (lRegularizedCurve S T x Z) a b / (b - a) ^ 2 := by
    rw [hb2, hEnd] at htrace
    exact htrace
  exact hsum.trans_eq htrace'

theorem exists_contMDiffOn_lCost_upper_support_hess_trace_le_hamilton
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (K T : Real) (x : M) {Z : TangentSpace I x} {tau a : Real}
    (hmin : (Z, tau) ∈ lMinDomain S T x)
    (hreg : Icc (T - tau) T ⊆ D.regular)
    (hRm : ∀ q ∈ Icc (T - tau) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K)
    (ha : 0 < a) (hab : a < Real.sqrt tau) :
    ∃ (P : Fin (Module.finrank Real E) →
      ∀ s, TangentSpace I (lRegularizedCurve S T x Z s)) (Omega : Set Real),
      IsOpen Omega ∧ Icc (0 : Real) (Real.sqrt tau) ⊆ Omega ∧
      (∀ i, ContMDiffOn 𝓘(Real, Real) I.tangent ∞
        (fun s : Real ↦
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (lRegularizedCurve S T x Z s) (P i s) : TangentBundle I M)) Omega) ∧
      (∀ i, IsLAdapted S T (lRegularizedCurve S T x Z) (P i) Omega) ∧
      (∀ i j, (S.base.metric (T - tau)).inner (lExp S T x Z tau)
        (P i (Real.sqrt tau)) (P j (Real.sqrt tau)) = if i = j then 1 else 0) ∧
      ∃ U : Set M, IsOpen U ∧ lExp S T x Z tau ∈ U ∧
        ∃ F : M → Real, ContMDiffOn I 𝓘(Real, Real) ∞ F U ∧
          F (lExp S T x Z tau) = lCost S T x (lExp S T x Z tau) tau ∧
          (∀ y ∈ U, lCost S T x y tau ≤ F y) ∧
          (∑ i : Fin (Module.finrank Real E),
            hessFun (I := I) (S.base.metric (T - tau)) F (lExp S T x Z tau)
              (P i (Real.sqrt tau)) (P i (Real.sqrt tau))) ≤
            (Module.finrank Real E : Real) / (Real.sqrt tau - a) -
              2 * Real.sqrt tau * S.scalar (T - tau) (lExp S T x Z tau) -
              lKTail S T (lRegularizedCurve S T x Z) a (Real.sqrt tau) /
                (Real.sqrt tau - a) ^ 2 := by
  obtain ⟨P, Omega, hOmega, hsegment, hPsm, hDP, hON,
      U, hUopen, hyU, F, hFsm, hcontact, hupper, hgrad, htrace⟩ :=
    exists_contMDiffOn_lCost_upper_support_gradient_hess_trace_le_hamilton
      (I := I) S hS K T x hmin hreg hRm ha hab
  exact ⟨P, Omega, hOmega, hsegment, hPsm, hDP, hON,
    U, hUopen, hyU, F, hFsm, hcontact, hupper, htrace⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/UpperSupport/HamiltonGradientTrace.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/UpperSupport/GradientEnergy.lean ======
section



noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open scoped BigOperators Manifold ContDiff _root_.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
  [TopologicalSpace H] {I : ModelWithCorners Real E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

theorem exists_contMDiffOn_lCost_upper_support_gradient_hess_trace_lt_energy
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (K T : Real) (x : M) {Z : TangentSpace I x} {tau : Real}
    (hmin : (Z, tau) ∈ lMinDomain S T x)
    (hreg : Icc (T - tau) T ⊆ D.regular)
    (hRm : ∀ q ∈ Icc (T - tau) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K)
    {epsilon : Real} (hepsilon : 0 < epsilon) :
    ∃ (P : Fin (Module.finrank Real E) →
      ∀ s, TangentSpace I (lRegularizedCurve S T x Z s)) (Omega : Set Real),
      IsOpen Omega ∧ Icc (0 : Real) (Real.sqrt tau) ⊆ Omega ∧
      (∀ i, ContMDiffOn 𝓘(Real, Real) I.tangent ∞
        (fun s : Real ↦
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (lRegularizedCurve S T x Z s) (P i s) : TangentBundle I M)) Omega) ∧
      (∀ i, IsLAdapted S T (lRegularizedCurve S T x Z) (P i) Omega) ∧
      (∀ i j, (S.base.metric (T - tau)).inner (lExp S T x Z tau)
        (P i (Real.sqrt tau)) (P j (Real.sqrt tau)) = if i = j then 1 else 0) ∧
      ∃ U : Set M, IsOpen U ∧ lExp S T x Z tau ∈ U ∧
        ∃ F : M → Real, ContMDiffOn I 𝓘(Real, Real) ∞ F U ∧
          F (lExp S T x Z tau) = lCost S T x (lExp S T x Z tau) tau ∧
          (∀ y ∈ U, lCost S T x y tau ≤ F y) ∧
          gradientFun (I := I) (S.base.metric (T - tau)) F
            (lExp S T x Z tau) =
              lVelocity (I := I) (lRegularizedCurve S T x Z) (Real.sqrt tau) ∧
          (∑ i : Fin (Module.finrank Real E),
            hessFun (I := I) (S.base.metric (T - tau)) F (lExp S T x Z tau)
              (P i (Real.sqrt tau)) (P i (Real.sqrt tau))) <
            (Module.finrank Real E : Real) / Real.sqrt tau -
              Real.sqrt tau * S.scalar (T - tau) (lExp S T x Z tau) -
              lCost S T x (lExp S T x Z tau) tau / (2 * tau) +
              (S.base.metric (T - tau)).inner (lExp S T x Z tau)
                (lVelocity (I := I) (lRegularizedCurve S T x Z) (Real.sqrt tau))
                (lVelocity (I := I) (lRegularizedCurve S T x Z) (Real.sqrt tau)) /
                  (4 * Real.sqrt tau) + epsilon := by
  let b : Real := Real.sqrt tau
  let gamma : Real → M := lRegularizedCurve S T x Z
  have htau : 0 < tau := lMinDomain_pos S T x Z tau hmin
  have hb : 0 < b := Real.sqrt_pos.mpr htau
  have hb2 : b ^ 2 = tau := Real.sq_sqrt htau.le
  have hEnd : gamma b = lExp S T x Z tau := rfl
  have hbdom : b ∈ lRegularizedDomain S T x Z := by
    have hpos := ((mem_lMinDomain S T x Z tau).mp hmin).1
    exact ((mem_lExpPosDom S T x Z tau).mp hpos).2.2
  let B : Real → Real := fun a ↦
    (Module.finrank Real E : Real) / (b - a) -
      2 * b * S.scalar (T - tau) (lExp S T x Z tau) -
      lKTail S T gamma a b / (b - a) ^ 2
  let C : Real := (Module.finrank Real E : Real) / b -
    2 * b * S.scalar (T - tau) (lExp S T x Z tau) -
    lK S T gamma b / b ^ 2
  have hid : Tendsto (fun a : Real ↦ a) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    tendsto_inf_left tendsto_id
  have hdenom : Tendsto (fun a : Real ↦ b - a)
      (nhdsWithin 0 (Ioi 0)) (nhds b) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := b)).sub hid
  have htail := lKTail_tendsto (I := I) S hS T x Z hb hbdom
  have hB : Tendsto B (nhdsWithin 0 (Ioi 0)) (nhds C) :=
    ((tendsto_const_nhds.div hdenom hb.ne').sub tendsto_const_nhds).sub
      (htail.div (hdenom.pow 2) (pow_ne_zero 2 hb.ne'))
  have hnear : ∀ᶠ a in nhdsWithin (0 : Real) (Ioi 0), B a < C + epsilon :=
    hB.eventually (Iio_mem_nhds (lt_add_of_pos_right C hepsilon))
  have hsmall : ∀ᶠ a : Real in nhdsWithin 0 (Ioi 0), a ∈ Ioo 0 b :=
    Ioo_mem_nhdsGT hb
  obtain ⟨a, ha, hbound⟩ := (hsmall.and hnear).exists
  obtain ⟨P, Omega, hOmega, hsegment, hPsm, hDP, hON,
      U, hUopen, hyU, F, hFsm, hcontact, hupper, hgrad, htrace⟩ :=
    exists_contMDiffOn_lCost_upper_support_gradient_hess_trace_le_hamilton
      (I := I) S hS K T x hmin hreg hRm ha.1 ha.2
  have hact : lRegularizedAction S T gamma 0 b =
      lCost S T x (lExp S T x Z tau) tau := by
    calc
      lRegularizedAction S T gamma 0 b =
          lLength S T (squareRootReparametrization gamma) 0 tau := by
        simpa only [b] using
          (lLength_squareRootReparametrization_eq_lRegularizedAction
            (I := I) S T gamma tau htau.le).symm
      _ = lCost S T x (lExp S T x Z tau) tau := by
        exact ((mem_lMinDomain S T x Z tau).mp hmin).2
  have hK := lK_ray_energy (I := I) S hS T x Z hb hbdom
  have hCenergy : C =
      (Module.finrank Real E : Real) / b -
        b * S.scalar (T - b ^ 2) (gamma b) -
        lCost S T x (lExp S T x Z tau) tau / (2 * b ^ 2) +
        (S.base.metric (T - b ^ 2)).inner (gamma b)
          (lVelocity (I := I) gamma b) (lVelocity (I := I) gamma b) / (4 * b) := by
    change (Module.finrank Real E : Real) / b -
      2 * b * S.scalar (T - tau) (lExp S T x Z tau) -
      lK S T gamma b / b ^ 2 = _
    rw [hK, hact]
    unfold lRegularizedLagrangian
    rw [← hEnd, ← hb2]
    field_simp [hb.ne']
    ring
  refine ⟨P, Omega, hOmega, hsegment, hPsm, hDP, hON,
    U, hUopen, hyU, F, hFsm, hcontact, hupper, hgrad, ?_⟩
  have htrace' : (∑ i : Fin (Module.finrank Real E),
      hessFun (I := I) (S.base.metric (T - tau)) F (lExp S T x Z tau)
        (P i b) (P i b)) ≤ B a := htrace
  have hstrict := htrace'.trans_lt hbound
  rw [hCenergy, hb2, hEnd] at hstrict
  exact hstrict

theorem exists_contMDiffOn_lCost_upper_support_hess_trace_lt_energy
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (K T : Real) (x : M) {Z : TangentSpace I x} {tau : Real}
    (hmin : (Z, tau) ∈ lMinDomain S T x)
    (hreg : Icc (T - tau) T ⊆ D.regular)
    (hRm : ∀ q ∈ Icc (T - tau) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K)
    {epsilon : Real} (hepsilon : 0 < epsilon) :
    ∃ (P : Fin (Module.finrank Real E) →
      ∀ s, TangentSpace I (lRegularizedCurve S T x Z s)) (Omega : Set Real),
      IsOpen Omega ∧ Icc (0 : Real) (Real.sqrt tau) ⊆ Omega ∧
      (∀ i, ContMDiffOn 𝓘(Real, Real) I.tangent ∞
        (fun s : Real ↦
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (lRegularizedCurve S T x Z s) (P i s) : TangentBundle I M)) Omega) ∧
      (∀ i, IsLAdapted S T (lRegularizedCurve S T x Z) (P i) Omega) ∧
      (∀ i j, (S.base.metric (T - tau)).inner (lExp S T x Z tau)
        (P i (Real.sqrt tau)) (P j (Real.sqrt tau)) = if i = j then 1 else 0) ∧
      ∃ U : Set M, IsOpen U ∧ lExp S T x Z tau ∈ U ∧
        ∃ F : M → Real, ContMDiffOn I 𝓘(Real, Real) ∞ F U ∧
          F (lExp S T x Z tau) = lCost S T x (lExp S T x Z tau) tau ∧
          (∀ y ∈ U, lCost S T x y tau ≤ F y) ∧
          (∑ i : Fin (Module.finrank Real E),
            hessFun (I := I) (S.base.metric (T - tau)) F (lExp S T x Z tau)
              (P i (Real.sqrt tau)) (P i (Real.sqrt tau))) <
            (Module.finrank Real E : Real) / Real.sqrt tau -
              Real.sqrt tau * S.scalar (T - tau) (lExp S T x Z tau) -
              lCost S T x (lExp S T x Z tau) tau / (2 * tau) +
              (S.base.metric (T - tau)).inner (lExp S T x Z tau)
                (lVelocity (I := I) (lRegularizedCurve S T x Z) (Real.sqrt tau))
                (lVelocity (I := I) (lRegularizedCurve S T x Z) (Real.sqrt tau)) /
                  (4 * Real.sqrt tau) + epsilon := by
  obtain ⟨P, Omega, hOmega, hsegment, hPsm, hDP, hON,
      U, hUopen, hyU, F, hFsm, hcontact, hupper, hgrad, htrace⟩ :=
    exists_contMDiffOn_lCost_upper_support_gradient_hess_trace_lt_energy
      (I := I) S hS K T x hmin hreg hRm hepsilon
  exact ⟨P, Omega, hOmega, hsegment, hPsm, hDP, hON,
    U, hUopen, hyU, F, hFsm, hcontact, hupper, htrace⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/UpperSupport/GradientEnergy.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedLength/UpperSupportTrace.lean ======
section



noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open scoped BigOperators Manifold ContDiff _root_.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
  [TopologicalSpace H] {I : ModelWithCorners Real E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

theorem exists_contMDiffOn_redLength_upper_support_hess_trace_lt
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (K T : Real) (x : M) {Z : TangentSpace I x} {tau : Real}
    (hmin : (Z, tau) ∈ lMinDomain S T x)
    (hreg : Icc (T - tau) T ⊆ D.regular)
    (hRm : ∀ q ∈ Icc (T - tau) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K)
    {epsilon : Real} (hepsilon : 0 < epsilon) :
    ∃ (P : Fin (Module.finrank Real E) →
      ∀ s, TangentSpace I (lRegularizedCurve S T x Z s)) (Omega : Set Real),
      IsOpen Omega ∧ Icc (0 : Real) (Real.sqrt tau) ⊆ Omega ∧
      (∀ i, ContMDiffOn 𝓘(Real, Real) I.tangent ∞
        (fun s : Real ↦
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (lRegularizedCurve S T x Z s) (P i s) : TangentBundle I M)) Omega) ∧
      (∀ i, IsLAdapted S T (lRegularizedCurve S T x Z) (P i) Omega) ∧
      (∀ i j, (S.base.metric (T - tau)).inner (lExp S T x Z tau)
        (P i (Real.sqrt tau)) (P j (Real.sqrt tau)) = if i = j then 1 else 0) ∧
      ∃ U : Set M, IsOpen U ∧ lExp S T x Z tau ∈ U ∧
        ∃ phi : M → Real, ContMDiffOn I 𝓘(Real, Real) ∞ phi U ∧
          phi (lExp S T x Z tau) = redLength S T x (lExp S T x Z tau) tau ∧
          (∀ y ∈ U, redLength S T x y tau ≤ phi y) ∧
          gradientFun (I := I) (S.base.metric (T - tau)) phi
            (lExp S T x Z tau) = (2 * Real.sqrt tau)⁻¹ •
              lVelocity (I := I) (lRegularizedCurve S T x Z) (Real.sqrt tau) ∧
          (∑ i : Fin (Module.finrank Real E),
            hessFun (I := I) (S.base.metric (T - tau)) phi (lExp S T x Z tau)
              (P i (Real.sqrt tau)) (P i (Real.sqrt tau))) <
            (1 / 2 : Real) * (S.base.metric (T - tau)).inner (lExp S T x Z tau)
              (gradientFun (I := I) (S.base.metric (T - tau)) phi (lExp S T x Z tau))
              (gradientFun (I := I) (S.base.metric (T - tau)) phi (lExp S T x Z tau)) -
              (1 / 2 : Real) * S.scalar (T - tau) (lExp S T x Z tau) +
              ((Module.finrank Real E : Real) -
                redLength S T x (lExp S T x Z tau) tau) / (2 * tau) + epsilon := by
  let b : Real := Real.sqrt tau
  have htau : 0 < tau := lMinDomain_pos S T x Z tau hmin
  have hb : 0 < b := Real.sqrt_pos.mpr htau
  have hb2 : b ^ 2 = tau := Real.sq_sqrt htau.le
  have hEnd : lRegularizedCurve S T x Z b = lExp S T x Z tau := rfl
  have hscale : 0 < 2 * b := mul_pos (by norm_num) hb
  obtain ⟨P, Omega, hOmega, hsegment, hPsm, hDP, hON,
      U, hUopen, hyU, F, hFsm, hcontact, hupper, hgrad, htrace⟩ :=
    exists_contMDiffOn_lCost_upper_support_gradient_hess_trace_lt_energy
      (I := I) S hS K T x hmin hreg hRm (mul_pos hscale hepsilon)
  let phi : M → Real := (2 * b)⁻¹ • F
  have hphism : ContMDiffOn I 𝓘(Real, Real) ∞ phi U := by
    change ContMDiffOn I 𝓘(Real, Real) ∞ (fun y ↦ (2 * b)⁻¹ * F y) U
    exact contMDiffOn_const.mul hFsm
  have hphicontact : phi (lExp S T x Z tau) =
      redLength S T x (lExp S T x Z tau) tau := by
    change (2 * b)⁻¹ * F (lExp S T x Z tau) =
      lCost S T x (lExp S T x Z tau) tau / (2 * b)
    rw [hcontact, div_eq_mul_inv, mul_comm]
  have hphiupper : ∀ y ∈ U, redLength S T x y tau ≤ phi y := by
    intro y hy
    change lCost S T x y tau / (2 * b) ≤ (2 * b)⁻¹ * F y
    calc
      _ ≤ F y / (2 * b) := div_le_div_of_nonneg_right (hupper y hy) hscale.le
      _ = _ := by rw [div_eq_mul_inv, mul_comm]
  have hFdiff : MDifferentiableAt I 𝓘(Real, Real) F (lExp S T x Z tau) :=
    (hFsm (lExp S T x Z tau) hyU).contMDiffAt (hUopen.mem_nhds hyU)
      |>.mdifferentiableAt (by simp)
  have hphigrad : gradientFun (I := I) (S.base.metric (T - tau)) phi
      (lExp S T x Z tau) = (2 * b)⁻¹ •
        lVelocity (I := I) (lRegularizedCurve S T x Z) b := by
    change gradientFun (I := I) (S.base.metric (T - tau)) ((2 * b)⁻¹ • F)
      (lExp S T x Z tau) = _
    rw [gradientFun_const_smul _ _ hFdiff, hgrad]
    rfl
  have htraceScale : (∑ i : Fin (Module.finrank Real E),
      hessFun (I := I) (S.base.metric (T - tau)) phi (lExp S T x Z tau)
        (P i b) (P i b)) =
      (∑ i : Fin (Module.finrank Real E),
        hessFun (I := I) (S.base.metric (T - tau)) F (lExp S T x Z tau)
          (P i b) (P i b)) / (2 * b) := by
    change (∑ i : Fin (Module.finrank Real E),
      hessFun (I := I) (S.base.metric (T - tau)) ((2 * b)⁻¹ • F)
        (lExp S T x Z tau) (P i b) (P i b)) = _
    rw [hessFun_smul]
    change (∑ i : Fin (Module.finrank Real E), (2 * b)⁻¹ *
      hessFun (I := I) (S.base.metric (T - tau)) F (lExp S T x Z tau)
        (P i b) (P i b)) = _
    rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm]
  have henergy :
      ((Module.finrank Real E : Real) / b -
        b * S.scalar (T - tau) (lExp S T x Z tau) -
        lCost S T x (lExp S T x Z tau) tau / (2 * tau) +
        (S.base.metric (T - tau)).inner (lExp S T x Z tau)
          (lVelocity (I := I) (lRegularizedCurve S T x Z) b)
          (lVelocity (I := I) (lRegularizedCurve S T x Z) b) / (4 * b) +
        2 * b * epsilon) / (2 * b) =
      (1 / 2 : Real) * (S.base.metric (T - tau)).inner (lExp S T x Z tau)
        (gradientFun (I := I) (S.base.metric (T - tau)) phi (lExp S T x Z tau))
        (gradientFun (I := I) (S.base.metric (T - tau)) phi (lExp S T x Z tau)) -
        (1 / 2 : Real) * S.scalar (T - tau) (lExp S T x Z tau) +
        ((Module.finrank Real E : Real) -
          redLength S T x (lExp S T x Z tau) tau) / (2 * tau) + epsilon := by
    rw [hphigrad]
    rw [show redLength S T x (lExp S T x Z tau) tau =
      lCost S T x (lExp S T x Z tau) tau / (2 * b) from rfl]
    rw [← hEnd]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← hb2]
    field_simp [hb.ne']
    ring
  refine ⟨P, Omega, hOmega, hsegment, hPsm, hDP, hON,
    U, hUopen, hyU, phi, hphism, hphicontact, hphiupper, hphigrad, ?_⟩
  rw [htraceScale]
  exact (div_lt_div_of_pos_right htrace hscale).trans_eq henergy

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedLength/UpperSupportTrace.lean ======
