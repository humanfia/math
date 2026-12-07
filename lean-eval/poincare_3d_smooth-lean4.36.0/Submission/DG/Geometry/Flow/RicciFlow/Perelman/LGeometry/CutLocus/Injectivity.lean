-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/CutLocus/LocalExponentialMap.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/CutLocus/Minimizer/Regularity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/CutLocus/BeforeCutTime.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/CutLocus/Minimizer/Existence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/CutLocus/Minimizer/Closedness.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/CutLocus/Alternative.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/CutLocus/Injectivity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.ConjugatePoint
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.CutLocus.Minimizer.Domain
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.ChartPartition.Construction.TwoPieceSplicing
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Minimizer.Existence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.NegativeDirection
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.PiecewiseNonnegativity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Continuity.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Ray.InitialVector.VariableEndpoint
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Ray.DomainContinuation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/CutLocus/LocalExponentialMap.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Set
open scoped Manifold ContDiff Topology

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

private theorem cut_hasFDerivAt_written
    {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F]
    {G₀ : Type*} [TopologicalSpace G₀]
    {J₀ : ModelWithCorners Real F G₀} [J₀.Boundaryless]
    {N₀ : Type*} [TopologicalSpace N₀] [ChartedSpace G₀ N₀]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners Real F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    {f : N₀ → N} {u : N₀}
    (hf : MDifferentiableAt J₀ J f u) :
    HasFDerivAt (writtenInExtChartAt J₀ J u f)
      ((tangentSpaceModelContinuousLinearEquiv
          (I := J) (f u)).toContinuousLinearMap.comp
        ((mfderiv J₀ J f u).comp
          (tangentSpaceModelContinuousLinearEquiv
            (I := J₀) u).symm.toContinuousLinearMap))
      (extChartAt J₀ u u) := by
  have h := hf.hasMFDerivAt.2
  rw [ModelWithCorners.Boundaryless.range_eq_univ] at h
  with_unfolding_all
    exact h.hasFDerivAt_of_univ.congr_fderiv (by ext v; rfl)

omit [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] [IsManifold I ∞ M] in
private theorem written_prod_inv
    {f : E × Real → M × Real} {u : E × Real}
    (hf : MDifferentiableAt
      (𝓘(Real, E).prod 𝓘(Real, Real))
      (I.prod 𝓘(Real, Real)) f u)
    (hinv : (mfderiv
      (𝓘(Real, E).prod 𝓘(Real, Real))
      (I.prod 𝓘(Real, Real)) f u).IsInvertible) :
    (fderiv Real
      (writtenInExtChartAt
        (𝓘(Real, E).prod 𝓘(Real, Real))
        (I.prod 𝓘(Real, Real)) u f)
      (extChartAt
        (𝓘(Real, E).prod 𝓘(Real, Real)) u u)).IsInvertible := by
  rw [(cut_hasFDerivAt_written
    (J₀ := 𝓘(Real, E).prod 𝓘(Real, Real))
    (J := I.prod 𝓘(Real, Real)) hf).fderiv]
  simpa only [ContinuousLinearMap.isInvertible_comp_equiv,
    ContinuousLinearMap.isInvertible_equiv_comp] using hinv

omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lExpTime_local
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : Real) (x : M) (Z : TangentSpace I x) (tau : Real)
    (hdom : (Z, tau) ∈ lExpPosDom S T x)
    (hconj : ¬ IsLConjugate S T x Z tau) :
    IsLocalDiffeomorphAt
      (𝓘(Real, E).prod 𝓘(Real, Real))
      (I.prod 𝓘(Real, Real)) ∞
      (fun p : E × Real => (lExp S T x p.1 p.2, p.2)) (Z, tau) := by
  let J := 𝓘(Real, E).prod 𝓘(Real, Real)
  let K := I.prod 𝓘(Real, Real)
  let f : E × Real → M := fun p => lExp S T x p.1 p.2
  let F : E × Real → M × Real := fun p => (f p, p.2)
  let U : Set (E × Real) := lExpPosDom S T x
  let z : E := Z
  have hUopen : IsOpen U := lExpPosDom_open S hS T x
  have hZU : (z, tau) ∈ U := by
    with_unfolding_all exact hdom
  have hfU : ContMDiffOn J I ∞ f U := by
    simpa only [J, f, U] using lExp_smoothOn S hS T x
  have hFU : ContMDiffOn J K ∞ F U := by
    exact hfU.prodMk contMDiffOn_snd
  have hFdiff : MDifferentiableAt J K F (z, tau) :=
    (hFU.contMDiffAt (hUopen.mem_nhds hZU)).mdifferentiableAt (by simp)
  have hfdiff : MDifferentiableAt J I f (z, tau) :=
    (hfU.contMDiffAt (hUopen.mem_nhds hZU)).mdifferentiableAt (by simp)
  have hsnddiff : MDifferentiableAt J 𝓘(Real, Real)
      (@Prod.snd E Real) (z, tau) :=
    (show ContMDiffAt J 𝓘(Real, Real) ∞
        (@Prod.snd E Real) (z, tau) from
      contMDiffAt_snd).mdifferentiableAt (by simp)
  have hFderiv := mfderiv_prodMk hfdiff hsnddiff
  have hDFinj : Function.Injective (mfderiv J K F (z, tau)) := by
    apply LinearMap.ker_eq_bot.mp
    ext v
    simp only [LinearMap.mem_ker, Submodule.mem_bot]
    constructor
    · intro hv
      have hpair :
          (mfderiv J I f (z, tau) v,
            mfderiv J 𝓘(Real, Real) (@Prod.snd E Real)
              (z, tau) v) = 0 := by
        have hv' : mfderiv J K (fun p : E × Real => (f p, p.2))
            (z, tau) v = 0 := by
          with_unfolding_all exact hv
        rw [hFderiv] at hv'
        exact hv'
      have hv2 : v.2 = 0 := by
        have := congrArg Prod.snd hpair
        have hsndEq :
            mfderiv J 𝓘(Real, Real) (@Prod.snd E Real) (z, tau) v =
              v.2 := by
          change (mfderiv
            (𝓘(Real, E).prod 𝓘(Real, Real)) 𝓘(Real, Real)
            (@Prod.snd E Real) (z, tau)) v = v.2
          rw [mfderiv_snd]
          rfl
        rw [hsndEq] at this
        with_unfolding_all exact this
      have hfirst : mfderiv J I f (z, tau) (v.1, 0) = 0 := by
        have := congrArg Prod.fst hpair
        have hvEq : v = (v.1, 0) := Prod.ext rfl hv2
        rw [hvEq] at this
        simpa only [Prod.fst_zero] using this
      let g : E → E × Real := fun W => (W, tau)
      have hidC : ContMDiffAt 𝓘(Real, E) 𝓘(Real, E) ∞
          (fun W : E => W) z := contMDiffAt_id
      have hconstC : ContMDiffAt 𝓘(Real, E) 𝓘(Real, Real) ∞
          (fun _ : E => tau) z := contMDiffAt_const
      have hidDiff : MDifferentiableAt 𝓘(Real, E) 𝓘(Real, E)
          (fun W : E => W) z := hidC.mdifferentiableAt (by simp)
      have hconstDiff : MDifferentiableAt 𝓘(Real, E) 𝓘(Real, Real)
          (fun _ : E => tau) z := hconstC.mdifferentiableAt (by simp)
      have hgdiff : MDifferentiableAt 𝓘(Real, E) J g z :=
        (hidC.prodMk hconstC).mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp z hfdiff hgdiff
      have hgderiv : mfderiv 𝓘(Real, E) J g z v.1 = (v.1, 0) := by
        have hprod := mfderiv_prodMk hidDiff hconstDiff
        rw [show (fun W : E => W) = id from rfl, mfderiv_id,
          mfderiv_const] at hprod
        change mfderiv 𝓘(Real, E) J (fun W : E => (W, tau)) z v.1 = _
        rw [hprod]
        rfl
      have hfix :
          mfderiv 𝓘(Real, E) I (fun W : E => lExp S T x W tau) z v.1 =
            mfderiv J I f (z, tau) (v.1, 0) := by
        have hcompVal := congrArg (fun L => L v.1) hcomp
        have hfun : f ∘ g = fun W : E => lExp S T x W tau := by
          funext W
          rfl
        have hgz : g z = (z, tau) := rfl
        rw [hfun, hgz] at hcompVal
        change
          mfderiv 𝓘(Real, E) I (fun W : E => lExp S T x W tau) z v.1 =
            ((mfderiv J I f (z, tau)).comp
              (mfderiv 𝓘(Real, E) J g z)) v.1 at hcompVal
        with_unfolding_all
          change mfderiv 𝓘(Real, E) I
              (fun W : E => lExp S T x W tau) z v.1 =
            mfderiv J I f (z, tau)
              (mfderiv 𝓘(Real, E) J g z v.1) at hcompVal
        rw [hgderiv] at hcompVal
        exact hcompVal
      have hzero :
          mfderiv 𝓘(Real, E) I (fun W : E => lExp S T x W tau) z v.1 =
            0 := hfix.trans hfirst
      have hv1 : v.1 = 0 := by
        apply lExpDeriv_inj S T x z tau (by simpa only [z] using hdom)
          (by simpa only [z] using hconj)
        exact hzero.trans (map_zero _).symm
      exact Prod.ext hv1 hv2
    · rintro rfl
      exact map_zero _
  have hDFsurj : Function.Surjective (mfderiv J K F (z, tau)) :=
    LinearMap.surjective_of_injective hDFinj
  let DF : (E × Real) ≃L[Real] (E × Real) :=
    ContinuousLinearEquiv.ofBijective (mfderiv J K F (z, tau))
      (LinearMap.ker_eq_bot.mpr hDFinj)
      (LinearMap.range_eq_top.mpr hDFsurj)
  have hDinv : (mfderiv J K F (z, tau)).IsInvertible := by
    refine ⟨DF, ?_⟩
    rfl
  have hfdinv := written_prod_inv hFdiff hDinv
  obtain ⟨Psi, hZPsi, hPsiU, hEqPsi⟩ :=
    DifferentialGeometry.Coordinates.exists_partialDiffeomorph_of_contMDiffOn
      (I := J) (J := K) (n := 1) le_rfl
      (by exact_mod_cast (WithTop.one_ne_top : (1 : ℕ∞) ≠ ⊤))
      hUopen hZU (hFU.of_le (by exact_mod_cast le_top)) hfdinv
  have hFPsi : ContMDiffOn J K ∞ F Psi.source :=
    hFU.mono hPsiU
  have hinvPsi : ∀ p ∈ Psi.source,
      (fderiv Real (writtenInExtChartAt J K p F)
        (extChartAt J p p)).IsInvertible := by
    intro p hp
    have hloc : IsLocalDiffeomorphAt J K 1 F p :=
      ⟨Psi, hp, hEqPsi⟩
    have hmfdinv : (mfderiv J K F p).IsInvertible :=
      ⟨hloc.mfderivToContinuousLinearEquiv one_ne_zero,
        hloc.mfderivToContinuousLinearEquiv_coe one_ne_zero⟩
    have hFp : MDifferentiableAt J K F p :=
      (hFPsi.contMDiffAt (Psi.open_source.mem_nhds hp)).mdifferentiableAt
        (by simp)
    exact written_prod_inv hFp hmfdinv
  obtain ⟨Phi, hZPhi, _hPhiPsi, hEqPhi⟩ :=
    DifferentialGeometry.Coordinates.exists_partialDiffeomorph_of_contMDiffOn_infty
      (I := J) (J := K) Psi.open_source hZPsi hFPsi hinvPsi
  exact ⟨Phi, by simpa only [z] using hZPhi,
    by simpa only [F, f, z] using hEqPhi⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/CutLocus/LocalExponentialMap.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/CutLocus/Minimizer/Regularity.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Set
open scoped ContDiff Manifold Topology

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

omit [NeZero (Module.finrank Real E)] in
theorem lMinimizingVector_regularity_min
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : Real) (x : M) {Z : TangentSpace I x} {tau : Real}
    (hmin : (Z, tau) ∈ lMinDomain S T x)
    (delta : Real → M)
    (hdelta : ContMDiff (modelWithCornersSelf Real Real) I 1 delta)
    (hd0 : delta 0 = lRegularizedCurve S T x Z 0)
    (hdt : delta (Real.sqrt tau) =
      lRegularizedCurve S T x Z (Real.sqrt tau)) :
    lRegularizedAction S T (lRegularizedCurve S T x Z) 0 (Real.sqrt tau) ≤
      lRegularizedAction S T delta 0 (Real.sqrt tau) := by
  have hvec := (mem_lMinDomain S T x Z tau).1 hmin
  have htau : 0 < tau := lMinDomain_pos S T x Z tau hmin
  have hreg : ∀ s ∈ Icc (0 : Real) (Real.sqrt tau),
      T - s ^ 2 ∈ D.regular := by
    intro s hs
    exact lExpPosDom_regularity S T x Z hvec.1 hs
  have hback : ∀ s ∈ Icc (0 : Real) (Real.sqrt tau),
      T - s ^ 2 ∈ Icc (T - tau) T := by
    intro s hs
    have hsSq : s ^ 2 ≤ tau := by
      calc
        s ^ 2 ≤ (Real.sqrt tau) ^ 2 :=
          (sq_le_sq₀ hs.1 (Real.sqrt_nonneg tau)).2 hs.2
        _ = tau := Real.sq_sqrt htau.le
    exact ⟨by linarith, by nlinarith [sq_nonneg s]⟩
  have htime : Icc (T - tau) T ⊆ D.carrier := by
    intro r hr
    have hnonneg : 0 ≤ T - r := by linarith [hr.2]
    have hleTau : T - r ≤ tau := by linarith [hr.1]
    have hsqrtMem : Real.sqrt (T - r) ∈
        Icc (0 : Real) (Real.sqrt tau) :=
      ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt hleTau⟩
    have hregR := lExpPosDom_regularity S T x Z hvec.1 hsqrtMem
    have heq : T - (Real.sqrt (T - r)) ^ 2 = r := by
      rw [Real.sq_sqrt hnonneg]
      ring
    exact D.regular_subset (by simpa only [heq] using hregR)
  have hcost : lRegularizedAction S T (lRegularizedCurve S T x Z) 0
      (Real.sqrt tau) = lRegularizedCostC1 S T 0 (Real.sqrt tau) x
        (lRegularizedCurve S T x Z (Real.sqrt tau)) := by
    calc
      lRegularizedAction S T (lRegularizedCurve S T x Z) 0 (Real.sqrt tau) =
          lLength S T (fun r : Real ↦ lExp S T x Z r) 0 tau := by
        change _ = lLength S T
          (fun r : Real ↦ lRegularizedCurve S T x Z (Real.sqrt r)) 0 tau
        rw [show (fun r : Real ↦ lRegularizedCurve S T x Z (Real.sqrt r)) =
          squareRootReparametrization (lRegularizedCurve S T x Z) by rfl]
        exact (lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T (lRegularizedCurve S T x Z) tau
          htau.le).symm
      _ = lCost S T x (lExp S T x Z tau) tau := hvec.2
      _ = lRegularizedCostC1 S T 0 (Real.sqrt tau) x
          (lExp S T x Z tau) :=
        lCost_eq_regularity (I := I) S T x (lExp S T x Z tau) tau htau.le
      _ = lRegularizedCostC1 S T 0 (Real.sqrt tau) x
          (lRegularizedCurve S T x Z (Real.sqrt tau)) := by rfl
  rw [hcost]
  exact lRegularizedCostC1_le (I := I) S hS T (T - tau) T 0
    (Real.sqrt tau) (Real.sqrt_pos.2 htau).le htime hback x
    (lRegularizedCurve S T x Z (Real.sqrt tau)) delta hdelta
    (hd0.trans (by simp only [lRegularizedCurve_zero])) hdt hreg

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/CutLocus/Minimizer/Regularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/CutLocus/BeforeCutTime.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Function MeasureTheory Set
open scoped ContDiff Manifold Topology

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

omit [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
private theorem lVelocity_eq_of_eqOn
    {alpha beta : Real -> M} {s : Real} {A : Set Real}
    (hA : UniqueMDiffWithinAt (modelWithCornersSelf Real Real) A s)
    (halpha : MDifferentiableAt (modelWithCornersSelf Real Real) I alpha s)
    (hbeta : MDifferentiableAt (modelWithCornersSelf Real Real) I beta s)
    (heq : EqOn alpha beta A) (hs : s ∈ A) :
    lVelocity (I := I) alpha s = lVelocity (I := I) beta s := by
  have hder := mfderivWithin_congr_of_mem
    (I := modelWithCornersSelf Real Real) (I' := I) heq hs
  rw [mfderivWithin_eq_mfderiv hA halpha,
    mfderivWithin_eq_mfderiv hA hbeta] at hder
  unfold lVelocity
  rw [hder]
  rfl

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [CompactSpace M] in
private theorem lRegularizedLag_int_of_eqOn
    (S : SolutionOn (I := I) (M := M) D) (T a b : Real)
    (alpha beta : Real -> M)
    (heq : EqOn alpha beta (uIoo a b))
    (hbeta : IntervalIntegrable (lRegularizedLagrangian S T beta) volume a b) :
    IntervalIntegrable (lRegularizedLagrangian S T alpha) volume a b := by
  apply hbeta.congr_ae
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume (max a b)]
    with s hsmax
  intro hs
  have hsIoo : s ∈ Ioo (min a b) (max a b) :=
    ⟨hs.1, lt_of_le_of_ne hs.2 hsmax⟩
  have hev : Filter.EventuallyEq (nhds s) alpha beta := by
    filter_upwards [Ioo_mem_nhds hsIoo.1 hsIoo.2] with r hr
    exact heq (by simpa only [uIoo] using hr)
  have hval : alpha s = beta s := hev.self_of_nhds
  have hmf :
      mfderiv (modelWithCornersSelf Real Real) I alpha s =
        mfderiv (modelWithCornersSelf Real Real) I beta s :=
    hev.mfderiv_eq (I := modelWithCornersSelf Real Real) (I' := I)
  have hvel : lVelocity (I := I) alpha s = lVelocity (I := I) beta s := by
    unfold lVelocity
    rw [hmf]
    rfl
  simp only [lRegularizedLagrangian]
  rw [hval, hvel]

theorem lMinimizingVector_unique_lt
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : Real) (x : M) {Z W : TangentSpace I x} {sigma tau : Real}
    (hZ : (Z, tau) ∈ lMinDomain S T x)
    (hsigma : 0 < sigma) (hlt : sigma < tau)
    (hW : (W, sigma) ∈ lMinDomain S T x)
    (hend : lExp S T x W sigma = lExp S T x Z sigma) :
    W = Z := by
  classical
  have hZsigma : (Z, sigma) ∈ lMinDomain S T x :=
    lMinDomain_down S hS T x Z hZ hsigma hlt.le
  have hZvec := (mem_lMinDomain S T x Z tau).1 hZ
  have hZsigvec := (mem_lMinDomain S T x Z sigma).1 hZsigma
  have hWvec := (mem_lMinDomain S T x W sigma).1 hW
  rcases (mem_lExpPosDom S T x Z tau).1 hZvec.1 with
    ⟨htau, _htau0, hbDom⟩
  rcases (mem_lExpPosDom S T x Z sigma).1 hZsigvec.1 with
    ⟨_hsigmaZ, _hsigmaZ0, hcZDom⟩
  rcases (mem_lExpPosDom S T x W sigma).1 hWvec.1 with
    ⟨_hsigmaW, _hsigmaW0, hcWDom⟩
  let c : Real := Real.sqrt sigma
  let b : Real := Real.sqrt tau
  let gammaW : Real -> M := lRegularizedCurve S T x W
  let gammaZ : Real -> M := lRegularizedCurve S T x Z
  have hc0 : 0 < c := by simpa only [c] using Real.sqrt_pos.2 hsigma
  have hcb : c < b := by
    simpa only [c, b] using Real.sqrt_lt_sqrt hsigma.le hlt
  have hWc1 : ContMDiffOn (modelWithCornersSelf Real Real) I 1 gammaW
      (Icc (0 : Real) c) := by
    simpa only [gammaW, c] using lRegularizedCurve_c1On S hS T x W hcWDom
  have hZc1 : ContMDiffOn (modelWithCornersSelf Real Real) I 1 gammaZ
      (Icc (0 : Real) b) := by
    simpa only [gammaZ, b] using lRegularizedCurve_c1On S hS T x Z hbDom
  have hZtail : ContMDiffOn (modelWithCornersSelf Real Real) I 1 gammaZ
      (Icc c b) := hZc1.mono (by intro s hs; exact ⟨hc0.le.trans hs.1, hs.2⟩)
  have hnode : gammaW c = gammaZ c := by
    simpa only [gammaW, gammaZ, c, lExp, squareRootReparametrization] using hend
  let prW : Real -> Real := fun s =>
    ((projIcc (0 : Real) c hc0.le s : Icc (0 : Real) c) : Real)
  let prZ : Real -> Real := fun s =>
    ((projIcc c b hcb.le s : Icc c b) : Real)
  let left : Real -> M := fun s => gammaW (prW s)
  let right : Real -> M := fun s => gammaZ (prZ s)
  let gamma : Real -> M := Set.piecewise (Iic c) left right
  have hprWmem (s : Real) : prW s ∈ Icc (0 : Real) c :=
    (projIcc (0 : Real) c hc0.le s).property
  have hprZmem (s : Real) : prZ s ∈ Icc c b :=
    (projIcc c b hcb.le s).property
  have hleft : Continuous left := by
    exact hWc1.continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) hprWmem
  have hright : Continuous right := by
    exact hZtail.continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) hprZmem
  have hleftc : left c = gammaW c := by
    have hmem : c ∈ Icc (0 : Real) c := ⟨hc0.le, le_rfl⟩
    simpa only [left, prW] using congrArg gammaW
      (congrArg Subtype.val (projIcc_of_mem hc0.le hmem))
  have hrightc : right c = gammaZ c := by
    have hmem : c ∈ Icc c b := ⟨le_rfl, hcb.le⟩
    simpa only [right, prZ] using congrArg gammaZ
      (congrArg Subtype.val (projIcc_of_mem hcb.le hmem))
  have hgammaCont : Continuous gamma := by
    apply hleft.piecewise (s := Iic c)
    · intro s hs
      have hs' : s = c := by
        rw [frontier_Iic] at hs
        exact Set.mem_singleton_iff.mp hs
      subst s
      exact hleftc.trans (hnode.trans hrightc.symm)
    · exact hright
  have hgammaW : EqOn gamma gammaW (Icc (0 : Real) c) := by
    intro s hs
    change Set.piecewise (Iic c) left right s = gammaW s
    rw [(Iic c).piecewise_eq_of_mem left right (mem_Iic.mpr hs.2)]
    have hpr : prW s = s := by
      simpa only [prW] using congrArg Subtype.val (projIcc_of_mem hc0.le hs)
    simp only [left, hpr]
  have hgammaZ : EqOn gamma gammaZ (Icc c b) := by
    intro s hs
    by_cases hsc : s = c
    · subst s
      exact (hgammaW ⟨hc0.le, le_rfl⟩).trans hnode
    · change Set.piecewise (Iic c) left right s = gammaZ s
      rw [(Iic c).piecewise_eq_of_notMem left right]
      · have hpr : prZ s = s := by
          simpa only [prZ] using congrArg Subtype.val
            (projIcc_of_mem hcb.le hs)
        simp only [right, hpr]
      · rw [mem_Iic]
        exact not_le.mpr (lt_of_le_of_ne hs.1 (Ne.symm hsc))
  have hreg : ∀ s ∈ Icc (0 : Real) b, T - s ^ 2 ∈ D.regular := by
    intro s hs
    simpa only [b] using lExpPosDom_regularity S T x Z hZvec.1 hs
  have hMet : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric :=
    hS.smoothMetric
  have hSc : ScalarSTContOn (I := I) (M := M) S := ⟨hS.scalarCont⟩
  have hWint := intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one (I := I) S hMet hSc T 0 c hc0.le gammaW hWc1
    (fun s hs => lExpPosDom_regularity S T x W hWvec.1 (by simpa only [c] using hs))
  have hZint0 := intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one (I := I) S hMet hSc T 0 c hc0.le gammaZ
    (hZc1.mono (by intro s hs; exact ⟨hs.1, hs.2.trans hcb.le⟩))
    (fun s hs => hreg s ⟨hs.1, hs.2.trans hcb.le⟩)
  have hZint1 := intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one (I := I) S hMet hSc T c b hcb.le gammaZ hZtail
    (fun s hs => hreg s ⟨hc0.le.trans hs.1, hs.2⟩)
  have hgammaInt0 : IntervalIntegrable (lRegularizedLagrangian S T gamma) volume 0 c :=
    lRegularizedLag_int_of_eqOn S T 0 c gamma gammaW
      (fun s hs => hgammaW (by
        have hs' : s ∈ Ioo (0 : Real) c := by
          simpa only [uIoo_of_le hc0.le] using hs
        exact ⟨hs'.1.le, hs'.2.le⟩)) hWint
  have hgammaInt1 : IntervalIntegrable (lRegularizedLagrangian S T gamma) volume c b :=
    lRegularizedLag_int_of_eqOn S T c b gamma gammaZ
      (fun s hs => hgammaZ (by
        have hs' : s ∈ Ioo c b := by
          simpa only [uIoo_of_le hcb.le] using hs
        exact ⟨hs'.1.le, hs'.2.le⟩)) hZint1
  have hprefix : lRegularizedAction S T gammaW 0 c = lRegularizedAction S T gammaZ 0 c := by
    calc
      lRegularizedAction S T gammaW 0 c =
          lLength S T (fun r : Real => lExp S T x W r) 0 sigma := by
        change _ = lLength S T
          (fun r : Real ↦ lRegularizedCurve S T x W (Real.sqrt r)) 0 sigma
        rw [show (fun r : Real ↦ lRegularizedCurve S T x W (Real.sqrt r)) =
          squareRootReparametrization gammaW by rfl]
        exact (lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T gammaW sigma hsigma.le).symm
      _ = lCost S T x (lExp S T x W sigma) sigma := hWvec.2
      _ = lCost S T x (lExp S T x Z sigma) sigma := by rw [hend]
      _ = lLength S T (fun r : Real => lExp S T x Z r) 0 sigma := hZsigvec.2.symm
      _ = lRegularizedAction S T gammaZ 0 c := by
        change lLength S T
          (fun r : Real ↦ lRegularizedCurve S T x Z (Real.sqrt r)) 0 sigma = _
        rw [show (fun r : Real ↦ lRegularizedCurve S T x Z (Real.sqrt r)) =
          squareRootReparametrization gammaZ by rfl]
        exact lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T gammaZ sigma hsigma.le
  have haction : lRegularizedAction S T gamma 0 b = lRegularizedAction S T gammaZ 0 b := by
    rw [← lRegularizedAction_add S T gamma 0 c b hgammaInt0 hgammaInt1,
      lRegularizedAction_congr S T gamma gammaW 0 c (fun s hs => hgammaW (by
        have hs' : s ∈ Ioo (0 : Real) c := by
          simpa only [uIoo_of_le hc0.le] using hs
        exact ⟨hs'.1.le, hs'.2.le⟩)),
      lRegularizedAction_congr S T gamma gammaZ c b (fun s hs => hgammaZ (by
        have hs' : s ∈ Ioo c b := by
          simpa only [uIoo_of_le hcb.le] using hs
        exact ⟨hs'.1.le, hs'.2.le⟩)),
      hprefix, lRegularizedAction_add S T gammaZ 0 c b hZint0 hZint1]
  have hcost : lRegularizedAction S T gammaZ 0 b =
      lRegularizedCostC1 S T 0 b x (gammaZ b) := by
    calc
      lRegularizedAction S T gammaZ 0 b =
          lLength S T (fun r : Real => lExp S T x Z r) 0 tau := by
        change _ = lLength S T
          (fun r : Real ↦ lRegularizedCurve S T x Z (Real.sqrt r)) 0 tau
        rw [show (fun r : Real ↦ lRegularizedCurve S T x Z (Real.sqrt r)) =
          squareRootReparametrization gammaZ by rfl]
        exact (lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T gammaZ tau htau.le).symm
      _ = lCost S T x (lExp S T x Z tau) tau := hZvec.2
      _ = lRegularizedCostC1 S T 0 b x (gammaZ b) := by
        simpa only [gammaZ, b, lExp, squareRootReparametrization] using
          lCost_eq_regularity (I := I) S T x (lExp S T x Z tau) tau htau.le
  have hback : ∀ s ∈ Icc (0 : Real) b,
      T - s ^ 2 ∈ Icc (T - tau) T := by
    intro s hs
    have hsSq : s ^ 2 ≤ tau := by
      calc
        s ^ 2 ≤ b ^ 2 := (sq_le_sq₀ hs.1 (by simpa only [b] using Real.sqrt_nonneg tau)).2 hs.2
        _ = tau := by simpa only [b] using Real.sq_sqrt htau.le
    exact ⟨by linarith, by nlinarith [sq_nonneg s]⟩
  have htime : Icc (T - tau) T ⊆ D.carrier := by
    intro r hr
    have hnonneg : 0 ≤ T - r := by linarith [hr.2]
    have hleTau : T - r ≤ tau := by linarith [hr.1]
    have hsqrtMem : Real.sqrt (T - r) ∈ Icc (0 : Real) b :=
      ⟨Real.sqrt_nonneg _, by simpa only [b] using Real.sqrt_le_sqrt hleTau⟩
    have hregR := hreg _ hsqrtMem
    have heq : T - (Real.sqrt (T - r)) ^ 2 = r := by
      rw [Real.sq_sqrt hnonneg]
      ring
    exact D.regular_subset (by simpa only [heq] using hregR)
  have hmin : ∀ delta : Real -> M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta ->
      delta 0 = gamma 0 -> delta b = gamma b ->
      lRegularizedAction S T gamma 0 b ≤ lRegularizedAction S T delta 0 b := by
    intro delta hdelta hd0 hdb
    rw [haction, hcost]
    apply lRegularizedCostC1_le (I := I) S hS T (T - tau) T 0 b (hc0.trans hcb).le
      htime hback x (gammaZ b) delta hdelta
    · exact hd0.trans ((hgammaW ⟨le_rfl, hc0.le⟩).trans
        (by simp only [gammaW, lRegularizedCurve_zero]))
    · exact hdb.trans (hgammaZ ⟨hcb.le, le_rfl⟩)
    · exact hreg
  obtain ⟨eta, m, t, p, v, hetaW, hetaZ, htmono, ht0, htlast, _hcnode,
      hsrc, hrep⟩ := exists_chartH1_join (I := I) 0 c b hc0 hcb gammaW gammaZ
        hWc1 hZtail hnode
  have hetaGamma : EqOn eta gamma (Icc (0 : Real) b) := by
    intro s hs
    rcases le_total s c with hsc | hcs
    · exact (hetaW ⟨hs.1, hsc⟩).trans (hgammaW ⟨hs.1, hsc⟩).symm
    · exact (hetaZ ⟨hcs, hs.2⟩).trans (hgammaZ ⟨hcs, hs.2⟩).symm
  have htmem (i : Fin (m + 1)) : t i ∈ Icc (0 : Real) b := by
    exact ⟨by simpa only [ht0] using htmono (Fin.zero_le i),
      by simpa only [htlast] using htmono (Fin.le_last i)⟩
  have hsegmem (i : Fin m) (s : Real)
      (hs : s ∈ Icc (t i.castSucc) (t i.succ)) : s ∈ Icc (0 : Real) b :=
    ⟨(htmem i.castSucc).1.trans hs.1, hs.2.trans (htmem i.succ).2⟩
  have hsrcGamma : ∀ i, MapsTo gamma (Icc (t i.castSucc) (t i.succ))
      (chartAt H (p i)).source := by
    intro i s hs
    rw [← hetaGamma (hsegmem i s hs)]
    exact hsrc i hs
  have hrepGamma : ∀ i, EqOn (v i).toFun
      (fun r => extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)) := by
    intro i r hr
    rw [hrep i hr]
    apply congrArg (fun y => extChartAt I (p i) y)
    apply hetaGamma
    have hstart := htmem i.castSucc
    have hendseg := htmem i.succ
    simp only [partitionIntervalLength] at hr
    exact ⟨by linarith [hstart.1, hr.1], by linarith [hendseg.2, hr.2]⟩
  have hgammaC1 : ContMDiffOn (modelWithCornersSelf Real Real) I 1 gamma
      (Icc (0 : Real) b) :=
    lMinCurve_c1 (I := I) S hS T 0 b (hc0.trans hcb) t htmono ht0 htlast p
      gamma hgammaCont v hsrcGamma hrepGamma hreg hmin
  have hgammaDiff : MDifferentiableAt (modelWithCornersSelf Real Real) I gamma c :=
    (hgammaC1.contMDiffAt (Icc_mem_nhds hc0 hcb)).mdifferentiableAt (by norm_num)
  have hWDiff : MDifferentiableAt (modelWithCornersSelf Real Real) I gammaW c := by
    have hpair : ContMDiffAt (modelWithCornersSelf Real Real)
        ((modelWithCornersSelf Real E).prod (modelWithCornersSelf Real Real)) ∞
        ((fun r : Real => (W, r)) : Real -> E × Real) c :=
      (contMDiff_const.prodMk contMDiff_id).contMDiffAt
    exact ((lRegularizedCurve_smooth S hS T x hcWDom).comp c hpair).mdifferentiableAt
      (by norm_num)
  have hZDiff : MDifferentiableAt (modelWithCornersSelf Real Real) I gammaZ c := by
    have hpair : ContMDiffAt (modelWithCornersSelf Real Real)
        ((modelWithCornersSelf Real E).prod (modelWithCornersSelf Real Real)) ∞
        ((fun r : Real => (Z, r)) : Real -> E × Real) c :=
      (contMDiff_const.prodMk contMDiff_id).contMDiffAt
    exact ((lRegularizedCurve_smooth S hS T x hcZDom).comp c hpair).mdifferentiableAt
      (by norm_num)
  have hvelW : lVelocity (I := I) gammaW c = lVelocity (I := I) gamma c := by
    apply lVelocity_eq_of_eqOn
      ((uniqueDiffOn_Icc hc0) c ⟨hc0.le, le_rfl⟩).uniqueMDiffWithinAt
      hWDiff hgammaDiff
    · exact fun s hs => (hgammaW hs).symm
    · exact ⟨hc0.le, le_rfl⟩
  have hvelZ : lVelocity (I := I) gamma c = lVelocity (I := I) gammaZ c := by
    apply lVelocity_eq_of_eqOn
      ((uniqueDiffOn_Icc hcb) c ⟨le_rfl, hcb.le⟩).uniqueMDiffWithinAt
      hgammaDiff hZDiff
    · exact hgammaZ
    · exact ⟨le_rfl, hcb.le⟩
  have hnodeVelocity : lVelocity (I := I) gammaW c = lVelocity (I := I) gammaZ c :=
    hvelW.trans hvelZ
  obtain ⟨JW, hJWopen, hJWconn, h0JW, hcJW, hchosenW⟩ :=
    lRegularizedChosen_spec S T x W hcWDom
  obtain ⟨JZ, hJZopen, hJZconn, h0JZ, hcJZ, hchosenZ⟩ :=
    lRegularizedChosen_spec S T x Z hcZDom
  let alphaW := lRegularizedChosen S T x W hcWDom
  let alphaZ := lRegularizedChosen S T x Z hcZDom
  have heqW := lRegularizedCurve_eqOn S hS T hJWopen hJWconn h0JW hchosenW
  have heqZ := lRegularizedCurve_eqOn S hS T hJZopen hJZconn h0JZ hchosenZ
  have hWgerm : Filter.EventuallyEq (nhds c) gammaW alphaW := by
    filter_upwards [hJWopen.mem_nhds hcJW] with r hr
    exact heqW hr
  have hZgerm : Filter.EventuallyEq (nhds c) gammaZ alphaZ := by
    filter_upwards [hJZopen.mem_nhds hcJZ] with r hr
    exact heqZ hr
  have hposChosen : alphaW c = alphaZ c := by
    exact hWgerm.eq_of_nhds.symm.trans (hnode.trans hZgerm.eq_of_nhds)
  have hvelChosen : lVelocity (I := I) alphaW c = lVelocity (I := I) alphaZ c := by
    have hWval : alphaW c = gammaW c := hWgerm.eq_of_nhds.symm
    have hZval : alphaZ c = gammaZ c := hZgerm.eq_of_nhds.symm
    have hderW := hWgerm.symm.mfderiv_eq
      (I := modelWithCornersSelf Real Real) (I' := I)
    have hderZ := hZgerm.symm.mfderiv_eq
      (I := modelWithCornersSelf Real Real) (I' := I)
    unfold lVelocity
    rw [hWval, hZval]
    rw [hderW, hderZ]
    exact hnodeVelocity
  have hsolEq := lRegularizedSolution_eqOn S hS T hJWopen hJWconn hcJW hJZopen hJZconn hcJZ
    hchosenW.2.2 hchosenZ.2.2 hposChosen hvelChosen
  have heq0 : Filter.EventuallyEq (nhds (0 : Real)) alphaW alphaZ := by
    filter_upwards [(hJWopen.inter hJZopen).mem_nhds ⟨h0JW, h0JZ⟩] with r hr
    exact hsolEq hr
  have hvel0 : lVelocity (I := I) alphaW 0 = lVelocity (I := I) alphaZ 0 := by
    unfold lVelocity
    rw [heq0.mfderiv_eq (I := modelWithCornersSelf Real Real) (I' := I)]
    rfl
  have hW2 : lVelocity (I := I) alphaW 0 = (2 : Real) • W :=
    hchosenW.2.1.trans (Nat.cast_smul_eq_nsmul Real 2 W).symm
  have hZ2 : lVelocity (I := I) alphaZ 0 = (2 : Real) • Z :=
    hchosenZ.2.1.trans (Nat.cast_smul_eq_nsmul Real 2 Z).symm
  apply smul_right_injective (TangentSpace I x) (by norm_num : (2 : Real) ≠ 0)
  exact hW2.symm.trans (hvel0.trans hZ2)

omit [NeZero (Module.finrank ℝ E)] in
theorem lMinimizingVector_nconj_lt
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real) (x : M)
    {Z : TangentSpace I x} {sigma tau : Real}
    (hmin : (Z, tau) ∈ lMinDomain S T x)
    (hlt : sigma < tau) : ¬ IsLConjugate S T x Z sigma := by
  intro hconj
  have htau : (Z, tau) ∈ lExpPosDom S T x :=
    ((mem_lMinDomain S T x Z tau).1 hmin).1
  have hsdom : (Z, sigma) ∈ lExpPosDom S T x :=
    ((isLConjugate_iff_jacobian (I := I) S T x Z sigma).1 hconj).1
  have hspos : 0 < sigma :=
    ((mem_lExpPosDom (I := I) S T x Z sigma).1 hsdom).1
  have hc0 : 0 < Real.sqrt sigma := Real.sqrt_pos.2 hspos
  have hcb : Real.sqrt sigma < Real.sqrt tau :=
    Real.sqrt_lt_sqrt hspos.le hlt
  obtain ⟨gamma, Y0, Y1, hEq, hgeo, hY0, hY1,
      hY0zero, hY1zero, hnode, hneg⟩ :=
    exists_lRegularizedIndex_split_lt_zero_of_isLConjugate (I := I) S hS T x Z htau hlt hconj
  have hminGamma : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta 0 = gamma 0 →
      delta (Real.sqrt tau) = gamma (Real.sqrt tau) →
      lRegularizedAction S T gamma 0 (Real.sqrt tau) ≤
        lRegularizedAction S T delta 0 (Real.sqrt tau) := by
    intro delta hdelta hd0 hdt
    have hEq0 : gamma 0 = lRegularizedCurve S T x Z 0 :=
      hEq ⟨le_rfl, Real.sqrt_nonneg tau⟩
    have hEqT : gamma (Real.sqrt tau) =
        lRegularizedCurve S T x Z (Real.sqrt tau) :=
      hEq ⟨Real.sqrt_nonneg tau, le_rfl⟩
    have hraw := lMinimizingVector_regularity_min (I := I) S hS T x hmin delta hdelta
      (hd0.trans hEq0) (hdt.trans hEqT)
    have haction : lRegularizedAction S T gamma 0 (Real.sqrt tau) =
        lRegularizedAction S T (lRegularizedCurve S T x Z) 0 (Real.sqrt tau) := by
      apply lRegularizedAction_congr (I := I) S T
      intro s hs
      have hs' : s ∈ Set.Ioo (0 : Real) (Real.sqrt tau) := by
        simpa only [Set.uIoo_of_le (Real.sqrt_nonneg tau)] using hs
      exact hEq ⟨hs'.1.le, hs'.2.le⟩
    rw [haction]
    exact hraw
  have hnonneg := lRegularizedIndex_piecewise_nonneg (I := I) S hS T gamma
    0 (Real.sqrt sigma) (Real.sqrt tau) hc0 hcb x Z hgeo hminGamma
    Y0 Y1 hY0 hY1 hY0zero hY1zero hnode
  linarith

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/CutLocus/BeforeCutTime.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/CutLocus/Minimizer/Existence.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Set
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

theorem exists_lMinimizingVector_ray
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : Real) (x : M) (Z : TangentSpace I x) (tau : Real)
    (hdom : (Z, tau) ∈ lExpPosDom S T x) :
    ∃ W : TangentSpace I x,
      (W, tau) ∈ lMinDomain S T x ∧
        lExp S T x W tau = lExp S T x Z tau := by
  rcases (mem_lExpPosDom S T x Z tau).1 hdom with
    ⟨htau, _htau0, hbDom⟩
  let b : Real := Real.sqrt tau
  obtain ⟨rho, hrho, hrho_id, _hrho_deriv, hrho_range⟩ :=
    exists_lRegularizedDomain_smoothClamp S T x Z (Real.sqrt_pos.2 htau) hbDom
  let z : E := Z
  let alpha : Real → M := fun s ↦ lRegularizedCurve S T x Z (rho s)
  have hrhoM : ContMDiff (modelWithCornersSelf Real Real)
      (modelWithCornersSelf Real Real) ∞ rho :=
    contMDiff_iff_contDiff.mpr hrho
  have hpair : ContMDiff (modelWithCornersSelf Real Real)
      ((modelWithCornersSelf Real E).prod
        (modelWithCornersSelf Real Real)) ∞
      (fun s : Real ↦ (z, rho s)) :=
    contMDiff_const.prodMk hrhoM
  have halphaInf : ContMDiff (modelWithCornersSelf Real Real) I ∞ alpha := by
    rw [← contMDiffOn_univ]
    change ContMDiffOn (modelWithCornersSelf Real Real) I ∞
      (fun s ↦ lRegularizedCurve S T x Z (rho s)) univ
    exact (lRegularizedCurve_smoothOn S hS T x).comp hpair.contMDiffOn
      (fun s _hs ↦ by
        change rho s ∈ lRegularizedDomain S T x Z
        exact hrho_range s)
  have halpha : ContMDiff (modelWithCornersSelf Real Real) I 1 alpha :=
    halphaInf.of_le (by norm_num)
  have hrho0 : rho 0 = 0 := by
    simpa only [id_eq] using hrho_id ⟨le_rfl, (Real.sqrt_pos.2 htau).le⟩
  have hrhob : rho b = b := by
    simpa only [id_eq] using hrho_id ⟨(Real.sqrt_pos.2 htau).le, le_rfl⟩
  have halpha0 : alpha 0 = x := by
    simp only [alpha, hrho0, lRegularizedCurve_zero]
  have halphab : alpha b = lExp S T x Z tau := by
    simp only [alpha, hrhob, lExp, b]
  have hreg : ∀ s ∈ Icc (0 : Real) b, T - s ^ 2 ∈ D.regular := by
    intro s hs
    exact lExpPosDom_regularity S T x Z hdom (by simpa only [b] using hs)
  have hback : ∀ s ∈ Icc (0 : Real) b,
      T - s ^ 2 ∈ Icc (T - tau) T := by
    intro s hs
    have hsSq : s ^ 2 ≤ tau := by
      calc
        s ^ 2 ≤ (Real.sqrt tau) ^ 2 :=
          (sq_le_sq₀ hs.1 (Real.sqrt_nonneg tau)).2
            (by simpa only [b] using hs.2)
        _ = tau := Real.sq_sqrt htau.le
    exact ⟨by linarith, by nlinarith [sq_nonneg s]⟩
  have htime : Icc (T - tau) T ⊆ D.carrier := by
    intro r hr
    have hnonneg : 0 ≤ T - r := by linarith [hr.2]
    have hleTau : T - r ≤ tau := by linarith [hr.1]
    have hsqrtMem : Real.sqrt (T - r) ∈ Icc (0 : Real) b :=
      ⟨Real.sqrt_nonneg _, by
        simpa only [b] using Real.sqrt_le_sqrt hleTau⟩
    have hregR := lExpPosDom_regularity S T x Z hdom hsqrtMem
    have heq : T - (Real.sqrt (T - r)) ^ 2 = r := by
      rw [Real.sq_sqrt hnonneg]
      ring
    exact D.regular_subset (by simpa only [heq] using hregR)
  obtain ⟨W, hW, hend⟩ :=
    exists_lMinimizingVector (I := I) S hS T (T - tau) T tau htau htime
      (by simpa only [b] using hback) x (lExp S T x Z tau) alpha halpha
      halpha0 (by simpa only [b] using halphab)
      (by simpa only [b] using hreg)
  exact ⟨W, hW, hend⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/CutLocus/Minimizer/Existence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/CutLocus/Minimizer/Closedness.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Function Set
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

omit [NeZero (Module.finrank ℝ E)] in
theorem lMinimizingVector_lim
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : Real) (x : M) {Z : Nat → TangentSpace I x}
    {Z₀ : TangentSpace I x} {tau : Real}
    (hmin : ∀ n, (Z n, tau) ∈ lMinDomain S T x)
    (hZ : Tendsto Z atTop (nhds Z₀))
    (hdom : (Z₀, tau) ∈ lExpPosDom S T x) :
    (Z₀, tau) ∈ lMinDomain S T x := by
  have hdomData := (mem_lExpPosDom S T x Z₀ tau).1 hdom
  rcases hdomData with ⟨htau, _htau0, hbDom⟩
  let b : Real := Real.sqrt tau
  let gamma : Real → M := lRegularizedCurve S T x Z₀
  let y : M := lExp S T x Z₀ tau
  let q : Nat → M := fun n ↦ lExp S T x (Z n) tau
  have hb : 0 < b := Real.sqrt_pos.2 htau
  have hreg : ∀ s ∈ Icc (0 : Real) b, T - s ^ 2 ∈ D.regular := by
    intro s hs
    exact lExpPosDom_regularity S T x Z₀ hdom (by simpa only [b] using hs)
  have hback : ∀ s ∈ Icc (0 : Real) b,
      T - s ^ 2 ∈ Icc (T - tau) T := by
    intro s hs
    have hsSq : s ^ 2 ≤ tau := by
      calc
        s ^ 2 ≤ (Real.sqrt tau) ^ 2 :=
          (sq_le_sq₀ hs.1 (Real.sqrt_nonneg tau)).2 (by simpa only [b] using hs.2)
        _ = tau := Real.sq_sqrt htau.le
    exact ⟨by linarith, by nlinarith [sq_nonneg s]⟩
  have htime : Icc (T - tau) T ⊆ D.carrier := by
    intro r hr
    have hnonneg : 0 ≤ T - r := by linarith [hr.2]
    have hleTau : T - r ≤ tau := by linarith [hr.1]
    have hsqrtMem : Real.sqrt (T - r) ∈ Icc (0 : Real) b :=
      ⟨Real.sqrt_nonneg _, by
        simpa only [b] using Real.sqrt_le_sqrt hleTau⟩
    have hregR := lExpPosDom_regularity S T x Z₀ hdom hsqrtMem
    have heq : T - (Real.sqrt (T - r)) ^ 2 = r := by
      rw [Real.sq_sqrt hnonneg]
      ring
    exact D.regular_subset (by simpa only [heq] using hregR)
  have hpair : Tendsto (fun n ↦ (Z n, tau)) atTop (nhds (Z₀, tau)) :=
    hZ.prodMk_nhds tendsto_const_nhds
  have hExpAt : ContinuousAt
      (fun p : E × Real ↦ lExp S T x p.1 p.2) (Z₀, tau) :=
    ((lExp_smoothOn S hS T x) (Z₀, tau) hdom).continuousWithinAt.continuousAt
      ((lExpPosDom_open S hS T x).mem_nhds hdom)
  have hq : Tendsto q atTop (nhds y) := by
    have h := hExpAt.tendsto.comp hpair
    change Tendsto (fun n ↦ lExp S T x (Z n) tau) atTop
      (nhds (lExp S T x Z₀ tau))
    convert h using 1 ; rfl
  have hactLim : Tendsto
      (fun n ↦ lRegularizedAction S T (lRegularizedCurve S T x (Z n)) 0 b)
      atTop (nhds (lRegularizedAction S T gamma 0 b)) := by
    have hcontinuous := continuousAt_lRegularizedAction_lRegularizedCurve (I := I) S hS T x hb hbDom
    have hresult := hcontinuous.tendsto.comp
      (hZ.prodMk_nhds
        (tendsto_const_nhds : Tendsto (fun _ : Nat ↦ b) atTop (nhds b)))
    change Tendsto
      (fun n ↦ lRegularizedAction S T (lRegularizedCurve S T x (Z n)) 0 b)
      atTop (nhds (lRegularizedAction S T (lRegularizedCurve S T x Z₀) 0 b)) at hresult
    simpa only [gamma] using hresult
  have hactEq (n : Nat) :
      lRegularizedAction S T (lRegularizedCurve S T x (Z n)) 0 b =
        lCost S T x (q n) tau := by
    have hn := ((mem_lMinDomain S T x (Z n) tau).1 (hmin n)).2
    calc
      lRegularizedAction S T (lRegularizedCurve S T x (Z n)) 0 b =
          lLength S T (squareRootReparametrization (lRegularizedCurve S T x (Z n))) 0 tau := by
        simpa only [b] using
          (lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T (lRegularizedCurve S T x (Z n)) tau htau.le).symm
      _ = lCost S T x (q n) tau := by
        rw [show squareRootReparametrization (lRegularizedCurve S T x (Z n)) =
          (fun r ↦ lRegularizedCurve S T x (Z n) (Real.sqrt r)) by rfl]
        simpa only [lExp, q] using hn
  have hgammaC1 : ContMDiffOn (modelWithCornersSelf Real Real) I 1 gamma
      (Icc (0 : Real) b) := by
    simpa only [gamma, b] using lRegularizedCurve_c1On S hS T x Z₀ hbDom
  have hmin0 : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta 0 = x → delta b = y →
      lRegularizedAction S T gamma 0 b ≤ lRegularizedAction S T delta 0 b := by
    intro delta hdelta hd0 hdb
    by_contra hnot
    have hlt : lRegularizedAction S T delta 0 b < lRegularizedAction S T gamma 0 b :=
      lt_of_not_ge hnot
    let A : Real :=
      (lRegularizedAction S T delta 0 b + lRegularizedAction S T gamma 0 b) / 2
    have hdeltaA : lRegularizedAction S T delta 0 b < A := by
      dsimp only [A]
      linarith
    have hcostEvent : ∀ᶠ n in atTop, lCost S T x (q n) tau < A :=
      lCost_lt_event (I := I) S hS T (T - tau) T tau htau htime
        (by simpa only [b] using hback) x y delta hdelta hd0 hdb
        (by simpa only [b] using hreg) A hdeltaA q hq
    have hactEvent : ∀ᶠ n in atTop,
        lRegularizedAction S T (lRegularizedCurve S T x (Z n)) 0 b ≤ A := by
      filter_upwards [hcostEvent] with n hn
      rw [hactEq n]
      exact hn.le
    have hle : lRegularizedAction S T gamma 0 b ≤ A :=
      le_of_tendsto hactLim hactEvent
    dsimp only [A] at hle
    linarith
  have hcostEq : lRegularizedAction S T gamma 0 b =
      lRegularizedCostC1 S T 0 b x y :=
    lRegularizedCostC1_eq_on (I := I) S hS T (T - tau) T 0 b hb htime
      hback x y gamma hgammaC1 (by simp only [gamma, lRegularizedCurve_zero]) rfl
      hreg hmin0
  apply (mem_lMinDomain S T x Z₀ tau).2
  refine ⟨hdom, ?_⟩
  calc
    lLength S T (fun r : Real ↦ lExp S T x Z₀ r) 0 tau =
        lRegularizedAction S T gamma 0 b := by
      change lLength S T
          (fun r : Real ↦ lRegularizedCurve S T x Z₀ (Real.sqrt r)) 0 tau = _
      rw [show (fun r : Real ↦ lRegularizedCurve S T x Z₀ (Real.sqrt r)) =
        squareRootReparametrization (lRegularizedCurve S T x Z₀) by rfl]
      exact lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T (lRegularizedCurve S T x Z₀) tau htau.le
    _ = lRegularizedCostC1 S T 0 b x y := hcostEq
    _ = lCost S T x (lExp S T x Z₀ tau) tau := by
      simpa only [b, y] using
        (lCost_eq_regularity (I := I) S T x (lExp S T x Z₀ tau) tau htau.le).symm

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/CutLocus/Minimizer/Closedness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/CutLocus/Alternative.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bornology Bundle Filter Function Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}

theorem isLConjugate_or_exists_distinct_minimizer_same_endpoint
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : Real) (x : M) (Z : TangentSpace I x) (tau : Real)
    (hcut : IsGreatest
      {sigma : Real | ((Z : E), sigma) ∈ lMinDomain S T x} tau) :
    IsLConjugate S T x Z tau ∨
      ∃ W : TangentSpace I x, W ≠ Z ∧
        ((W : E), tau) ∈ lMinDomain S T x ∧
          lExp S T x W tau = lExp S T x Z tau := by
  classical
  by_cases hconj : IsLConjugate S T x Z tau
  · exact Or.inl hconj
  right
  have hZmin : (Z, tau) ∈ lMinDomain S T x := hcut.1
  have hZdom : ((Z : E), tau) ∈ lExpPosDom S T x :=
    ((mem_lMinDomain S T x Z tau).1 hZmin).1
  have htau : 0 < tau := lMinDomain_pos S T x Z tau hZmin
  let z : E := Z
  let U : Set Real :=
    (fun sigma : Real ↦ (z, sigma)) ⁻¹' lExpPosDom S T x
  have hUopen : IsOpen U := by
    apply (lExpPosDom_open S hS T x).preimage
    exact continuous_const.prodMk continuous_id
  have htauU : tau ∈ U := by
    change ((Z : E), tau) ∈ lExpPosDom S T x
    exact hZdom
  obtain ⟨u, huAnti, hutau, hulim⟩ :=
    exists_seq_strictAnti_tendsto tau
  have huU : ∀ᶠ n in atTop, u n ∈ U :=
    hulim.eventually (hUopen.mem_nhds htauU)
  obtain ⟨N, hNU⟩ := (eventually_atTop.1 huU)
  let sigma : Nat → Real := fun n ↦ u (n + N)
  have hsigmaAnti : StrictAnti sigma := by
    intro a b hab
    exact huAnti (Nat.add_lt_add_right hab N)
  have hsigmaGt (n : Nat) : tau < sigma n := hutau (n + N)
  have hsigmaPos (n : Nat) : 0 < sigma n := htau.trans (hsigmaGt n)
  have hsigmaLim : Tendsto sigma atTop (nhds tau) := by
    simpa only [sigma, Function.comp_def] using
      hulim.comp (tendsto_add_atTop_nat N)
  have hZdomN (n : Nat) : ((Z : E), sigma n) ∈ lExpPosDom S T x := by
    have hmem : u (n + N) ∈ U := hNU (n + N) (by omega)
    change ((Z : E), u (n + N)) ∈ lExpPosDom S T x at hmem
    exact hmem
  have hZnotMin (n : Nat) : (Z, sigma n) ∉ lMinDomain S T x := by
    intro hmin
    exact (not_lt_of_ge (hcut.2 hmin)) (hsigmaGt n)
  have hminExists (n : Nat) :
      ∃ W : TangentSpace I x,
        (W, sigma n) ∈ lMinDomain S T x ∧
          lExp S T x W (sigma n) = lExp S T x Z (sigma n) :=
    exists_lMinimizingVector_ray S hS T x Z (sigma n) (hZdomN n)
  let W : Nat → TangentSpace I x := fun n ↦ (hminExists n).choose
  have hWmin (n : Nat) : (W n, sigma n) ∈ lMinDomain S T x :=
    (hminExists n).choose_spec.1
  have hWend (n : Nat) :
      lExp S T x (W n) (sigma n) = lExp S T x Z (sigma n) :=
    (hminExists n).choose_spec.2
  have hWne (n : Nat) : W n ≠ Z := by
    intro hEq
    apply hZnotMin n
    simpa only [hEq] using hWmin n
  let B : Nat → Real := fun n ↦ Real.sqrt (sigma n)
  let eps : Real := Real.sqrt tau
  let R : Real := Real.sqrt (sigma 0)
  have heps : 0 < eps := by
    simpa only [eps] using Real.sqrt_pos.2 htau
  have hepsB (n : Nat) : eps ≤ B n := by
    simpa only [eps, B] using Real.sqrt_le_sqrt (hsigmaGt n).le
  have hsigmaLe (n : Nat) : sigma n ≤ sigma 0 :=
    hsigmaAnti.antitone (Nat.zero_le n)
  have hBR (n : Nat) : B n ≤ R := by
    simpa only [B, R] using Real.sqrt_le_sqrt (hsigmaLe n)
  have hsig0 : 0 < sigma 0 := htau.trans (hsigmaGt 0)
  have hR2 : R ^ 2 = sigma 0 := by
    simpa only [R] using Real.sq_sqrt hsig0.le
  have hslab : Set.Icc (T - R ^ 2) T ⊆ D.regular := by
    intro r hr
    have hnonneg : 0 ≤ T - r := by linarith [hr.2]
    have hle : T - r ≤ sigma 0 := by
      rw [hR2] at hr
      linarith [hr.1]
    have hsqrtMem : Real.sqrt (T - r) ∈
        Set.Icc (0 : Real) (Real.sqrt (sigma 0)) :=
      ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt hle⟩
    have hreg := lExpPosDom_regularity S T x Z (hZdomN 0) hsqrtMem
    have heq : T - (Real.sqrt (T - r)) ^ 2 = r := by
      rw [Real.sq_sqrt hnonneg]
      ring
    simpa only [heq] using hreg
  have hWdom (n : Nat) : B n ∈ lRegularizedDomain S T x (W n) := by
    have hdom := ((mem_lMinDomain S T x (W n) (sigma n)).1 (hWmin n)).1
    have hdata := (mem_lExpPosDom S T x (W n) (sigma n)).1 hdom
    simpa only [B] using hdata.2.2
  have hZreg (n : Nat) : B n ∈ lRegularizedDomain S T x Z := by
    have hdata := (mem_lExpPosDom S T x Z (sigma n)).1 (hZdomN n)
    simpa only [B] using hdata.2.2
  let aZ : Nat → Real := fun n ↦
    lRegularizedAction S T (lRegularizedCurve S T x Z) 0 (B n)
  have hBLim : Tendsto B atTop (nhds eps) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hsigmaLim
    change Tendsto (fun n ↦ Real.sqrt (sigma n)) atTop
      (nhds (Real.sqrt tau))
    convert h using 1 ; rfl
  have haZlim : Tendsto aZ atTop
      (nhds (lRegularizedAction S T (lRegularizedCurve S T x Z) 0 eps)) := by
    have hcontinuous := continuousAt_lRegularizedAction_lRegularizedCurve (I := I) S hS T x heps
      (by simpa only [eps] using
        ((mem_lExpPosDom S T x Z tau).1 hZdom).2.2)
    have hresult := hcontinuous.tendsto.comp
      ((tendsto_const_nhds : Tendsto (fun _ : Nat ↦ Z) atTop (nhds Z)).prodMk_nhds hBLim)
    change Tendsto
      (fun n ↦ lRegularizedAction S T (lRegularizedCurve S T x Z) 0 (B n))
      atTop (nhds (lRegularizedAction S T (lRegularizedCurve S T x Z) 0 eps)) at hresult
    simpa only [aZ] using hresult
  obtain ⟨A, hA⟩ := (Metric.isBounded_range_of_tendsto aZ haZlim).bddAbove
  have hWact (n : Nat) :
      lRegularizedAction S T (lRegularizedCurve S T x (W n)) 0 (B n) ≤ A := by
    have hminEq := ((mem_lMinDomain S T x (W n) (sigma n)).1 (hWmin n)).2
    have hcostEq :
        lRegularizedAction S T (lRegularizedCurve S T x (W n)) 0 (B n) =
          lCost S T x (lExp S T x (W n) (sigma n)) (sigma n) := by
      calc
        lRegularizedAction S T (lRegularizedCurve S T x (W n)) 0 (B n) =
            lLength S T (squareRootReparametrization (lRegularizedCurve S T x (W n))) 0
              (sigma n) := by
          simpa only [B] using
            (lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T (lRegularizedCurve S T x (W n))
              (sigma n) (hsigmaPos n).le).symm
        _ = lCost S T x (lExp S T x (W n) (sigma n)) (sigma n) := by
          rw [show squareRootReparametrization (lRegularizedCurve S T x (W n)) =
            (fun r ↦ lRegularizedCurve S T x (W n) (Real.sqrt r)) by rfl]
          simpa only [lExp] using hminEq
    have hcostLe := lCost_le_ray (I := I) S hS T x Z (B n)
      (by simpa only [B] using Real.sqrt_pos.2 (htau.trans (hsigmaGt n)))
      (hZreg n)
    have hcostLe' :
        lCost S T x (lExp S T x Z (sigma n)) (sigma n) ≤ aZ n := by
      simpa only [lExp, B, aZ, Real.sq_sqrt (hsigmaPos n).le] using hcostLe
    calc
      lRegularizedAction S T (lRegularizedCurve S T x (W n)) 0 (B n) =
          lCost S T x (lExp S T x (W n) (sigma n)) (sigma n) := hcostEq
      _ = lCost S T x (lExp S T x Z (sigma n)) (sigma n) := by
        rw [hWend n]
      _ ≤ aZ n := hcostLe'
      _ ≤ A := hA (Set.mem_range_self n)
  have hWbounded : Bornology.IsBounded (Set.range W) :=
    isBounded_range_initialVector_of_lRegularizedAction_le (I := I) S hS T x W B eps R A heps hepsB hBR
      hslab hWdom hWact
  let : ProperSpace (TangentSpace I x) := FiniteDimensional.proper Real _
  obtain ⟨W0, _hW0cl, phi, hphi, hWlim⟩ :=
    tendsto_subseq_of_bounded hWbounded (fun n ↦ Set.mem_range_self n)
  have hsigmaSub : Tendsto (fun n ↦ sigma (phi n)) atTop (nhds tau) :=
    hsigmaLim.comp hphi.tendsto_atTop
  have hWdown (n : Nat) : (W (phi n), tau) ∈ lMinDomain S T x :=
    lMinDomain_down S hS T x (W (phi n)) (hWmin (phi n)) htau
      (hsigmaGt (phi n)).le
  have hW0regR : R ∈ lRegularizedDomain S T x W0 :=
    mem_lRegularizedDomain_of_time_slab S hS T x W0 R (Real.sqrt_nonneg _) hslab
  have hW0reg : Real.sqrt tau ∈ lRegularizedDomain S T x W0 :=
    lRegularizedDomain_segment S T x W0 hW0regR (Real.sqrt_nonneg tau)
      (by simpa only [R] using Real.sqrt_le_sqrt (hsigmaGt 0).le)
  have hW0dom : (W0, tau) ∈ lExpPosDom S T x :=
    (mem_lExpPosDom S T x W0 tau).2 ⟨htau, htau.le, hW0reg⟩
  have hW0min : (W0, tau) ∈ lMinDomain S T x :=
    lMinimizingVector_lim S hS T x hWdown hWlim hW0dom
  have hWpair : Tendsto (fun n ↦ (W (phi n), sigma (phi n))) atTop
      (nhds (W0, tau)) := hWlim.prodMk_nhds hsigmaSub
  have hZpair : Tendsto (fun n ↦ (Z, sigma (phi n))) atTop
      (nhds (Z, tau)) := tendsto_const_nhds.prodMk_nhds hsigmaSub
  have hWExpAt : ContinuousAt
      (fun p : E × Real ↦ lExp S T x p.1 p.2) (W0, tau) :=
    ((lExp_smoothOn S hS T x) (W0, tau) hW0dom).continuousWithinAt.continuousAt
      ((lExpPosDom_open S hS T x).mem_nhds hW0dom)
  have hZExpAt : ContinuousAt
      (fun p : E × Real ↦ lExp S T x p.1 p.2) (Z, tau) :=
    ((lExp_smoothOn S hS T x) (Z, tau) hZdom).continuousWithinAt.continuousAt
      ((lExpPosDom_open S hS T x).mem_nhds hZdom)
  have hWExpLim : Tendsto
      (fun n ↦ lExp S T x (W (phi n)) (sigma (phi n))) atTop
      (nhds (lExp S T x W0 tau)) := by
    have h := hWExpAt.tendsto.comp hWpair
    convert h using 1 ; rfl
  have hZExpLim : Tendsto
      (fun n ↦ lExp S T x Z (sigma (phi n))) atTop
      (nhds (lExp S T x Z tau)) := by
    have h := hZExpAt.tendsto.comp hZpair
    convert h using 1 ; rfl
  have hend0 : lExp S T x W0 tau = lExp S T x Z tau := by
    apply tendsto_nhds_unique hWExpLim
    exact hZExpLim.congr'
      (Filter.Eventually.of_forall fun n ↦ (hWend (phi n)).symm)
  by_cases hW0ne : W0 ≠ Z
  · exact ⟨W0, hW0ne, hW0min, hend0⟩
  have hW0eq : W0 = Z := not_ne_iff.mp hW0ne
  have hlocal := lExpTime_local (I := I) S hS T x Z tau hZdom hconj
  obtain ⟨Phi, hPhiSource, hPhiEq⟩ := hlocal
  have hWpairZ : Tendsto (fun n ↦ (W (phi n), sigma (phi n))) atTop
      (nhds (Z, tau)) := by
    simpa only [hW0eq] using hWpair
  have hWsrc : ∀ᶠ n in atTop,
      (W (phi n), sigma (phi n)) ∈ Phi.source :=
    hWpairZ.eventually (Phi.open_source.mem_nhds hPhiSource)
  have hZsrc : ∀ᶠ n in atTop,
      (Z, sigma (phi n)) ∈ Phi.source :=
    hZpair.eventually (Phi.open_source.mem_nhds hPhiSource)
  obtain ⟨n, hnW, hnZ⟩ := (hWsrc.and hZsrc).exists
  have hpairEq : (W (phi n), sigma (phi n)) = (Z, sigma (phi n)) := by
    apply Phi.injOn hnW hnZ
    rw [← hPhiEq hnW, ← hPhiEq hnZ]
    exact Prod.ext (hWend (phi n)) rfl
  exact ((hWne (phi n)) (congrArg Prod.fst hpairEq)).elim

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/CutLocus/Alternative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/CutLocus/Injectivity.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bornology Bundle Filter Function Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}

def lInjDomain
    (S : SolutionOn (I := I) (M := M) D) (T : Real) (x : M)
    (tau : Real) : Set E :=
  {Z | ∃ sigma > tau, (Z, sigma) ∈ lMinDomain S T x}

theorem lInj_isOpen
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : Real) (x : M) (tau : Real) :
    IsOpen (lInjDomain S T x tau) := by
  classical
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  rw [isOpen_iff_mem_nhds]
  intro Z hZ
  obtain ⟨sigma, hsigma, hZmin⟩ := hZ
  have hsigmaPos : 0 < sigma := lMinDomain_pos S T x Z sigma hZmin
  have hmaxS : max tau 0 < sigma := max_lt hsigma hsigmaPos
  let rho : Real := (max tau 0 + sigma) / 2
  have htRho : tau < rho := by
    dsimp only [rho]
    linarith [le_max_left tau 0, hmaxS]
  have hRhoS : rho < sigma := by
    dsimp only [rho]
    linarith [hmaxS]
  have hrho : 0 < rho := by
    dsimp only [rho]
    linarith [le_max_right tau 0, hmaxS]
  have hZrho : (Z, rho) ∈ lMinDomain S T x :=
    lMinDomain_down S hS T x Z hZmin hrho hRhoS.le
  have hZdom : (Z, rho) ∈ lExpPosDom S T x :=
    ((mem_lMinDomain S T x Z rho).1 hZrho).1
  by_contra hnot
  have hcl : Z ∈ closure (lInjDomain S T x tau)ᶜ := by
    rw [mem_closure_iff_nhds]
    intro U hU
    by_contra hempty
    have hsub : U ⊆ lInjDomain S T x tau := by
      intro q hq
      by_contra hqnot
      exact hempty ⟨q, hq, hqnot⟩
    exact hnot (mem_of_superset hU hsub)
  choose Q hQnot hQdist using fun n : Nat ↦
    (Metric.mem_closure_iff.1 hcl (1 / ((n : Real) + 1)) (by positivity))
  have hQlim : Tendsto Q atTop (nhds Z) := by
    apply tendsto_iff_dist_tendsto_zero.2
    apply squeeze_zero'
    · exact Filter.Eventually.of_forall fun n ↦ dist_nonneg
    · exact Filter.Eventually.of_forall fun n ↦ by
        simpa only [dist_comm] using (hQdist n).le
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
  let U : Set E := (fun W : E ↦ (W, rho)) ⁻¹' lExpPosDom S T x
  have hUopen : IsOpen U := by
    apply (lExpPosDom_open S hS T x).preimage
    exact continuous_id.prodMk continuous_const
  have hZU : Z ∈ U := by
    simpa only [U, mem_preimage] using hZdom
  have hQU : ∀ᶠ n in atTop, Q n ∈ U :=
    hQlim.eventually (hUopen.mem_nhds hZU)
  obtain ⟨N, hNU⟩ := eventually_atTop.1 hQU
  let V : Nat → E := fun n ↦ Q (n + N)
  have hVlim : Tendsto V atTop (nhds Z) := by
    simpa only [V, Function.comp_def] using
      hQlim.comp (tendsto_add_atTop_nat N)
  have hVnot (n : Nat) : V n ∉ lInjDomain S T x tau :=
    hQnot (n + N)
  have hVdom (n : Nat) : (V n, rho) ∈ lExpPosDom S T x := by
    have hmem := hNU (n + N) (by omega)
    simpa only [U, V, mem_preimage] using hmem
  have hminExists (n : Nat) :
      ∃ W : TangentSpace I x,
        (W, rho) ∈ lMinDomain S T x ∧
          lExp S T x W rho = lExp S T x (V n) rho :=
    exists_lMinimizingVector_ray S hS T x (V n) rho (hVdom n)
  let W : Nat → TangentSpace I x := fun n ↦ (hminExists n).choose
  have hWmin (n : Nat) : (W n, rho) ∈ lMinDomain S T x :=
    (hminExists n).choose_spec.1
  have hWend (n : Nat) :
      lExp S T x (W n) rho = lExp S T x (V n) rho :=
    (hminExists n).choose_spec.2
  let b : Real := Real.sqrt rho
  have hb : 0 < b := by
    simpa only [b] using Real.sqrt_pos.2 hrho
  have hb2 : b ^ 2 = rho := by
    simpa only [b] using Real.sq_sqrt hrho.le
  have hslab : Icc (T - b ^ 2) T ⊆ D.regular := by
    intro r hr
    have hnonneg : 0 ≤ T - r := by linarith [hr.2]
    have hle : T - r ≤ rho := by
      rw [hb2] at hr
      linarith [hr.1]
    have hsqrt : Real.sqrt (T - r) ∈ Icc (0 : Real) (Real.sqrt rho) :=
      ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt hle⟩
    have hreg := lExpPosDom_regularity S T x Z hZdom hsqrt
    have heq : T - (Real.sqrt (T - r)) ^ 2 = r := by
      rw [Real.sq_sqrt hnonneg]
      ring
    simpa only [heq] using hreg
  have hWdom (n : Nat) : b ∈ lRegularizedDomain S T x (W n) := by
    have hdata := (mem_lExpPosDom S T x (W n) rho).1
      ((mem_lMinDomain S T x (W n) rho).1 (hWmin n)).1
    simpa only [b] using hdata.2.2
  have hVreg (n : Nat) : b ∈ lRegularizedDomain S T x (V n) := by
    have hdata := (mem_lExpPosDom S T x (V n) rho).1 (hVdom n)
    simpa only [b] using hdata.2.2
  let aV : Nat → Real := fun n ↦
    lRegularizedAction S T (lRegularizedCurve S T x (V n)) 0 b
  have haVlim : Tendsto aV atTop
      (nhds (lRegularizedAction S T (lRegularizedCurve S T x Z) 0 b)) := by
    have hcontinuous := continuousAt_lRegularizedAction_lRegularizedCurve (I := I) S hS T x hb
      (by simpa only [b] using ((mem_lExpPosDom S T x Z rho).1 hZdom).2.2)
    have hresult := hcontinuous.tendsto.comp
      (hVlim.prodMk_nhds
        (tendsto_const_nhds : Tendsto (fun _ : Nat ↦ b) atTop (nhds b)))
    change Tendsto
      (fun n ↦ lRegularizedAction S T (lRegularizedCurve S T x (V n)) 0 b)
      atTop (nhds (lRegularizedAction S T (lRegularizedCurve S T x Z) 0 b)) at hresult
    simpa only [aV] using hresult
  obtain ⟨A, hA⟩ := (Metric.isBounded_range_of_tendsto aV haVlim).bddAbove
  have hWact (n : Nat) :
      lRegularizedAction S T (lRegularizedCurve S T x (W n)) 0 b ≤ A := by
    have hminEq := ((mem_lMinDomain S T x (W n) rho).1 (hWmin n)).2
    have hcostEq :
        lRegularizedAction S T (lRegularizedCurve S T x (W n)) 0 b =
          lCost S T x (lExp S T x (W n) rho) rho := by
      calc
        lRegularizedAction S T (lRegularizedCurve S T x (W n)) 0 b =
            lLength S T (squareRootReparametrization (lRegularizedCurve S T x (W n))) 0 rho := by
          simpa only [b] using
            (lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T (lRegularizedCurve S T x (W n)) rho hrho.le).symm
        _ = lCost S T x (lExp S T x (W n) rho) rho := by
          change lLength S T (squareRootReparametrization (lRegularizedCurve S T x (W n))) 0 rho =
            lCost S T x (lRegularizedCurve S T x (W n) (Real.sqrt rho)) rho
          exact hminEq
    have hcostLe := lCost_le_ray (I := I) S hS T x (V n) b hb (hVreg n)
    have hcostLe' :
        lCost S T x (lExp S T x (V n) rho) rho ≤ aV n := by
      simpa only [lExp, b, aV, hb2] using hcostLe
    calc
      lRegularizedAction S T (lRegularizedCurve S T x (W n)) 0 b =
          lCost S T x (lExp S T x (W n) rho) rho := hcostEq
      _ = lCost S T x (lExp S T x (V n) rho) rho := by rw [hWend n]
      _ ≤ aV n := hcostLe'
      _ ≤ A := hA (Set.mem_range_self n)
  have hWbounded : Bornology.IsBounded (Set.range W) :=
    isBounded_range_initialVector_of_lRegularizedAction_le (I := I) S hS T x W (fun _ : Nat ↦ b) b b A hb
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hslab hWdom hWact
  let : ProperSpace (TangentSpace I x) := FiniteDimensional.proper Real _
  obtain ⟨W0, _hW0cl, phi, hphi, hWlim⟩ :=
    tendsto_subseq_of_bounded hWbounded (fun n ↦ Set.mem_range_self n)
  have hW0reg : b ∈ lRegularizedDomain S T x W0 :=
    mem_lRegularizedDomain_of_time_slab S hS T x W0 b hb.le hslab
  have hW0dom : (W0, rho) ∈ lExpPosDom S T x :=
    (mem_lExpPosDom S T x W0 rho).2 ⟨hrho, hrho.le, hW0reg⟩
  have hW0min : (W0, rho) ∈ lMinDomain S T x :=
    lMinimizingVector_lim S hS T x (fun n ↦ hWmin (phi n)) hWlim hW0dom
  have hVsub : Tendsto (fun n ↦ V (phi n)) atTop (nhds Z) :=
    hVlim.comp hphi.tendsto_atTop
  have hWpair : Tendsto (fun n ↦ (W (phi n), rho)) atTop
      (nhds (W0, rho)) := hWlim.prodMk_nhds tendsto_const_nhds
  have hVpair : Tendsto (fun n ↦ (V (phi n), rho)) atTop
      (nhds (Z, rho)) := hVsub.prodMk_nhds tendsto_const_nhds
  have hWExpAt : ContinuousAt
      (fun p : E × Real ↦ lExp S T x p.1 p.2) (W0, rho) :=
    ((lExp_smoothOn S hS T x) (W0, rho) hW0dom).continuousWithinAt.continuousAt
      ((lExpPosDom_open S hS T x).mem_nhds hW0dom)
  have hVExpAt : ContinuousAt
      (fun p : E × Real ↦ lExp S T x p.1 p.2) (Z, rho) :=
    ((lExp_smoothOn S hS T x) (Z, rho) hZdom).continuousWithinAt.continuousAt
      ((lExpPosDom_open S hS T x).mem_nhds hZdom)
  have hWExpLim : Tendsto (fun n ↦ lExp S T x (W (phi n)) rho) atTop
      (nhds (lExp S T x W0 rho)) := by
    change Tendsto
      ((fun p : E × Real ↦ lExp S T x p.1 p.2) ∘
        fun n ↦ (W (phi n), rho)) atTop (nhds (lExp S T x W0 rho))
    exact hWExpAt.tendsto.comp hWpair
  have hVExpLim : Tendsto (fun n ↦ lExp S T x (V (phi n)) rho) atTop
      (nhds (lExp S T x Z rho)) := by
    change Tendsto
      ((fun p : E × Real ↦ lExp S T x p.1 p.2) ∘
        fun n ↦ (V (phi n), rho)) atTop (nhds (lExp S T x Z rho))
    exact hVExpAt.tendsto.comp hVpair
  have hend0 : lExp S T x W0 rho = lExp S T x Z rho := by
    apply tendsto_nhds_unique hWExpLim
    exact hVExpLim.congr'
      (Filter.Eventually.of_forall fun n ↦ (hWend (phi n)).symm)
  have hW0eq : W0 = Z :=
    lMinimizingVector_unique_lt S hS T x (Z := Z) (W := W0)
      hZmin hrho hRhoS hW0min hend0
  have hlocal := lExp_localDiffeo S hS T x Z rho hZdom
    (lMinimizingVector_nconj_lt S hS T x hZmin hRhoS)
  obtain ⟨Phi, hPhiSource, hPhiEq⟩ := hlocal
  have hWsubZ : Tendsto (fun n ↦ W (phi n)) atTop (nhds Z) := by
    change Tendsto (W ∘ phi) atTop (nhds Z)
    rw [← hW0eq]
    exact hWlim
  have hWsrc : ∀ᶠ n in atTop, W (phi n) ∈ Phi.source :=
    hWsubZ.eventually (Phi.open_source.mem_nhds hPhiSource)
  have hVsrc : ∀ᶠ n in atTop, V (phi n) ∈ Phi.source :=
    hVsub.eventually (Phi.open_source.mem_nhds hPhiSource)
  obtain ⟨n, hnW, hnV⟩ := (hWsrc.and hVsrc).exists
  have hEq : W (phi n) = V (phi n) := by
    apply Phi.injOn hnW hnV
    rw [← hPhiEq hnW, ← hPhiEq hnV]
    exact hWend (phi n)
  apply hVnot (phi n)
  refine ⟨rho, htRho, ?_⟩
  have hm := hWmin (phi n)
  change (show E from W (phi n), rho) ∈ lMinDomain S T x at hm
  rw [hEq] at hm
  exact hm

omit [NeZero (Module.finrank ℝ E)] in
theorem lInj_local
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : Real) (x : M) (tau : Real) (htau : 0 < tau) {Z : E}
    (hZ : Z ∈ lInjDomain S T x tau) :
    IsLocalDiffeomorphAt 𝓘(Real, E) I ∞
      (fun W : E => lExp S T x W tau) Z := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  obtain ⟨sigma, hsigma, hmin⟩ := hZ
  have hminTau : (Z, tau) ∈ lMinDomain S T x :=
    lMinDomain_down S hS T x Z hmin htau hsigma.le
  have hdom : (Z, tau) ∈ lExpPosDom S T x :=
    ((mem_lMinDomain S T x Z tau).1 hminTau).1
  have hconj : ¬ IsLConjugate S T x Z tau :=
    lMinimizingVector_nconj_lt S hS T x hmin hsigma
  exact lExp_localDiffeo S hS T x Z tau hdom hconj

theorem lInj_inj
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : Real) (x : M) (tau : Real) (htau : 0 < tau) :
    Set.InjOn (fun Z : E => lExp S T x Z tau) (lInjDomain S T x tau) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  intro Z hZ W hW hend
  obtain ⟨sigmaZ, hsigmaZ, hZmin⟩ := hZ
  obtain ⟨sigmaW, hsigmaW, hWmin⟩ := hW
  let sigma : Real := min sigmaZ sigmaW
  have htauSigma : tau < sigma := lt_min hsigmaZ hsigmaW
  have hZsigma : (Z, sigma) ∈ lMinDomain S T x :=
    lMinDomain_down S hS T x Z hZmin (htau.trans htauSigma) (min_le_left _ _)
  have hWtau : (W, tau) ∈ lMinDomain S T x :=
    lMinDomain_down S hS T x W hWmin htau (htauSigma.le.trans (min_le_right _ _))
  exact (lMinimizingVector_unique_lt S hS T x (Z := Z) (W := W)
    hZsigma htau htauSigma hWtau hend.symm).symm

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/CutLocus/Injectivity.lean ======
