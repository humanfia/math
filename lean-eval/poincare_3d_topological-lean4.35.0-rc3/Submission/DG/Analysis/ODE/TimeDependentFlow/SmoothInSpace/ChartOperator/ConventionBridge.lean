-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/VariationalODE/EuclideanVariationalODE.lean, DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/CovariantIdentity/VariationalLift.lean, DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/CovariantIdentity/Transport.lean, DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/CovariantIdentity/Covariant.lean, DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/ChartOperator/ChartDictionary.lean, DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/ChartOperator/ConventionBridge.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Submission.DG.Analysis.ODE.TimeDependentFlow.SmoothInSpace.VariationalODE.BanachIC
import Submission.DG.Analysis.ODE.TimeDependentFlow.VariationalEquation.VariationalFlow
import Submission.DG.Geometry.Connection.LeviCivita.Defs
import Submission.DG.Analysis.ODE.TimeDependentFlow.Regularity.PushforwardSmooth

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/VariationalODE/EuclideanVariationalODE.lean ======
section



noncomputable section

namespace DifferentialGeometry.Analysis.ODE.Flow

open Set Metric Function ContinuousLinearMap
open scoped Topology NNReal ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]
variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem hasDerivAt_line (x δ : E) :
    HasDerivAt (fun rr : ℝ => x + rr • δ) δ 0 := by
  have h1 : HasDerivAt (fun rr : ℝ => rr • δ) δ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const δ
  have h2 : HasDerivAt (fun rr : ℝ => x + rr • δ) (0 + δ) 0 :=
    (hasDerivAt_const (0 : ℝ) x).add h1
  simpa using h2

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem partial_spatial_fderiv_eq_comp_inl
    {x : E} {s : ℝ} (hΦdiff : DifferentiableAt ℝ Φ (x, s)) :
    fderiv ℝ (fun y => Φ (y, s)) x
      = (fderiv ℝ Φ (x, s)).comp (ContinuousLinearMap.inl ℝ E ℝ) := by
  have hslice : HasFDerivAt (fun y => Φ (y, s))
      ((fderiv ℝ Φ (x, s)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x :=
    hΦdiff.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x s)
  exact hslice.fderiv

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem flow_joint_fderiv_inr_eq
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    {x : E} {s : ℝ} (hx : x ∈ closedBall x₀ r) (hs : s ∈ Ioo tmin tmax)
    (hΦdiff : DifferentiableAt ℝ Φ (x, s)) :
    fderiv ℝ Φ (x, s) (ContinuousLinearMap.inr ℝ E ℝ 1) = f s (Φ (x, s)) := by
  have hcurve : HasDerivAt (fun u => Φ (x, u))
      (fderiv ℝ Φ (x, s) (ContinuousLinearMap.inr ℝ E ℝ 1)) s := by
    have hcomp : HasDerivAt (fun u : ℝ => (x, u)) (ContinuousLinearMap.inr ℝ E ℝ 1) s := by
      have : HasDerivAt (fun u : ℝ => (x, u)) ((0 : E), (1 : ℝ)) s := by
        simpa using (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
      simpa [ContinuousLinearMap.inr_apply] using this
    exact hΦdiff.hasFDerivAt.comp_hasDerivAt s hcomp
  have hflow : HasDerivAt (fun u => Φ (x, u)) (f s (Φ (x, s))) s := by
    have hwithin := hΦ.hasDerivWithinAt x hx s (Ioo_subset_Icc_self hs)
    exact hwithin.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  exact hcurve.unique hflow

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem contDiffAt_of_mem {U : Set (E × ℝ)} (hUopen : IsOpen U)
    (hΦsmooth : ContDiffOn ℝ ∞ Φ U) {q : E × ℝ} (hq : q ∈ U) :
    ContDiffAt ℝ ∞ Φ q :=
  hΦsmooth.contDiffAt (hUopen.mem_nhds hq)

section PerDirection

variable (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
  (hf : ContDiff ℝ ∞ (uncurry f))
  {U : Set (E × ℝ)} (hUopen : IsOpen U)
  (hΦsmooth : ContDiffOn ℝ ∞ Φ U)

include hΦ hf hUopen hΦsmooth in
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem IsLocalFlow.hasDerivAt_partial_spatial_fderiv_apply
    {x : E} {s : ℝ} (hxsU : (x, s) ∈ U)
    (hx : x ∈ ball x₀ r) (hs : s ∈ Ioo tmin tmax) (δ : E) :
    HasDerivAt (fun u : ℝ => fderiv ℝ (fun y => Φ (y, u)) x δ)
      (fderiv ℝ (f s) (Φ (x, s)) (fderiv ℝ (fun y => Φ (y, s)) x δ)) s := by
  have hΦ_at : ∀ q ∈ U, ContDiffAt ℝ ∞ Φ q := fun q hq => contDiffAt_of_mem hUopen hΦsmooth hq
  have hΦ_xs : ContDiffAt ℝ ∞ Φ (x, s) := hΦ_at _ hxsU
  have hΦ_diffOn : ∀ q ∈ U, DifferentiableAt ℝ Φ q := fun q hq =>
    (hΦ_at q hq).differentiableAt (by simp)
  have hone_one_le : (1 + 1 : WithTop ℕ∞) ≤ ∞ := by decide
  have hsndDiff : DifferentiableAt ℝ (fderiv ℝ Φ) (x, s) :=
    (hΦ_xs.fderiv_right (m := 1) hone_one_le).differentiableAt (by simp)
  have hsndHas : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) (x, s)) (x, s) :=
    hsndDiff.hasFDerivAt
  set B := fderiv ℝ (fderiv ℝ Φ) (x, s) with hB
  have hsymm : IsSymmSndFDerivAt ℝ Φ (x, s) := by
    refine hΦ_xs.isSymmSndFDerivAt ?_
    rw [minSmoothness_of_isRCLikeNormedField]; decide
  set eX : E × ℝ := ContinuousLinearMap.inl ℝ E ℝ δ with heX
  set eT : E × ℝ := ContinuousLinearMap.inr ℝ E ℝ 1 with heT
  have hcurveT : HasDerivAt (fun u : ℝ => (x, u)) eT s := by
    have : HasDerivAt (fun u : ℝ => (x, u)) ((0 : E), (1 : ℝ)) s := by
      simpa using (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
    simpa [heT, ContinuousLinearMap.inr_apply] using this
  have hfderivCurve : HasDerivAt (fun u : ℝ => fderiv ℝ Φ (x, u)) (B eT) s :=
    hsndHas.comp_hasDerivAt s hcurveT
  have hslopeApply : HasDerivAt (fun u : ℝ => fderiv ℝ Φ (x, u) eX) (B eT eX) s := by
    have := (ContinuousLinearMap.apply ℝ E eX).hasFDerivAt.comp_hasDerivAt s hfderivCurve
    let h : HasDerivAt (fun u : ℝ => fderiv ℝ Φ (x, u) eX) (B eT eX) s := this
    exact h
  have hUx_open : IsOpen {u : ℝ | (x, u) ∈ U} := hUopen.preimage (by fun_prop)
  have hEvEq : (fun u : ℝ => fderiv ℝ Φ (x, u) eX)
      =ᶠ[𝓝 s] (fun u : ℝ => fderiv ℝ (fun y => Φ (y, u)) x δ) := by
    filter_upwards [hUx_open.mem_nhds (show s ∈ {u : ℝ | (x, u) ∈ U} from hxsU)] with u hu
    rw [partial_spatial_fderiv_eq_comp_inl (hΦ_diffOn _ hu)]
    simp [heX, ContinuousLinearMap.comp_apply]
  have hLHS :
      HasDerivAt (fun u : ℝ => fderiv ℝ (fun y => Φ (y, u)) x δ) (B eT eX) s :=
    hEvEq.hasDerivAt_iff.mp hslopeApply
  have hswap : B eT eX = B eX eT := hsymm eT eX
  have hlineCurve : HasDerivAt (fun rr : ℝ => (x + rr • δ, s)) eX 0 := by
    have : HasDerivAt (fun rr : ℝ => (x + rr • δ, s)) (δ, (0 : ℝ)) 0 := by
      simpa using (hasDerivAt_line x δ).prodMk (hasDerivAt_const (0 : ℝ) s)
    simpa [heX, ContinuousLinearMap.inl_apply] using this
  have hcompLine :
      HasDerivAt (fun rr : ℝ => fderiv ℝ Φ (x + rr • δ, s) eT) (B eX eT) 0 := by
    have h1 : HasDerivAt (fun rr : ℝ => fderiv ℝ Φ (x + rr • δ, s)) (B eX) 0 :=
      hsndHas.comp_hasDerivAt_of_eq 0 hlineCurve (by simp)
    have := (ContinuousLinearMap.apply ℝ E eT).hasFDerivAt.comp_hasDerivAt 0 h1
    let h : HasDerivAt (fun rr : ℝ => fderiv ℝ Φ (x + rr • δ, s) eT)
        (B eX eT) 0 := this
    exact h
  have hball_open : IsOpen {rr : ℝ | (x + rr • δ) ∈ ball x₀ (r : ℝ)} :=
    (isOpen_ball).preimage (by fun_prop)
  have hball_mem : (0 : ℝ) ∈ {rr : ℝ | (x + rr • δ) ∈ ball x₀ (r : ℝ)} := by
    simpa using hx
  have hUline_open : IsOpen {rr : ℝ | (x + rr • δ, s) ∈ U} :=
    hUopen.preimage (by fun_prop)
  have hUline_mem : (0 : ℝ) ∈ {rr : ℝ | (x + rr • δ, s) ∈ U} := by simpa using hxsU
  have hEqLine : (fun rr : ℝ => fderiv ℝ Φ (x + rr • δ, s) eT)
      =ᶠ[𝓝 0] (fun rr : ℝ => f s (Φ (x + rr • δ, s))) := by
    filter_upwards [hball_open.mem_nhds hball_mem, hUline_open.mem_nhds hUline_mem]
      with rr hrr hrrU
    have hxb : (x + rr • δ) ∈ closedBall x₀ (r : ℝ) := ball_subset_closedBall hrr
    have hdiff : DifferentiableAt ℝ Φ (x + rr • δ, s) := hΦ_diffOn _ hrrU
    simpa [heT] using flow_joint_fderiv_inr_eq hΦ hxb hs hdiff
  have hRHSline :
      HasDerivAt (fun rr : ℝ => f s (Φ (x + rr • δ, s))) (B eX eT) 0 :=
    hEqLine.hasDerivAt_iff.mp hcompLine
  have hRHSchain :
      HasDerivAt (fun rr : ℝ => f s (Φ (x + rr • δ, s)))
        (fderiv ℝ (f s) (Φ (x, s)) (fderiv ℝ (fun y => Φ (y, s)) x δ)) 0 := by
    have hfs_diff : DifferentiableAt ℝ (f s) (Φ (x, s)) := by
      have : ContDiffAt ℝ ∞ (f s) (Φ (x, s)) := by
        have hcd : ContDiffAt ℝ ∞ (uncurry f) (s, Φ (x, s)) :=
          hf.contDiffAt
        exact hcd.comp _ (contDiffAt_const.prodMk contDiffAt_id)
      exact this.differentiableAt (by simp)
    have hinner : HasDerivAt (fun rr : ℝ => Φ (x + rr • δ, s))
        (fderiv ℝ (fun y => Φ (y, s)) x δ) 0 := by
      have hsliceDiff : DifferentiableAt ℝ (fun y => Φ (y, s)) x :=
        (hΦ_diffOn _ hxsU).comp x (differentiableAt_id.prodMk (differentiableAt_const s))
      have hsliceHas : HasFDerivAt (fun y => Φ (y, s))
          (fderiv ℝ (fun y => Φ (y, s)) x) x := hsliceDiff.hasFDerivAt
      have := hsliceHas.comp_hasDerivAt_of_eq 0 (hasDerivAt_line x δ) (by simp)
      let h : HasDerivAt (fun rr : ℝ => Φ (x + rr • δ, s))
          (fderiv ℝ (fun y => Φ (y, s)) x δ) 0 := this
      exact h
    have := hfs_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hinner (by simp)
    let h : HasDerivAt (fun rr : ℝ => f s (Φ (x + rr • δ, s)))
        (fderiv ℝ (f s) (Φ (x, s)) (fderiv ℝ (fun y => Φ (y, s)) x δ)) 0 := this
    exact h
  have hBval : B eX eT
      = fderiv ℝ (f s) (Φ (x, s)) (fderiv ℝ (fun y => Φ (y, s)) x δ) :=
    hRHSline.unique hRHSchain
  rw [hswap, hBval] at hLHS
  exact hLHS

end PerDirection

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem IsLocalFlow.hasDerivAt_partial_spatial_fderiv
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf : ContDiff ℝ ∞ (uncurry f))
    {U : Set (E × ℝ)} (hUopen : IsOpen U) (hΦsmooth : ContDiffOn ℝ ∞ Φ U)
    {x : E} {s : ℝ} (hxsU : (x, s) ∈ U)
    (hx : x ∈ ball x₀ r) (hs : s ∈ Ioo tmin tmax) :
    HasDerivAt (fun u : ℝ => fderiv ℝ (fun y => Φ (y, u)) x)
      ((fderiv ℝ (f s) (Φ (x, s))).comp (fderiv ℝ (fun y => Φ (y, s)) x)) s := by
  have hΦ_at : ∀ q ∈ U, ContDiffAt ℝ ∞ Φ q := fun q hq => contDiffAt_of_mem hUopen hΦsmooth hq
  have hΦ_xs : ContDiffAt ℝ ∞ Φ (x, s) := hΦ_at _ hxsU
  have hΦ_diffOn : ∀ q ∈ U, DifferentiableAt ℝ Φ q := fun q hq =>
    (hΦ_at q hq).differentiableAt (by simp)
  set Lsp : E × ℝ → (E →L[ℝ] E) :=
    fun q => (fderiv ℝ Φ q).comp (ContinuousLinearMap.inl ℝ E ℝ) with hLsp
  have hfderivSmooth : ContDiffAt ℝ ∞ (fderiv ℝ Φ) (x, s) :=
    hΦ_xs.fderiv_right (m := ∞) (by simp)
  have hLspSmooth : ContDiffAt ℝ ∞ Lsp (x, s) := by
    have hpost : ContDiffAt ℝ ∞
        (fun L : E × ℝ →L[ℝ] E => L.comp (ContinuousLinearMap.inl ℝ E ℝ)) (fderiv ℝ Φ (x, s)) :=
      (ContinuousLinearMap.compL ℝ E (E × ℝ) E |>.flip
        (ContinuousLinearMap.inl ℝ E ℝ)).contDiff.contDiffAt
    exact hpost.comp _ hfderivSmooth
  have hLspTime : ContDiffAt ℝ ∞ (fun u : ℝ => Lsp (x, u)) s :=
    hLspSmooth.comp s (contDiffAt_const.prodMk contDiffAt_id)
  have hLspTimeDiff : DifferentiableAt ℝ (fun u : ℝ => Lsp (x, u)) s :=
    hLspTime.differentiableAt (by simp)
  set D' : E →L[ℝ] E := deriv (fun u : ℝ => Lsp (x, u)) s with hD'
  have hLspDeriv : HasDerivAt (fun u : ℝ => Lsp (x, u)) D' s := hLspTimeDiff.hasDerivAt
  have hUx_open : IsOpen {u : ℝ | (x, u) ∈ U} := hUopen.preimage (by fun_prop)
  have hSliceEq : (fun u : ℝ => Lsp (x, u))
      =ᶠ[𝓝 s] (fun u : ℝ => fderiv ℝ (fun y => Φ (y, u)) x) := by
    filter_upwards [hUx_open.mem_nhds (show s ∈ {u : ℝ | (x, u) ∈ U} from hxsU)] with u hu
    rw [hLsp, partial_spatial_fderiv_eq_comp_inl (hΦ_diffOn _ hu)]
  have hSliceDeriv : HasDerivAt (fun u : ℝ => fderiv ℝ (fun y => Φ (y, u)) x) D' s :=
    hSliceEq.hasDerivAt_iff.mp hLspDeriv
  set RHS : E →L[ℝ] E :=
    (fderiv ℝ (f s) (Φ (x, s))).comp (fderiv ℝ (fun y => Φ (y, s)) x) with hRHS
  have hDeq : D' = RHS := by
    apply ContinuousLinearMap.ext
    intro δ
    have hcurveδ : HasDerivAt (fun u : ℝ => fderiv ℝ (fun y => Φ (y, u)) x δ) (D' δ) s := by
      have := (ContinuousLinearMap.apply ℝ E δ).hasFDerivAt.comp_hasDerivAt s hSliceDeriv
      let h : HasDerivAt (fun u : ℝ => fderiv ℝ (fun y => Φ (y, u)) x δ)
          (D' δ) s := this
      exact h
    have hvarδ := IsLocalFlow.hasDerivAt_partial_spatial_fderiv_apply hΦ hf hUopen hΦsmooth
      hxsU hx hs δ
    have := hcurveδ.unique hvarδ
    rw [this, hRHS, ContinuousLinearMap.comp_apply]
  rw [← hDeq]
  exact hSliceDeriv

end DifferentialGeometry.Analysis.ODE.Flow
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/VariationalODE/EuclideanVariationalODE.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/CovariantIdentity/VariationalLift.lean ======
section

open DifferentialGeometry.Geometry.Connection


noncomputable section

namespace DifferentialGeometry.Analysis.ODE

open Set Function Bundle
open scoped Manifold Topology ContDiff

open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem hasDerivAt_clm_pre_post
    {A : ℝ → (E →L[ℝ] E)} {A' : E →L[ℝ] E} {t : ℝ}
    (hA : HasDerivAt A A' t) (Q : E →L[ℝ] E) (d : E) :
    HasDerivAt (fun s : ℝ => Q (A s d)) (Q (A' d)) t := by
  have hEval : HasDerivAt (fun s : ℝ => A s d) (A' d) t := by
    have := (ContinuousLinearMap.apply ℝ E d).hasFDerivAt.comp_hasDerivAt t hA
    change HasDerivAt (fun s : ℝ => A s d) (A' d) t at this
    exact this
  have := Q.hasFDerivAt.comp_hasDerivAt t hEval
  change HasDerivAt (fun s : ℝ => Q (A s d)) (Q (A' d)) t at this
  exact this

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [SigmaCompactSpace M]
    [T2Space M] [BoundarylessManifold I M] in
theorem hasDerivAt_mfderiv_flow_of_chart
    (Fam : ℝ → (M → M)) (t : ℝ) (x : M) (v : TangentSpace I x)
    (Q : E →L[ℝ] E) (d : E)
    {Dchart : ℝ → (E →L[ℝ] E)} {Dchart' : E →L[ℝ] E}
    (hDchart : HasDerivAt Dchart Dchart' t)
    (hagree : (fun s : ℝ => (mfderiv I I (Fam s) x v : E))
      =ᶠ[𝓝 t] (fun s : ℝ => Q (Dchart s d))) :
    HasDerivAt (fun s : ℝ => (mfderiv I I (Fam s) x v : E)) (Q (Dchart' d)) t := by
  have hchart : HasDerivAt (fun s : ℝ => Q (Dchart s d)) (Q (Dchart' d)) t :=
    hasDerivAt_clm_pre_post hDchart Q d
  exact hchart.congr_of_eventuallyEq hagree

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem chartLeviCivita_flat_add_christoffel
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Π x : M, TangentSpace I x) {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α)
    (hX : MDiffAt (T% X) x) (v : TangentSpace I x) :
    (LeviCivita (I := I) g).toFun X x v
      = trivFromE (I := I) α x
          (fderiv ℝ (chartESectionRepr (I := I) α X ∘ (extChartAt I α).symm)
              (extChartAt I α x) (trivToE (I := I) α x v)
            + christoffelCorrection (I := I) g α x
                (chartESectionRepr (I := I) α X x) v) := by
  rw [LeviCivita_chart_apply (I := I) g α hx hX v]
  rw [chartLeviCivita_apply (I := I) g α X hx v]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem chartLeviCivita_flat_eq_sub_christoffel
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Π x : M, TangentSpace I x) {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α)
    (hX : MDiffAt (T% X) x) (v : TangentSpace I x) :
    trivFromE (I := I) α x
        (fderiv ℝ (chartESectionRepr (I := I) α X ∘ (extChartAt I α).symm)
          (extChartAt I α x) (trivToE (I := I) α x v))
      = (LeviCivita (I := I) g).toFun X x v
          - trivFromE (I := I) α x
              (christoffelCorrection (I := I) g α x
                (chartESectionRepr (I := I) α X x) v) := by
  have hsplit := chartLeviCivita_flat_add_christoffel (I := I) g α X hx hX v
  rw [map_add] at hsplit
  rw [hsplit]
  abel

end DifferentialGeometry.Analysis.ODE
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/CovariantIdentity/VariationalLift.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/CovariantIdentity/Transport.lean ======
section

open DifferentialGeometry.Geometry.Connection

noncomputable section

namespace DifferentialGeometry.Analysis.ODE

open Set Function Bundle
open scoped Manifold Topology ContDiff

open DifferentialGeometry.Integral.Measure

section InnerCLMBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [InnerProductSpace ℝ E] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem trivFromE_innerCLM_eq_leviCivita_at_orbit
    (g : SmoothRiemannianMetric I M)
    (X : Π x : M, TangentSpace I x)
    (α : M) (d : TangentSpace I α)
    (hα : α ∈ chartLeviCivitaGoodSet (I := I) α)
    (hX : MDiffAt (T% X) α) :
    trivFromE (I := I) α α (chartLeviCivitaInnerCLM (I := I) g α X α d)
      = (LeviCivita (I := I) g) X α d := by
  have hchart :
      chartLeviCivita (I := I) g α X α d
        = trivFromE (I := I) α α (chartLeviCivitaInnerCLM (I := I) g α X α d) := by
    rw [chartLeviCivita_apply (I := I) g α X hα d]
    rw [chartLeviCivitaInnerCLM_apply (I := I) g α X α d]
  have hbundled :
      (LeviCivita (I := I) g) X α d = chartLeviCivita (I := I) g α X α d :=
    LeviCivita_chart_apply (I := I) g α hα hX d
  rw [hbundled, hchart]

end InnerCLMBridge

section Transport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] [T2Space M] in
theorem rawVariationalIdentity_of_chartFlow_value
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v : TangentSpace I x)
    (Q : E →L[ℝ] E) (d : E)
    {Dchart : ℝ → (E →L[ℝ] E)} {Dchart' : E →L[ℝ] E}
    (hDchart : HasDerivAt Dchart Dchart' t)
    (hagree : (fun s : ℝ => (mfderiv I I (Φ_fam s : M → M) x v : E))
      =ᶠ[𝓝 t] (fun s : ℝ => Q (Dchart s d)))
    (hQval : Q (Dchart' d)
      = -(LeviCivita (I := I) g) (X : ∀ x : M, TangentSpace I x) (Φ_fam t x)
          (mfderiv I I (Φ_fam t : M → M) x v)) :
    RawVariationalIdentity (I := I) g X Φ_fam t x v := by
  have h1 :=
    hasDerivAt_mfderiv_flow_of_chart (I := I) (Fam := fun s => (Φ_fam s : M → M))
      t x v Q d hDchart hagree
  rw [hQval] at h1
  exact h1

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] [T2Space M] in
theorem rawVariationalIdentity_of_chartFlow
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v : TangentSpace I x)
    (Q : E →L[ℝ] E) (d : E)
    {Dchart : ℝ → (E →L[ℝ] E)} {Dchart' : E →L[ℝ] E}
    (hDchart : HasDerivAt Dchart Dchart' t)
    (hagree : (fun s : ℝ => (mfderiv I I (Φ_fam s : M → M) x v : E))
      =ᶠ[𝓝 t] (fun s : ℝ => Q (Dchart s d)))
    (hLC : trivFromE (I := I) (Φ_fam t x) (Φ_fam t x)
        (chartLeviCivitaInnerCLM (I := I) g (Φ_fam t x)
          (X : ∀ x : M, TangentSpace I x) (Φ_fam t x)
          (mfderiv I I (Φ_fam t : M → M) x v))
      = (LeviCivita (I := I) g) (X : ∀ x : M, TangentSpace I x) (Φ_fam t x)
          (mfderiv I I (Φ_fam t : M → M) x v))
    (hQinner : Q (Dchart' d)
      = -trivFromE (I := I) (Φ_fam t x) (Φ_fam t x)
          (chartLeviCivitaInnerCLM (I := I) g (Φ_fam t x)
            (X : ∀ x : M, TangentSpace I x) (Φ_fam t x)
            (mfderiv I I (Φ_fam t : M → M) x v))) :
    RawVariationalIdentity (I := I) g X Φ_fam t x v := by
  have hQval : Q (Dchart' d)
      = -(LeviCivita (I := I) g) (X : ∀ x : M, TangentSpace I x) (Φ_fam t x)
          (mfderiv I I (Φ_fam t : M → M) x v) := by
    rw [hQinner, hLC]
  exact rawVariationalIdentity_of_chartFlow_value (I := I) g X Φ_fam t x v Q d
    hDchart hagree hQval

end Transport

end DifferentialGeometry.Analysis.ODE
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/CovariantIdentity/Transport.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/CovariantIdentity/Covariant.lean ======
section

open DifferentialGeometry.Geometry.Connection

noncomputable section

namespace DifferentialGeometry.Analysis.ODE

open Set Function Bundle
open scoped Manifold Topology ContDiff

open DifferentialGeometry.Integral.Measure

section OrbitValue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [InnerProductSpace ℝ E] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem leviCivita_orbit_value_eq
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v : TangentSpace I x) :
    trivFromE (I := I) (Φ_fam t x) (Φ_fam t x)
        (chartLeviCivitaInnerCLM (I := I) g (Φ_fam t x)
          (X : ∀ x : M, TangentSpace I x) (Φ_fam t x)
          (mfderiv I I (Φ_fam t : M → M) x v))
      = (LeviCivita (I := I) g) (X : ∀ x : M, TangentSpace I x) (Φ_fam t x)
          (mfderiv I I (Φ_fam t : M → M) x v) := by
  have hα : (Φ_fam t x) ∈ chartLeviCivitaGoodSet (I := I) (Φ_fam t x) :=
    self_mem_chartLeviCivitaGoodSet (I := I) (Φ_fam t x)
  have hX : MDiffAt (T% (X : ∀ x : M, TangentSpace I x)) (Φ_fam t x) :=
    (X.contMDiff (Φ_fam t x)).mdifferentiableAt (by simp)
  exact trivFromE_innerCLM_eq_leviCivita_at_orbit (I := I) g
    (X : ∀ x : M, TangentSpace I x) (Φ_fam t x)
    (mfderiv I I (Φ_fam t : M → M) x v) hα hX

omit [InnerProductSpace ℝ E] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem negCovariant_value_of_innerCLM_value
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v : TangentSpace I x) (val : E)
    (hQinner : val
      = -trivFromE (I := I) (Φ_fam t x) (Φ_fam t x)
          (chartLeviCivitaInnerCLM (I := I) g (Φ_fam t x)
            (X : ∀ x : M, TangentSpace I x) (Φ_fam t x)
            (mfderiv I I (Φ_fam t : M → M) x v))) :
    val
      = -(LeviCivita (I := I) g) (X : ∀ x : M, TangentSpace I x) (Φ_fam t x)
          (mfderiv I I (Φ_fam t : M → M) x v) := by
  rw [hQinner, leviCivita_orbit_value_eq (I := I) g X Φ_fam t x v]

end OrbitValue

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem rawVariationalIdentity_of_chartFlow_innerCLM
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v : TangentSpace I x)
    (Q : E →L[ℝ] E) (d : E)
    {Dchart : ℝ → (E →L[ℝ] E)} {Dchart' : E →L[ℝ] E}
    (hDchart : HasDerivAt Dchart Dchart' t)
    (hagree : (fun s : ℝ => (mfderiv I I (Φ_fam s : M → M) x v : E))
      =ᶠ[𝓝 t] (fun s : ℝ => Q (Dchart s d)))
    (hQinner : Q (Dchart' d)
      = -trivFromE (I := I) (Φ_fam t x) (Φ_fam t x)
          (chartLeviCivitaInnerCLM (I := I) g (Φ_fam t x)
            (X : ∀ x : M, TangentSpace I x) (Φ_fam t x)
            (mfderiv I I (Φ_fam t : M → M) x v))) :
    RawVariationalIdentity (I := I) g X Φ_fam t x v := by
  have hQval := negCovariant_value_of_innerCLM_value (I := I) g X Φ_fam t x v
    (Q (Dchart' d)) hQinner
  exact rawVariationalIdentity_of_chartFlow_value (I := I) g X Φ_fam t x v Q d
    hDchart hagree hQval

end

end DifferentialGeometry.Analysis.ODE
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/CovariantIdentity/Covariant.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/ChartOperator/ChartDictionary.lean ======
section

open DifferentialGeometry.Geometry.Connection


noncomputable section

namespace DifferentialGeometry.Analysis.ODE

open Set Function Bundle
open scoped Manifold Topology ContDiff

open DifferentialGeometry.Integral.Measure

section Dictionary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem trivToE_mfderiv_eq_chartFderiv_apply
    (F : M → M) (α : M) {x : M} (v : TangentSpace I x)
    (hF : MDifferentiableAt I I F x)
    (hFx : F x ∈ (chartAt H α).source) :
    trivToE (I := I) α (F x) (mfderiv I I F x v)
      = mfderiv I 𝓘(ℝ, E) (fun y => extChartAt I α (F y)) x v := by
  have htriv : trivToE (I := I) α (F x)
      = mfderiv I 𝓘(ℝ, E) (extChartAt I α) (F x) :=
    TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hFx
  have hext : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I α) (F x) :=
    mdifferentiableAt_extChartAt (I := I) hFx
  have hchain :
      mfderiv I 𝓘(ℝ, E) (extChartAt I α ∘ F) x
        = (mfderiv I 𝓘(ℝ, E) (extChartAt I α) (F x)).comp (mfderiv I I F x) :=
    mfderiv_comp x hext hF
  rw [htriv]
  have hchainApply := mfderiv_comp_apply x hext hF v
  have hfun : (fun y => extChartAt I α (F y)) = extChartAt I α ∘ F := rfl
  rw [hfun]
  exact hchainApply.symm

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem mfderiv_flow_eq_chartFderiv_apply
    (F : M → M) (α : M) {x : M} (v : TangentSpace I x)
    (hF : MDifferentiableAt I I F x)
    (hFx : F x ∈ (chartAt H α).source) :
    mfderiv I I F x v
      = trivFromE (I := I) α (F x)
          (mfderiv I 𝓘(ℝ, E) (fun y => extChartAt I α (F y)) x v) := by
  have hbase : F x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hFx
  have hdict := trivToE_mfderiv_eq_chartFderiv_apply (I := I) F α v hF hFx
  calc
    mfderiv I I F x v
        = trivFromE (I := I) α (F x)
            (trivToE (I := I) α (F x) (mfderiv I I F x v)) :=
          (trivFromE_trivToE (I := I) α hbase (mfderiv I I F x v)).symm
    _ = trivFromE (I := I) α (F x)
            (mfderiv I 𝓘(ℝ, E) (fun y => extChartAt I α (F y)) x v) := by
          rw [hdict]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem orbit_continuousAt_of_jointContinuous
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M) (t : ℝ) (x : M)
    (hcont : Continuous (fun s : ℝ => (Φ_fam s : M → M) x)) :
    ContinuousAt (fun s : ℝ => (Φ_fam s : M → M) x) t :=
  hcont.continuousAt

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem flow_orbit_eventually_mem_chartAt_source
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M) (t : ℝ) (x : M)
    (hcontAt : ContinuousAt (fun s : ℝ => (Φ_fam s : M → M) x) t) :
    ∀ᶠ s : ℝ in 𝓝 t, (Φ_fam s : M → M) x ∈ (chartAt H (Φ_fam t x)).source := by
  have hsrc_mem : (chartAt H (Φ_fam t x)).source ∈ 𝓝 (Φ_fam t x) :=
    (chartAt H (Φ_fam t x)).open_source.mem_nhds (mem_chart_source H (Φ_fam t x))
  exact hcontAt.eventually_mem hsrc_mem

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartFderiv_eventuallyEq
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M) (t : ℝ) (x : M) (v : TangentSpace I x)
    (Q : E →L[ℝ] E) (d : E) (Dchart : ℝ → (E →L[ℝ] E))
    (hcontAt : ContinuousAt (fun s : ℝ => (Φ_fam s : M → M) x) t)
    (hwitness : (fun s : ℝ =>
        trivFromE (I := I) (Φ_fam t x) ((Φ_fam s : M → M) x)
          (mfderiv I 𝓘(ℝ, E)
            (fun y => extChartAt I (Φ_fam t x) ((Φ_fam s : M → M) y)) x v))
      =ᶠ[𝓝 t] (fun s : ℝ => Q (Dchart s d))) :
    (fun s : ℝ => (mfderiv I I (Φ_fam s : M → M) x v : E))
      =ᶠ[𝓝 t] (fun s : ℝ => Q (Dchart s d)) := by
  have hmem := flow_orbit_eventually_mem_chartAt_source (I := I) Φ_fam t x hcontAt
  have hinfty : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  have hstep : (fun s : ℝ => (mfderiv I I (Φ_fam s : M → M) x v : E))
      =ᶠ[𝓝 t] (fun s : ℝ =>
        trivFromE (I := I) (Φ_fam t x) ((Φ_fam s : M → M) x)
          (mfderiv I 𝓘(ℝ, E)
            (fun y => extChartAt I (Φ_fam t x) ((Φ_fam s : M → M) y)) x v)) := by
    filter_upwards [hmem] with s hs
    exact mfderiv_flow_eq_chartFderiv_apply (I := I) (Φ_fam s : M → M) (Φ_fam t x) v
      ((Φ_fam s).mdifferentiable hinfty x) hs
  exact hstep.trans hwitness

end Dictionary

section Producer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem rawVariationalIdentity_of_chartFderiv_eventuallyEq
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v : TangentSpace I x)
    (Q : E →L[ℝ] E) (d : E)
    {Dchart : ℝ → (E →L[ℝ] E)} {Dchart' : E →L[ℝ] E}
    (hDchart : HasDerivAt Dchart Dchart' t)
    (hcontAt : ContinuousAt (fun s : ℝ => (Φ_fam s : M → M) x) t)
    (hwitness : (fun s : ℝ =>
        trivFromE (I := I) (Φ_fam t x) ((Φ_fam s : M → M) x)
          (mfderiv I 𝓘(ℝ, E)
            (fun y => extChartAt I (Φ_fam t x) ((Φ_fam s : M → M) y)) x v))
      =ᶠ[𝓝 t] (fun s : ℝ => Q (Dchart s d)))
    (hQinner : Q (Dchart' d)
      = -trivFromE (I := I) (Φ_fam t x) (Φ_fam t x)
          (chartLeviCivitaInnerCLM (I := I) g (Φ_fam t x)
            (X : ∀ x : M, TangentSpace I x) (Φ_fam t x)
            (mfderiv I I (Φ_fam t : M → M) x v))) :
    RawVariationalIdentity (I := I) g X Φ_fam t x v := by
  have hagree :=
    chartFderiv_eventuallyEq (I := I) Φ_fam t x v Q d Dchart hcontAt hwitness
  exact rawVariationalIdentity_of_chartFlow_innerCLM (I := I) g X Φ_fam t x v Q d
    hDchart hagree hQinner

end Producer

end DifferentialGeometry.Analysis.ODE
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/ChartOperator/ChartDictionary.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/ChartOperator/ConventionBridge.lean ======
section

open DifferentialGeometry.Geometry.Connection


noncomputable section

namespace DifferentialGeometry.Analysis.ODE

open Set Function Bundle
open scoped Manifold Topology ContDiff

open DifferentialGeometry.Integral.Measure

section Bridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

def chartRawRepr (α : M) (X : Π y : M, TangentSpace I y) (z : E) : E :=
  (X ((extChartAt I α).symm z) : E)

def chartTrivRepr (α : M) (X : Π y : M, TangentSpace I y) (z : E) : E :=
  chartESectionRepr (I := I) α X ((extChartAt I α).symm z)

def chartMovingTriv (α : M) (z : E) : E →L[ℝ] E :=
  trivToE (I := I) α ((extChartAt I α).symm z)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
lemma chartTrivRepr_eq_movingTriv_rawRepr
    (α : M) (X : Π y : M, TangentSpace I y) (z : E) :
    chartTrivRepr (I := I) α X z
      = chartMovingTriv (I := I) α z (chartRawRepr (I := I) α X z) := by
  unfold chartTrivRepr chartMovingTriv chartRawRepr
  rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
lemma chartMovingTriv_basepoint
    (α : M) (v : E) :
    chartMovingTriv (I := I) α (extChartAt I α α) v = v := by
  unfold chartMovingTriv
  have hself : (extChartAt I α).symm (extChartAt I α α) = α :=
    (extChartAt I α).left_inv (mem_extChartAt_source (I := I) α)
  rw [hself]
  have hcore : trivToE (I := I) α α
      = (tangentBundleCore I M).coordChange (achart H α) (achart H α) α :=
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (I := I) (M := M)
      (b₀ := α) (b := α) (mem_chart_source H α)
  rw [hcore]
  exact (tangentBundleCore I M).coordChange_self (achart H α) α
    (by rw [tangentBundleCore_baseSet]; exact mem_chart_source H α) v

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem chartTrivRepr_fderiv_eq
    (α : M) (X : Π y : M, TangentSpace I y) (h : E)
    (hR : DifferentiableAt ℝ (chartRawRepr (I := I) α X) (extChartAt I α α))
    (hC : DifferentiableAt ℝ (fun z => chartMovingTriv (I := I) α z) (extChartAt I α α)) :
    fderiv ℝ (chartTrivRepr (I := I) α X) (extChartAt I α α) h
      = fderiv ℝ (chartRawRepr (I := I) α X) (extChartAt I α α) h
        + (fderiv ℝ (fun z => chartMovingTriv (I := I) α z) (extChartAt I α α) h)
            (chartRawRepr (I := I) α X (extChartAt I α α)) := by
  classical
  set z₀ : E := extChartAt I α α with hz₀
  have hTeq : chartTrivRepr (I := I) α X
      = fun z => chartMovingTriv (I := I) α z (chartRawRepr (I := I) α X z) :=
    funext (fun z => chartTrivRepr_eq_movingTriv_rawRepr (I := I) α X z)
  rw [hTeq]
  rw [fderiv_clm_apply hC hR]
  rw [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  rw [chartMovingTriv_basepoint (I := I) α (fderiv ℝ (chartRawRepr (I := I) α X) z₀ h)]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem chartLeviCivita_flat_summand_eq_rawRepr
    (α : M) (X : Π y : M, TangentSpace I y) (w : E)
    (hR : DifferentiableAt ℝ (chartRawRepr (I := I) α X) (extChartAt I α α))
    (hC : DifferentiableAt ℝ (fun z => chartMovingTriv (I := I) α z) (extChartAt I α α)) :
    fderiv ℝ (chartESectionRepr (I := I) α X ∘ (extChartAt I α).symm)
        (extChartAt I α α) w
      = fderiv ℝ (chartRawRepr (I := I) α X) (extChartAt I α α) w
        + (fderiv ℝ (fun z => chartMovingTriv (I := I) α z) (extChartAt I α α) w)
            (chartRawRepr (I := I) α X (extChartAt I α α)) := by
  have hcomp : (chartESectionRepr (I := I) α X ∘ (extChartAt I α).symm)
      = chartTrivRepr (I := I) α X := rfl
  rw [hcomp]
  exact chartTrivRepr_fderiv_eq (I := I) α X w hR hC

end Bridge

end DifferentialGeometry.Analysis.ODE
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/ChartOperator/ConventionBridge.lean ======
