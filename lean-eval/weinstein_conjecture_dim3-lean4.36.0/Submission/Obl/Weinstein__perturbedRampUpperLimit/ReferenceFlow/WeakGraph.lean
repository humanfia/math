-- Adapted from this LOT tree, o058/x0146 at fb4a70a, WeakGraph.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.WindowEquation
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.InteriorSpectrum
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.ProjectedDerivative

/-! # Strong graph regularity of weak cylinder solutions with a local forcing modulus -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.WeakGraph

open Submission.Obl.Weinstein__hessianSpectralWindows
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open SpectralShell SpectralSeries FlowCoordinates WindowEquation UniformSpace Filter Set Metric
open scoped Topology RealInnerProductSpace

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {A : V →ₗ[ℝ] V}
  (b : DiscreteSpectral.Resolution A) (F : Completion V ≃ₗᵢ[ℝ] Y)

private theorem short {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (C : ℝ) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ 4*C*(h^α/α) < ε/2 := by
  let d (n : ℕ) := 1/((n:ℝ)+1)
  have hz : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have lim := ((hz.rpow_const_nhds_zero hα).div_const α).const_mul (4*C)
  simp only [zero_div,mul_zero] at lim
  obtain ⟨n,hn⟩ := (lim.eventually_lt_const (half_pos hε)).exists
  refine ⟨d n,by dsimp [d]; positivity,?_,hn⟩
  apply (div_le_one (by positivity)).mpr
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- A positive time Hölder exponent on compact slabs turns the weak coordinate
equation into locally uniform graph convergence of the actual finite projections. -/
theorem cauchy (hA : A.IsSymmetric) (u f : C(ℝ,Y)) (eqn : Equation b F u f) {α : ℝ}
    (hα : 0 < α) (modulus : ∀ R : ℝ, 0 ≤ R → ∃ C ≥ (0:ℝ),
      ∀ s t, |s| ≤ R → |t| ≤ R → |t-s| ≤ 1 → ‖f t-f s‖ ≤ C*|t-s|^α)
    (K : Set ℝ) (hK : IsCompact K) : UniformCauchySeqOn (fun n t => path b F u n t) atTop K := by
  obtain ⟨R,hR,Ksub⟩ := hK.isBounded.subset_closedBall_lt 0 (0:ℝ)
  let K' := closedBall (0:ℝ) (R+1)
  have hK' : IsCompact K' := isCompact_closedBall .. 
  let P := Galerkin.projection b F
  let x := path b F u
  let J := F.toContinuousLinearEquiv.toContinuousLinearMap.comp (GraphHilbert.inclusion A)
  let T := F.toContinuousLinearEquiv.toContinuousLinearMap.comp (GraphHilbert.action A)
  have Jx (n t) : J (x n t) = P n (u t) := projection b F (u t) n
  have norm_control (w : GraphHilbert.Space A) : ‖w‖ ≤ ‖J w‖+‖T w‖ := by
    change ‖w‖ ≤ ‖F (GraphHilbert.inclusion A w)‖ + ‖F (GraphHilbert.action A w)‖
    rw [F.norm_map,F.norm_map]
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [GraphHilbert.completed_norm_sq A w,
      mul_nonneg (norm_nonneg (GraphHilbert.inclusion A w)) (norm_nonneg (GraphHilbert.action A w))]
  obtain ⟨C,hC,hmod⟩ := modulus (R+1) (by linarith)
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  obtain ⟨h,hh,hh1,small⟩ := short hα hε C
  let D := 5+2*h⁻¹
  have hD : 0 < D := by dsimp [D]; positivity
  let δ := (ε/2)/D
  have hδ : 0 < δ := div_pos (half_pos hε) hD
  have mulδ : D*δ = ε/2 := mul_div_cancel₀ _ hD.ne' |>.trans (by ring)
  obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp (projected_uniform b F u K' hK').uniformCauchySeqOn δ hδ
  obtain ⟨L,hL⟩ := Metric.uniformCauchySeqOn_iff.mp (projected_uniform b F f K' hK').uniformCauchySeqOn δ hδ
  refine ⟨max N L,fun p hp q hq t ht => ?_⟩
  let a s := x p s-x q s
  let g s := P p (f s)-P q (f s)
  have htR : |t| ≤ R := by simpa only [mem_closedBall,Real.dist_eq,sub_zero] using Ksub ht
  have within (s : ℝ) (hs : |s-t| ≤ h) : |s| ≤ R+1 := by
    linarith only [abs_sub_abs_le_abs_sub s t,htR,hs,hh1]
  have hfield (s : ℝ) (hs : |s-t| ≤ h) : ‖J (a s)‖ ≤ δ := by
    rw [show J (a s) = P p (u s)-P q (u s) by simp only [a,map_sub,Jx]]
    have hdr := hN p ((le_max_left ..).trans hp) q ((le_max_left ..).trans hq) s
      (show s ∈ K' by simpa only [K',mem_closedBall,Real.dist_eq,sub_zero] using within s hs)
    simpa only [dist_eq_norm,P] using! hdr.le
  have hforce : ‖g t‖ ≤ δ := by
    have hdr := hL p ((le_max_right ..).trans hp) q ((le_max_right ..).trans hq) t
      (show t ∈ K' by simp only [K',mem_closedBall,Real.dist_eq,sub_zero]; linarith)
    simpa only [g,P,dist_eq_norm] using! hdr.le
  have dg : Continuous g := ((P p).continuous.comp f.continuous).sub ((P q).continuous.comp f.continuous)
  have ode' (s : ℝ) : HasDerivAt (fun z => F (GraphHilbert.inclusion A (a z)))
      (-(F (GraphHilbert.action A (a s))+g s)) s := by
    have d := (ode b F u f eqn p s).sub (ode b F u f eqn q s)
    simp only [a,g,x,P,map_sub]
    apply d.congr_deriv
    abel
  have htime (s : ℝ) (hs : |t-s| ≤ h) : ‖g t-g s‖ ≤ (2*C)*|t-s|^α := by
    have w := hmod s t (within s (by rwa [abs_sub_comm])) (by linarith) (hs.trans hh1)
    have eq : g t-g s = P p (f t-f s)-P q (f t-f s) := by simp only [g,map_sub]; abel
    rw [eq]
    linarith only [norm_sub_le (P p (f t-f s)) (P q (f t-f s)),
      Galerkin.projection_bound b F p (f t-f s),Galerkin.projection_bound b F q (f t-f s),w]
  have action : ‖T (a t)‖ ≤ 2*(h⁻¹*δ + 2*δ + (2*C)*(h^α/α)) :=
    InteriorSpectrum.action_from_field b F hA a g dg ode' hh hα hδ.le (by positivity) hfield hforce htime
  have hcenter : ‖J (a t)‖ ≤ δ := hfield t (by simpa only [sub_self,abs_zero] using hh.le)
  change dist (x p t) (x q t) < ε
  rw [dist_eq_norm]
  change ‖a t‖ < ε
  dsimp only [D] at mulδ
  nlinarith only [norm_control (a t),action,hcenter,small,mulδ]

/-- The limit has a continuous graph-valued representative and the prescribed
strong physical derivative at every time. -/
theorem strong [CompleteSpace Y] (hA : A.IsSymmetric) (u f : C(ℝ,Y)) (eqn : Equation b F u f)
    {α : ℝ} (hα : 0 < α) (modulus : ∀ R : ℝ, 0 ≤ R → ∃ C ≥ (0:ℝ),
      ∀ s t, |s| ≤ R → |t| ≤ R → |t-s| ≤ 1 → ‖f t-f s‖ ≤ C*|t-s|^α) :
    ∃ v : C(ℝ,GraphHilbert.Space A), (∀ t, F (GraphHilbert.inclusion A (v t)) = u t) ∧
      (∀ t, HasDerivAt (fun s => u s) (-(F (GraphHilbert.action A (v t))+f t)) t) := by
  let x := path b F u
  let J := F.toContinuousLinearEquiv.toContinuousLinearMap.comp (GraphHilbert.inclusion A)
  let T := F.toContinuousLinearEquiv.toContinuousLinearMap.comp (GraphHilbert.action A)
  have C (K : Set ℝ) (hK : IsCompact K) := cauchy b F hA u f eqn hα modulus K hK
  choose v hv using fun t => cauchySeq_tendsto_of_complete ((C {t} isCompact_singleton).cauchySeq (mem_singleton t))
  have uniform (K : Set ℝ) (hK : IsCompact K) : TendstoUniformlyOn (fun n t => x n t) v atTop K :=
    (C K hK).tendstoUniformlyOn_of_tendsto (fun t _ => hv t)
  have loc := tendstoLocallyUniformly_iff_forall_isCompact.mpr uniform
  let V : C(ℝ,GraphHilbert.Space A) := ⟨v,loc.continuous (.of_forall fun n => (x n).continuous)⟩
  have xv : Tendsto x atTop (𝓝 V) := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr uniform
  have ju (t : ℝ) : J (V t) = u t := by
    apply tendsto_nhds_unique (J.continuous.continuousAt.tendsto.comp (hv t))
    simpa only [Function.comp_apply] using! ((Galerkin.projection_tendsto b F (u t)).congr
      fun n => (projection b F (u t) n).symm)
  let P (n : ℕ) : C(Y,Y) := (Galerkin.projection b F n : Y →L[ℝ] Y)
  let Q : C(GraphHilbert.Space A,Y) := ⟨T,T.continuous⟩
  have plim : Tendsto (fun n => (P n).comp f) atTop (𝓝 f) :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr (projected_uniform b F f)
  have dlim := (((Q.continuous_postcomp.tendsto V).comp xv).add plim).neg
  have du := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp dlim
  refine ⟨V,ju,fun t => ?_⟩
  apply hasDerivAt_of_tendstoLocallyUniformlyOn (f := fun n s => J (x n s)) isOpen_univ
    (tendstoLocallyUniformlyOn_univ.mpr (tendstoLocallyUniformly_iff_forall_isCompact.mpr du))
  · exact .of_forall fun n s _ => ode b F u f eqn n s
  · intro s _
    exact ju s ▸ J.continuous.continuousAt.tendsto.comp (hv s)
  · exact mem_univ _

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.WeakGraph
