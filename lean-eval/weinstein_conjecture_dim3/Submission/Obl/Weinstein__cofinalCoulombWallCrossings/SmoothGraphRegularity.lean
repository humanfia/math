-- Adapted from this LOT tree, o070/x0183 at fb27250, SmoothGraphRegularity.lean.
-- Adapted from this LOT tree, o060/0bf9bda at 0bf9bda, SmoothGraphRegularity.lean.
-- Adapted from this LOT tree, o060/x0157 at 32ece64, SmoothGraphRegularity.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.SmoothSecant

/-! # Smooth time dependence for a general smooth cylinder nonlinearity

The graph Cauchy estimate and the tangent-system induction are from this LOT tree,
o062, ReferenceFlow/LocalGraphDerivative.lean. The divided differences here
accommodate an arbitrary smooth lower-order term, including time-dependent gauge terms.
-/

noncomputable section
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.SmoothGraphFlow

open Set Filter Function
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate
open scoped ContDiff Topology

universe u v w
variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup W] [NormedSpace ℝ W]

private def spaceCoefficient (N : W × ℝ → Y) (p : (W × ℝ) × (W × ℝ)) : W →L[ℝ] Y :=
  (meanDerivative N p).comp (.inl ℝ W ℝ)

private def timeCoefficient (N : W × ℝ → Y) (p : (W × ℝ) × (W × ℝ)) : Y :=
  meanDerivative N p (0,1)

omit [CompleteSpace X] in
private theorem split_difference (L : X →L[ℝ] W) {N : W × ℝ → Y} (hN : ContDiff ℝ ∞ N)
    (x : ℝ → X) (h : ℝ) (hn : h ≠ 0) (t : ℝ) :
    let p := ((L (x t),t),(L (x (t+h)),t+h))
    difference h (fun s => N (L (x s),s)) t =
      spaceCoefficient N p (L (difference h x t)) + timeCoefficient N p := by
  dsimp only
  let a := (L (x t),t)
  let b := (L (x (t+h)),t+h)
  have dp : (L (difference h x t),(1:ℝ)) = h⁻¹ • (b-a) := by
    apply Prod.ext
    · simp [a,b,difference,map_sub,map_smul]
    · change (1:ℝ) = h⁻¹ * ((t+h)-t)
      simp [hn]
  calc
    _ = h⁻¹ • (N b - N a) := rfl
    _ = meanDerivative N (a,b) (L (difference h x t),1) := by
      rw [dp,map_smul,meanDerivative_sub hN]
    _ = _ := by
      change _ = meanDerivative N (a,b) (L (difference h x t),0) + meanDerivative N (a,b) (0,1)
      rw [←map_add]
      simp

/-- A graph-continuous solution of a smooth lower-order cylinder equation has
a continuous time derivative in the full spatial graph norm. -/
theorem graph_derivative {J T : X →L[ℝ] Y} (op : LocalCylinder J T)
    (L : X →L[ℝ] W) {N : W × ℝ → Y} (hN : ContDiff ℝ ∞ N) {C : ℝ} (hC : 0 ≤ C)
    (interp : ∀ z, ‖L z‖^4 ≤ C*‖J z‖*‖z‖^3) {x : ℝ → X}
    (cx : Continuous x) (flow : Solves J T x (fun t => N (L (x t),t))) :
    ∃ v : ℝ → X, Continuous v ∧ ∀ t, HasDerivAt x (v t) t := by
  let z (n : ℕ) := difference (timeStep n) x
  let p (t : ℝ) := (L (x t),t)
  let leg (n : ℕ) (t : ℝ) := (p t,p (t+timeStep n))
  let K (n : ℕ) (t : ℝ) := spaceCoefficient N (leg n t)
  let g (n : ℕ) (t : ℝ) := timeCoefficient N (leg n t)
  let f n (t : ℝ) := K n t (L (z n t)) + g n t
  let vj (t : ℝ) := -(T (x t)+N (p t))
  have sk : ContDiff ℝ ∞ (spaceCoefficient N) :=
    (meanDerivative_smooth hN).clm_comp contDiff_const
  have sg : ContDiff ℝ ∞ (timeCoefficient N) :=
    (meanDerivative_smooth hN).clm_apply contDiff_const
  have cp : Continuous p := (L.continuous.comp cx).prodMk continuous_id
  have cl (n : ℕ) : Continuous (leg n) := cp.prodMk (cp.comp (continuous_id.add continuous_const))
  have cs := hN.continuous.comp cp
  have cj : Continuous vj := ((T.continuous.comp cx).add cs).neg
  have cz (n : ℕ) : Continuous (z n) := difference_continuous cx _
  have cK (n : ℕ) : Continuous (K n) := sk.continuous.comp (cl n)
  have cg (n : ℕ) : Continuous (g n) := sg.continuous.comp (cl n)
  have cf n : Continuous (f n) := ((cK n).clm_apply (L.continuous.comp (cz n))).add (cg n)
  have sol (n : ℕ) : Solves J T (z n) (f n) := by
    have eq : difference (timeStep n) (fun t => N (L (x t),t)) = f n :=
      funext (split_difference L hN x (timeStep n) (timeStep_pos n).ne')
    exact eq ▸ flow.diff (timeStep n)
  have val : (fun n t => J (z n t)) = fun n => difference (timeStep n) (fun s => J (x s)) := by
    funext n t
    exact map_difference J (timeStep n) x t
  obtain ⟨jb,jl⟩ := difference_local cj flow
  rw [←val] at jb jl
  have jc : LocalCauchy (fun n t => J (z n t)) := fun r _ => (jl r).uniformCauchySeqOn
  have qlow := local_low J T L hC interp (bounds_of_continuous (ι := ℕ) cx) (bounds_of_continuous cs)
    (fun _ => flow)
  have qp : LocalQuarters (fun _ : ℕ => p) := time_observation qlow
  obtain ⟨qK,kc⟩ := translated_observations cp qp sk
  obtain ⟨qg,gc⟩ := translated_observations cp qp sg
  have wb := op.linear_family L hC interp cz cK cg jb qK qg sol
  have lb := wb.map L
  have fb : LocalBounds f := (qK.bounds.apply lb).add qg.bounds
  have ql := local_low J T L hC interp wb fb sol
  have lc := LocalCauchy.interpolate J L hC interp wb jc
  have fc : LocalCauchy f := (kc.apply lc qK.bounds lb).add gc
  have qf : LocalQuarters f := (qK.apply ql).add qg
  obtain ⟨v,cv,hv⟩ := (op.graph_cauchy cf qf sol jc fc).limit cz
  have jv (t : ℝ) : J (v t) = vj t := tendsto_nhds_unique (J.continuous.continuousAt.tendsto.comp (hv t))
    ((jl |t|).tendsto_at (abs_le.mp (le_rfl : |t| ≤ |t|)))
  exact ⟨v,cv,lift_derivative J op.injective cv (fun t => jv t ▸ flow t)⟩

/-- The lower-order source in the tangent equation for a field and its first
time derivative. The last component of the observation is absolute time. -/
def tangentSource (N : W × ℝ → Y) (z : (W × W) × ℝ) : Y × Y :=
  (N (z.1.1,z.2), fderiv ℝ N (z.1.1,z.2) (z.1.2,1))

omit [CompleteSpace Y] in
theorem tangentSource_smooth {N : W × ℝ → Y} (hN : ContDiff ℝ ∞ N) :
    ContDiff ℝ ∞ (tangentSource N) := by
  have p : ContDiff ℝ ∞ (fun z : (W×W)×ℝ => (z.1.1,z.2)) := by fun_prop
  have v : ContDiff ℝ ∞ (fun z : (W×W)×ℝ => (z.1.2,(1:ℝ))) := by fun_prop
  exact (hN.comp p).prodMk (((hN.fderiv_right (m := ∞) (by simp)).comp p).clm_apply v)

omit [CompleteSpace X] [CompleteSpace Y] in
theorem tangent_flow {J T : X →L[ℝ] Y} (L : X →L[ℝ] W) {N : W × ℝ → Y}
    (hN : ContDiff ℝ ∞ N) {x v : ℝ → X} (flow : Solves J T x (fun t => N (L (x t),t)))
    (dx : ∀ t, HasDerivAt x (v t) t) :
    Solves (J.prodMap J) (T.prodMap T) (fun t => (x t,v t))
      (fun t => tangentSource N (L.prodMap L (x t,v t),t)) := by
  have eq : (fun t => J (v t)) = fun t => -(T (x t)+N (L (x t),t)) := by
    funext t
    exact (J.hasFDerivAt.comp_hasDerivAt t (dx t)).unique (flow t)
  intro t
  have dl : HasDerivAt (fun s => L (x s)) (L (v t)) t :=
    L.hasFDerivAt.comp_hasDerivAt t (dx t)
  have du : HasDerivAt (fun s => (L (x s),s)) (L (v t),1) t := dl.prodMk (hasDerivAt_id t)
  have dn := (hN.differentiable (by simp) (L (x t),t)).hasFDerivAt.comp_hasDerivAt (f := fun s => (L (x s),s)) t du
  have dv := ((T.hasFDerivAt.comp_hasDerivAt t (dx t)).add dn).neg
  change HasDerivAt (fun t => -(T (x t)+N (L (x t),t))) _ t at dv
  rw [←eq] at dv
  exact (flow t).prodMk dv

private theorem regular_order (n : ℕ) :
    ∀ {X : Type u} {Y : Type v} {W : Type w}
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      [NormedAddCommGroup W] [NormedSpace ℝ W] {J T : X →L[ℝ] Y},
      LocalCylinder J T → ∀ (L : X →L[ℝ] W) {N : W × ℝ → Y},
      ContDiff ℝ ∞ N → ∀ {C : ℝ}, 0 ≤ C → (∀ z, ‖L z‖^4 ≤ C*‖J z‖*‖z‖^3) →
      ∀ {x : ℝ → X}, Continuous x → Solves J T x (fun t => N (L (x t),t)) → ContDiff ℝ n x := by
  induction n with
  | zero =>
    intro X Y W _ _ _ _ _ _ _ _ J T op L N hN C hC interp x cx flow
    exact contDiff_zero.mpr cx
  | succ n ih =>
    intro X Y W _ _ _ _ _ _ _ _ J T op L N hN C hC interp x cx flow
    obtain ⟨v,cv,dv⟩ := graph_derivative op L hN hC interp cx flow
    have reg := ih op.prod (L.prodMap L) (tangentSource_smooth hN) hC (prod_interpolation J L hC interp)
      (cx.prodMk cv) (tangent_flow L hN flow dv)
    rw [Nat.cast_succ,contDiff_succ_iff_deriv,show deriv x = v from funext fun s => (dv s).deriv]
    exact ⟨fun s => (dv s).differentiableAt,by simp,contDiff_snd.comp reg⟩

/-- The full spatial graph path is smooth in time for a smooth nonlinear
observation satisfying the fourth-power interpolation estimate. -/
theorem smooth_time {J T : X →L[ℝ] Y} (op : LocalCylinder J T)
    (L : X →L[ℝ] W) {N : W × ℝ → Y} (hN : ContDiff ℝ ∞ N) {C : ℝ} (hC : 0 ≤ C)
    (interp : ∀ z, ‖L z‖^4 ≤ C*‖J z‖*‖z‖^3) {x : ℝ → X}
    (cx : Continuous x) (flow : Solves J T x (fun t => N (L (x t),t))) : ContDiff ℝ ∞ x :=
  contDiff_infty.mpr fun n => regular_order n op L hN hC interp cx flow

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.SmoothGraphFlow
