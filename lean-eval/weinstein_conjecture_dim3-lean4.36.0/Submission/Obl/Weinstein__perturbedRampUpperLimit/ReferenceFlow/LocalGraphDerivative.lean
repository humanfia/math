-- Adapted from this LOT tree, o058/x0145 at aa993edc, LocalGraphDerivative.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.LocalDifferences
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SmoothTime

/-! # Interior smooth time dependence for nonlinear cylinder trajectories -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate

open Set Real Filter Function
open scoped Topology ContDiff

universe u v w
variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem LocalCauchy.const {Z : Type*} [NormedAddCommGroup Z] (f : ℝ → Z) : LocalCauchy (fun (_ : ℕ) => f) := by
  intro r _
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε he
  exact ⟨0,fun _ _ _ _ _ _ => by simpa only [dist_self] using he⟩

/-- Strong differentiability in the spatial graph norm follows on each
interior slab, with no hypothesis on growth at the ends of time. -/
theorem LocalCylinder.quadratic_derivative {J T : X →L[ℝ] Y} (op : LocalCylinder J T)
    (L : X →L[ℝ] W) (B : W →L[ℝ] W →L[ℝ] Y) {C : ℝ} (hC : 0 ≤ C)
    (interp : ∀ z, ‖L z‖^4 ≤ C*‖J z‖*‖z‖^3) {x : ℝ → X} {p p' : ℝ → Y} {G : ℝ}
    (cx : Continuous x) (pd : ∀ t, HasDerivAt p (p' t) t) (pg : QuarterBound p' G)
    (flow : Solves J T x (fun t => B (L (x t)) (L (x t))+p t)) :
    ∃ v : ℝ → X, Continuous v ∧ ∀ t, HasDerivAt x (v t) t := by
  let w (n : ℕ) := difference (timeStep n) x
  let low (s : ℝ) := L (x s)
  let K n := translatedCoefficient B low (timeStep n)
  let g n := difference (timeStep n) p
  let f n (t : ℝ) := K n t (L (w n t))+g n t
  let src (s : ℝ) := B (low s) (low s)+p s
  let vj (s : ℝ) := -(T (x s)+src s)
  have cl : Continuous low := L.continuous.comp cx
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun t => (pd t).continuousAt
  have cs : Continuous src := ((B.continuous.comp cl).clm_apply cl).add cp
  have cj : Continuous vj := ((T.continuous.comp cx).add cs).neg
  have cw (n : ℕ) : Continuous (w n) := difference_continuous cx _
  have cg (n : ℕ) : Continuous (g n) := difference_continuous cp _
  have cK (n : ℕ) : Continuous (K n) :=
    (B.flip.continuous.comp (cl.comp (continuous_id.add continuous_const))).add (B.continuous.comp cl)
  have cf n : Continuous (f n) := ((cK n).clm_apply (L.continuous.comp (cw n))).add (cg n)
  have sol (n : ℕ) : Solves J T (w n) (f n) := flow.quadratic_difference L B (timeStep n)
  have val : (fun n t => J (w n t)) = fun n => difference (timeStep n) (fun s => J (x s)) := by
    funext n t
    exact map_difference J (timeStep n) x t
  have ⟨jbound,jlim⟩ := difference_local cj flow
  rw [← val] at jbound jlim
  have jc : LocalCauchy (fun n t => J (w n t)) := fun r _ => (jlim r).uniformCauchySeqOn
  have qc := local_low J T L hC interp (bounds_of_continuous (ι := ℕ) cx) (bounds_of_continuous cs) (fun _ => flow)
  have qK : LocalQuarters K := local_coefficients B timeStep_le qc
  have qg : LocalQuarters g := LocalQuarters.of_global pg.nonneg fun n =>
    pg.of_derivative_difference pd (timeStep_pos n).ne'
  have wb := op.linear_family L hC interp cw cK cg jbound qK qg sol
  have lb := wb.map L
  have fb : LocalBounds f := (qK.bounds.apply lb).add qg.bounds
  have ql := local_low J T L hC interp wb fb sol
  have lc := LocalCauchy.interpolate J L hC interp wb jc
  have kc : LocalCauchy K := (shift_cauchy (B.flip.continuous.comp cl)).add (LocalCauchy.const (fun s => B (low s)))
  have gc : LocalCauchy g := fun r _ => ((difference_local pg.cont pd).2 r).uniformCauchySeqOn
  have fc : LocalCauchy f := (kc.apply lc qK.bounds lb).add gc
  have qf : LocalQuarters f := (qK.apply ql).add qg
  obtain ⟨v,cv,hv⟩ := (op.graph_cauchy cf qf sol jc fc).limit cw
  have jv (t : ℝ) : J (v t) = vj t := tendsto_nhds_unique (J.continuous.continuousAt.tendsto.comp (hv t))
    ((jlim |t|).tendsto_at (abs_le.mp (le_rfl : |t| ≤ |t|)))
  exact ⟨v,cv,lift_derivative J op.injective cv (fun t => jv t ▸ flow t)⟩

theorem local_quadratic_regular (n : ℕ) :
    ∀ {X : Type u} {Y : Type v} {W : Type w}
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      [NormedAddCommGroup W] [NormedSpace ℝ W] {J T : X →L[ℝ] Y},
      LocalCylinder J T → ∀ (L : X →L[ℝ] W) (B : W →L[ℝ] W →L[ℝ] Y) {C : ℝ},
      0 ≤ C → (∀ z, ‖L z‖^4 ≤ C*‖J z‖*‖z‖^3) → ∀ {x : ℝ → X} {p : ℕ → ℝ → Y},
      Continuous x → SourceJets p → Solves J T x (fun t => B (L (x t)) (L (x t))+p 0 t) → ContDiff ℝ n x := by
  induction n with
  | zero =>
    intro X Y W _ _ _ _ _ _ _ _ J T op L B C hC interp x p cx _ _
    exact contDiff_zero.mpr cx
  | succ n ih =>
    intro X Y W _ _ _ _ _ _ _ _ J T op L B C hC interp x p cx hp flow
    obtain ⟨_,pg⟩ := hp.quarter 1
    obtain ⟨v,cv,dv⟩ := op.quadratic_derivative L B hC interp cx (hp.hasDeriv 0) pg flow
    have reg := ih op.prod (L.prodMap L) (tangentForm B) hC (prod_interpolation J L hC interp)
      (cx.prodMk cv) hp.tangent (flow.tangent L B dv (hp.hasDeriv 0))
    rw [Nat.cast_succ,contDiff_succ_iff_deriv,show deriv x = v from funext fun s => (dv s).deriv]
    exact ⟨fun s => (dv s).differentiableAt,by simp,contDiff_snd.comp reg⟩

/-- Interior time regularity in all graph orders for the entire-line
quadratic equation with a smooth source of bounded derivatives. -/
theorem LocalCylinder.smooth_time {J T : X →L[ℝ] Y} (op : LocalCylinder J T)
    (L : X →L[ℝ] W) (B : W →L[ℝ] W →L[ℝ] Y) {C : ℝ} (hC : 0 ≤ C)
    (interp : ∀ z, ‖L z‖^4 ≤ C*‖J z‖*‖z‖^3) {x : ℝ → X} {p : ℕ → ℝ → Y}
    (cx : Continuous x) (hp : SourceJets p) (flow : Solves J T x (fun t => B (L (x t)) (L (x t))+p 0 t)) :
    ContDiff ℝ ∞ x := contDiff_infty.mpr fun n => local_quadratic_regular n op L B hC interp cx hp flow

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate
