-- Adapted from this LOT tree, o058/x0145 at 6ef196e, SmoothTime.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.TangentCylinder
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! # Smoothness in time in the full spatial graph norm -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate

open Set Filter Real
open scoped Topology NNReal ContDiff

universe u v w

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Bounded continuous time derivatives up to a specified order. -/
def TimeRegular : ℕ → (ℝ → X) → Prop
  | 0, x => Continuous x ∧ ∃ R : ℝ, ∀ t, ‖x t‖ ≤ R
  | n+1, x => (∃ R : ℝ, ∀ t, ‖x t‖ ≤ R) ∧
      ∃ v : ℝ → X, (∀ t, HasDerivAt x (v t) t) ∧ TimeRegular n v

theorem TimeRegular.map (L : X →L[ℝ] Y) {n : ℕ} {x : ℝ → X} (hx : TimeRegular n x) :
    TimeRegular n (fun t => L (x t)) := by
  have bound {v : ℝ → X} (h : ∃ R : ℝ, ∀ t, ‖v t‖ ≤ R) :
      ∃ S : ℝ, ∀ t, ‖L (v t)‖ ≤ S := by
    obtain ⟨R,hR⟩ := h
    exact ⟨‖L‖*R,fun t => (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hR t) (norm_nonneg _))⟩
  induction n generalizing x with
  | zero => exact ⟨L.continuous.comp hx.1,bound hx.2⟩
  | succ n ih =>
    obtain ⟨b,v,hd,hv⟩ := hx
    exact ⟨bound b,fun t => L (v t),fun t => L.hasFDerivAt.comp_hasDerivAt t (hd t),ih hv⟩

theorem TimeRegular.contDiff {n : ℕ} {x : ℝ → X} (hx : TimeRegular n x) : ContDiff ℝ n x := by
  induction n generalizing x with
  | zero => exact contDiff_zero.mpr hx.1
  | succ n ih =>
    obtain ⟨_,v,hd,hv⟩ := hx
    have eq : deriv x = v := funext fun t => (hd t).deriv
    rw [Nat.cast_succ,contDiff_succ_iff_deriv,eq]
    exact ⟨fun t => (hd t).differentiableAt,by simp,ih hv⟩

theorem TimeRegular.top_bound {n : ℕ} {x : ℝ → X} (hx : TimeRegular n x) :
    ∃ R : ℝ, ∀ t, ‖iteratedDeriv n x t‖ ≤ R := by
  induction n generalizing x with
  | zero => simpa only [iteratedDeriv_zero] using hx.2
  | succ n ih =>
    obtain ⟨_,v,hd,hv⟩ := hx
    have eq : deriv x = v := funext fun t => (hd t).deriv
    rw [iteratedDeriv_succ',eq]
    exact ih hv

/-- A source with bounded derivatives of all orders. -/
structure SourceJets (p : ℕ → ℝ → Y) : Prop where
  bound : ∀ n, ∃ R : ℝ, ∀ t, ‖p n t‖ ≤ R
  hasDeriv : ∀ n t, HasDerivAt (p n) (p (n+1) t) t

theorem SourceJets.quarter {p : ℕ → ℝ → Y} (hp : SourceJets p) (n : ℕ) :
    ∃ G : ℝ, QuarterBound (p n) G := by
  obtain ⟨P,hP⟩ := hp.bound n
  obtain ⟨G,hG⟩ := hp.bound (n+1)
  have h0 := (norm_nonneg _).trans (hG 0)
  have lip : LipschitzWith ⟨G,h0⟩ (p n) := by
    apply lipschitzWith_of_nnNorm_deriv_le (fun t => (hp.hasDeriv n t).differentiableAt)
    intro t
    change ‖deriv (p n) t‖ ≤ G
    rw [(hp.hasDeriv n t).deriv]
    exact hG t
  exact ⟨_,QuarterBound.of_lipschitz hP lip⟩

theorem SourceJets.tangent {p : ℕ → ℝ → Y} (hp : SourceJets p) :
    SourceJets (fun n t => (p n t,p (n+1) t)) := by
  refine ⟨fun n => ?_,fun n t => (hp.hasDeriv n t).prodMk (hp.hasDeriv (n+1) t)⟩
  obtain ⟨R,hR⟩ := hp.bound n
  obtain ⟨S,hS⟩ := hp.bound (n+1)
  exact ⟨max R S,fun t => max_le_max (hR t) (hS t)⟩

theorem quadratic_regular (n : ℕ) :
    ∀ {X : Type u} {Y : Type v} {W : Type w}
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      [NormedAddCommGroup W] [NormedSpace ℝ W] {J T : X →L[ℝ] Y},
      CylinderOperator J T → ∀ (L : X →L[ℝ] W) (B : W →L[ℝ] W →L[ℝ] Y) {C : ℝ},
      0 ≤ C → (∀ z, ‖L z‖^4 ≤ C*‖J z‖*‖z‖^3) → ∀ {x : ℝ → X} {p : ℕ → ℝ → Y} {R : ℝ},
      Continuous x → (∀ t, ‖x t‖ ≤ R) → SourceJets p →
      Solves J T x (fun t => B (L (x t)) (L (x t))+p 0 t) → TimeRegular n x := by
  induction n with
  | zero =>
    intro X Y W _ _ _ _ _ _ _ _ J T op L B C hC interp x p R cx xr hp flow
    exact ⟨cx,R,xr⟩
  | succ n ih =>
    intro X Y W _ _ _ _ _ _ _ _ J T op L B C hC interp x p R cx xr hp flow
    obtain ⟨P,hP⟩ := hp.bound 0
    obtain ⟨G,hG⟩ := hp.quarter 1
    obtain ⟨v,S,cv,hS,hd⟩ := op.quadratic_derivative L B hC interp cx xr hP (hp.hasDeriv 0) hG flow
    have jet := ih op.prod (L.prodMap L) (tangentForm B) hC (prod_interpolation J L hC interp)
      (cx.prodMk cv) (fun t => show ‖(x t,v t)‖ ≤ max R S from max_le_max (xr t) (hS t)) hp.tangent
      (flow.tangent L B hd (hp.hasDeriv 0))
    exact ⟨⟨R,xr⟩,v,hd,jet.map (.snd ℝ X X)⟩

theorem CylinderOperator.smooth_time {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace X] [CompleteSpace Y] {J T : X →L[ℝ] Y} (op : CylinderOperator J T)
    (L : X →L[ℝ] W) (B : W →L[ℝ] W →L[ℝ] Y) {C : ℝ} (hC : 0 ≤ C)
    (interp : ∀ z, ‖L z‖^4 ≤ C*‖J z‖*‖z‖^3) {x : ℝ → X} {p : ℕ → ℝ → Y} {R : ℝ}
    (cx : Continuous x) (xr : ∀ t, ‖x t‖ ≤ R) (hp : SourceJets p)
    (flow : Solves J T x (fun t => B (L (x t)) (L (x t))+p 0 t)) :
    ContDiff ℝ ∞ x ∧ ∀ n : ℕ, ∃ S : ℝ, ∀ t, ‖iteratedDeriv n x t‖ ≤ S := by
  have hr (n : ℕ) := quadratic_regular n op L B hC interp cx xr hp flow
  exact ⟨contDiff_infty.mpr (fun n => (hr n).contDiff),fun n => (hr n).top_bound⟩

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate
