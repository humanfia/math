-- Adapted from this LOT tree, o058/x0145 at a6e03c8, TangentCylinder.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.GraphDerivative

/-! # The continuation equation for a field together with its time derivative -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate

open Function Set Filter Real
open scoped Topology NNReal

variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem CylinderOperator.prod {J T : X →L[ℝ] Y} (op : CylinderOperator J T) :
    CylinderOperator (J.prodMap J) (T.prodMap T) := by
  refine ⟨fun z w e => Prod.ext (op.injective (congrArg Prod.fst e)) (op.injective (congrArg Prod.snd e)),
    fun z => max_le_max (op.contraction z.1) (op.contraction z.2),?_⟩
  intro ε hε
  obtain ⟨D,hD,est⟩ := op.estimate ε hε
  refine ⟨D,hD,?_⟩
  intro x f flow U M H xu cf fm hH mod t
  have proj (P : X × X →L[ℝ] X) (Q : Y × Y →L[ℝ] Y) (q : ∀ y, ‖Q y‖ ≤ ‖y‖)
      (j : ∀ z, J (P z) = Q (J.prodMap J z)) (a : ∀ z, T (P z) = Q (T.prodMap T z)) :
      ‖P (x t)‖ ≤ D*U+5*M+ε*H := by
    have v : Solves J T (fun s => P (x s)) (fun s => Q (f s)) := by
      intro s
      simpa only [j,a,Function.comp_def,map_neg,map_add] using Q.hasFDerivAt.comp_hasDerivAt s (flow s)
    apply est _ _ v (fun s => (j _).symm ▸ (q _).trans (xu s)) (Q.continuous.comp cf)
      (fun s => (q _).trans (fm s)) hH _ t
    intro s r hsr
    rw [← Q.map_sub]
    exact (q _).trans (mod s r hsr)
  apply max_le
  · exact proj (.fst ℝ X X) (.fst ℝ Y Y) (fun _ => le_max_left ..) (fun _ => rfl) (fun _ => rfl)
  · exact proj (.snd ℝ X X) (.snd ℝ Y Y) (fun _ => le_max_right ..) (fun _ => rfl) (fun _ => rfl)

theorem prod_interpolation (J : X →L[ℝ] Y) (L : X →L[ℝ] W) {C : ℝ} (hC : 0 ≤ C)
    (interp : ∀ z, ‖L z‖^4 ≤ C*‖J z‖*‖z‖^3) (z : X × X) :
    ‖L.prodMap L z‖^4 ≤ C*‖J.prodMap J z‖*‖z‖^3 := by
  have part (v : X) (hj : ‖J v‖ ≤ ‖J.prodMap J z‖) (hx : ‖v‖ ≤ ‖z‖) :
      ‖L v‖^4 ≤ C*‖J.prodMap J z‖*‖z‖^3 := (interp v).trans (mul_le_mul (mul_le_mul_of_nonneg_left hj hC)
        (pow_le_pow_left₀ (norm_nonneg _) hx 3) (by positivity) (by positivity))
  change (max ‖L z.1‖ ‖L z.2‖)^4 ≤ _
  rcases le_total ‖L z.1‖ ‖L z.2‖ with h|h
  · rw [max_eq_right h]
    exact part z.2 (le_max_right ..) (le_max_right ..)
  · rw [max_eq_left h]
    exact part z.1 (le_max_left ..) (le_max_left ..)

/-- Quadratic part of the differentiated system. -/
def tangentForm (B : W →L[ℝ] W →L[ℝ] Y) : W × W →L[ℝ] W × W →L[ℝ] Y × Y :=
  let p := ContinuousLinearMap.fst ℝ W W
  let q := ContinuousLinearMap.snd ℝ W W
  (ContinuousLinearMap.prodₗᵢ ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((B.bilinearComp p p).prod (B.bilinearComp q p + B.bilinearComp p q))

theorem tangentForm_apply (B : W →L[ℝ] W →L[ℝ] Y) (x y : W × W) :
    tangentForm B x y = (B x.1 y.1, B x.2 y.1+B x.1 y.2) := rfl

theorem Solves.tangent {J T : X →L[ℝ] Y} (L : X →L[ℝ] W) (B : W →L[ℝ] W →L[ℝ] Y)
    {x v : ℝ → X} {p p' : ℝ → Y} (flow : Solves J T x (fun t => B (L (x t)) (L (x t))+p t))
    (dx : ∀ t, HasDerivAt x (v t) t) (dp : ∀ t, HasDerivAt p (p' t) t) :
    Solves (J.prodMap J) (T.prodMap T) (fun s => (x s,v s)) (fun t =>
      tangentForm B (L.prodMap L (x t,v t)) (L.prodMap L (x t,v t)) + (p t,p' t)) := by
  have eq : (fun t => J (v t)) = fun t => -(T (x t)+(B (L (x t)) (L (x t))+p t)) := by
    funext t
    exact (J.hasFDerivAt.comp_hasDerivAt t (dx t)).unique (flow t)
  intro t
  have dL : HasDerivAt (fun t => L (x t)) (L (v t)) t := L.hasFDerivAt.comp_hasDerivAt t (dx t)
  have q := (B.hasFDerivAt.comp_hasDerivAt t dL).clm_apply dL
  have dT := T.hasFDerivAt.comp_hasDerivAt t (dx t)
  have dv := (dT.add (q.add (dp t))).neg
  change HasDerivAt (fun t => -(T (x t)+(B (L (x t)) (L (x t))+p t))) _ t at dv
  rw [← eq] at dv
  exact (flow t).prodMk dv

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate
