-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/ChartEntry.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.JointEntries
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.FinalChart
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.CommonColors
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.SewnEntry

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open Matrix ColorBundle ColorBundle.Charts PortColors
open Submission.Obl.Piccirillo__leeBoundariesAreCycles
open scoped Classical Kronecker
noncomputable section

attribute [local instance] ColorBundle.finiteGen ColorBundle.fiberFinite Wiring.finiteLift

private theorem commonBlock {n : ℕ} {E : Type} {X X' Y Y' : ColorBundle (Fin n)}
    (f : X.Hom X') (g : Y.Hom Y')
    (v : (Fin n → Bool) → X'.Gen → X.Gen → ℂ) (w : (Fin n → Bool) → Y'.Gen → Y.Gen → ℂ)
    (hf : ∀ φ (z : X'.Fiber φ) (a : X.Fiber φ), f φ z a = v φ z.val a.val)
    (hg : ∀ φ (z : Y'.Fiber φ) (a : Y.Fiber φ), g φ z a = w φ z.val a.val)
    {φ : E → Bool} (z : Pair (finalCharts n E) X' Y' φ) (a : Pair (finalCharts n E) X Y φ) :
    coloredBlock (finalCharts n E) f g z a = Matrix.of fun c d =>
      let u := ((finalChart (X'.mate z.val.1) (Y'.mate z.val.2)).colors.symm c).val
      let t := ((finalChart (X.mate a.val.1) (Y.mate a.val.2)).colors.symm d).val
      if u = t then v u z.val.1 a.val.1 * w u z.val.2 a.val.2 else 0 := by
  have entry (j : Joint (closeWiring n E) X' Y' φ) (i : Joint (closeWiring n E) X Y φ) :
      jointMap (closeWiring n E) f g φ j i =
        if j.1 = i.1 then v j.1 j.2.1.val i.2.1.val * w j.1 j.2.2.val i.2.2.val else 0 := by
    obtain ⟨u,zl,zr⟩ := j
    obtain ⟨t,al,ar⟩ := i
    by_cases h : u = t
    · subst t
      simp only [jointMap,Matrix.blockDiagonal'_apply_eq,Matrix.kronecker_apply,ite_true]
      rw [hf,hg]
      rfl
    · simp only [jointMap,Matrix.blockDiagonal'_apply_ne _ _ _ h,ite_eq_right h]
  ext c d
  change jointMap (closeWiring n E) f g φ ((groupJoint _ X' Y' φ).symm ⟨z,c⟩)
    ((groupJoint _ X Y φ).symm ⟨a,d⟩) = _
  rw [entry]
  let u : Fin n → Bool := ((finalChart (X'.mate z.val.1) (Y'.mate z.val.2)).colors.symm c).val
  let t : Fin n → Bool := ((finalChart (X.mate a.val.1) (Y.mate a.val.2)).colors.symm d).val
  change _ = (if u = t then v u z.val.1 a.val.1 * w u z.val.2 a.val.2 else 0)
  by_cases h : u = t
  · have e : ((groupJoint _ X' Y' φ).symm ⟨z,c⟩).1 = ((groupJoint _ X Y φ).symm ⟨a,d⟩).1 := h
    rw [ite_eq_left h,ite_eq_left e]
    rfl
  · have e : ((groupJoint _ X' Y' φ).symm ⟨z,c⟩).1 ≠ ((groupJoint _ X Y φ).symm ⟨a,d⟩).1 := h
    rw [ite_eq_right h,ite_eq_right e]

/-- The sewn mixed-basis map at fixed generators has one summand per
boundary coloring respecting both the source and target pair of matchings. -/
theorem final_glued_entry {n : ℕ} {E : Type} {X X' Y Y' : ColorBundle (Fin n)}
    (f : X.Hom X') (g : Y.Hom Y')
    (v : (Fin n → Bool) → X'.Gen → X.Gen → ℂ) (w : (Fin n → Bool) → Y'.Gen → Y.Gen → ℂ)
    (hf : ∀ φ (z : X'.Fiber φ) (a : X.Fiber φ), f φ z a = v φ z.val a.val)
    (hg : ∀ φ (z : Y'.Fiber φ) (a : Y.Fiber φ), g φ z a = w φ z.val a.val)
    {φ : E → Bool} (z : Pair (finalCharts n E) X' Y' φ) (a : Pair (finalCharts n E) X Y φ)
    (y : Fourier.Labels (Loop (finalCharts n E) X' Y' z.val))
    (x : Fourier.Labels (Loop (finalCharts n E) X Y a.val)) :
    Join.map (glue (finalCharts n E) X Y) (glue (finalCharts n E) X' Y') f g φ
        ((groupJoined (finalCharts n E) X' Y' φ).symm ⟨z,y⟩)
        ((groupJoined (finalCharts n E) X Y φ).symm ⟨a,x⟩) =
      ∑ u : {c : Fin n → Bool // (Fits (X'.mate z.val.1) c ∧ Fits (Y'.mate z.val.2) c) ∧
          (Fits (X.mate a.val.1) c ∧ Fits (Y.mate a.val.2) c)},
        tensorCoeff ((finalChart (X'.mate z.val.1) (Y'.mate z.val.2)).colors ⟨u.val,u.property.1⟩) y *
          (v u.val z.val.1 a.val.1 * w u.val z.val.2 a.val.2) *
        dualTensorCoeff ((finalChart (X.mate a.val.1) (Y.mate a.val.2)).colors ⟨u.val,u.property.2⟩) x := by
  rw [glued_entry,commonBlock f g v w hf hg]
  let sc := (finalChart (X.mate a.val.1) (Y.mate a.val.2)).colors.symm
  let oc := (finalChart (X'.mate z.val.1) (Y'.mate z.val.2)).colors.symm
  let val (u : Fin n → Bool) := v u z.val.1 a.val.1 * w u z.val.2 a.val.2
  let P (c : Fin n → Bool) := Fits (X.mate a.val.1) c ∧ Fits (Y.mate a.val.2) c
  let Q (c : Fin n → Bool) := Fits (X'.mate z.val.1) c ∧ Fits (Y'.mate z.val.2) c
  have q := common_fourier (Ω := Fin n → Bool) (P := P) (Q := Q)
    (I := Fin (finalChart (X.mate a.val.1) (Y.mate a.val.2)).count)
    (O := Fin (finalChart (X'.mate z.val.1) (Y'.mate z.val.2)).count) sc oc val y x
  exact q

def overlapEdges (n a b r s : ℕ) :
    {c : Fin n → Bool // (Fits (partner b) c ∧ Fits (partner s) c) ∧
      (Fits (partner a) c ∧ Fits (partner r) c)} ≃ Boundary (edges n [a,b,r,s]) :=
  Equiv.subtypeEquivRight fun c => by
    rw [edge_iff]
    simp [Fits]
    tauto

private theorem mask_colors {n a b : ℕ}
    (h : Specification (edges n [a,b]) (circles n [a,b]) id)
    (u : Both (partner (n := n) a) (partner b)) :
    (maskChart n a b h).colors u = circleColors u.val (circles n [a,b]) := by
  funext i
  have hr : representative ((circles n [a,b]).get i) < n := h.rep_lt i
  simp only [circleColors, dite_eq_left hr]
  rfl

theorem tensor_mask {n a b : ℕ} (T : ClosedChart (partner (n := n) a) (partner b))
    (h : Specification (edges n [a,b]) (circles n [a,b]) id) (eq : T = maskChart n a b h)
    (u : Both (partner (n := n) a) (partner b)) (y : ℕ) :
    tensorCoeff (T.colors u) (fun j => y.testBit j) =
      tensorCoeff (circleColors u.val (circles n [a,b])) (fun j => y.testBit j) := by
  subst T
  rw [mask_colors]
  rfl

theorem dual_mask {n a b : ℕ} (T : ClosedChart (partner (n := n) a) (partner b))
    (h : Specification (edges n [a,b]) (circles n [a,b]) id) (eq : T = maskChart n a b h)
    (u : Both (partner (n := n) a) (partner b)) (x : ℕ) :
    dualTensorCoeff (T.colors u) (fun j => x.testBit j) =
      dualTensorCoeff (circleColors u.val (circles n [a,b])) (fun j => x.testBit j) := by
  subst T
  rw [mask_colors]
  rfl

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
