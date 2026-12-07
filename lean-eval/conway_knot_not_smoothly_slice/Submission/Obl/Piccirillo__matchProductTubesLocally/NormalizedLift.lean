-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/NormalizedLift.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.MarkedFraming
import Submission.Obl.Piccirillo__matchProductTubesLocally.MarkedLift

/-! Lift a marked change of charts after correcting the integral normal framing. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally

open Function Set

def meridianCover : C(LogSpace Circle,TubeCylinder) :=
  ⟨fun p => (p.2.1,p.1,Circle.exp p.2.2),by fun_prop⟩

theorem meridianCover_val (p : LogSpace Circle) : (polarTube (meridianCover p)).val = normalExp p := by
  rw [polarTube_val]
  refine Prod.ext rfl ?_
  change Real.exp p.2.1 • (Circle.exp p.2.2 : ℂ) = (Complex.mk p.2.1 p.2.2).exp
  rw [Algebra.smul_def,Circle.coe_exp]
  change (Real.exp p.2.1 : ℂ) * (↑p.2.2 * Complex.I).exp = _
  rw [Complex.ofReal_exp,← Complex.exp_add]
  exact congrArg Complex.exp (Complex.re_add_im (Complex.mk p.2.1 p.2.2))

private def forwardLift (G : TubeCylinder ≃ₜ TubeCylinder) (u : C(TubeCylinder,ℝ)) :
    C(LogSpace Circle,LogSpace Circle) :=
  ⟨fun p => ((G (meridianCover p)).2.1,(G (meridianCover p)).1,p.2.2+u (meridianCover p)),by fun_prop⟩

private theorem forwardLift_proj (G : TubeCylinder ≃ₜ TubeCylinder) (u : C(TubeCylinder,ℝ))
    (eq : ∀ p : TubeCylinder, (G p).2.2 = p.2.2 * Circle.exp (u p)) (p : LogSpace Circle) :
    meridianCover (forwardLift G u p) = G (meridianCover p) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change Circle.exp (p.2.2 + u (meridianCover p)) = _
  rw [Circle.exp_add,eq]
  rfl

private theorem forwardLift_apply (G : TubeCylinder ≃ₜ TubeCylinder) (u : C(TubeCylinder,ℝ))
    (p : LogSpace Circle) : forwardLift G u p =
      ((G (meridianCover p)).2.1,(G (meridianCover p)).1,p.2.2+u (meridianCover p)) := rfl

private theorem lift_left_inverse (G J : TubeCylinder ≃ₜ TubeCylinder) (u v : C(TubeCylinder,ℝ))
    (inv : ∀ p, J (G p) = p) (cancel : ∀ p, v (G p) = -u p)
    (proj : ∀ p, meridianCover (forwardLift G u p) = G (meridianCover p)) :
    LeftInverse (forwardLift J v) (forwardLift G u) := by
  intro p
  rw [forwardLift_apply J,proj,inv,cancel,forwardLift_apply G]
  change (p.1,p.2.1,(p.2.2+u (meridianCover p)) + -u (meridianCover p)) = p
  rw [add_neg_cancel_right]

private theorem cover_shift (a : Circle) (s t P : ℝ) (period : Periodic Circle.exp P) :
    meridianCover (a,s,t+P) = meridianCover (a,s,t) :=
  congrArg (fun m : Circle => (s,a,m)) (period t)

private theorem shift_coordinates (G : TubeCylinder ≃ₜ TubeCylinder) (u : C(TubeCylinder,ℝ))
    {x y : TubeCylinder} (h : x = y) (t P : ℝ) :
    ((G x).2.1,(G x).1,(t+P)+u x) = ((G y).2.1,(G y).1,(t+u y)+P) := by
  subst x
  exact congrArg (fun b : ℝ => ((G y).2.1,(G y).1,b)) (add_right_comm t P (u y))

private theorem lift_shift (G : TubeCylinder ≃ₜ TubeCylinder) (u : C(TubeCylinder,ℝ))
    (P : ℝ) (period : Periodic Circle.exp P) (a : Circle) (s t : ℝ) :
    forwardLift G u (a,s,t+P) =
      ((forwardLift G u (a,s,t)).1,(forwardLift G u (a,s,t)).2.1,
        (forwardLift G u (a,s,t)).2.2+P) := by
  rw [forwardLift_apply,forwardLift_apply]
  exact shift_coordinates G u (cover_shift a s t P period) t P

private def inverseAngle (G : TubeCylinder ≃ₜ TubeCylinder) (u : C(TubeCylinder,ℝ)) :
    C(TubeCylinder,ℝ) := ⟨fun p => -u (G.symm p),(u.continuous.comp G.symm.continuous).neg⟩

private theorem inverseAngle_apply (G : TubeCylinder ≃ₜ TubeCylinder) (u : C(TubeCylinder,ℝ))
    (p : TubeCylinder) : inverseAngle G u p = -u (G.symm p) := rfl

private theorem inverseAngle_action (G : TubeCylinder ≃ₜ TubeCylinder) (u : C(TubeCylinder,ℝ))
    (eq : ∀ p : TubeCylinder, (G p).2.2 = p.2.2 * Circle.exp (u p)) (p : TubeCylinder) :
    (G.symm p).2.2 = p.2.2 * Circle.exp (inverseAngle G u p) := by
  have e := eq (G.symm p)
  rw [G.apply_symm_apply] at e
  rw [inverseAngle_apply,e,Circle.exp_neg,mul_assoc,mul_inv_cancel,mul_one]

/-- The real logarithm of the angular displacement gives an equivariant lift,
with inverse obtained from the same logarithm. -/
theorem cylinder_lift (G : TubeCylinder ≃ₜ TubeCylinder) (u : C(TubeCylinder,ℝ))
    (eq : ∀ p : TubeCylinder, (G p).2.2 = p.2.2 * Circle.exp (u p)) :
    ∃ F : LogSpace Circle ≃ₜ LogSpace Circle,
      (∀ p, meridianCover (F p) = G (meridianCover p)) ∧
      (∀ p, (F p).2.2 = p.2.2 + u (meridianCover p)) ∧
      ∀ a s t, F (a,s,t+2*Real.pi) = ((F (a,s,t)).1,(F (a,s,t)).2.1,(F (a,s,t)).2.2+2*Real.pi) := by
  let v := inverseAngle G u
  have vu (p : TubeCylinder) : v (G p) = -u p := by
    change inverseAngle G u (G p) = _
    rw [inverseAngle_apply,G.symm_apply_apply]
  have uv (p : TubeCylinder) : u (G.symm p) = -v p := (neg_neg _).symm
  have proj := forwardLift_proj G u eq
  have back := forwardLift_proj G.symm v (inverseAngle_action G u eq)
  let F : LogSpace Circle ≃ₜ LogSpace Circle := {
    toFun := forwardLift G u
    invFun := forwardLift G.symm v
    left_inv := lift_left_inverse G G.symm u v G.symm_apply_apply vu proj
    right_inv := lift_left_inverse G.symm G v u G.apply_symm_apply uv back
    continuous_toFun := (forwardLift G u).continuous
    continuous_invFun := (forwardLift G.symm v).continuous }
  exact ⟨F,proj,fun _ => rfl,lift_shift G u _ Circle.periodic_exp⟩

/-- Every pointwise marked open-tube homeomorphism, up to a radius-preserving
change of normal framing, has a meridional lift isotopic to the identity. -/
theorem marked_tube_lift_isotopy (h : Circle × ℂ ≃ₜ Circle × ℂ) (axis : ∀ a, h (a,0) = (a,0)) :
    ∃ (k : ℤ) (d : ℤˣ) (F : LogSpace Circle ≃ₜ LogSpace Circle)
      (H : unitInterval → LogSpace Circle ≃ₜ LogSpace Circle),
      (∀ p, normalExp (F p) = h ((normalFrame k d).symm (normalExp p))) ∧
      (∀ a s t, F (a,s,t+2*Real.pi) = ((F (a,s,t)).1,(F (a,s,t)).2.1,(F (a,s,t)).2.2+2*Real.pi)) ∧
      Continuous (fun q : unitInterval × LogSpace Circle => H q.1 q.2) ∧
      Continuous (fun q : unitInterval × LogSpace Circle => (H q.1).symm q.2) ∧
      H 0 = Homeomorph.refl _ ∧ H 1 = F := by
  obtain ⟨k,d,u,fixed,hu⟩ := normalize_marked_angle h axis
  let g := (normalFrame k d).symm.trans h
  obtain ⟨F,hF,_,deck⟩ := cylinder_lift (cylinderOfMarked g fixed) u hu
  have lift (p : LogSpace Circle) : normalExp (F p) = g (normalExp p) := by
    rw [← meridianCover_val, hF, cylinderOfMarked_val,meridianCover_val]
  obtain ⟨H,hH⟩ := isotopy_of_marked_lift g fixed F lift (by positivity : 0 < 2*Real.pi) deck
  exact ⟨k,d,F,H,lift,deck,hH⟩

end Submission.Obl.Piccirillo__matchProductTubesLocally
