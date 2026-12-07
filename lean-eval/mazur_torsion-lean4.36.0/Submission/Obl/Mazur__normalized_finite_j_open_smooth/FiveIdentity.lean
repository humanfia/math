import Submission.Obl.Mazur__normalized_finite_j_open_smooth.FiveMap
namespace Submission.Obl.Mazur__normalized_finite_j_open_smooth.FiveMap
open TrivSqZeroExt
open scoped DualNumber
private theorem diff_id_u {R : Type*} [CommRing R] (e g u : R) :
    let v := 2*(e*u-8*g^2)
    let w := 16*g^2*v-u^3
    let gv' := u*(u+e^2)-8*e*g^2
    let w' := 32*g*e*v+16*g*gv'-36*g*u^2
    let m := 4*g*u*v*(w-v^2)
    let m' := 4*((e*u*v+12*g^2*v+u*gv')*(w-v^2)+g*u*v*w'-2*u*v^2*gv')
    g*(w^3+2*m*w'-m'*w)^2 =
      25*(g*w^6-e*m*w^4+(u+e^2)*u*v*(w-v^2)*m*w^2-m^3) := by
  dsimp only
  ring
private theorem diff_id_step {R : Type*} [CommRing R] (x e g u v w : R)
    (hu : u = 12*x*g-e^2)
    (heq :
      let gv' := u*(u+e^2)-8*e*g^2
      let w' := 32*g*e*v+16*g*gv'-36*g*u^2
      let m := 4*g*u*v*(w-v^2)
      let m' := 4*((e*u*v+12*g^2*v+u*gv')*(w-v^2)+g*u*v*w'-2*u*v^2*gv')
      g*(w^3+2*m*w'-m'*w)^2 =
        25*(g*w^6-e*m*w^4+(u+e^2)*u*v*(w-v^2)*m*w^2-m^3)) :
    let v' := 12*x*u-8*e*g
    let w' := 32*g*e*v+16*g^2*v'-36*g*u^2
    let m := 4*g*u*v*(w-v^2)
    let m' := 4*((e*u*v+12*g^2*v+g*u*v')*(w-v^2)+g*u*v*(w'-2*v*v'))
    g*(w^3+2*m*w'-m'*w)^2 =
      25*(g*w^6-e*m*w^4+3*x*m^2*w^2-m^3) := by
  dsimp only at heq ⊢
  have hu' : u + e^2 = 12*x*g := by linear_combination hu
  rw [hu'] at heq
  linear_combination heq
theorem differential_identity {R : Type*} [CommRing R] (x e g : R) :
    let u := 12*x*g-e^2
    let v := 2*(e*u-8*g^2)
    let w := 16*g^2*v-u^3
    let v' := 12*x*u-8*e*g
    let w' := 32*g*e*v+16*g^2*v'-36*g*u^2
    let m := 4*g*u*v*(w-v^2)
    let m' := 4*((e*u*v+12*g^2*v+g*u*v')*(w-v^2)+g*u*v*(w'-2*v*v'))
    g*(w^3+2*m*w'-m'*w)^2 =
      25*(g*w^6-e*m*w^4+3*x*m^2*w^2-m^3) := by
  exact diff_id_step x e g (12*x*g-e^2) (2*(e*(12*x*g-e^2)-8*g^2))
    (16*g^2*(2*(e*(12*x*g-e^2)-8*g^2))-(12*x*g-e^2)^3) rfl (diff_id_u e g (12*x*g-e^2))
end Submission.Obl.Mazur__normalized_finite_j_open_smooth.FiveMap
