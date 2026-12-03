import Submission.Obl.hs304_regular_ball_global_form_normalization.GlobalModels
import Submission.Obl.hs304_shift_dense_double_relation_reflection.PreimageClass

/-! Actual isometries for transport and substitution of global model expressions. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_shift_dense_double_relation_reflection

noncomputable section

universe u v u' v'

namespace Model

variable {C : Type u} {B : Type u'}

/-- Apply an object map to every hyperbolic summand of an expression. -/
def map (f : C → B) : Model C → Model B
  | .line => .line
  | .hyperbolic X => .hyperbolic (f X)
  | .negative A => .negative (map f A)
  | .sum A B => .sum (map f A) (map f B)

/-- Replace each distinguished line by a chosen model expression. -/
def substituteLine : Model C → Model C → Model C
  | .line, P => P
  | .hyperbolic X, _ => .hyperbolic X
  | .negative A, P => .negative (substituteLine A P)
  | .sum A B, P => .sum (substituteLine A P) (substituteLine B P)

/-- Mapping the hyperbolic objects commutes with replacing the distinguished line. -/
theorem map_substituteLine (f : C → B) (A P : Model C) :
    (A.substituteLine P).map f = (A.map f).substituteLine (P.map f) := by
  induction A with
  | line => rfl
  | hyperbolic X => rfl
  | negative A hA => simp only [substituteLine, map, hA]
  | sum A B hA hB => simp only [substituteLine, map, hA, hB]

variable [Category.{v} C] [Preadditive C] [HasShift C ℤ] [HasBinaryBiproducts C]
  [Category.{v'} B] [Preadditive B] [HasShift B ℤ] [HasBinaryBiproducts B]
  {D : Duality C} {E : Duality B}

/-- An additive actual duality functor carries evaluation of every model
to the evaluation of its transported model by an actual pairing isometry. -/
def mapFormIsometry (G : DualityFunctor D E) [G.functor.Additive]
    (O : D.Form) : (A : Model C) →
    (G.mapForm (A.form D O)).Isometry ((A.map G.functor.obj).form E (G.mapForm O))
  | .line => Form.Isometry.refl _
  | .hyperbolic X => mapHypIsometry G X
  | .negative A => Form.Isometry.trans (mapNegIsometry G (A.form D O))
      (Form.Isometry.neg (mapFormIsometry G O A))
  | .sum A B => Form.Isometry.trans (mapOrthSumIsometry G (A.form D O) (B.form D O))
      (Form.Isometry.sum (mapFormIsometry G O A) (mapFormIsometry G O B))

/-- A line isometry extends through all the finite orthogonal/hyperbolic
constructors, including negative signs. -/
def substituteLineIsometry (O O' : D.Form) (P : Model C)
    (e : O'.Isometry (P.form D O)) : (A : Model C) →
    (A.form D O').Isometry ((A.substituteLine P).form D O)
  | .line => e
  | .hyperbolic X => Form.Isometry.refl _
  | .negative A => Form.Isometry.neg (substituteLineIsometry O O' P e A)
  | .sum A B => Form.Isometry.sum
      (substituteLineIsometry O O' P e A) (substituteLineIsometry O O' P e B)

end Model

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
