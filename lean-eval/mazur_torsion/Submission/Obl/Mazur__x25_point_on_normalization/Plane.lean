import Mathlib
namespace Submission.Obl.Mazur__x25_point_on_normalization
open Polynomial
def plane {R : Type*} [CommRing R] (h z : R) : R :=
  let n := z ^ 2 - (h ^ 3 + h + 1) * z + h
  let d := (h ^ 2 - h + 1) * z - h
  h ^ 3 * z * n ^ 2 + ((1 - h ^ 5) * z - h) * n * d - h * z * (z - h) * d ^ 2
noncomputable def fiber {R : Type*} [CommRing R] (h : R) : R[X] := plane (C h) X
end Submission.Obl.Mazur__x25_point_on_normalization
