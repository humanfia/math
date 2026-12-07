import Mathlib
import ChallengeDeps
import Submission.Obl.iso_angle_conv
import Submission.Obl.iso_side_order
import Submission.Obl.iso_mirror_angles
import Submission.Obl.iso_dist_eq
import Submission.Obl.iso_circumcentre
set_option linter.unusedVariables false

/-!
# `Submission.core_isosceles`

The isosceles case of IMO 2026 Problem 2: if `AB = AC`, the circumcentre `O` of `AKL`
satisfies the power identity `OB² - OC² = (AB² - AC²)/2`.

The proof is assembled from five children (see `outbox/PROOF.md`):

* `iso_angle_conv` — the two sine-rule equations `E2`, `E3` are equivalent to the angle
  equalities `∠KBL = ∠LNC`, `∠LCK = ∠BMK` (converse of the sine rule, by strict
  monotonicity of `θ ↦ sin θ / sin (x + θ)`);
* `iso_side_order` — the rays `BK`, `CL` have not crossed yet:
  `∠CBL < ∠CBK` and `∠BCK < ∠BCL`;
* `iso_mirror_angles` — for the mirror points `L' = C + (BK/CL)•(L - C)` and
  `K' = B + (CL/BK)•(K - B)`, the mirror identities `∠KBL' = ∠L'NC`, `∠LCK' = ∠K'MB`;
* `iso_dist_eq` — from the angle data, `BK = CL`;
* `iso_circumcentre` — from `BK = CL`, the circumcentre is equidistant from `B` and `C`.

In the isosceles case `E2` and `E3` are the same scalar equation in the two distances
`BK` and `CL`; the order facts put both solutions on the same side of the apex, where
that equation is strictly monotone, hence `BK = CL` and the configuration is mirror
symmetric about the perpendicular bisector of `BC`.
-/

theorem Submission.core_isosceles : ∀ (A B C K L O M N : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B = dist A C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → dist O B ^ 2 - dist O C ^ 2 = (dist A B ^ 2 - dist A C ^ 2) / 2 := by
  intro A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hAB hE2 hE3
  -- The two sine-rule equations become the angle equalities `∠KBL = ∠LNC`, `∠LCK = ∠BMK`.
  have hconv : EuclideanGeometry.angle K B L = EuclideanGeometry.angle L N C ∧
      EuclideanGeometry.angle L C K = EuclideanGeometry.angle B M K :=
    Submission.iso_angle_conv A B C K L M N hABC hM hN hK hL hKa hLa h1 hE2 hE3
  -- The two rays have not crossed: `∠CBL < ∠CBK` and `∠BCK < ∠BCL`.
  have hord : EuclideanGeometry.angle C B L < EuclideanGeometry.angle C B K ∧
      EuclideanGeometry.angle B C K < EuclideanGeometry.angle B C L :=
    Submission.iso_side_order A B C K L M N hABC hM hN hK hL hKa hLa h1 hE2 hE3
  -- The mirror points of `K` and `L` on the opposite rays.
  set L' : Plane := C + (dist B K / dist C L) • (L - C) with hL'
  set K' : Plane := B + (dist C L / dist B K) • (K - B) with hK'
  -- The mirror identities for `K'` and `L'`.
  have hmir : EuclideanGeometry.angle K B L' = EuclideanGeometry.angle L' N C ∧
      EuclideanGeometry.angle L C K' = EuclideanGeometry.angle K' M B :=
    Submission.iso_mirror_angles A B C K L M N K' L' hABC hM hN hK hL hKa hLa h1 hAB
      hconv.1 hconv.2 hL' hK'
  -- Hence the two distances are equal.
  have hdist : dist B K = dist C L :=
    Submission.iso_dist_eq A B C K L M N K' L' hABC hM hN hK hL hKa hLa h1
      hconv.1 hconv.2 hord.1 hord.2 hL' hK' hmir.1 hmir.2
  -- Hence the circumcentre is equidistant from `B` and `C`.
  have hO' : dist O B = dist O C :=
    Submission.iso_circumcentre A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hAB hdist
  -- The power identity is now arithmetic.
  have hAB' : dist A B ^ 2 - dist A C ^ 2 = 0 := by
    rw [hAB]
    ring
  rw [hO', hAB']
  ring
