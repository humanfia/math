import Mathlib
import ChallengeDeps
import Submission.Obl.tc_keq_leq
import Submission.Obl.tc_cot_relations
set_option linter.unusedVariables false

/-!
# `Submission.tc_chi_kelim`

The K-elimination: the `K`-equation (E3 rewritten in the triangle `BCK`) with
`cot(LCK)` eliminated through the cot relation `cot a₁ = cot x + 2 cot(LCK)`, in
division-free form.  The statement is a quadratic relation among
`x = ∠KBA`, `a₁ = ∠BAK`, `α = ∠BAC`, `β = ∠ABC`, `γ = ∠ACB`.

The elimination is purely algebraic.  Writing `s = sin x`, `c = cos x`,
`sa = sin a₁`, `S = sin u`, `C = cos u` with `u = ∠LCK`, and

`D = sin (x - a₁)`,  `E = 2 · sa · s`,
`P = sin (γ - x)`, `Q = cos (γ - x)`, `R = sin (α + 2x)`, `T = cos (α + 2x)`,

the two inputs are

* the cot relation `S · D = E · C` (this is `cot a₁ = cot x + 2 cot u`), and
* the `K`-equation `2 sA (P C - Q S)(s C + c S) = sG S (R C + T S)`,

where `sA = sin α`, `sG = sin γ`.  The elimination identity is

`(S² + C²) · G = (E² + D²) · F + (E C - S D) · L`

with `F` the difference of the two sides of the `K`-equation and `G` the
difference of the two sides of the goal; `L` is an explicit quadratic form.
With `S² + C² = 1` and the two inputs vanishing this gives `G = 0` — no
non-vanishing side condition is needed.
-/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Submission.Obl.tc_chi_kelim

/-- Algebraic core of the K-elimination.  If the cot relation `S * D = (2 sa s) * C`
holds, the `K`-equation `2 sA (P C - Q S) (s C + c S) = sG S (R C + T S)` holds and
`S² + C² = 1`, then the elimination identity `G = 0` holds, where `G` is the target
relation with `D = sin (x - a₁)` and `E = 2 sa s`. -/
lemma kelim_core {s c sa sA sG S C P Q R T D : ℝ}
    (hunit : S ^ 2 + C ^ 2 = 1)
    (hcot : S * D = (2 * sa * s) * C)
    (hK : 2 * sA * (P * C - Q * S) * (s * C + c * S) = sG * S * (R * C + T * S)) :
    2 * sA * (P * D - Q * (2 * sa * s)) * (s * D + c * (2 * sa * s)) =
      sG * (R * D + T * (2 * sa * s)) * (2 * sa * s) := by
  have hF : 2 * sA * (P * C - Q * S) * (s * C + c * S) - sG * S * (R * C + T * S) = 0 := by
    linarith [hK]
  have hlin : (2 * sa * s) * C - S * D = 0 := by linarith [hcot]
  have hpoly : (S ^ 2 + C ^ 2) *
        (2 * sA * (P * D - Q * (2 * sa * s)) * (s * D + c * (2 * sa * s)) -
          sG * (R * D + T * (2 * sa * s)) * (2 * sa * s))
      = ((2 * sa * s) ^ 2 + D ^ 2) *
          (2 * sA * (P * C - Q * S) * (s * C + c * S) - sG * S * (R * C + T * S))
        + ((2 * sa * s) * C - S * D) *
            ((2 * sA * (P * c - Q * s) - sG * R) * C * D
              + (-2 * sA * Q * c - sG * T) * (D * S + C * (2 * sa * s))
              - (2 * sA * P * s) * ((2 * sa * s) * C + S * D)
              - (2 * sA * (P * c - Q * s) - sG * R) * (2 * sa * s) * S) := by
    ring
  rw [hF, hlin, hunit] at hpoly
  simp only [mul_zero, zero_mul, add_zero, one_mul] at hpoly
  exact sub_eq_zero.mp hpoly

end Submission.Obl.tc_chi_kelim

theorem Submission.tc_chi_kelim : ∀ (A B C K L O M N : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B ≠ dist A C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → (2 * Real.sin (EuclideanGeometry.angle B A C) * (Real.sin (EuclideanGeometry.angle A C B - EuclideanGeometry.angle K B A) * Real.sin (EuclideanGeometry.angle K B A - EuclideanGeometry.angle B A K) - Real.cos (EuclideanGeometry.angle A C B - EuclideanGeometry.angle K B A) * (2 * Real.sin (EuclideanGeometry.angle B A K) * Real.sin (EuclideanGeometry.angle K B A))) * (Real.sin (EuclideanGeometry.angle K B A) * Real.sin (EuclideanGeometry.angle K B A - EuclideanGeometry.angle B A K) + Real.cos (EuclideanGeometry.angle K B A) * (2 * Real.sin (EuclideanGeometry.angle B A K) * Real.sin (EuclideanGeometry.angle K B A))) = Real.sin (EuclideanGeometry.angle A C B) * (Real.sin (EuclideanGeometry.angle B A C + 2 * EuclideanGeometry.angle K B A) * Real.sin (EuclideanGeometry.angle K B A - EuclideanGeometry.angle B A K) + Real.cos (EuclideanGeometry.angle B A C + 2 * EuclideanGeometry.angle K B A) * (2 * Real.sin (EuclideanGeometry.angle B A K) * Real.sin (EuclideanGeometry.angle K B A))) * (2 * Real.sin (EuclideanGeometry.angle B A K) * Real.sin (EuclideanGeometry.angle K B A))) := by
  intro A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3
  -- ## The two inputs from lib
  -- the `K`-equation, from `tc_keq_leq`
  have hKeq := (Submission.tc_keq_leq A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3).1
  -- the `K`-side cotangent relation, from `tc_cot_relations`
  have hKcot := (Submission.tc_cot_relations A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3).1
  -- ## Expand the sines of the `K`-equation
  have hs1 : Real.sin (∠ A C B - ∠ K B A - ∠ L C K)
      = Real.sin (∠ A C B - ∠ K B A) * Real.cos (∠ L C K)
        - Real.cos (∠ A C B - ∠ K B A) * Real.sin (∠ L C K) :=
    Real.sin_sub (∠ A C B - ∠ K B A) (∠ L C K)
  have hs2 : Real.sin (∠ K B A + ∠ L C K)
      = Real.sin (∠ K B A) * Real.cos (∠ L C K)
        + Real.cos (∠ K B A) * Real.sin (∠ L C K) :=
    Real.sin_add (∠ K B A) (∠ L C K)
  have hs3 : Real.sin (∠ B A C + 2 * ∠ K B A + ∠ L C K)
      = Real.sin (∠ B A C + 2 * ∠ K B A) * Real.cos (∠ L C K)
        + Real.cos (∠ B A C + 2 * ∠ K B A) * Real.sin (∠ L C K) :=
    Real.sin_add (∠ B A C + 2 * ∠ K B A) (∠ L C K)
  rw [hs1, hs2, hs3] at hKeq
  -- ## The cot relation in the form `sin u * sin (x - a₁) = (2 sin a₁ sin x) * cos u`
  have hKcot' : Real.sin (∠ L C K) * Real.sin (∠ K B A - ∠ B A K)
      = (2 * Real.sin (∠ B A K) * Real.sin (∠ K B A)) * Real.cos (∠ L C K) := by
    have hd : Real.sin (∠ K B A - ∠ B A K)
        = Real.sin (∠ K B A) * Real.cos (∠ B A K)
          - Real.cos (∠ K B A) * Real.sin (∠ B A K) :=
      Real.sin_sub (∠ K B A) (∠ B A K)
    rw [hd]
    linear_combination hKcot
  -- ## The algebraic elimination
  exact Submission.Obl.tc_chi_kelim.kelim_core
    (s := Real.sin (∠ K B A)) (c := Real.cos (∠ K B A))
    (sa := Real.sin (∠ B A K)) (sA := Real.sin (∠ B A C)) (sG := Real.sin (∠ A C B))
    (S := Real.sin (∠ L C K)) (C := Real.cos (∠ L C K))
    (P := Real.sin (∠ A C B - ∠ K B A)) (Q := Real.cos (∠ A C B - ∠ K B A))
    (R := Real.sin (∠ B A C + 2 * ∠ K B A)) (T := Real.cos (∠ B A C + 2 * ∠ K B A))
    (D := Real.sin (∠ K B A - ∠ B A K))
    (Real.sin_sq_add_cos_sq (∠ L C K)) hKcot' hKeq
