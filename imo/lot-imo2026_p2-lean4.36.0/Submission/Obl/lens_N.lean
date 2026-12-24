import Mathlib
import ChallengeDeps
import Submission.Obl.iso_angle_conv
import Submission.Obl.lensN_sine_L
import Submission.Obl.lensN_setup
import Submission.Obl.lensN_angle_AYL
import Submission.Obl.lensN_sine_Y
set_option linter.unusedVariables false

/-!
# `Submission.lens_N`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.lens_N`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/lens_N/`
belong to this obligation.

The proof is the glue of the split of `o013`:

* `lensN_sine_L` is the sine rule in the triangle `L N C` (with `h2` from `o005`),
  giving `NL·sin(∠ACL+∠KBL) = (AC/2)·sin∠ACL` and the first nonzero factor;
* `lensN_setup` gives `¬ Collinear {A,K,L}` and a point `D` strictly between `K` and
  `Y` on the line `A L` (the segment `K Y` crosses the line `A L`);
* `lensN_angle_AYL` is the inscribed-angle determination at `Y`: four points on a
  circle with `K Y` crossing `A L` give `∠AYL = π − ∠AKL`;
* `lensN_sine_Y` is the sine rule in the triangle `A N Y`, giving
  `NY·sin∠AKL = (AC/2)·sin(∠AKL−∠KBL)` and the second nonzero factor.

`h2 : ∠KBL = ∠LNC` is the first conjunct of the accepted obligation `o005`
(`Submission.iso_angle_conv`): `E2` and `E3` determine the two angles of the parent
statement.  The last conjunct of the goal is the product of the two nonzero factors.
-/

theorem Submission.lens_N : ∀ (A B C K L O M N Y : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B ≠ dist A C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → dist O Y = dist O A → Y ≠ L → Collinear ℝ ({N, L, Y} : Set Plane) → dist L Y = dist L N + dist N Y → dist N L * Real.sin (EuclideanGeometry.angle A C L + EuclideanGeometry.angle K B L) = dist A C / 2 * Real.sin (EuclideanGeometry.angle A C L) ∧ dist N Y * Real.sin (EuclideanGeometry.angle A K L) = dist A C / 2 * Real.sin (EuclideanGeometry.angle A K L - EuclideanGeometry.angle K B L) ∧ Real.sin (EuclideanGeometry.angle A C L + EuclideanGeometry.angle K B L) * Real.sin (EuclideanGeometry.angle A K L) ≠ 0 := by
  intro A B C K L O M N Y hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3 hOY hYL hYcol hYord
  -- `h2 : ∠KBL = ∠LNC`, from `E2` and `E3` (accepted obligation `o005`)
  have h2 : EuclideanGeometry.angle K B L = EuclideanGeometry.angle L N C :=
    (Submission.iso_angle_conv A B C K L M N hABC hM hN hK hL hKa hLa h1 hE2 hE3).1
  -- the geometry of `Y`: `A, K, L` not collinear, and the segment `K Y` crosses `A L`
  obtain ⟨hnc, D, hSbtw, hcolD⟩ :=
    Submission.lensN_setup A B C K L O M N Y hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3
      hOY hYL hYcol hYord
  -- the inscribed-angle branch at `Y`
  have hang : EuclideanGeometry.angle A Y L = Real.pi - EuclideanGeometry.angle A K L :=
    Submission.lensN_angle_AYL A K L O Y D hO.1 hO.2 hOY hnc hSbtw hcolD
  -- the two sine rules
  have hNL :=
    Submission.lensN_sine_L A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3 h2
  have hNY :=
    Submission.lensN_sine_Y A B C K L O M N Y hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3
      hOY hYL hYcol hYord h2 hnc hang
  exact ⟨hNL.1, hNY.1, mul_ne_zero hNL.2 hNY.2⟩
