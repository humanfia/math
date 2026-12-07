import Mathlib
import ChallengeDeps
import Submission.Obl.dagger_sines
import Submission.Obl.dagger_trig
set_option linter.unusedVariables false

/-!
# `Submission.dagger_final`

The final rewriting step of `o022`: from the sine-rule ratio `R` and the cot
form `E5` of the reduced identity, derive the reduced identity itself.

The proof is the glue of two children:

* `Submission.dagger_sines` — the six sines `sin∠ACB`, `sin(∠KBA+∠CAL)`,
  `sin∠ALK`, `sin∠LCK`, `sin∠AKL`, `sin∠KBL` are all non-zero in the
  configuration;
* `Submission.dagger_trig` — the pure trigonometric elimination: `R` and `E5`,
  together with those six non-zero sines, imply the reduced identity.

The only work of the glue beyond applying the children is rewriting
`sin(∠ACL+∠CAL)` in `R` to `sin(∠KBA+∠CAL)` with the hypothesis
`∠KBA = ∠ACL` (and instantiating the real-variable child with the angles of
the configuration).
-/

theorem Submission.dagger_final : ∀ (A B C K L O M N : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → Real.sin (EuclideanGeometry.angle A L K)*Real.sin (EuclideanGeometry.angle A B C)*Real.sin (EuclideanGeometry.angle K B A+EuclideanGeometry.angle B A K) = Real.sin (EuclideanGeometry.angle A K L)*Real.sin (EuclideanGeometry.angle A C B)*Real.sin (EuclideanGeometry.angle A C L+EuclideanGeometry.angle C A L) → (Real.sin (EuclideanGeometry.angle A C B))^2*Real.sin (EuclideanGeometry.angle B A K)*Real.sin (EuclideanGeometry.angle K B A+EuclideanGeometry.angle C A L)*(Real.cot (EuclideanGeometry.angle L C K) - Real.cot (EuclideanGeometry.angle A L K)) = (Real.sin (EuclideanGeometry.angle A B C))^2*Real.sin (EuclideanGeometry.angle C A L)*Real.sin (EuclideanGeometry.angle K B A+EuclideanGeometry.angle B A K)*(Real.cot (EuclideanGeometry.angle K B L) - Real.cot (EuclideanGeometry.angle A K L)) → Real.sin (EuclideanGeometry.angle A C B)*Real.sin (EuclideanGeometry.angle B A K)*Real.sin (EuclideanGeometry.angle A L K - EuclideanGeometry.angle L C K)*Real.sin (EuclideanGeometry.angle K B L) = Real.sin (EuclideanGeometry.angle A B C)*Real.sin (EuclideanGeometry.angle C A L)*Real.sin (EuclideanGeometry.angle A K L - EuclideanGeometry.angle K B L)*Real.sin (EuclideanGeometry.angle L C K) := by
  intro A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hR hE5
  -- The six non-zero sines of the configuration.
  obtain ⟨hga, hxa2, hlam, hu, hchi, hz⟩ :=
    Submission.dagger_sines A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO
  -- Rewrite `sin(∠ACL + ∠CAL)` in `R` to `sin(∠KBA + ∠CAL)`.
  have hR' : Real.sin (EuclideanGeometry.angle A L K) * Real.sin (EuclideanGeometry.angle A B C) *
      Real.sin (EuclideanGeometry.angle K B A + EuclideanGeometry.angle B A K)
      = Real.sin (EuclideanGeometry.angle A K L) * Real.sin (EuclideanGeometry.angle A C B) *
        Real.sin (EuclideanGeometry.angle K B A + EuclideanGeometry.angle C A L) := by
    have h := hR
    rwa [← h1] at h
  exact Submission.dagger_trig (EuclideanGeometry.angle K B A) (EuclideanGeometry.angle B A K)
    (EuclideanGeometry.angle C A L) (EuclideanGeometry.angle A L K) (EuclideanGeometry.angle A K L)
    (EuclideanGeometry.angle L C K) (EuclideanGeometry.angle K B L) (EuclideanGeometry.angle A B C)
    (EuclideanGeometry.angle A C B) hR' hE5 hga hxa2 hlam hu hchi hz
