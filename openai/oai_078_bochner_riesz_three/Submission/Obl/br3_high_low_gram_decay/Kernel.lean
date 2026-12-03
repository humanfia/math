import Mathlib

/-!
# The Gram kernel of the high-low argument

Definitions for the Gram kernel of the high-low argument (written for o034, `br3_discrete_high_low`, on branch x0124).

* `window` is a smooth cutoff in the horizontal variable: it is `1` on `[-2, 2]`
  and `0` outside `(-3, 3)`.
* `hp a R` is the high-pass strip profile: the indicator of `[-a, a]` minus `a / R` times
  the indicator of `[-R, R]`. Its integral vanishes.
* `tube a R l y = hp a R (y.2 - l 0 * y.1 - l 1)` is the high part of the strip of the line
  with slope `l 0` and intercept `l 1`, as a function on `ℝ × ℝ`.
* `gram a R l l'` is the `window`-weighted `L²` pairing of two such tubes.
-/

namespace Submission.Obl.br3_high_low_gram_decay

open MeasureTheory

/-- The bump underlying `window`. -/
noncomputable def windowBump : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩

/-- A smooth cutoff, `1` on `[-2, 2]` and `0` outside `(-3, 3)`. -/
noncomputable def window (t : ℝ) : ℝ := windowBump t

/-- The high-pass strip profile. -/
noncomputable def hp (a R t : ℝ) : ℝ :=
  (Set.Icc (-a) a).indicator (fun _ => (1 : ℝ)) t -
    a / R * (Set.Icc (-R) R).indicator (fun _ => (1 : ℝ)) t

/-- The high part of the strip of the line `y.2 = l 0 * y.1 + l 1`. -/
noncomputable def tube (a R : ℝ) (l : EuclideanSpace ℝ (Fin 2)) (y : ℝ × ℝ) : ℝ :=
  hp a R (y.2 - l 0 * y.1 - l 1)

/-- The Gram kernel: the `window`-weighted pairing of two high-pass tubes. -/
noncomputable def gram (a R : ℝ) (l l' : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ y : ℝ × ℝ, window y.1 * (tube a R l y * tube a R l' y)

end Submission.Obl.br3_high_low_gram_decay
