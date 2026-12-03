-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Scalar/Costs.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Scalar/Costs.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Mathlib

/-!
# Scalar costs of the one-ball/one-tube scheme

The continuum cost definitions `windowCost`, `unequalNestedCost`, `terminalNestedCost` and
`ballUnequalCost` are inlined from this LOT tree:

* `windowCost`: o005/x0093, `Submission/Obl/br3_ren_wang/ProfileFunctional.lean`
  (origin/x0093 at eeb2f24b, as quoted in o005/x0114's copy);
* `unequalNestedCost`, `terminalNestedCost`: o005/x0114,
  `Submission/Obl/br3_ren_wang/UnequalPencilCost.lean` (commit 0ce3b8d1);
* `ballUnequalCost`: o005/x0114, `Submission/Obl/br3_ren_wang/BallUnequalPencilCost.lean`
  (commit f4c057b1).

They are copied verbatim, renamed into this namespace. Everything else in this file is own code
of session x0827 (o209):

* `contCost` is the expanded form of `ballUnequalCost` (`ballUnequalCost_eq_contCost`);
* `finCost` is the finite version in block units with horizon `n` and natural cuts;
* `finCost_eq_scaled` rescales `finCost` to `contCost` of any function interpolating `h / n`.
-/

namespace Submission.Obl.br3_ren_wang.Narrow.Scalar

/-- Inlined from o005/x0093 `ProfileFunctional.windowCost`. -/
noncomputable def windowCost (h : ℝ → ℝ) (k a b u v : ℝ) : ℝ :=
  (h u + h v) / 2 - h a + k * (v - u) + (b - v)

/-- Inlined from o005/x0114 `UnequalPencilCost.unequalNestedCost`. -/
noncomputable def unequalNestedCost (h : ℝ → ℝ)
    (kC kF c u v p q r z : ℝ) : ℝ :=
  ((h u + windowCost h kC u (u + c) p q) +
    (h v + windowCost h kC v (v + c) r z)) / 2 +
      kF * (v - u) + (1 - c - v)

/-- Inlined from o005/x0114 `UnequalPencilCost.terminalNestedCost`. -/
noncomputable def terminalNestedCost (h : ℝ → ℝ)
    (kC kF L c u v p q r z : ℝ) : ℝ :=
  unequalNestedCost h kC kF c u v p q r z + (L - 1)

/-- Inlined from o005/x0114 `BallUnequalPencilCost.ballUnequalCost`. -/
noncomputable def ballUnequalCost (h : ℝ → ℝ)
    (kO kC kF a c oP oQ u v p q r z : ℝ) : ℝ :=
  windowCost h kO 0 a oP oQ +
    terminalNestedCost (fun t => h (a + t) - h a) kC kF (1 - a) c u v p q r z

/-- The expanded continuum cost: eight point values and explicit linear terms. -/
noncomputable def contCost (h : ℝ → ℝ) (kO kC kF a c oP oQ u v p q r z : ℝ) : ℝ :=
  (h oP + h oQ) / 2 - h 0 + kO * (oQ - oP) + (a - oQ) +
    (h (a + p) + h (a + q) + h (a + r) + h (a + z)) / 4 - h a +
    (kC * (q - p + (z - r)) + (u + c - q) + (v + c - z)) / 2 +
    kF * (v - u) + (1 - c - v) - a

theorem ballUnequalCost_eq_contCost (h : ℝ → ℝ) (kO kC kF a c oP oQ u v p q r z : ℝ) :
    ballUnequalCost h kO kC kF a c oP oQ u v p q r z =
      contCost h kO kC kF a c oP oQ u v p q r z := by
  unfold ballUnequalCost terminalNestedCost unequalNestedCost windowCost contCost
  ring

/-- The finite cost in block units: horizon `n`, natural cuts, `h : ℕ → ℝ`. -/
noncomputable def finCost (n : ℕ) (h : ℕ → ℝ) (kO kC kF : ℝ) (a c oP oQ u v p q r z : ℕ) : ℝ :=
  (h oP + h oQ) / 2 - h 0 + kO * ((oQ : ℝ) - oP) + ((a : ℝ) - oQ) +
    (h (a + p) + h (a + q) + h (a + r) + h (a + z)) / 4 - h a +
    (kC * ((q : ℝ) - p + ((z : ℝ) - r)) + ((u : ℝ) + c - q) + ((v : ℝ) + c - z)) / 2 +
    kF * ((v : ℝ) - u) + ((n : ℝ) - c - v) - a

/-- Rescaling: `finCost` is `n` times `contCost` of any function that interpolates `h / n` at the
eight grid points used by the cost. -/
theorem finCost_eq_scaled {n : ℕ} (hn : 0 < n) (h : ℕ → ℝ) (H : ℝ → ℝ)
    (hH : ∀ j : ℕ, j ≤ n → H ((j : ℝ) / n) = h j / n) (kO kC kF : ℝ)
    {a c oP oQ u v p q r z : ℕ}
    (hle : oP ≤ n ∧ oQ ≤ n ∧ a + p ≤ n ∧ a + q ≤ n ∧ a + r ≤ n ∧ a + z ≤ n ∧ a ≤ n) :
    finCost n h kO kC kF a c oP oQ u v p q r z =
      n * contCost H kO kC kF ((a : ℝ) / n) ((c : ℝ) / n) ((oP : ℝ) / n) ((oQ : ℝ) / n)
        ((u : ℝ) / n) ((v : ℝ) / n) ((p : ℝ) / n) ((q : ℝ) / n) ((r : ℝ) / n) ((z : ℝ) / n) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hle
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hadd : ∀ x y : ℕ, (x : ℝ) / n + (y : ℝ) / n = ((x + y : ℕ) : ℝ) / n := by
    intro x y; push_cast; ring
  have h0 : H 0 = h 0 / n := by simpa using hH 0 (Nat.zero_le n)
  unfold contCost finCost
  rw [hadd a p, hadd a q, hadd a r, hadd a z, hH oP h1, hH oQ h2, h0, hH (a + p) h3,
    hH (a + q) h4, hH (a + r) h5, hH (a + z) h6, hH a h7]
  field_simp

end Submission.Obl.br3_ren_wang.Narrow.Scalar
