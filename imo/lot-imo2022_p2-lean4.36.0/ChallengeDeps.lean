import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Tactic

/-
Copyright (c) 2023 David Renshaw. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw
-/

/-!
# International Mathematical Olympiad 2022, Problem 2

Let ℝ+ be the set of positive real numbers.
Determine all functions f: ℝ+ → ℝ+ such that
for each x ∈ ℝ+, there is exactly one y ∈ ℝ+
satisfying

  x·f(y) + y·f(x) ≤ 2
-/

namespace Imo2022P2

abbrev PosReal : Type := { x : ℝ // 0 < x }

notation "ℝ+" => PosReal

set_option linter.unusedVariables false in
noncomputable abbrev solution_set : Set (ℝ+ → ℝ+) := { fun x ↦ 1 / x }

end Imo2022P2
