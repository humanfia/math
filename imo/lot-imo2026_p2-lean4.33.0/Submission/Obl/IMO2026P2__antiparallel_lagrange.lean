import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.IMO2026P2.antiparallel_lagrange`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.IMO2026P2__antiparallel_lagrange`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/IMO2026P2__antiparallel_lagrange/`
belong to this obligation.

Lagrange identity for two plane vectors: `cr(u,v)² + ip(u,v)² = ‖u‖²·‖v‖²`.
Unfold `inner` and `‖·‖²` in coordinates (each a sum over `Fin 2`) and close
by `ring`.
-/

namespace Submission.Obl.IMO2026P2__antiparallel_lagrange

private lemma inner_real (r s : ℝ) : inner ℝ r s = r * s := by
  simp
  ring

/-- In coordinates, the inner product of two plane vectors. -/
lemma inner2_comp (u v : IMO2026P2.Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, inner_real, inner_real]

/-- In coordinates, the squared norm of a plane vector. -/
lemma norm2_comp (u : IMO2026P2.Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℝ) u, inner2_comp u u]
  simp
  ring

end Submission.Obl.IMO2026P2__antiparallel_lagrange

theorem Submission.IMO2026P2.antiparallel_lagrange : ∀ (u v : IMO2026P2.Plane), (u 0 * v 1 - u 1 * v 0) ^ 2 + (inner ℝ u v) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  intro u v
  rw [Submission.Obl.IMO2026P2__antiparallel_lagrange.inner2_comp u v,
      Submission.Obl.IMO2026P2__antiparallel_lagrange.norm2_comp u,
      Submission.Obl.IMO2026P2__antiparallel_lagrange.norm2_comp v]
  ring
