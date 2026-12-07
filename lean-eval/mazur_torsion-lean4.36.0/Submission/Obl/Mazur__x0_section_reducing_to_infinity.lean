import Mathlib
import ChallengeDeps
import Submission.Lib.ModularCuspChart
import Submission.Obl.Mazur__x0_section_reducing_to_infinity.Section
import Submission.Obl.Mazur__x0_section_reducing_to_infinity.ChartField
open Submission.Lib.ModularCuspChart
open Submission.Obl.Mazur__x0_section_reducing_to_infinity
theorem Submission.Mazur.x0_section_reducing_to_infinity :
    ∀ (p : ℕ), Nat.Prime p → p ≠ 5 → ∀ x : chartAlgebra p →ₐ[BaseRing] BaseRing,
      x (parameter p) ≠ 0 → x (parameter p) ∈ IsLocalRing.maximalIdeal BaseRing →
      ∃ y : Section (chart p), y ≠ infinity p ∧ reduction y = reduction (infinity p) := by
  intro p hp _ x ht hm
  let : Fact p.Prime := ⟨hp⟩
  have hroot : (cuspEquation p (x (parameter p))).eval (x (cuspCoordinate p)) = 0 := by
    exact (map_eval_cuspEquation p x.toRingHom (parameter p) (cuspCoordinate p)).symm.trans
      ((congrArg x (cuspCoordinate_root p)).trans (map_zero x))
  obtain ⟨a, b, ha, ham, hb, hab⟩ := exists_oriented_root p (phi_corner p) ht hm hroot
  obtain ⟨y, hya, hy⟩ := lift_oriented_chart p a b ham hb hab
  exact section_of_chart_eval y (hya ▸ ha) hy
