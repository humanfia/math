import Submission.Obl.SphereFlow__Rounding__rescaled_pinching_limits.Limits

namespace Submission.Obl.SphereFlow__Rounding__rescaled_pinching_limits

open Filter
open scoped Topology
open Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder
open Submission.Obl.SphereFlow__PIC2__strict_pic2_margin (algebraic_sub_round form_sub)

variable {n : ℕ}

lemma sectional_nonneg {S : Tensor n}
    (hS : ∀ ε : ℝ, 0 < ε → ε < 1 → Pinched ε S)
    (u v : Vec n) (hu : dot u u = 1) (hv : dot v v = 1) (huv : dot u v = 0) :
    0 ≤ form S u v u v := by
  have h := hS (1 / 2) (by norm_num) (by norm_num) u v u v hu hv huv hu hv huv
  linarith

lemma sectional_le {S : Tensor n}
    (hS : ∀ ε : ℝ, 0 < ε → ε < 1 → Pinched ε S)
    (u v w z : Vec n) (hu : dot u u = 1) (hv : dot v v = 1) (huv : dot u v = 0)
    (hw : dot w w = 1) (hz : dot z z = 1) (hwz : dot w z = 0) :
    form S w z w z ≤ form S u v u v := by
  have hy := sectional_nonneg hS u v hu hv huv
  by_contra h
  have hlt : form S u v u v < form S w z w z := lt_of_not_ge h
  have hx : 0 < form S w z w z := lt_of_le_of_lt hy hlt
  let ε := (form S w z w z + form S u v u v) / (2 * form S w z w z)
  have hεpos : 0 < ε := div_pos (by linarith) (by positivity)
  have hεlt : ε < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have heq : ε * (2 * form S w z w z) = form S w z w z + form S u v u v :=
    div_mul_cancel₀ _ (by positivity)
  have hi := hS ε hεpos hεlt u v w z hu hv huv hw hz hwz
  nlinarith

/-- Pinching for every factor below one forces a nonnegative round tensor. -/
lemma round_of_all_pinched (hn : 2 ≤ n) {S : Tensor n} (halg : Algebraic S)
    (hS : ∀ ε : ℝ, 0 < ε → ε < 1 → Pinched ε S) :
    ∃ κ : ℝ, 0 ≤ κ ∧ S = κ • round n := by
  classical
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let u : Vec n := Pi.single i 1
  let v : Vec n := Pi.single j 1
  have hij : i ≠ j := by
    intro h
    have := congrArg Fin.val h
    dsimp [i, j] at this
    omega
  have hu : dot u u = 1 := by simp [u, dot_apply, Pi.single_apply, mul_ite]
  have hv : dot v v = 1 := by simp [v, dot_apply, Pi.single_apply, mul_ite]
  have huv : dot u v = 0 := by
    simp [u, v, dot_apply, Pi.single_apply, mul_ite, hij.symm]
  refine ⟨form S u v u v, sectional_nonneg hS u v hu hv huv, ?_⟩
  apply sub_eq_zero.mp
  apply eq_zero_of_sectional_zero (algebraic_sub_round halg _)
  intro w z hw hz hwz
  have heq : form S w z w z = form S u v u v :=
    le_antisymm (sectional_le hS u v w z hu hv huv hw hz hwz)
      (sectional_le hS w z u v hw hz hwz hu hv huv)
  rw [form_sub, form_smul, form_round, hw, hz, hwz, heq]
  ring

end Submission.Obl.SphereFlow__Rounding__rescaled_pinching_limits
