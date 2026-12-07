import Submission.P2M.Context_6069156906a740a6b30ec60be275d9ca
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
                                              
                              
                     

open Set

theorem _root_.P2M_Sol_85fad7769bc3425da5b33a8ffb44f7c3.solution (μ x a : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hx : 0 < x) (ha : 0 < a) :
    ∃! n : ℤ, a ≤ μ ^ n * x ∧ μ ^ n * x < a / μ := by
  have hμne : μ ≠ 0 := ne_of_gt hμ0
  obtain ⟨n, hn⟩ := exists_mem_Ico_zpow (div_pos hx ha) ((one_lt_inv₀ hμ0).2 hμ1)
  have hcancel (k : ℤ) : μ ^ k * (μ⁻¹) ^ k = 1 := by
    rw [inv_zpow, mul_inv_cancel₀ (zpow_ne_zero _ hμne)]
  have hlo : a ≤ μ ^ n * x := by
    have h := mul_le_mul_of_nonneg_left ((le_div_iff₀ ha).mp hn.1)
      (zpow_pos hμ0 n).le
    simpa only [← mul_assoc, hcancel, one_mul] using h
  have hhi : μ ^ n * x < a / μ := by
    have h := mul_lt_mul_of_pos_left ((div_lt_iff₀ ha).mp hn.2) (zpow_pos hμ0 n)
    rw [zpow_add_one₀ (inv_ne_zero hμne)] at h
    calc
      μ ^ n * x < μ ^ n * ((μ⁻¹ ^ n * μ⁻¹) * a) := h
      _ = (μ ^ n * μ⁻¹ ^ n) * (a * μ⁻¹) := by ring
      _ = a / μ := by rw [hcancel, one_mul, div_eq_mul_inv]
  refine ⟨n, ⟨hlo, hhi⟩, ?_⟩
  intro m hm
  have hstep (i j : ℤ) (hi : μ ^ i * x < a / μ) (hj : a ≤ μ ^ j * x) : j ≤ i := by
    by_contra hji
    have hij : i + 1 ≤ j := by omega
    have hp : μ ^ j ≤ μ ^ (i + 1) :=
      zpow_le_zpow_right_of_le_one₀ hμ0 hμ1.le hij
    have hbad := mul_le_mul_of_nonneg_right hp hx.le
    rw [zpow_add_one₀ hμne] at hbad
    have hi' := (lt_div_iff₀ hμ0).mp hi
    nlinarith
  have hmn : m ≤ n := hstep n m hhi hm.1
  have hnm : n ≤ m := hstep m n hm.2 hlo
  omega

