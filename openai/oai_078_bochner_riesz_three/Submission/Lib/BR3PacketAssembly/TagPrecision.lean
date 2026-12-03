/-
Adapted from: here:o033
Finite packet assembly developed by session x0111.
-/

import Submission.Lib.BR3PacketPreparation.FiberSubdivision
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
The two numerical tags in the actual fiber subdivision have a uniformly
negligible logarithmic cost when the atom count is bounded by a fixed power
of the precision. The threshold is chosen before the atom set and its grids.
-/

namespace Submission.Lib.BR3PacketAssembly

open Filter

/-- A polynomial atom bound gives a logarithmic-size numerical tag menu.
The displayed bound applies even when the atom set is empty. -/
theorem numerical_tag_log_bound
    {base : ℕ} (hbase : 1 < base) (n d : ℕ)
    {e C Q : ℝ} (he : 0 < e) (hC : 1 ≤ C) (hQ : 0 ≤ Q)
    (hell : 1 ≤ Real.log (1 / e)) (hn : (n : ℝ) ≤ C * e ^ (-Q)) :
    Real.log (((Nat.log base n + 1) ^ d : ℕ) : ℝ) ≤
      (d : ℝ) * (Real.log ((Real.log C + Q) / Real.log (base : ℝ) + 1) +
        Real.log (Real.log (1 / e))) := by
  have hbaseR : 1 < (base : ℝ) := by exact_mod_cast hbase
  have hb : 0 < Real.log (base : ℝ) := Real.log_pos hbaseR
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  let ell := Real.log (1 / e)
  let A := (Real.log C + Q) / Real.log (base : ℝ) + 1
  have hellpos : 0 < ell := zero_lt_one.trans_le hell
  have hApos : 0 < A := by dsimp [A]; positivity
  have hlogn : Real.log (n : ℝ) ≤ Real.log C + Q * ell := by
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · simp only [hn0, Nat.cast_zero, Real.log_zero]
      exact add_nonneg hlogC (mul_nonneg hQ hellpos.le)
    · have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hnpos
      have hlog := Real.log_le_log hnR hn
      rw [Real.log_mul hCpos.ne' (Real.rpow_pos_of_pos he _).ne', Real.log_rpow he] at hlog
      have hloge : Real.log e = -ell := by simp [ell, one_div]
      rw [hloge] at hlog
      nlinarith
  have hcount : ((Nat.log base n : ℕ) : ℝ) + 1 ≤ A * ell := by
    have hnat : ((Nat.log base n : ℕ) : ℝ) ≤
        (Real.log C + Q * ell) / Real.log (base : ℝ) :=
      (Real.natLog_le_logb n base).trans
        (div_le_div_of_nonneg_right hlogn hb.le)
    calc
      _ ≤ (Real.log C + Q * ell) / Real.log (base : ℝ) + 1 := add_le_add hnat (le_refl 1)
      _ ≤ ((Real.log C + Q) * ell) / Real.log (base : ℝ) + ell := by
        apply add_le_add _ hell
        apply div_le_div_of_nonneg_right _ hb.le
        nlinarith [mul_nonneg hlogC (sub_nonneg.mpr hell)]
      _ = A * ell := by dsimp [A]; ring
  rw [Nat.cast_pow, Real.log_pow]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
  rw [Nat.cast_add, Nat.cast_one]
  rw [← Real.log_mul hApos.ne' hellpos.ne']
  exact Real.log_le_log (by positivity) hcount

/-- A fixed polynomial atom bound makes every fixed power of its numerical
tag count cost at most `eta*log(1/e)`, uniformly in the actual atom count. -/
theorem exists_numerical_tag_precision
    {base : ℕ} (hbase : 1 < base) (d : ℕ)
    {C Q eta : ℝ} (hC : 1 ≤ C) (hQ : 0 ≤ Q) (heta : 0 < eta) :
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ e : ℝ, 0 < e → e < min e0 1 →
      ∀ n : ℕ, (n : ℝ) ≤ C * e ^ (-Q) →
      Real.log (((Nat.log base n + 1) ^ d : ℕ) : ℝ) ≤ eta * Real.log (1 / e) := by
  let A := (Real.log C + Q) / Real.log (base : ℝ) + 1
  have hconstant : Tendsto (fun x : ℝ => Real.log A / x) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hlim : Tendsto (fun x : ℝ => (d : ℝ) * (Real.log A + Real.log x) / x)
      atTop (nhds 0) := by
    simpa only [mul_div_assoc, add_div, mul_zero, zero_add] using
      (hconstant.add hlog).const_mul (d : ℝ)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds heta))
  let L := max T 1
  refine ⟨Real.exp (-L), Real.exp_pos _, ?_⟩
  intro e he heSmall n hn
  have heExp : e < Real.exp (-L) := heSmall.trans_le (min_le_left _ _)
  have hloge := Real.log_lt_log he heExp
  rw [Real.log_exp] at hloge
  let ell := Real.log (1 / e)
  have hellL : L < ell := by
    dsimp [ell]
    rw [one_div, Real.log_inv]
    linarith
  have hell1 : 1 ≤ ell := (le_max_right _ _).trans hellL.le
  have hellpos : 0 < ell := zero_lt_one.trans_le hell1
  have hsmall := (div_lt_iff₀ hellpos).mp (hT ell ((le_max_left _ _).trans hellL.le))
  have hbound := numerical_tag_log_bound hbase n d he hC hQ hell1 hn
  exact hbound.trans hsmall.le

/-- In particular, the literal pair of numerical tags of the accepted fiber
subdivision has uniformly negligible alphabet entropy. -/
theorem exists_fiber_tag_precision
    {base : ℕ} (hbase : 1 < base)
    {C Q eta : ℝ} (hC : 1 ≤ C) (hQ : 0 ≤ Q) (heta : 0 < eta) :
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ e : ℝ, 0 < e → e < min e0 1 →
      ∀ {T : Type*} (F : Finset T), (F.card : ℝ) ≤ C * e ^ (-Q) →
      Real.log (Fintype.card (Fin (Nat.log base F.card + 1) ×
        Fin (Nat.log base F.card + 1)) : ℝ) ≤ eta * Real.log (1 / e) := by
  obtain ⟨e0, he0, hbound⟩ := exists_numerical_tag_precision hbase 2 hC hQ heta
  refine ⟨e0, he0, ?_⟩
  intro e he hes T F hF
  simpa only [Fintype.card_prod, Fintype.card_fin, pow_two] using hbound e he hes F.card hF

end Submission.Lib.BR3PacketAssembly
