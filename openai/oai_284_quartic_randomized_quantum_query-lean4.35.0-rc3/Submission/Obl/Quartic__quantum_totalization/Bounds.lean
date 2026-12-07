import Submission.Obl.Quartic__quantum_totalization.Encoding
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

set_option autoImplicit false
noncomputable section

namespace Submission.Obl.Quartic__quantum_totalization

lemma layout_pos (t N S : ℕ) : 1 ≤ inputSize t N S := by
  apply Nat.succ_le_of_lt
  apply Fintype.card_pos_iff.mpr
  exact ⟨Sum.inl (⟨0, by positivity⟩, ⟨0, by positivity⟩)⟩

lemma four_pow_pos (t : ℕ) : 1 ≤ 4 ^ t := by
  exact one_le_pow₀ (by norm_num)

lemma log_four : Real.log 4 = 2 * Real.log 2 := by
  have h := Real.log_pow (2 : ℝ) 2
  norm_num at h
  exact h

lemma log_bound (t : ℕ) :
    0 ≤ 1 + Real.log ((4 ^ t : ℕ) : ℝ) ∧
      1 + Real.log ((4 ^ t : ℕ) : ℝ) ≤ 3 * (t + 1 : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have ht : 0 ≤ (t : ℝ) := Nat.cast_nonneg _
  have h4 : 0 ≤ Real.log 4 := (Real.log_pos (by norm_num)).le
  have h4' : Real.log 4 ≤ 2 := by
    rw [log_four]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  constructor <;> nlinarith

lemma rounds_bounds (t : ℕ) : 1 ≤ rounds t ∧ rounds t ≤ 40 * (t + 1) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm : 0 < ((4 ^ t : ℕ) : ℝ) := by positivity
  have h1000 : 0 < Real.log (1000 * ((4 ^ t : ℕ) : ℝ)) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ ((4 ^ t : ℕ) : ℝ) := by exact_mod_cast four_pow_pos t
    linarith
  have hpos : 0 < Real.log (1000 * ((4 ^ t : ℕ) : ℝ)) / Real.log 2 := div_pos h1000 h2
  have hu1000 : Real.log 1000 ≤ 10 * Real.log 2 := by
    calc
      Real.log 1000 ≤ Real.log ((2 : ℝ) ^ 10) :=
        Real.log_le_log (by norm_num) (by norm_num)
      _ = 10 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hu : Real.log (1000 * ((4 ^ t : ℕ) : ℝ)) / Real.log 2 ≤
      (40 * (t + 1) : ℕ) := by
    apply (div_le_iff₀ h2).mpr
    rw [Real.log_mul (by norm_num) (ne_of_gt hm), Nat.cast_pow,
      Nat.cast_ofNat, Real.log_pow, log_four]
    push_cast
    nlinarith [show (0 : ℝ) ≤ (t : ℝ) from Nat.cast_nonneg t]
  constructor
  · exact Nat.one_le_ceil_iff.mpr hpos
  · exact Nat.ceil_le.mpr hu

lemma sqrt_four_pow (t : ℕ) : Real.sqrt ((4 ^ t : ℕ) : ℝ) = (2 : ℝ) ^ t := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  have heq : (4 : ℝ) ^ t = ((2 : ℝ) ^ t) ^ 2 := by
    rw [← pow_mul, mul_comm t 2, pow_mul]
    norm_num
  rw [heq, Real.sqrt_sq (by positivity)]

lemma error_budget (t : ℕ) :
    (1 / 100 : ℝ) + (rounds t + 1 : ℝ) * (1 / (1000 * (rounds t : ℝ))) ≤ 1 / 3 := by
  have hT : (1 : ℝ) ≤ (rounds t : ℝ) := by exact_mod_cast (rounds_bounds t).1
  have hpos : (0 : ℝ) < 1000 * (rounds t : ℝ) := by positivity
  have hb : ((rounds t : ℝ) + 1) / (1000 * (rounds t : ℝ)) ≤ 1 / 500 :=
    (div_le_iff₀ hpos).mpr (by linarith)
  rw [mul_one_div]
  linarith

lemma combine_costs (D C H a b : ℕ) :
    ∃ K e : ℕ, 1 ≤ K ∧ ∀ (t qc ql qv qf : ℕ),
      (qc : ℝ) ≤ (C : ℝ) * (t + 1 : ℝ) ^ a →
      (ql : ℝ) ≤ (D : ℝ) * (qc : ℝ) * Real.sqrt ((4 ^ t : ℕ) : ℝ) *
        (1 + Real.log ((4 ^ t : ℕ) : ℝ)) ^ 3 →
      (qv : ℝ) ≤ (H : ℝ) * (2 : ℝ) ^ t * (t + 1 : ℝ) ^ b →
      qf ≤ ql + 2 * rounds t * (qv + 1) →
      (qf : ℝ) ≤ (K : ℝ) * (2 : ℝ) ^ t * (t + 1 : ℝ) ^ e := by
  refine ⟨D * C * 27 + 80 * (H + 1) + 1, a + b + 4, by omega, ?_⟩
  intro t qc ql qv qf hc hl hv hf
  let z : ℝ := (t + 1 : ℝ)
  have hz : 1 ≤ z := by
    dsimp [z]
    have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    linarith
  have htwo : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
  have hpowA : z ^ (a + 3) ≤ z ^ (a + b + 4) :=
    pow_le_pow_right₀ hz (by omega)
  have hpowB : z ^ (b + 1) ≤ z ^ (a + b + 4) :=
    pow_le_pow_right₀ hz (by omega)
  have hlog := (log_bound t).2
  have hlog0 := (log_bound t).1
  have hlogs : (1 + Real.log ((4 ^ t : ℕ) : ℝ)) ^ 3 ≤ 27 * z ^ 3 := by
    calc
      _ ≤ (3 * z) ^ 3 := pow_le_pow_left₀ hlog0 hlog 3
      _ = _ := by ring
  have hlist : (ql : ℝ) ≤ (D * C * 27 : ℕ) * (2 : ℝ) ^ t * z ^ (a + b + 4) := by
    rw [sqrt_four_pow] at hl
    calc
      (ql : ℝ) ≤ (D : ℝ) * ((C : ℝ) * z ^ a) * (2 : ℝ) ^ t * (27 * z ^ 3) := by
        exact hl.trans (mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)) (by positivity)) hlogs
          (by positivity) (by positivity))
      _ = (D * C * 27 : ℕ) * (2 : ℝ) ^ t * z ^ (a + 3) := by push_cast; rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpowA (by positivity)
  have hver : (qv : ℝ) + 1 ≤ (H + 1 : ℕ) * (2 : ℝ) ^ t * z ^ b := by
    have hbase : 1 ≤ (2 : ℝ) ^ t * z ^ b :=
      one_le_mul_of_one_le_of_one_le htwo (one_le_pow₀ hz)
    push_cast
    dsimp [z] at *
    nlinarith
  have hround : (rounds t : ℝ) ≤ 40 * z := by
    dsimp [z]
    exact_mod_cast (rounds_bounds t).2
  have htail : 2 * (rounds t : ℝ) * ((qv : ℝ) + 1) ≤
      (80 * (H + 1) : ℕ) * (2 : ℝ) ^ t * z ^ (a + b + 4) := by
    calc
      _ ≤ 2 * (40 * z) * ((H + 1 : ℕ) * (2 : ℝ) ^ t * z ^ b) := by gcongr
      _ = (80 * (H + 1) : ℕ) * (2 : ℝ) ^ t * z ^ (b + 1) := by
        push_cast; rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpowB (by positivity)
  have hf' : (qf : ℝ) ≤ (ql : ℝ) + 2 * (rounds t : ℝ) * ((qv : ℝ) + 1) := by
    exact_mod_cast hf
  dsimp [z] at *
  push_cast at hlist htail ⊢
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ (2 : ℝ) ^ t by positivity)
    (show (0 : ℝ) ≤ (t + 1 : ℝ) ^ (a + b + 4) by positivity)]

end Submission.Obl.Quartic__quantum_totalization
