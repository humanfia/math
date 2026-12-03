-- Adapted from this LOT tree, obligation o060, session x0229, commit 1ddc4ea,
-- file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/Final.lean.
-- Namespace/module paths changed; Final omits the unused weighted moment theorem.

import Submission.Obl.br3_gevrey_unit_population_moment.Packet.Interface
import Submission.Lib.BR3Packet.LogSum

/-!
# From endpoint growth to the frozen cubic moment bound

The coefficient certificates of the frozen statement (total energy, the norm option
and the oriented velocity-cap energies) bound every coefficient root score by
`log (B^(3/2) s)`, by the log-sum inequality applied once without and once with
conditioning on the aperture.  `EndpointGrowth` with `γ/2 + ν ≤ δ` then gives the
frozen conclusion.
-/

namespace Submission.Obl.br3_gevrey_unit_population_moment

open scoped BigOperators
open Submission.Lib.BR3Packet

/-- Unconditional log-sum for a table: `H(T) + E log x_T ≤ log Σ x`. -/
theorem table_rowLogSum_le {n k : ℕ} (q : Fin n → Fin k → ℝ) (x : Fin n → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hsum : (∑ i, ∑ j, q i j) = 1)
    (hx : ∀ i, 0 ≤ x i) (hpos : ∀ i j, 0 < q i j → 0 < x i) :
    (∑ i, Real.negMulLog (∑ j, q i j)) + (∑ i, ∑ j, q i j * Real.log (x i)) ≤
      Real.log (∑ i, x i) := by
  have hmu : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ ∑ j, q i j :=
    fun i _ => Finset.sum_nonneg fun j _ => hq i j
  have hmupos : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 < ∑ j, q i j → 0 < x i := by
    intro i _ hi
    obtain ⟨j, _, hj⟩ := (Finset.sum_pos_iff_of_nonneg fun j _ => hq i j).mp hi
    exact hpos i j hj
  have h := finite_log_sum_le_log_bound Finset.univ (fun i => ∑ j, q i j) x hmu hsum
    (fun i _ => hx i) hmupos le_rfl
  have hrw : (∑ i, Real.negMulLog (∑ j, q i j)) + (∑ i, ∑ j, q i j * Real.log (x i)) =
      ∑ i, (∑ j, q i j) * (Real.log (x i) - Real.log (∑ j, q i j)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.negMulLog, ← Finset.sum_mul]
    ring
  rw [hrw]
  exact h

/-- Conditional log-sum on one aperture column: if the column is supported in `s`,
`Σ_i q_i (log x_i + log (ν / q_i)) ≤ ν log Σ_{i ∈ s} x_i`, with `ν = Σ_i q_i`. -/
theorem column_logSum_le {n : ℕ} (q x : Fin n → ℝ) (s : Finset (Fin n))
    (hq : ∀ i, 0 ≤ q i) (hx : ∀ i, 0 ≤ x i) (hpos : ∀ i, 0 < q i → 0 < x i)
    (hsupp : ∀ i, 0 < q i → i ∈ s) :
    (∑ i, q i * (Real.log (x i) + Real.log ((∑ l, q l) / q i))) ≤
      (∑ l, q l) * Real.log (∑ i ∈ s, x i) := by
  set ν := ∑ l, q l with hν
  have hν0 : 0 ≤ ν := Finset.sum_nonneg fun l _ => hq l
  have hzero : ∀ i, i ∉ s → q i = 0 := by
    intro i hi
    by_contra h
    exact hi (hsupp i (lt_of_le_of_ne (hq i) (Ne.symm h)))
  rcases hν0.eq_or_lt with h0 | hνpos
  · have hall : ∀ i, q i = 0 := by
      intro i
      have hle : q i ≤ ν := Finset.single_le_sum (fun l _ => hq l) (Finset.mem_univ i)
      linarith [hq i]
    simp [hall, ← h0]
  · -- restrict to `s` and normalize
    have hsum_s : (∑ i ∈ s, q i) = ν := by
      rw [hν]
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hzero i hi
    have hp : ∀ i ∈ s, 0 ≤ q i / ν := fun i _ => div_nonneg (hq i) hνpos.le
    have hpsum : ∑ i ∈ s, q i / ν = 1 := by
      rw [← Finset.sum_div, hsum_s, div_self hνpos.ne']
    have hppos : ∀ i ∈ s, 0 < q i / ν → 0 < x i := by
      intro i _ hi
      exact hpos i (by
        rcases (hq i).eq_or_lt with h | h
        · rw [← h, zero_div] at hi; exact absurd hi (lt_irrefl 0)
        · exact h)
    have h := finite_log_sum_le_log_bound s (fun i => q i / ν) x hp hpsum
      (fun i _ => hx i) hppos le_rfl
    have hterm : ∀ i, q i * (Real.log (x i) + Real.log (ν / q i)) =
        ν * ((q i / ν) * (Real.log (x i) - Real.log (q i / ν))) := by
      intro i
      rcases (hq i).eq_or_lt with h0 | hqi
      · rw [← h0]; simp
      · rw [Real.log_div hνpos.ne' hqi.ne', Real.log_div hqi.ne' hνpos.ne']
        field_simp
        ring
    have hrest : (∑ i, q i * (Real.log (x i) + Real.log (ν / q i))) =
        ν * ∑ i ∈ s, (q i / ν) * (Real.log (x i) - Real.log (q i / ν)) := by
      rw [Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.subset_univ s)]
      · exact Finset.sum_congr rfl fun i _ => hterm i
      · intro i _ hi
        simp [hzero i hi]
    rw [hrest]
    exact mul_le_mul_of_nonneg_left h hν0

/-- The certificates bound every coefficient root score: total energy `≤ B s` and
cap energies `≤ B lam^(-(a+b))` give root scores `≤ log (B s) + ½ log B`. -/
theorem rootScore_le_of_certificates {n k : ℕ} {lam γ B s : ℝ} (hlam : 1 < lam)
    (hγ : 0 ≤ γ) (hB : 0 < B)
    (V X : Fin n → E2) (co : Fin n → ℂ)
    (htotal : (∑ i, ‖co i‖ ^ 2) ≤ B * s)
    (hcap : ∀ (cap : Finset (Fin n)) (b a : ℝ), 0 ≤ b → b ≤ a → a ≤ 1 / 2 →
      ∀ (U : E2 →ₗᵢ[ℝ] E2) (z : E2),
        (∀ i ∈ cap, |(U (V i - z)) 0| ≤ lam ^ (-b) ∧ |(U (V i - z)) 1| ≤ lam ^ (-a)) →
        (∑ i ∈ cap, ‖co i‖ ^ 2) ≤ B * lam ^ (-(a + b)))
    (q : Fin n → Fin k → ℝ) (U : Fin k → (E2 →ₗᵢ[ℝ] E2)) (z w : Fin k → E2)
    (b a : Fin k → ℝ) (hq : ∀ i j, 0 ≤ q i j) (hqsum : (∑ i, ∑ j, q i j) = 1)
    (hshape : ∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j ≤ 1 / 2)
    (hcompat : ∀ i j, 0 < q i j → co i ≠ 0 ∧
        InRect (U j) (z j) (lam ^ (-b j)) (lam ^ (-a j)) (V i) ∧
        InRect (U j) (w j) (lam ^ (-b j)) (lam ^ (-a j)) (X i)) :
    rootScoreNat q co γ (Real.log lam) b a ≤ Real.log (B * s) + (1 / 2 : ℝ) * Real.log B := by
  classical
  set x : Fin n → ℝ := fun i => ‖co i‖ ^ 2 with hxdef
  have hx : ∀ i, 0 ≤ x i := fun i => sq_nonneg _
  have hxpos : ∀ i j, 0 < q i j → 0 < x i := by
    intro i j hij
    have := (hcompat i j hij).1
    exact pow_pos (norm_pos_iff.mpr this) 2
  have hL : 0 < Real.log lam := Real.log_pos hlam
  -- the unconditional part
  have hrow := table_rowLogSum_le q x hq hqsum hx hxpos
  have hEpos : 0 < ∑ i, x i := by
    obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => hq i j)).mp (by rw [hqsum]; norm_num)
    obtain ⟨j, _, hj⟩ := (Finset.sum_pos_iff_of_nonneg fun j _ => hq i j).mp hi
    exact lt_of_lt_of_le (hxpos i j hj) (Finset.single_le_sum (fun l _ => hx l)
      (Finset.mem_univ i))
  have hrow' : (∑ i, Real.negMulLog (∑ j, q i j)) + (∑ i, ∑ j, q i j * Real.log (x i)) ≤
      Real.log (B * s) := hrow.trans (Real.log_le_log hEpos htotal)
  -- the conditional part, column by column
  let capS : Fin k → Finset (Fin n) := fun j =>
    Finset.univ.filter fun i => InRect (U j) (z j) (lam ^ (-b j)) (lam ^ (-a j)) (V i)
  have hcol : ∀ j, (∑ i, q i j * (Real.log (x i) + Real.log ((∑ l, q l j) / q i j))) +
      Real.log lam * (∑ i, q i j) * apWeight γ (b j) (a j) ≤
        (∑ i, q i j) * Real.log B := by
    intro j
    have hsupp : ∀ i, 0 < q i j → i ∈ capS j := by
      intro i hij
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcompat i j hij).2.1⟩
    have hc := column_logSum_le (fun i => q i j) x (capS j) (fun i => hq i j) hx
      (fun i hij => hxpos i j hij) hsupp
    set ν := ∑ l, q l j
    have hν0 : 0 ≤ ν := Finset.sum_nonneg fun l _ => hq l j
    rcases hν0.eq_or_lt with h0 | hνpos
    · have hall : ∀ i, q i j = 0 := by
        intro i
        have hle : q i j ≤ ν := Finset.single_le_sum (fun l _ => hq l j) (Finset.mem_univ i)
        linarith [hq i j]
      simp [hall, ← h0]
    · -- the cap energy is positive and bounded by the certificate
      obtain ⟨i0, _, hi0⟩ := (Finset.sum_pos_iff_of_nonneg fun l _ => hq l j).mp hνpos
      have hMpos : 0 < ∑ i ∈ capS j, x i :=
        lt_of_lt_of_le (hxpos i0 j hi0)
          (Finset.single_le_sum (fun l _ => hx l) (hsupp i0 hi0))
      have hMcap : (∑ i ∈ capS j, x i) ≤ B * lam ^ (-(a j + b j)) := by
        apply hcap (capS j) (b j) (a j) (hshape j).1 (hshape j).2.1 (hshape j).2.2 (U j) (z j)
        intro i hi
        exact (Finset.mem_filter.mp hi).2
      have hroot := root_cap_log_bound hlam hB hMpos
        (by rw [show -a j - b j = -(a j + b j) by ring]; exact hMcap) (hshape j).2.1 hγ
      have : Real.log lam * ν * apWeight γ (b j) (a j) =
          ν * (Real.log lam * ((1 + γ) * b j + (1 - γ) * a j)) := by
        unfold apWeight; ring
      rw [this]
      have h2 : ν * Real.log (∑ i ∈ capS j, x i) +
          ν * (Real.log lam * ((1 + γ) * b j + (1 - γ) * a j)) ≤ ν * Real.log B := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left hroot hν0
      linarith
  have hcols := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hcol j
  have hνsum : (∑ j, ∑ i, q i j) = 1 := by rw [Finset.sum_comm]; exact hqsum
  rw [← Finset.sum_mul, hνsum, one_mul] at hcols
  -- reassemble
  have hswap1 : (∑ i, ∑ j, q i j * Real.log ((∑ l, q l j) / q i j)) +
      (∑ i, ∑ j, q i j * Real.log (x i)) =
      ∑ j, ∑ i, q i j * (Real.log (x i) + Real.log ((∑ l, q l j) / q i j)) := by
    rw [Finset.sum_comm (f := fun i j => q i j * Real.log ((∑ l, q l j) / q i j)),
      Finset.sum_comm (f := fun i j => q i j * Real.log (x i)), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hswap2 : (∑ i, ∑ j, q i j * apWeight γ (b j) (a j)) =
      ∑ j, (∑ i, q i j) * apWeight γ (b j) (a j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
  have hcols' : (∑ j, ∑ i, q i j * (Real.log (x i) + Real.log ((∑ l, q l j) / q i j))) +
      Real.log lam * (∑ j, (∑ i, q i j) * apWeight γ (b j) (a j)) ≤ Real.log B := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine le_trans (le_of_eq ?_) hcols
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold rootScoreNat
  simp only [hxdef] at hrow' hswap1
  rw [hswap2]
  nlinarith [hrow', hswap1, hcols']

/-- The norm option: `(3/2) log Σ|c|^2 ≤ log (B s)` from `(Σ|c|^2)^(3/2) ≤ B s`. -/
theorem normOption_le {E B s : ℝ} (hE : 0 < E) (hnorm : E ^ ((3 : ℝ) / 2) ≤ B * s) :
    (3 / 2 : ℝ) * Real.log E ≤ Real.log (B * s) := by
  have h := Real.log_le_log (Real.rpow_pos_of_pos hE _) hnorm
  rwa [Real.log_rpow hE] at h

/-- The certificates give `RootBounded` with `K = log (B^(3/2) s) / log lam`. -/
theorem rootBounded_of_certificates {n : ℕ} {lam γ B s : ℝ} (hlam : 1 < lam)
    (hγ : 0 ≤ γ) (hB : 1 ≤ B) (hs : 0 < s)
    (V X : Fin n → E2) (co : Fin n → ℂ) (hE : 0 < ∑ i, ‖co i‖ ^ 2)
    (htotal : (∑ i, ‖co i‖ ^ 2) ≤ B * s)
    (hnorm : (∑ i, ‖co i‖ ^ 2) ^ ((3 : ℝ) / 2) ≤ B * s)
    (hcap : ∀ (cap : Finset (Fin n)) (b a : ℝ), 0 ≤ b → b ≤ a → a ≤ 1 / 2 →
      ∀ (U : E2 →ₗᵢ[ℝ] E2) (z : E2),
        (∀ i ∈ cap, |(U (V i - z)) 0| ≤ lam ^ (-b) ∧ |(U (V i - z)) 1| ≤ lam ^ (-a)) →
        (∑ i ∈ cap, ‖co i‖ ^ 2) ≤ B * lam ^ (-(a + b))) :
    RootBounded lam γ (Real.log (B ^ ((3 : ℝ) / 2) * s) / Real.log lam) V X co := by
  have hL : 0 < Real.log lam := Real.log_pos hlam
  have hB0 : 0 < B := by linarith
  have hK : Real.log (B ^ ((3 : ℝ) / 2) * s) / Real.log lam * Real.log lam =
      Real.log (B * s) + (1 / 2 : ℝ) * Real.log B := by
    rw [div_mul_cancel₀ _ hL.ne', Real.log_mul (Real.rpow_pos_of_pos hB0 _).ne' hs.ne',
      Real.log_mul hB0.ne' hs.ne', Real.log_rpow hB0]
    ring
  refine ⟨?_, ?_⟩
  · intro k q U z w b a hq hqsum hshape hcompat
    rw [hK]
    exact rootScore_le_of_certificates hlam hγ hB0 V X co htotal hcap q U z w b a hq hqsum
      hshape hcompat
  · rw [hK]
    have h1 := normOption_le hE hnorm
    have h2 : 0 ≤ (1 / 2 : ℝ) * Real.log B := mul_nonneg (by norm_num) (Real.log_nonneg hB)
    linarith


end Submission.Obl.br3_gevrey_unit_population_moment
