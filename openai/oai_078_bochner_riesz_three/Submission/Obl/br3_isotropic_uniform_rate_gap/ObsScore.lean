import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsEntropy

-- Adapted from this tree's obligation o054 (`br3_unit_shape_cap_transport`), branch x0202,
-- file `Submission/Obl/br3_unit_shape_cap_transport/ScoreBridge.lean` (session x0202, own work on
-- Mathlib and the accepted lib only); renamed into this obligation's namespace.


/-!
# The frozen score in entropy form

On the finite space `Fin n × Fin m` with weights `p i j`, the particle `T`, the
column `G` and the time value `C = c G`, the logarithmic sum in the frozen
statement of o054 is `I(T ; G) - 2 H(C | T)`.
-/

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

namespace Obs

open Finset Submission.Lib.BR3Transport

variable {n m : ℕ}

/-- The joint weights of a table. -/
def tableLaw (p : Fin n → Fin m → ℝ) : Fin n × Fin m → ℝ := fun ij => p ij.1 ij.2

theorem fiberMass_tableLaw_fst (p : Fin n → Fin m → ℝ) (i : Fin n) :
    fiberMass (tableLaw p) Prod.fst i = ∑ j, p i j := by
  unfold fiberMass tableLaw
  rw [Fintype.sum_prod_type]
  rw [sum_eq_single i]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem fiberMass_tableLaw_snd (p : Fin n → Fin m → ℝ) (j : Fin m) :
    fiberMass (tableLaw p) Prod.snd j = ∑ i, p i j := by
  unfold fiberMass tableLaw
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem fiberMass_tableLaw_pair (p : Fin n → Fin m → ℝ) (ij : Fin n × Fin m) :
    fiberMass (tableLaw p) (fun x => (x.1, x.2)) ij = p ij.1 ij.2 := by
  unfold fiberMass tableLaw
  rw [sum_eq_single ij]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem fiberMass_tableLaw_time (p : Fin n → Fin m → ℝ) (c : Fin m → ℝ)
    (i : Fin n) (j : Fin m) :
    fiberMass (tableLaw p) (fun x : Fin n × Fin m => (c x.2, x.1)) (c j, i) =
      ∑ k, if c k = c j then p i k else 0 := by
  unfold fiberMass tableLaw
  rw [Fintype.sum_prod_type]
  rw [sum_eq_single i]
  · apply sum_congr rfl
    intro k _
    by_cases hk : c k = c j <;> simp [hk]
  · intro b _ hb
    apply sum_eq_zero
    intro k _
    simp [hb]
  · simp

/-- The logarithmic sum of the frozen transport score is `I(T ; G) - 2 H(C | T)`. -/
theorem frozen_score_sum_eq (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ)
    (c : Fin m → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (hrow : ∀ i, μ i = ∑ j, p i j) (hcol : ∀ j, ν j = ∑ i, p i j) :
    (∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) +
        2 * Real.log ((∑ k, if c k = c j then p i k else 0) / μ i))) =
      mutInf (tableLaw p) Prod.fst Prod.snd -
        2 * condEnt (tableLaw p) (fun x : Fin n × Fin m => c x.2) Prod.fst := by
  unfold mutInf condEnt ent
  have hpair : (fun x : Fin n × Fin m => (x.1, x.2)) = id := by ext <;> rfl
  simp only [fiberMass_tableLaw_fst, fiberMass_tableLaw_snd]
  have e1 : ∀ x : Fin n × Fin m, fiberMass (tableLaw p) (fun x => (x.1, x.2)) (x.1, x.2) =
      p x.1 x.2 := fun x => fiberMass_tableLaw_pair p x
  have e2 : ∀ x : Fin n × Fin m,
      fiberMass (tableLaw p) (fun x : Fin n × Fin m => (c x.2, x.1)) (c x.2, x.1) =
        ∑ k, if c k = c x.2 then p x.1 k else 0 := fun x => fiberMass_tableLaw_time p c x.1 x.2
  simp only [e1, e2]
  simp only [← sum_sub_distrib, ← sum_add_distrib, mul_sum]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [tableLaw]
  rcases (hp i j).eq_or_lt with h0 | hpos
  · simp [← h0]
  have hμ : 0 < μ i := by
    rw [hrow]; exact hpos.trans_le (single_le_sum (fun k _ => hp i k) (mem_univ j))
  have hν : 0 < ν j := by
    rw [hcol]; exact hpos.trans_le (single_le_sum (fun k _ => hp k j) (mem_univ i))
  have hC : 0 < ∑ k, if c k = c j then p i k else 0 := by
    apply hpos.trans_le
    have := single_le_sum (s := univ) (f := fun k => if c k = c j then p i k else 0)
      (fun k _ => by split_ifs; exacts [hp i k, le_rfl]) (mem_univ j)
    simpa using this
  rw [← hrow, ← hcol, Real.log_div hpos.ne' (mul_pos hμ hν).ne',
    Real.log_mul hμ.ne' hν.ne', Real.log_div hC.ne' hμ.ne']
  ring

end Obs

end Submission.Obl.br3_isotropic_uniform_rate_gap
