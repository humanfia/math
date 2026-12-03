/- Adapted from: here:o161
Own x0586 CoarseSlopes.lean, checked commit8e30f28. -/
import Submission.Lib.BR3TwoSided.SlopeLaw
import Submission.Lib.BR3CellCollision.Definitions

namespace Submission.Lib.BR3CellCollision

open Submission.Lib.BR3TwoSided

open scoped BigOperators

theorem Configuration.slope_row_atom_at {ρ η s d h : ℝ} {P : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} (hC : Configuration ρ η s d P m T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hs : 0 ≤ s) (hs2 : s ≤ 2)
    (hρh : ρ ≤ h) {x : Plane} (hx : x ∈ P) (k : ℤ) :
    (((T x).filter (fun l => slopeTag h l = k)).card : ℝ) ≤
      16 * ρ ^ (-η) * h ^ s * m := by
  classical
  have hh : 0 < h := hρ.trans_le hρh
  have hc := hC.2.2.2.2.2 x hx
  let u : ℝ := h * (k : ℝ)
  let v : ℝ := h * ((k : ℝ) + 1)
  have hsub : (T x).filter (fun l => slopeTag h l = k) ⊆
      (T x).filter (fun l => u ≤ l 0 ∧ l 0 ≤ v) := by
    intro l hl
    obtain ⟨hlT, hk⟩ := Finset.mem_filter.mp hl
    have hlo := Int.floor_le (l 0 / h)
    have hhi := Int.lt_floor_add_one (l 0 / h)
    change ⌊l 0 / h⌋ = k at hk
    rw [hk] at hlo hhi
    refine Finset.mem_filter.mpr ⟨hlT, ?_, ?_⟩
    · simpa [u, mul_comm] using (le_div_iff₀ hh).mp hlo
    · have hh : l 0 < v := by simpa [v, mul_comm] using (div_lt_iff₀ hh).mp hhi
      exact hh.le
  have hconst : 1 ≤ ρ ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (by linarith)
  have hcount := Submission.Lib.BR3AffineGain.Affine.Sampling.slope_interval_count_le
    hρ hs hconst (hC.2.1 x hx).1 hc.2.2.2.2 hc.2.2.2.1 u v
  have hwidth : v - u = h := by dsimp [u, v]; ring
  have h4 : (4 : ℝ) ^ s ≤ 16 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 4 by norm_num) hs2
    norm_num at hh ⊢
    exact hh
  calc
    _ ≤ (((T x).filter (fun l => u ≤ l 0 ∧ l 0 ≤ v)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ ρ ^ (-η) * (4 * max ρ |v - u|) ^ s * (T x).card := hcount
    _ = (4 : ℝ) ^ s * ρ ^ (-η) * h ^ s * m := by
      rw [hwidth, abs_of_pos hh, max_eq_right hρh, hc.1,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hh.le]
      ring
    _ ≤ _ := by gcongr


/-- Coarse slope atoms of any actual point subset keep the original row cap. -/
theorem Configuration.slope_law_atom_at {ρ η s d h : ℝ} {P Q : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} (hC : Configuration ρ η s d P m T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hs : 0 ≤ s) (hs2 : s ≤ 2)
    (hρh : ρ ≤ h) (hQP : Q ⊆ P) (hQ : Q.Nonempty) (k : ℤ) :
    incidenceLaw Q m T (slopeTag h) k ≤ 16 * ρ ^ (-η) * h ^ s := by
  have hmass : 0 < (Q.card : ℝ) * m :=
    mul_pos (Nat.cast_pos.mpr hQ.card_pos) (Nat.cast_pos.mpr hC.2.2.2.2.1)
  unfold incidenceLaw
  apply (div_le_iff₀ hmass).mpr
  calc
    _ ≤ ∑ _x ∈ Q, (16 * ρ ^ (-η) * h ^ s * m) :=
      Finset.sum_le_sum (fun x hx => Submission.Lib.BR3CellCollision.Configuration.slope_row_atom_at hC hρ hρ1 hη hs hs2 hρh (hQP hx) k)
    _ = _ := by simp; ring

/-- Every source-cell conditional collision obeys the coarse-scale atom cap. -/
theorem Configuration.slope_collision_at_le {ρ η s d h : ℝ} {P Q : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} (hC : Configuration ρ η s d P m T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hs : 0 ≤ s) (hs2 : s ≤ 2)
    (hρh : ρ ≤ h) (hQP : Q ⊆ P) (hQ : Q.Nonempty) :
    slopeCollision h Q m T ≤ 16 * ρ ^ (-η) * h ^ s := by
  classical
  let B := (Q.biUnion T).image (slopeTag h)
  have ht := incidenceLaw_total Q m T (slopeTag h) B hQ hC.2.2.2.2.1
    (fun x hx => (hC.2.2.2.2.2 x (hQP hx)).1)
    (fun x hx l hl => Finset.mem_image.mpr
      ⟨l, Finset.mem_biUnion.mpr ⟨x, hx, hl⟩, rfl⟩)
  change (∑ k ∈ B, (incidenceLaw Q m T (slopeTag h) k) ^ 2) ≤ _
  calc
    _ ≤ ∑ k ∈ B, (16 * ρ ^ (-η) * h ^ s) * incidenceLaw Q m T (slopeTag h) k := by
      apply Finset.sum_le_sum
      intro k hk
      have hc := Submission.Lib.BR3CellCollision.Configuration.slope_law_atom_at hC hρ hρ1 hη hs hs2 hρh hQP hQ k
      have hn := incidenceLaw_nonneg Q m T (slopeTag h) k
      nlinarith only [hc, hn]
    _ = _ := by rw [← Finset.mul_sum, ht, mul_one]

end Submission.Lib.BR3CellCollision
