/- Adapted from: here:o161

Own o161/x0586 proofs, commits 5e7d0c8, d3c7ceb, 04eebc0, fe805bc, 1d8e738;
promoted from `Submission/Obl/br3_rw_saturated_small_slope_normalization/SlopeLaw.lean`.
-/

import Submission.Lib.BR3TwoSided.Collision
import Submission.Lib.BR3AffineGain.Affine.SamplingGeometry

namespace Submission.Lib.BR3TwoSided

open scoped BigOperators

noncomputable def slopeTag (ρ : ℝ) (l : Plane) : ℤ := ⌊l 0 / ρ⌋

theorem Configuration.slope_row_atom {ρ η s d : ℝ} {P : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} (h : Configuration ρ η s d P m T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hs : 0 ≤ s) (hs2 : s ≤ 2)
    {x : Plane} (hx : x ∈ P) (k : ℤ) :
    (((T x).filter (fun l => slopeTag ρ l = k)).card : ℝ) ≤
      16 * ρ ^ (s - η) * m := by
  classical
  have hc := h.2.2.2.2.2 x hx
  let u : ℝ := ρ * (k : ℝ)
  let v : ℝ := ρ * ((k : ℝ) + 1)
  have hsub : (T x).filter (fun l => slopeTag ρ l = k) ⊆
      (T x).filter (fun l => u ≤ l 0 ∧ l 0 ≤ v) := by
    intro l hl
    obtain ⟨hlT, hk⟩ := Finset.mem_filter.mp hl
    have hlo := Int.floor_le (l 0 / ρ)
    have hhi := Int.lt_floor_add_one (l 0 / ρ)
    change ⌊l 0 / ρ⌋ = k at hk
    rw [hk] at hlo hhi
    refine Finset.mem_filter.mpr ⟨hlT, ?_, ?_⟩
    · simpa [u, mul_comm] using (le_div_iff₀ hρ).mp hlo
    · have hh : l 0 < v := by simpa [v, mul_comm] using (div_lt_iff₀ hρ).mp hhi
      exact hh.le
  have hC : 1 ≤ ρ ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (by linarith)
  have hcount := Submission.Lib.BR3AffineGain.Affine.Sampling.slope_interval_count_le
    hρ hs hC (h.2.1 x hx).1 hc.2.2.2.2 hc.2.2.2.1 u v
  have hwidth : v - u = ρ := by dsimp [u, v]; ring
  have h4 : (4 : ℝ) ^ s ≤ 16 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 4 by norm_num) hs2
    norm_num at hh ⊢
    exact hh
  calc
    _ ≤ (((T x).filter (fun l => u ≤ l 0 ∧ l 0 ≤ v)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ ρ ^ (-η) * (4 * max ρ |v - u|) ^ s * (T x).card := hcount
    _ = (4 : ℝ) ^ s * ρ ^ (s - η) * m := by
      rw [hwidth, abs_of_pos hρ, max_self, hc.1, Real.mul_rpow (by norm_num) hρ.le]
      calc
        _ = (4 : ℝ) ^ s * (ρ ^ s * ρ ^ (-η)) * m := by ring
        _ = _ := by rw [← Real.rpow_add hρ, show s + -η = s - η by ring]
    _ ≤ _ := by gcongr

/-- Every atom of the ORIGINAL uniform-incidence slope law has the source
Frostman cap, independently of how different the individual supports are. -/
theorem Configuration.slope_law_atom {ρ η s d : ℝ} {P : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} (h : Configuration ρ η s d P m T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hs : 0 ≤ s) (hs2 : s ≤ 2)
    (k : ℤ) : incidenceLaw P m T (slopeTag ρ) k ≤ 16 * ρ ^ (s - η) := by
  classical
  have hmass : 0 < (P.card : ℝ) * m :=
    mul_pos (Nat.cast_pos.mpr h.1.card_pos) (Nat.cast_pos.mpr h.2.2.2.2.1)
  unfold incidenceLaw
  apply (div_le_iff₀ hmass).mpr
  calc
    _ ≤ ∑ _x ∈ P, (16 * ρ ^ (s - η) * m) :=
      Finset.sum_le_sum (fun x hx => h.slope_row_atom hρ hρ1 hη hs hs2 hx k)
    _ = _ := by simp; ring

end Submission.Lib.BR3TwoSided
