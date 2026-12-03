import Submission.Lib.BR3HighLow
import Submission.Obl.br3_discrete_high_low.Packing

namespace Submission.Obl.br3_critical_sparse_of_kt

open Finset
open scoped BigOperators
open Submission.Lib.BR3HighLow

theorem incident_of_near_line {ρ r : ℝ} {x l q : Plane}
    (hwidth : 4 * ρ ≤ r) (hx : |x 0| ≤ 1)
    (hi : |x 1 - l 0 * x 0 - l 1| ≤ ρ) (hn : dist l q ≤ r / 4) :
    |x 1 - q 0 * x 0 - q 1| ≤ r := by
  have h0 := Submission.Obl.br3_discrete_high_low.coordinate_dist_le l q 0
  have h1 := Submission.Obl.br3_discrete_high_low.coordinate_dist_le l q 1
  have heq : x 1 - q 0 * x 0 - q 1 =
      (x 1 - l 0 * x 0 - l 1) + (l 0 - q 0) * x 0 + (l 1 - q 1) := by ring
  have hp : |(l 0 - q 0) * x 0| ≤ dist l q := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans (by simpa using h0)
  rw [heq]
  have ha := abs_add_le (x 1 - l 0 * x 0 - l 1) ((l 0 - q 0) * x 0)
  have hb := abs_add_le ((x 1 - l 0 * x 0 - l 1) + (l 0 - q 0) * x 0) (l 1 - q 1)
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans hi
  linarith

/-- Covering all attached lines by finitely many scale-dependent populations
forces one population to carry many coarse incidences. -/
theorem cover_incidence_extraction {I : Type*} [DecidableEq I]
    (J : Finset I) (ρ s H : ℝ) (hρ : 0 < ρ) (hs : 0 ≤ s) (hH : 0 < H)
    (P : Finset Plane) (T : Plane → Finset Plane) (m : ℕ)
    (hP : P.Nonempty) (hm : 0 < m)
    (hPx : ∀ x ∈ P, |x 0| ≤ 1)
    (hcard : ∀ x ∈ P, (T x).card = m)
    (hcount : ∀ x ∈ P, Submission.Lib.BR3Incidence.Nonconcentrated ρ s H (T x))
    (hinc : ∀ x ∈ P, ∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)
    (r : I → ℝ) (L : I → Finset Plane)
    (hwidth : ∀ j ∈ J, 4 * ρ ≤ r j ∧ r j ≤ 1)
    (hcover : ∀ x ∈ P, ∀ l ∈ T x, ∃ j ∈ J, ∃ q ∈ L j, dist l q ≤ r j / 4) :
    ∃ j ∈ J, (P.card : ℝ) ≤ (J.card : ℝ) * H * r j ^ s * incidenceCount (r j) P (L j) := by
  classical
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hnon : J.Nonempty := by
    obtain ⟨x, hx⟩ := hP
    have hT : (T x).Nonempty := card_pos.mp (by rw [hcard x hx]; exact hm)
    obtain ⟨l, hl⟩ := hT
    obtain ⟨j, hj, _⟩ := hcover x hx l hl
    exact ⟨j, hj⟩
  have hper (x : Plane) (hx : x ∈ P) :
      (m : ℝ) ≤ ∑ j ∈ J, H * r j ^ s * m *
        (((L j).filter (fun q => |x 1 - q 0 * x 0 - q 1| ≤ r j)).card : ℝ) := by
    have hsub : T x ⊆ J.biUnion (fun j => (L j).biUnion
        (fun q => (T x).filter (fun l => dist l q ≤ r j / 4))) := by
      intro l hl
      obtain ⟨j, hj, q, hq, hd⟩ := hcover x hx l hl
      exact mem_biUnion.mpr ⟨j, hj, mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨hl, hd⟩⟩⟩
    have hsum : (T x).card ≤ ∑ j ∈ J, ∑ q ∈ L j,
        ((T x).filter (fun l => dist l q ≤ r j / 4)).card := by
      calc
        _ ≤ (J.biUnion (fun j => (L j).biUnion
            (fun q => (T x).filter (fun l => dist l q ≤ r j / 4)))).card := card_le_card hsub
        _ ≤ ∑ j ∈ J, ((L j).biUnion
            (fun q => (T x).filter (fun l => dist l q ≤ r j / 4))).card := card_biUnion_le
        _ ≤ _ := sum_le_sum (fun j hj => card_biUnion_le)
    rw [hcard x hx] at hsum
    have hjbound (j : I) (hj : j ∈ J) :
        (∑ q ∈ L j, (((T x).filter (fun l => dist l q ≤ r j / 4)).card : ℝ)) ≤
          H * r j ^ s * m *
            (((L j).filter (fun q => |x 1 - q 0 * x 0 - q 1| ≤ r j)).card : ℝ) := by
      have hr : 0 < r j := by linarith [(hwidth j hj).1]
      have hrad : ρ ≤ r j / 4 := by linarith [(hwidth j hj).1]
      have hrad1 : r j / 4 ≤ 1 := by linarith [(hwidth j hj).2]
      have hterm (q : Plane) :
          (((T x).filter (fun l => dist l q ≤ r j / 4)).card : ℝ) ≤
            if |x 1 - q 0 * x 0 - q 1| ≤ r j then H * r j ^ s * m else 0 := by
        by_cases hi : |x 1 - q 0 * x 0 - q 1| ≤ r j
        · rw [if_pos hi]
          have hc := hcount x hx q (r j / 4) hrad hrad1
          rw [hcard x hx] at hc
          exact hc.trans (by
            apply mul_le_mul_of_nonneg_right _ hmR.le
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) (by linarith) hs) hH.le)
        · rw [if_neg hi]
          have he : (T x).filter (fun l => dist l q ≤ r j / 4) = ∅ := by
            apply filter_eq_empty_iff.mpr
            intro l hl hd
            exact hi (incident_of_near_line (hwidth j hj).1 (hPx x hx) (hinc x hx l hl) hd)
          simp only [he, card_empty, Nat.cast_zero, le_refl]
      calc
        _ ≤ ∑ q ∈ L j, if |x 1 - q 0 * x 0 - q 1| ≤ r j then H * r j ^ s * m else 0 :=
          sum_le_sum (fun q hq => hterm q)
        _ = _ := by rw [← sum_filter]; simp; ring
    exact (by exact_mod_cast hsum : (m : ℝ) ≤ ∑ j ∈ J, ∑ q ∈ L j,
      (((T x).filter (fun l => dist l q ≤ r j / 4)).card : ℝ)).trans
        (sum_le_sum hjbound)
  have htotal : (P.card : ℝ) * m ≤ H * (m : ℝ) *
      ∑ j ∈ J, r j ^ s * incidenceCount (r j) P (L j) := by
    calc
      _ = ∑ _x ∈ P, (m : ℝ) := by simp
      _ ≤ ∑ x ∈ P, ∑ j ∈ J, H * r j ^ s * m *
          (((L j).filter (fun q => |x 1 - q 0 * x 0 - q 1| ≤ r j)).card : ℝ) := sum_le_sum hper
      _ = ∑ j ∈ J, H * r j ^ s * m * incidenceCount (r j) P (L j) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro j hj
        simp only [incidenceCount, mul_sum]
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j hj
        ring
  have htot : (P.card : ℝ) ≤ H * ∑ j ∈ J, r j ^ s * incidenceCount (r j) P (L j) := by
    apply (mul_le_mul_iff_left₀ hmR).mp
    nlinarith only [htotal]
  obtain ⟨j, hj, hmax⟩ := J.exists_max_image
    (fun j => r j ^ s * incidenceCount (r j) P (L j)) hnon
  refine ⟨j, hj, htot.trans ?_⟩
  calc
    _ ≤ H * ∑ _k ∈ J, r j ^ s * incidenceCount (r j) P (L j) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hmax) hH.le
    _ = _ := by simp; ring

end Submission.Obl.br3_critical_sparse_of_kt
