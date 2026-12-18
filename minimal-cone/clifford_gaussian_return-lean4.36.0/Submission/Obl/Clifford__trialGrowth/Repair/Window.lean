import Submission.Obl.Clifford__trialGrowth.Repair.Short
import Submission.Obl.Clifford__trialGrowth.Repair.Transfer

/-! ## First jet comparison with the short array on the square -/
open Set Submission.Lib.CliffordAngular.Angular
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialGrowth.Repair.High
open Short (rows)
open Submission.Lib.CliffordJetTable (B Fits)

variable {L Q : List (List ℤ)}

def shortTests (L : List (List ℤ)) :=
  let D := removeRows (2^204) L rows
  moment 0 0 0 D * 10^12 ≤ 199 * 2^248 ∧
  moment 1 0 0 D * 10^9 ≤ 299 * 2^248 ∧
  moment 0 1 0 D * 10^9 ≤ 59 * 2^248

theorem bridge (h : checkAll 0 L Q) {i j a b : ℕ} (hb : 0 < b)
    (hm : moment i j 0 (removeRows (2^204) L rows) * b ≤ a * 2^248)
    {M : ℝ} (he : (growth:ℝ)^(i+j) * tolerance + (a:ℝ)/b ≤ M) :
    Estimate i j M (pull (trial Q) - rectangular 44 B) := by
  have hd := table_difference_bound (b := 44) (c := 204) hb hm
  have ha := (error_bound h (length_le h) i j).add hd
  rw [← Short.equivalent]
  refine (ha.mono he).replace (fun p => ?_)
  change (pull (trial Q) p - table 248 L p) + (table 248 L p - table 44 rows p) =
    pull (trial Q) p - table 44 rows p
  ring

theorem first_jets (h : checkAll 0 L Q) (hB : shortTests L) :
    Estimate 0 0 (2/10^10) (pull (trial Q) - rectangular 44 B) ∧
    Estimate 1 0 (3/10^7) (pull (trial Q) - rectangular 44 B) ∧
    Estimate 0 1 (6/10^8) (pull (trial Q) - rectangular 44 B) := by
  obtain ⟨h0,h1,h2⟩ := hB
  exact ⟨bridge h (by decide) h0 (by norm_num [growth,tolerance]),
    bridge h (by decide) h1 (by norm_num [growth,tolerance]),
    bridge h (by decide) h2 (by norm_num [growth,tolerance])⟩

theorem short_smooth : ContDiff ℝ ∞ (rectangular 44 B) := by
  rw [← Short.equivalent]
  exact (tableEstimate (i := 0) (j := 0) (b := 44) (L := rows) (A := moment 0 0 0 rows)
    (Nat.le_mul_of_pos_right _ (by positivity))).smooth

theorem window (h : checkAll 0 L Q) (hB : shortTests L) (p : Pt) (hp : p ∈ unitSq) :
    |pull (trial Q) p - rectangular 44 B p| ≤ 2/10^10 ∧
    |dr (pull (trial Q)) p - dr (rectangular 44 B) p| ≤ 3/10^7 ∧
    |dt (pull (trial Q)) p - dt (rectangular 44 B) p| ≤ 6/10^8 := by
  obtain ⟨h0,h1,h2⟩ := first_jets h hB
  refine ⟨h0.bound p hp,?_,?_⟩
  · have he := part_perturb (trial_smooth h) short_smooth (-1) 1 0
    simp only [neg_one_smul,← sub_eq_add_neg] at he
    have hh := h1.bound p hp
    rw [he] at hh
    exact hh
  · have he := part_perturb (trial_smooth h) short_smooth (-1) 0 1
    simp only [neg_one_smul,← sub_eq_add_neg] at he
    have hh := h2.bound p hp
    rw [he] at hh
    exact hh

theorem fits (h : checkAll 0 L Q) (hB : shortTests L) : Fits (pull (trial Q)) :=
  fun s hs x hx => window h hB (s,x) ⟨hs,hx⟩

end Submission.Obl.Clifford__trialGrowth.Repair.High
