import Submission.Lib.CliffordLaurent
import Submission.Obl.Clifford__trialGrowth.Repair.Defect

/-! ## The high precision transfer estimate -/
open Set Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordAngularCenter (mixed)
open scoped ContDiff
open Submission.Lib.CliffordLaurent.Candidate (polynomial)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialGrowth.Repair.High

variable {k : ℕ} {L Q : List (List ℤ)}

def moments (L : List (List ℤ)) :=
  moment 0 0 0 L ≤ 9 * 2^248 ∧
  moment 1 0 0 L ≤ 11 * 2^248 ∧
  moment 0 1 0 L ≤ 1 * 2^248 ∧
  moment 2 0 0 L ≤ 244 * 2^248 ∧
  moment 0 2 0 L ≤ 3 * 2^248 ∧
  moment 1 1 0 L ≤ 5 * 2^248

theorem length_le (h : checkAll k L Q) : L.length ≤ 114-k := by
  induction L generalizing k Q with
  | nil => simp
  | cons l L ih =>
    cases Q with
    | nil => simp [checkAll] at h
    | cons q Q =>
      rw [checkAll,Bool.and_eq_true] at h
      have hk := (valid h.1).1
      specialize ih h.2
      rw [List.length_cons]
      omega

theorem close {i j A : ℕ} (h : checkAll 0 L Q) (hc : moment i j 0 L ≤ A*2^248)
    (hij : i+j ≤ 2) {p : Pt} (hp : p ∈ unitSq) :
    Close tolerance ⟨A+1,growth^(i+j)⟩ (part i j (pull (trial Q)) p) (part i j (table 248 L) p) := by
  have ha := (tableEstimate hc).bound p hp
  have hd := (error_bound h (length_le h) i j).bound p hp
  have he := part_perturb (trial_smooth h) (table_smooth L) (-1) i j
  simp only [neg_one_smul,← sub_eq_add_neg] at he
  rw [he,Pi.sub_apply] at hd
  have ht : (growth:ℝ)^(i+j) * tolerance ≤ 1 := by
    calc
      _ ≤ (growth:ℝ)^2 * tolerance :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num [growth]) hij)
          (by unfold tolerance; positivity)
      _ ≤ _ := by norm_num [growth,tolerance]
  have hb := hd.trans ht
  constructor
  · simp only [Nat.cast_add,Nat.cast_one]
    exact (abs_le.mpr ⟨by linarith [(abs_le.mp hb).1,(abs_le.mp ha).1],
      by linarith [(abs_le.mp hb).2,(abs_le.mp ha).2]⟩)
  · simpa using ha.trans (le_add_of_nonneg_right (zero_le_one (α := ℝ)))
  · simpa only [Nat.cast_pow] using hd

theorem half_d {v : Pt → ℝ} (hv : ContDiff ℝ ∞ v) (p : Pt) :
    (jet v p).d / 2 = part 1 1 v p := by
  change (dt (dr v) p + dr (dt v) p) / 2 = dt (dr v) p
  rw [← mixed hv p]
  ring

theorem tolerated (h : checkAll 0 L Q) (hc : moments L) {p : Pt} (hp : p ∈ unitSq) :
    Tolerated tolerance (jet (pull (trial Q)) p) (jet (table 248 L) p) := by
  obtain ⟨hy,ha,hb,hc,he,hd⟩ := hc
  refine ⟨close h hy (by decide) hp,close h ha (by decide) hp,close h hb (by decide) hp,
    close h hc (by decide) hp,close h he (by decide) hp,?_⟩
  rw [half_d (trial_smooth h),half_d (table_smooth L)]
  exact close h hd (by decide) hp

theorem transfer (h : checkAll 0 L Q) (hc : moments L)
    {s x : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    |polynomial s x (jet (pull (trial Q)) (s,x)) -
      polynomial s x (jet (table 248 L) (s,x))| ≤ 8/10^48 :=
  (stability hs hx (by unfold tolerance; positivity) (tolerated h hc ⟨hs,hx⟩)).trans
    (by norm_num [tolerance])

theorem residual_bound (h : checkAll 0 L Q) (hc : moments L)
    {s x : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1)
    {ε : ℝ} (he : |polynomial s x (jet (table 248 L) (s,x))| ≤ ε) :
    |polynomial s x (jet (pull (trial Q)) (s,x))| ≤ ε + 8/10^48 := by
  rw [add_comm]
  refine (add_le_add (transfer h hc hs hx) he).trans' ?_
  simpa only [sub_zero] using (abs_sub_le (polynomial s x (jet (pull (trial Q)) (s,x)))
    (polynomial s x (jet (table 248 L) (s,x))) (0:ℝ))

end Submission.Obl.Clifford__trialGrowth.Repair.High
