import Submission.Obl.Clifford__trialGrowth.Repair.Estimate

/-! ## Integer bounds on each jet component of the rounded trial -/
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialGrowth.Repair
open Series

def rowMoment (i : ℕ) : ℕ → List ℤ → ℕ
  | _, [] => 0
  | n, c::l => 2*c.natAbs*(2*n^2)^i + rowMoment i (n+1) l

def moment (i j : ℕ) : ℕ → List (List ℤ) → ℕ
  | _, [] => 0
  | m, l::L => 2*rowMoment i 0 l*(2*m^2)^j + moment i j (m+1) L

theorem rowTail (i j m k : ℕ) (l : List ℤ) (w : ℝ) :
    Estimate i j (|w| * (rowMoment i (k+1) l : ℝ) * (2*(m:ℝ)^2)^j)
      (fun p => w * rest k (l.map (Int.castRingHom ℝ)) p.1 * basis m p.2) := by
  induction l generalizing k with
  | nil =>
    simp only [rest,List.map_nil,mul_zero,zero_mul,rowMoment,Nat.cast_zero]
    exact Estimate.zero
  | cons c l ih =>
    have h := (Estimate.basisTerm (i := i) (j := j) (w*2*c) (k+1) m).add (ih (k+1))
    refine (h.replace (g := fun p =>
      w * rest k ((c::l).map (Int.castRingHom ℝ)) p.1 * basis m p.2) ?_).mono ?_
    · intro p
      simp only [Pi.add_apply,term,basis,rest,List.map_cons,Int.coe_castRingHom]
      ring
    · rw [rowMoment]
      push_cast
      simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      rw [show |(c:ℝ)|=(c.natAbs:ℝ) by simp]
      exact le_of_eq (by ring)

theorem rowEstimate (i j m : ℕ) (l : List ℤ) (w : ℝ) :
    Estimate i j (|w| * (rowMoment i 0 l : ℝ) * (2*(m:ℝ)^2)^j)
      (fun p => w * scalar 0 l p.1 * basis m p.2) := by
  cases l with
  | nil =>
    simp only [scalar,repeatDiff,run,List.map_nil,List.headD_nil,List.tail_nil,rest,
      add_zero,mul_zero,zero_mul,rowMoment,Nat.cast_zero]
    exact Estimate.zero
  | cons c l =>
    have h := (Estimate.basisTerm (i := i) (j := j) (w*c) 0 m).add (rowTail i j m 0 l w)
    apply (h.replace ?_).mono
    · rw [rowMoment]
      push_cast
      rw [abs_mul,show |(c:ℝ)|=(c.natAbs:ℝ) by simp]
      simp only [pow_two,mul_zero]
      rw [← sub_nonneg]
      convert (show 0 ≤ |w| * (c.natAbs:ℝ) * (0:ℝ)^i * (2*(m:ℝ)^2)^j by positivity) using 1
      ring
    · intro p
      simp only [Pi.add_apply,term,scalar,repeatDiff,run,List.map_cons,List.headD_cons,
        List.tail_cons,Int.coe_castRingHom]
      have h0 : basis 0 p.1 = 1 := by simp [basis,Submission.Lib.CliffordAngular.Spectral.cheb]
      rw [h0]
      ring

theorem baselineEstimate (i j k : ℕ) (L : List (List ℤ)) (b : ℕ) :
    Estimate i j ((moment i j k L : ℝ)/2^b)
      (fun p => 2^152 * baseline k L p / 2^b) := by
  induction L generalizing k with
  | nil =>
    simp only [moment,baseline,mul_zero,zero_div,Nat.cast_zero]
    exact Estimate.zero
  | cons l L ih =>
    have h := (rowEstimate i j k l (amplitude k/2^b)).add (ih (k+1))
    apply (h.replace ?_).mono
    · rw [moment]
      push_cast
      rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^b)]
      have ha : |amplitude k| ≤ 2 := by unfold amplitude; split <;> norm_num
      calc
        _ ≤ 2 / (2:ℝ)^b * (rowMoment i 0 l : ℝ) * (2*(k:ℝ)^2)^j +
            (moment i j (k+1) L : ℝ)/2^b := by gcongr
        _ = _ := by ring
    · intro p
      simp only [Pi.add_apply,baseline,rawRow,basis]
      ring

def table (b : ℕ) (L : List (List ℤ)) (p : Pt) := func 0 0 L p.1 p.2 / 2^b

theorem tableEstimate {i j b A : ℕ} {L : List (List ℤ)}
    (h : moment i j 0 L ≤ A * 2^b) : Estimate i j A (table b L) := by
  apply ((baselineEstimate i j 0 L b).replace ?_).mono
  · rw [div_le_iff₀ (by positivity)]
    exact_mod_cast h
  · rintro ⟨s,x⟩
    rw [baseline_zero,table]
    field_simp

end Submission.Obl.Clifford__trialGrowth.Repair
