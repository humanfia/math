import Submission.Obl.Clifford__trialGrowth.Repair.Moments

/-! ## Comparing two tables with different dimensions and precisions -/
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialGrowth.Repair
open Series

def remove (C : ℤ) : List ℤ → List ℤ → List ℤ
  | [], q => q.map (fun c => -(C*c))
  | l, [] => l
  | c::l, d::q => (c-C*d)::remove C l q

def removeRows (C : ℤ) : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], Q => Q.map (remove C [])
  | L, [] => L
  | l::L, q::Q => remove C l q :: removeRows C L Q

theorem remove_tail (C : ℤ) (k : ℕ) (l q : List ℤ) (s : ℝ) :
    rest k ((remove C l q).map (Int.castRingHom ℝ)) s =
      rest k (l.map (Int.castRingHom ℝ)) s - C * rest k (q.map (Int.castRingHom ℝ)) s := by
  induction l generalizing k q with
  | nil =>
    induction q generalizing k with
    | nil => simp [remove,rest]
    | cons d q ih =>
      simp only [remove,List.map_cons,List.map_nil,rest,map_neg,map_mul] at ih ⊢
      rw [ih]
      simp only [Int.coe_castRingHom]
      ring
  | cons c l ih =>
    cases q with
    | nil => simp [remove,rest]
    | cons d q =>
      rw [remove,List.map_cons,List.map_cons,List.map_cons,rest,rest,rest,ih]
      simp only [Int.coe_castRingHom,Int.cast_sub,Int.cast_mul]
      ring

theorem remove_eval (C : ℤ) (l q : List ℤ) (s : ℝ) :
    scalar 0 (remove C l q) s = scalar 0 l s - C * scalar 0 q s := by
  have ht : (remove C l q).tail = remove C l.tail q.tail := by
    have nil (t : List ℤ) : remove C t [] = t := by cases t <;> rfl
    cases l <;> cases q <;> simp [remove,nil]
  have hh : (remove C l q).headD 0 = l.headD 0 - C * q.headD 0 := by
    cases l <;> cases q <;> simp [remove]
  have head (t : List ℤ) : (t.map (Int.castRingHom ℝ)).headD 0 = (t.headD 0 : ℝ) := by
    cases t <;> simp
  simp only [scalar,repeatDiff,run,← List.map_tail,ht,remove_tail,head,hh,Int.cast_sub,Int.cast_mul]
  ring

theorem remove_baseline (C : ℤ) (j : ℕ) (L Q : List (List ℤ)) (p : Pt) :
    baseline j (removeRows C L Q) p = baseline j L p - C * baseline j Q p := by
  induction L generalizing j Q with
  | nil =>
    induction Q generalizing j with
    | nil => simp [removeRows,baseline]
    | cons q Q ih =>
      simp only [removeRows,List.map_cons,baseline] at ih ⊢
      rw [ih]
      have hz : scalar 0 [] p.1 = 0 := by simp [scalar,repeatDiff,run,rest]
      simp only [rawRow,remove_eval,hz]
      ring
  | cons l L ih =>
    cases Q with
    | nil => simp [removeRows,baseline]
    | cons q Q =>
      rw [removeRows,baseline,baseline,baseline,ih]
      simp only [rawRow,remove_eval]
      ring

theorem table_difference (b c : ℕ) (L Q : List (List ℤ)) :
    table (b+c) (removeRows (2^c) L Q) = table (b+c) L - table b Q := by
  have eq (d : ℕ) (P : List (List ℤ)) (p : Pt) :
      table d P p = baseline 0 P p * 2^152 / 2^d := by
    rcases p with ⟨s,x⟩
    rw [baseline_zero,table,div_mul_cancel₀ _ (by positivity : (2:ℝ)^152 ≠ 0)]
  funext p
  simp only [Pi.sub_apply,eq,remove_baseline,Int.cast_pow,Int.cast_ofNat,pow_add]
  field_simp

theorem table_difference_bound {b c i j a d : ℕ} {L Q : List (List ℤ)}
    (hd : 0 < d) (h : moment i j 0 (removeRows (2^c) L Q)*d ≤ a*2^(b+c)) :
    Estimate i j ((a:ℝ)/d) (table (b+c) L - table b Q) := by
  rw [← table_difference]
  apply ((baselineEstimate i j 0 (removeRows (2^c) L Q) (b+c)).replace ?_).mono
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast h
  · rintro ⟨s,x⟩
    rw [baseline_zero,table]
    field_simp

end Submission.Obl.Clifford__trialGrowth.Repair
