import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_neutral_data.TenCycleIntervals

-- v4.36 port: noncomputable section
noncomputable section


/-! Exact finite tests for shrinking both critical phases of a neutral ten-cycle. -/

open Complex Set Function
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.localized_attachment_neutral_data
open Submission.Obl.relative_characteristic_wake
namespace ExactIntervals

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def tenParameterCenter : Rectangle := .rat (-5883) 894 5000

lemma tenParameterCenter_mem : tenParameterCenter.Mem cW := by
  convert Rectangle.mem_rat (-5883) 894 (d := 5000) (by decide) using 1 <;>
    norm_num [tenParameterCenter, cW]

def tenIntervalMultiplier (Z : Fin 10 → Rectangle) : Rectangle :=
  ((((((((((Rectangle.int 1024).mul (Z 0)).mul (Z 1).conj).mul (Z 2)).mul
    (Z 3).conj).mul (Z 4)).mul (Z 5).conj).mul (Z 6)).mul (Z 7).conj).mul (Z 8)).mul (Z 9).conj

def tenIntervalSecant (Z : Fin 10 → Rectangle) : Interval :=
  (((((Interval.int 1).mul ((Z 0).add (Z 5)).normSq).mul ((Z 1).add (Z 6)).normSq).mul
    ((Z 2).add (Z 7)).normSq).mul ((Z 3).add (Z 8)).normSq).mul ((Z 4).add (Z 9)).normSq

lemma tenIntervalMultiplier_mem {Z : Fin 10 → Rectangle} {z : Fin 10 → ℂ}
    (hZ : TenStateMem Z z) : (tenIntervalMultiplier Z).Mem (tenComplexProduct z) := by
  simpa only [tenIntervalMultiplier, tenComplexProduct, Int.cast_ofNat] using
    Rectangle.mem_mul (Rectangle.mem_mul (Rectangle.mem_mul (Rectangle.mem_mul
      (Rectangle.mem_mul (Rectangle.mem_mul (Rectangle.mem_mul (Rectangle.mem_mul
        (Rectangle.mem_mul (Rectangle.mem_mul (Rectangle.mem_int 1024) (hZ 0))
          (Rectangle.mem_conj (hZ 1))) (hZ 2)) (Rectangle.mem_conj (hZ 3))) (hZ 4))
            (Rectangle.mem_conj (hZ 5))) (hZ 6)) (Rectangle.mem_conj (hZ 7))) (hZ 8))
              (Rectangle.mem_conj (hZ 9))

lemma tenIntervalSecant_mem {Z : Fin 10 → Rectangle} {z : Fin 10 → ℂ}
    (hZ : TenStateMem Z z) : (tenIntervalSecant Z).Mem (tenSecantProduct z) := by
  simpa only [tenIntervalSecant, tenSecantProduct, Int.cast_one] using
    Interval.mem_mul (Interval.mem_mul (Interval.mem_mul (Interval.mem_mul
      (Interval.mem_mul (Interval.mem_int 1) (Rectangle.mem_normSq (Rectangle.mem_add (hZ 0) (hZ 5))))
        (Rectangle.mem_normSq (Rectangle.mem_add (hZ 1) (hZ 6))))
        (Rectangle.mem_normSq (Rectangle.mem_add (hZ 2) (hZ 7))))
        (Rectangle.mem_normSq (Rectangle.mem_add (hZ 3) (hZ 8))))
        (Rectangle.mem_normSq (Rectangle.mem_add (hZ 4) (hZ 9)))

def TenCovered (a b : ℕ) (z : Fin 10 → ℂ) : Prop :=
  (b : ℝ) * ‖z 0‖ ^ 2 ≤ a ∧ (b : ℝ) * ‖z 5‖ ^ 2 ≤ a

inductive TenTest where
  | minimum
  | parameter
  | fixed
  | initialEmpty (j : Fin 10)
  | refinedEmpty (j : Fin 10)
  | phase
  | multiplier
  | secant
  | cover

scoped instance : DecidableEq TenTest := fun x y => by
  cases x <;> cases y
  all_goals first
    | exact isTrue rfl
    | solve | apply isFalse; intro h; cases h
    | exact decidable_of_iff _ (Iff.of_eq (TenTest.initialEmpty.injEq _ _)).symm
    | exact decidable_of_iff _ (Iff.of_eq (TenTest.refinedEmpty.injEq _ _)).symm

def TenTest.checkState (a b : ℕ) (test : TenTest) (B : CycleBox) (Z : Fin 10 → Rectangle) : Bool :=
  match test with
  | .minimum => 1600 * B.phase.normSq.lo > 9 * scale
  | .parameter => 10000 * (B.parameter.sub tenParameterCenter).normSq.lo > scale
  | .fixed => !((B.parameter.step (tenInitial B 9)).sub B.phase).containsZero
  | .initialEmpty j => (tenInitial B j.val).empty
  | .refinedEmpty j => (Z j).empty
  | .phase => (Z 5).normSq.hi < (Z 0).normSq.lo
  | .multiplier => !((tenIntervalMultiplier (Z)).sub (.int 1)).containsZero
  | .secant => scale < (tenIntervalSecant (Z)).lo ||
      (tenIntervalSecant (Z)).hi < scale
  | .cover => (b : ℤ) * (Z 5).normSq.hi ≤ (a : ℤ) * scale

def TenTest.check (a b : ℕ) (test : TenTest) (B : CycleBox) : Bool :=
  test.checkState a b B (tenRefined B)

lemma TenTest.sound_state {a b : ℕ} {test : TenTest} {B : CycleBox} {c : ℂ} {z : Fin 10 → ℂ}
    {Z : Fin 10 → Rectangle} (hZ : TenStateMem Z z)
    (hcheck : test.checkState a b B Z = true) (hB : B.Mem c (z 0)) (h : TenConstraints c z) :
    TenCovered a b z := by
  cases test with
  | minimum =>
    simp only [checkState, decide_eq_true_eq] at hcheck
    have hn := Rectangle.mem_normSq hB.2
    rw [Interval.mem_iff_scaled] at hn
    have he : (9 : ℝ) * (scale : ℝ) < 1600 * (B.phase.normSq.lo : ℝ) := by exact_mod_cast hcheck
    have hs : ‖z 0‖ ^ 2 ≤ 9 / 1600 := by nlinarith [h.small, norm_nonneg (z 0)]
    have hh := mul_le_mul_of_nonneg_left hs scale_pos.le
    exfalso
    nlinarith
  | parameter =>
    simp only [checkState, decide_eq_true_eq] at hcheck
    have hn := Rectangle.mem_normSq (Rectangle.mem_sub hB.1 tenParameterCenter_mem)
    rw [Interval.mem_iff_scaled] at hn
    have he : (scale : ℝ) < 10000 * ((B.parameter.sub tenParameterCenter).normSq.lo : ℝ) := by
      exact_mod_cast hcheck
    have hs : ‖c - cW‖ ^ 2 ≤ 1 / 10000 := by nlinarith [h.parameter, norm_nonneg (c - cW)]
    have hh := mul_le_mul_of_nonneg_left hs scale_pos.le
    exfalso
    nlinarith
  | fixed =>
    have hi : (tenInitial B 9).Mem (z 9) := tenInitial_mem hB h (by decide : 9 < 10)
    have hm := Rectangle.mem_sub (Rectangle.mem_step hB.1 hi) hB.2
    have he : Tantibar c (z 9) = z 0 := h.step 9
    rw [he, sub_self] at hm
    have hh := Rectangle.containsZero_of_mem hm
    simp only [checkState, hh, Bool.not_true, Bool.false_eq_true] at hcheck
  | initialEmpty j =>
    have he := Rectangle.not_empty_of_mem (tenInitial_mem hB h j.isLt)
    change (tenInitial B j.val).empty = true at hcheck
    simp [he] at hcheck
  | refinedEmpty j =>
    have he := Rectangle.not_empty_of_mem (hZ j)
    change (Z j).empty = true at hcheck
    simp [he] at hcheck
  | phase =>
    simp only [checkState, decide_eq_true_eq] at hcheck
    have hq := Rectangle.mem_normSq (hZ 0)
    have hr := Rectangle.mem_normSq (hZ 5)
    rw [Interval.mem_iff_scaled] at hq hr
    have he : ((Z 5).normSq.hi : ℝ) < ((Z 0).normSq.lo : ℝ) := by
      exact_mod_cast hcheck
    have hs : ‖z 0‖ ^ 2 ≤ ‖z 5‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h.minimum
    have hh := mul_le_mul_of_nonneg_left hs scale_pos.le
    exfalso
    linarith
  | multiplier =>
    have hm := Rectangle.mem_sub (tenIntervalMultiplier_mem (hZ)) (Rectangle.mem_int 1)
    rw [h.multiplier] at hm
    have hm' : ((tenIntervalMultiplier (Z)).sub (.int 1)).Mem 0 := by simpa using hm
    have hh := Rectangle.containsZero_of_mem hm'
    simp only [checkState, hh, Bool.not_true, Bool.false_eq_true] at hcheck
  | secant =>
    have hm := tenIntervalSecant_mem (hZ)
    rw [h.secant, Interval.mem_iff_scaled, mul_one] at hm
    simp only [checkState, Bool.or_eq_true, decide_eq_true_eq] at hcheck
    rcases hcheck with he | he
    · have he' : (scale : ℝ) < ((tenIntervalSecant (Z)).lo : ℝ) := by exact_mod_cast he
      exfalso
      linarith
    · have he' : ((tenIntervalSecant (Z)).hi : ℝ) < (scale : ℝ) := by exact_mod_cast he
      exfalso
      linarith
  | cover =>
    simp only [checkState, decide_eq_true_eq] at hcheck
    have hr := Rectangle.mem_normSq (hZ 5)
    rw [Interval.mem_iff_scaled] at hr
    have he : (b : ℝ) * ((Z 5).normSq.hi : ℝ) ≤ (a : ℝ) * (scale : ℝ) := by
      exact_mod_cast hcheck
    have hbound : (b : ℝ) * ‖z 5‖ ^ 2 ≤ a := by
      have hh := mul_le_mul_of_nonneg_left hr.2 (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
      nlinarith [scale_pos]
    refine ⟨le_trans ?_ hbound, hbound⟩
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h.minimum)
      (Nat.cast_nonneg b)

lemma TenTest.sound {a b : ℕ} {test : TenTest} {B : CycleBox} {c : ℂ} {z : Fin 10 → ℂ}
    (hcheck : test.check a b B = true) (hB : B.Mem c (z 0)) (h : TenConstraints c z) :
    TenCovered a b z :=
  TenTest.sound_state (tenRefined_mem hB h) hcheck hB h

def TenBoxCovered (a b : ℕ) (B : CycleBox) : Prop :=
  ∀ c : ℂ, ∀ z : Fin 10 → ℂ, B.Mem c (z 0) → TenConstraints c z → TenCovered a b z

lemma TenBoxCovered.split {a b : ℕ} {B : CycleBox} (i : Fin 4)
    (hl : TenBoxCovered a b (B.split i false)) (hr : TenBoxCovered a b (B.split i true)) :
    TenBoxCovered a b B := by
  intro c z hB h
  rcases B.mem_split hB i with hB | hB
  · exact hl c z hB h
  · exact hr c z hB h

inductive TenCoverTree where
  | leaf (test : TenTest)
  | split (i : Fin 4) (left right : TenCoverTree)

def TenCoverTree.check (a b : ℕ) (B : CycleBox) : TenCoverTree → Bool
  | .leaf test => test.check a b B
  | .split i left right => left.check a b (B.split i false) && right.check a b (B.split i true)

theorem TenCoverTree.sound {a b : ℕ} {tree : TenCoverTree} {B : CycleBox}
    (h : tree.check a b B = true) : TenBoxCovered a b B := by
  induction tree generalizing B with
  | leaf test => exact fun _ _ hB hd => TenTest.sound h hB hd
  | split i left right hl hr =>
    simp only [TenCoverTree.check, Bool.and_eq_true] at h
    exact TenBoxCovered.split i (hl h.1) (hr h.2)

end ExactIntervals
end Submission.Obl.localized_attachment_neutral_data
