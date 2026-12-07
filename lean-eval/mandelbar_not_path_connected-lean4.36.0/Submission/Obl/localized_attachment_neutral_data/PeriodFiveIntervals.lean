import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_neutral_data.ComplexIntervals
import Submission.Obl.localized_attachment_neutral_data.OddFiveClosure

-- v4.36 port: noncomputable section
noncomputable section


/-! Sound interval tests for the compact neutral period-five locus. -/

open Complex Set Function
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.localized_attachment_neutral_data
open Submission.Obl.relative_characteristic_wake
namespace ExactIntervals

structure CycleConstraints (c q : ℂ) : Prop where
  parameter_norm : ‖c‖ ≤ 2
  minimum_norm : ‖q‖ ≤ 1 / 2
  orbit_norm : ∀ n : ℕ, ‖(Tantibar c)^[n] q‖ ≤ 2
  minimum_phase : ∀ n : ℕ, ‖q‖ ≤ ‖(Tantibar c)^[n] q‖
  fixed : (Tantibar c)^[5] q = q
  multiplier : 1024 * ‖q‖ ^ 2 * ‖(Tantibar c)^[1] q‖ ^ 2 *
    ‖(Tantibar c)^[2] q‖ ^ 2 * ‖(Tantibar c)^[3] q‖ ^ 2 * ‖(Tantibar c)^[4] q‖ ^ 2 = 1
  quotient : evenOrbitQuotient c 5 q = 0
  critical_norm : ∀ n : ℕ, ‖(Tantibar c)^[n] 0‖ ≤ 2
  sector : 1000 * c.im ≤ -1733 * c.re

structure CycleBox where
  parameter : Rectangle
  phase : Rectangle

scoped instance : DecidableEq CycleBox := fun x y => by
  cases x <;> cases y
  exact decidable_of_iff _ (Iff.of_eq (CycleBox.mk.injEq _ _ _ _)).symm

def CycleBox.Mem (B : CycleBox) (c q : ℂ) : Prop := B.parameter.Mem c ∧ B.phase.Mem q

def Rectangle.orbit (C Q : Rectangle) : ℕ → Rectangle
  | 0 => Q
  | n + 1 => (C.step (C.orbit Q n)).clipTwo

lemma Rectangle.mem_orbit {C Q : Rectangle} {c q : ℂ} (hc : C.Mem c) (hq : Q.Mem q)
    (hn : ∀ n : ℕ, ‖(Tantibar c)^[n] q‖ ≤ 2) (n : ℕ) :
    (C.orbit Q n).Mem ((Tantibar c)^[n] q) := by
  induction n with
  | zero => exact hq
  | succ n ih =>
    simpa only [Rectangle.orbit, Function.iterate_succ_apply'] using
      Rectangle.mem_clipTwo (Rectangle.mem_step hc ih) (by simpa only [Function.iterate_succ_apply'] using hn (n + 1))

def CycleBox.orbit (B : CycleBox) (n : ℕ) : Rectangle := B.parameter.orbit B.phase (n % 5)

lemma CycleBox.mem_orbit {B : CycleBox} {c q : ℂ} (hB : B.Mem c q)
    (h : CycleConstraints c q) (n : ℕ) : (B.orbit n).Mem ((Tantibar c)^[n] q) := by
  have hp : IsPeriodicPt (Tantibar c) 5 q := h.fixed
  rw [← hp.iterate_mod_apply n]
  exact Rectangle.mem_orbit hB.1 hB.2 h.orbit_norm _

def CycleBox.multiplier (B : CycleBox) : Interval :=
  ((((Interval.int 1024).mul B.phase.normSq).mul (B.orbit 1).normSq).mul
    (B.orbit 2).normSq |>.mul (B.orbit 3).normSq).mul (B.orbit 4).normSq

lemma CycleBox.mem_multiplier {B : CycleBox} {c q : ℂ} (hB : B.Mem c q)
    (h : CycleConstraints c q) : B.multiplier.Mem 1 := by
  rw [← h.multiplier]
  exact Interval.mem_mul (Interval.mem_mul (Interval.mem_mul (Interval.mem_mul
    (Interval.mem_mul (Interval.mem_int 1024) (Rectangle.mem_normSq hB.2))
      (Rectangle.mem_normSq (B.mem_orbit hB h 1)))
      (Rectangle.mem_normSq (B.mem_orbit hB h 2)))
      (Rectangle.mem_normSq (B.mem_orbit hB h 3)))
      (Rectangle.mem_normSq (B.mem_orbit hB h 4))

def Rectangle.secondDifference (C X Y : Rectangle) : Rectangle :=
  (X.add Y).mul ((X.sq.add Y.sq).add ((Rectangle.int 2).mul C.conj))

lemma Rectangle.mem_secondDifference {C X Y : Rectangle} {c x y : ℂ}
    (hc : C.Mem c) (hx : X.Mem x) (hy : Y.Mem y) :
    (C.secondDifference X Y).Mem (secondDividedDifference c x y) :=
  Rectangle.mem_mul (Rectangle.mem_add hx hy)
    (Rectangle.mem_add (Rectangle.mem_add (Rectangle.mem_sq hx) (Rectangle.mem_sq hy))
      (Rectangle.mem_mul (Rectangle.mem_int 2) (Rectangle.mem_conj hc)))

def CycleBox.quotient (B : CycleBox) : ℕ → Rectangle
  | 0 => .int 0
  | n + 1 => (Rectangle.int 1).add
      ((B.parameter.secondDifference (B.orbit (2 * n)) B.phase).mul (B.quotient n))

lemma CycleBox.mem_quotient {B : CycleBox} {c q : ℂ} (hB : B.Mem c q)
    (h : CycleConstraints c q) (n : ℕ) : (B.quotient n).Mem (evenOrbitQuotient c n q) := by
  induction n with
  | zero => simpa only [CycleBox.quotient, evenOrbitQuotient, Int.cast_zero] using Rectangle.mem_int 0
  | succ n ih =>
    simpa only [CycleBox.quotient, evenOrbitQuotient, Int.cast_one] using
      Rectangle.mem_add (Rectangle.mem_int 1)
        (Rectangle.mem_mul (Rectangle.mem_secondDifference hB.1 (B.mem_orbit hB h _) hB.2) ih)

/-- Rational disk centers. Exact knowledge that they are centers is unnecessary. -/
def targetX : Fin 4 → ℤ
  | 0 => -1985424253
  | 1 => -1860782522
  | 2 => -1625413725
  | 3 => -5883

def targetY : Fin 4 → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 894

def targetDen : Fin 4 → ℤ
  | 0 => 1000000000
  | 1 => 1000000000
  | 2 => 1000000000
  | 3 => 5000

def targetRectangle (i : Fin 4) : Rectangle := .rat (targetX i) (targetY i) (targetDen i)

noncomputable def targetCenter (i : Fin 4) : ℂ :=
  Complex.mk ((targetX i : ℝ) / (targetDen i : ℝ)) ((targetY i : ℝ) / (targetDen i : ℝ))

lemma targetRectangle_mem (i : Fin 4) : (targetRectangle i).Mem (targetCenter i) :=
  Rectangle.mem_rat _ _ (by fin_cases i <;> decide)

def CycleCovered (c q : ℂ) : Prop := ‖q‖ ≤ 3 / 20 ∧ ∃ i : Fin 4, ‖c - targetCenter i‖ ≤ 1 / 100

inductive CycleTest where
  | norm
  | sector
  | critical (n : ℕ)
  | large (n : ℕ)
  | empty (n : ℕ)
  | phase (n : ℕ)
  | fixed
  | multiplier
  | quotient
  | cover (i : Fin 4)

scoped instance : DecidableEq CycleTest := fun x y => by
  cases x <;> cases y
  all_goals first
    | exact isTrue rfl
    | solve | apply isFalse; intro h; cases h
    | exact decidable_of_iff _ (Iff.of_eq (CycleTest.critical.injEq _ _)).symm
    | exact decidable_of_iff _ (Iff.of_eq (CycleTest.large.injEq _ _)).symm
    | exact decidable_of_iff _ (Iff.of_eq (CycleTest.empty.injEq _ _)).symm
    | exact decidable_of_iff _ (Iff.of_eq (CycleTest.phase.injEq _ _)).symm
    | exact decidable_of_iff _ (Iff.of_eq (CycleTest.cover.injEq _ _)).symm

def CycleTest.check (test : CycleTest) (B : CycleBox) : Bool :=
  match test with
  | .norm => B.parameter.normSq.lo > 4 * scale || 4 * B.phase.normSq.lo > scale
  | .sector => 1000 * B.parameter.im.lo > -1733 * B.parameter.re.lo
  | .critical n => (B.parameter.orbit (Rectangle.int 0) n).normSq.lo > 4 * scale
  | .large n => (B.orbit n).normSq.lo > 4 * scale
  | .empty n => (B.orbit n).empty
  | .phase n => (B.orbit n).normSq.hi < B.phase.normSq.lo
  | .fixed => !((B.parameter.step (B.orbit 4)).sub B.phase).containsZero
  | .multiplier => scale < B.multiplier.lo || B.multiplier.hi < scale
  | .quotient => !(B.quotient 5).containsZero
  | .cover i => 10000 * (B.parameter.sub (targetRectangle i)).normSq.hi ≤ scale &&
      400 * B.phase.normSq.hi ≤ 9 * scale

private lemma false_of_large_interval {a : Interval} {x : ℂ}
    (h : a.Mem (‖x‖ ^ 2)) (hn : ‖x‖ ≤ 2) (ha : 4 * scale < a.lo) : False := by
  rw [Interval.mem_iff_scaled] at h
  have haR : (4 : ℝ) * (scale : ℝ) < (a.lo : ℝ) := by exact_mod_cast ha
  have hs : ‖x‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg x]
  have hh := mul_le_mul_of_nonneg_left hs scale_pos.le
  nlinarith

lemma CycleTest.sound {test : CycleTest} {B : CycleBox} {c q : ℂ}
    (hcheck : test.check B = true) (hB : B.Mem c q) (h : CycleConstraints c q) :
    CycleCovered c q := by
  cases test with
  | norm =>
    simp only [check, Bool.or_eq_true, decide_eq_true_eq] at hcheck
    rcases hcheck with hc | hq
    · exact (false_of_large_interval (Rectangle.mem_normSq hB.1) h.parameter_norm hc).elim
    · have hn := Rectangle.mem_normSq hB.2
      rw [Interval.mem_iff_scaled] at hn
      have he : (scale : ℝ) < 4 * (B.phase.normSq.lo : ℝ) := by exact_mod_cast hq
      have hs : ‖q‖ ^ 2 ≤ 1 / 4 := by nlinarith [h.minimum_norm, norm_nonneg q]
      have hh := mul_le_mul_of_nonneg_left hs scale_pos.le
      exfalso
      nlinarith
  | sector =>
    simp only [check, decide_eq_true_eq] at hcheck
    have hr := (Interval.mem_iff_scaled B.parameter.re c.re).mp hB.1.1
    have hi := (Interval.mem_iff_scaled B.parameter.im c.im).mp hB.1.2
    have he : -(1733 : ℝ) * (B.parameter.re.lo : ℝ) <
        1000 * (B.parameter.im.lo : ℝ) := by exact_mod_cast hcheck
    have hh := mul_le_mul_of_nonneg_left h.sector scale_pos.le
    exfalso
    nlinarith
  | critical n =>
    simp only [check, decide_eq_true_eq] at hcheck
    have hh := Rectangle.mem_orbit hB.1 (by simpa only [Int.cast_zero] using Rectangle.mem_int 0) h.critical_norm n
    exact (false_of_large_interval (Rectangle.mem_normSq hh) (h.critical_norm n) hcheck).elim
  | large n =>
    simp only [check, decide_eq_true_eq] at hcheck
    exact (false_of_large_interval (Rectangle.mem_normSq (B.mem_orbit hB h n))
      (h.orbit_norm n) hcheck).elim
  | empty n =>
    have he := Rectangle.not_empty_of_mem (B.mem_orbit hB h n)
    change (B.orbit n).empty = true at hcheck
    simp [he] at hcheck
  | phase n =>
    simp only [check, decide_eq_true_eq] at hcheck
    have hq := Rectangle.mem_normSq hB.2
    have hn := Rectangle.mem_normSq (B.mem_orbit hB h n)
    rw [Interval.mem_iff_scaled] at hq hn
    have he : ((B.orbit n).normSq.hi : ℝ) < (B.phase.normSq.lo : ℝ) := by exact_mod_cast hcheck
    have hs : ‖q‖ ^ 2 ≤ ‖(Tantibar c)^[n] q‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (h.minimum_phase n)
    have hh := mul_le_mul_of_nonneg_left hs scale_pos.le
    exfalso
    linarith
  | fixed =>
    have hm := Rectangle.mem_sub (Rectangle.mem_step hB.1 (B.mem_orbit hB h 4)) hB.2
    have he : Tantibar c ((Tantibar c)^[4] q) = q := h.fixed
    rw [he, sub_self] at hm
    have hh := Rectangle.containsZero_of_mem hm
    simp only [check, hh, Bool.not_true, Bool.false_eq_true] at hcheck
  | multiplier =>
    have hm := B.mem_multiplier hB h
    rw [Interval.mem_iff_scaled, mul_one] at hm
    simp only [check, Bool.or_eq_true, decide_eq_true_eq] at hcheck
    rcases hcheck with hcheck | hcheck
    · have he : (scale : ℝ) < (B.multiplier.lo : ℝ) := by exact_mod_cast hcheck
      exfalso
      linarith
    · have he : (B.multiplier.hi : ℝ) < (scale : ℝ) := by exact_mod_cast hcheck
      exfalso
      linarith
  | quotient =>
    have hm := B.mem_quotient hB h 5
    rw [h.quotient] at hm
    have hh := Rectangle.containsZero_of_mem hm
    simp only [check, hh, Bool.not_true, Bool.false_eq_true] at hcheck
  | cover i =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    have hq := Rectangle.mem_normSq hB.2
    have hc := Rectangle.mem_normSq (Rectangle.mem_sub hB.1 (targetRectangle_mem i))
    rw [Interval.mem_iff_scaled] at hq hc
    have he₁ : (10000 : ℝ) * ((B.parameter.sub (targetRectangle i)).normSq.hi : ℝ) ≤ scale := by
      exact_mod_cast hcheck.1
    have he₂ : (400 : ℝ) * (B.phase.normSq.hi : ℝ) ≤ 9 * (scale : ℝ) := by
      exact_mod_cast hcheck.2
    constructor
    · have hs : ‖q‖ ^ 2 ≤ 9 / 400 := by nlinarith [scale_pos]
      nlinarith [norm_nonneg q]
    · refine ⟨i, ?_⟩
      have hs : ‖c - targetCenter i‖ ^ 2 ≤ 1 / 10000 := by nlinarith [scale_pos]
      nlinarith [norm_nonneg (c - targetCenter i)]

end ExactIntervals
end Submission.Obl.localized_attachment_neutral_data
