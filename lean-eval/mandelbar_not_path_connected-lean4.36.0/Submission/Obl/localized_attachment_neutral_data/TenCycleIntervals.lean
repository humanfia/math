import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_neutral_data.IntervalDivision
import Submission.Obl.localized_attachment_neutral_data.PeriodFiveCover

-- v4.36 port: noncomputable section
noncomputable section


/-! Sound forward and backward enclosures for a marked tenth-return cycle. -/

open Complex Set Function
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.localized_attachment_neutral_data
open Submission.Obl.relative_characteristic_wake
namespace ExactIntervals

def tenCenterX : Fin 5 → ℤ := ![0, -1176600000, 175818120, -1505150781, 1087853321]
def tenCenterY : Fin 5 → ℤ := ![0, 178800000, 599552160, -32024267, 82397298]
def tenRadius : Fin 5 → ℤ := ![300000000, 79000000, 170000000, 170000000, 470000000]

def tenCenter (j : Fin 5) : Rectangle := .rat (tenCenterX j) (tenCenterY j) 1000000000

def Rectangle.diskBox (x y r d : ℤ) : Rectangle :=
  ⟨⟨(Interval.rat (x - r) d).lo, (Interval.rat (x + r) d).hi⟩,
    ⟨(Interval.rat (y - r) d).lo, (Interval.rat (y + r) d).hi⟩⟩

def tenPhaseBox (j : Fin 5) : Rectangle :=
  .diskBox (tenCenterX j) (tenCenterY j) (tenRadius j) 1000000000

def tenPhase (j : Fin 10) : Fin 5 := ⟨j.val % 5, Nat.mod_lt _ (by decide)⟩
def tenNext (j : Fin 10) : Fin 10 := ⟨(j.val + 1) % 10, Nat.mod_lt _ (by decide)⟩

lemma Rectangle.mem_diskBox {x y r d : ℤ} (hd : 0 < d) {z : ℂ}
    (hz : ‖z - Complex.mk ((x : ℝ) / d) ((y : ℝ) / d)‖ ≤ (r : ℝ) / d) :
    (Rectangle.diskBox x y r d).Mem z := by
  have hr := (Complex.abs_re_le_norm (z - Complex.mk ((x : ℝ) / d) ((y : ℝ) / d))).trans hz
  have hi := (Complex.abs_im_le_norm (z - Complex.mk ((x : ℝ) / d) ((y : ℝ) / d))).trans hz
  simp only [Complex.sub_re, Complex.sub_im] at hr hi
  have hxl := (Interval.mem_rat (x - r) hd).1
  have hxu := (Interval.mem_rat (x + r) hd).2
  have hyl := (Interval.mem_rat (y - r) hd).1
  have hyu := (Interval.mem_rat (y + r) hd).2
  push_cast at hxl hxu hyl hyu
  rw [sub_div] at hxl hyl
  rw [add_div] at hxu hyu
  exact ⟨⟨hxl.trans (by linarith [(abs_le.mp hr).1]),
    (by linarith [(abs_le.mp hr).2] : z.re ≤ (x : ℝ) / d + (r : ℝ) / d) |>.trans hxu⟩,
    ⟨hyl.trans (by linarith [(abs_le.mp hi).1]),
    (by linarith [(abs_le.mp hi).2] : z.im ≤ (y : ℝ) / d + (r : ℝ) / d) |>.trans hyu⟩⟩

def tenComplexProduct (z : Fin 10 → ℂ) : ℂ :=
  1024 * z 0 * conj (z 1) * z 2 * conj (z 3) * z 4 * conj (z 5) *
    z 6 * conj (z 7) * z 8 * conj (z 9)

noncomputable def tenSecantProduct (z : Fin 10 → ℂ) : ℝ :=
  1 * ‖z 0 + z 5‖ ^ 2 * ‖z 1 + z 6‖ ^ 2 * ‖z 2 + z 7‖ ^ 2 *
    ‖z 3 + z 8‖ ^ 2 * ‖z 4 + z 9‖ ^ 2

structure TenConstraints (c : ℂ) (z : Fin 10 → ℂ) : Prop where
  step : ∀ j, Tantibar c (z j) = z (tenNext j)
  parameter : ‖c - cW‖ ≤ 1 / 100
  minimum : ‖z 0‖ ≤ ‖z 5‖
  small : ‖z 0‖ ≤ 3 / 40
  phase : ∀ j, (tenPhaseBox (tenPhase j)).Mem (z j)
  multiplier : tenComplexProduct z = 1
  secant : tenSecantProduct z = 1

def tenInitial (B : CycleBox) : ℕ → Rectangle
  | 0 => B.phase
  | n + 1 => (B.parameter.step (tenInitial B n)).inter
      (tenPhaseBox ⟨(n + 1) % 5, Nat.mod_lt _ (by decide)⟩)

lemma tenInitial_mem {B : CycleBox} {c : ℂ} {z : Fin 10 → ℂ}
    (hB : B.Mem c (z 0)) (h : TenConstraints c z) {n : ℕ} (hn : n < 10) :
    (tenInitial B n).Mem (z ⟨n, hn⟩) := by
  induction n with
  | zero => exact hB.2
  | succ n ih =>
    have hn' : n < 10 := by omega
    have hs := Rectangle.mem_step hB.1 (ih hn')
    rw [h.step] at hs
    have he : tenNext ⟨n, hn'⟩ = ⟨n + 1, hn⟩ := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt hn
    rw [he] at hs
    exact Rectangle.mem_inter hs (h.phase ⟨n + 1, hn⟩)

def tenInitialState (B : CycleBox) : Fin 10 → Rectangle := fun j => tenInitial B j.val

def TenStateMem (Z : Fin 10 → Rectangle) (z : Fin 10 → ℂ) : Prop := ∀ j, (Z j).Mem (z j)

lemma tenInitialState_mem {B : CycleBox} {c : ℂ} {z : Fin 10 → ℂ}
    (hB : B.Mem c (z 0)) (h : TenConstraints c z) : TenStateMem (tenInitialState B) z :=
  fun j => tenInitial_mem hB h j.isLt

def Rectangle.midpoint (Z : Rectangle) : Rectangle :=
  ⟨.point ((Z.re.lo + Z.re.hi) / 2), .point ((Z.im.lo + Z.im.hi) / 2)⟩

lemma Rectangle.midpoint_has_mem (Z : Rectangle) : ∃ a : ℂ, Z.midpoint.Mem a :=
  ⟨Complex.mk (real ((Z.re.lo + Z.re.hi) / 2)) (real ((Z.im.lo + Z.im.hi) / 2)),
    Interval.mem_point _, Interval.mem_point _⟩

def tenPivot (Z : Fin 10 → Rectangle) (j : Fin 10) : Rectangle :=
  if j.val % 5 = 0 then (Z j).midpoint else tenCenter (tenPhase j)

lemma tenPivot_has_mem (Z : Fin 10 → Rectangle) (j : Fin 10) : ∃ a : ℂ, (tenPivot Z j).Mem a := by
  unfold tenPivot
  split_ifs
  · exact Rectangle.midpoint_has_mem _
  · exact ⟨_, Rectangle.mem_rat _ _ (by norm_num : (0 : ℤ) < 1000000000)⟩

def tenBackward (C : Rectangle) (Z : Fin 10 → Rectangle) (j : Fin 10) : Fin 10 → Rectangle :=
  Function.update Z j (C.inverseStep (Z j) (Z (tenNext j)) (tenPivot Z j))

def tenForward (C : Rectangle) (Z : Fin 10 → Rectangle) (j : Fin 10) : Fin 10 → Rectangle :=
  Function.update Z (tenNext j) ((Z (tenNext j)).inter (C.step (Z j)))

lemma tenBackward_mem {C : Rectangle} {Z : Fin 10 → Rectangle} {c : ℂ} {z : Fin 10 → ℂ}
    (hc : C.Mem c) (hZ : TenStateMem Z z) (hstep : ∀ j, Tantibar c (z j) = z (tenNext j))
    (j : Fin 10) : TenStateMem (tenBackward C Z j) z := by
  obtain ⟨a, ha⟩ := tenPivot_has_mem Z j
  intro i
  by_cases he : i = j
  · subst i
    simp only [tenBackward, Function.update_self]
    exact Rectangle.mem_inverseStep hc (hZ _) (hZ _) ha (hstep j)
  · simpa only [tenBackward, Function.update_of_ne he] using hZ i

lemma tenForward_mem {C : Rectangle} {Z : Fin 10 → Rectangle} {c : ℂ} {z : Fin 10 → ℂ}
    (hc : C.Mem c) (hZ : TenStateMem Z z) (hstep : ∀ j, Tantibar c (z j) = z (tenNext j))
    (j : Fin 10) : TenStateMem (tenForward C Z j) z := by
  intro i
  by_cases he : i = tenNext j
  · subst i
    simp only [tenForward, Function.update_self]
    exact Rectangle.mem_inter (hZ _) (hstep j ▸ Rectangle.mem_step hc (hZ j))
  · simpa only [tenForward, Function.update_of_ne he] using hZ i

lemma tenFold_mem (op : (Fin 10 → Rectangle) → Fin 10 → Fin 10 → Rectangle)
    {z : Fin 10 → ℂ} (hop : ∀ Z, TenStateMem Z z → ∀ j, TenStateMem (op Z j) z)
    (l : List (Fin 10)) {Z : Fin 10 → Rectangle} (hZ : TenStateMem Z z) :
    TenStateMem (l.foldl op Z) z := by
  induction l generalizing Z with
  | nil => exact hZ
  | cons i l ih => exact ih (hop Z hZ i)

def tenRefineOnce (C : Rectangle) (Z : Fin 10 → Rectangle) : Fin 10 → Rectangle :=
  (List.finRange 10).foldl (tenForward C)
    ((List.finRange 10).reverse.foldl (tenBackward C) Z)

lemma tenRefineOnce_mem {C : Rectangle} {Z : Fin 10 → Rectangle} {c : ℂ} {z : Fin 10 → ℂ}
    (hc : C.Mem c) (hZ : TenStateMem Z z) (hstep : ∀ j, Tantibar c (z j) = z (tenNext j)) :
    TenStateMem (tenRefineOnce C Z) z := by
  apply tenFold_mem _ (fun _ hz j => tenForward_mem hc hz hstep j)
  exact tenFold_mem _ (fun _ hz j => tenBackward_mem hc hz hstep j) _ hZ

def tenRefined (B : CycleBox) : Fin 10 → Rectangle :=
  tenRefineOnce B.parameter (tenRefineOnce B.parameter (tenInitialState B))

lemma tenRefined_mem {B : CycleBox} {c : ℂ} {z : Fin 10 → ℂ}
    (hB : B.Mem c (z 0)) (h : TenConstraints c z) : TenStateMem (tenRefined B) z :=
  tenRefineOnce_mem hB.1 (tenRefineOnce_mem hB.1 (tenInitialState_mem hB h) h.step) h.step

end ExactIntervals
end Submission.Obl.localized_attachment_neutral_data
