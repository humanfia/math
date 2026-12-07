import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_neutral_data.PeriodFiveIntervals

-- v4.36 port: noncomputable section
noncomputable section


/-! Binary certificates covering the compact cycle search domain. -/

open Complex Set

namespace Submission.Obl.localized_attachment_neutral_data
open Submission.Obl.relative_characteristic_wake
namespace ExactIntervals

def CycleBox.coordinate (B : CycleBox) : Fin 4 → Interval
  | 0 => B.parameter.re
  | 1 => B.parameter.im
  | 2 => B.phase.re
  | 3 => B.phase.im

def CycleBox.replace (B : CycleBox) (i : Fin 4) (a : Interval) : CycleBox :=
  match i with
  | 0 => ⟨⟨a, B.parameter.im⟩, B.phase⟩
  | 1 => ⟨⟨B.parameter.re, a⟩, B.phase⟩
  | 2 => ⟨B.parameter, ⟨a, B.phase.im⟩⟩
  | 3 => ⟨B.parameter, ⟨B.phase.re, a⟩⟩

def CycleBox.split (B : CycleBox) (i : Fin 4) (upper : Bool) : CycleBox :=
  let a := B.coordinate i
  let m := (a.lo + a.hi) / 2
  B.replace i (if upper then ⟨m, a.hi⟩ else ⟨a.lo, m⟩)

lemma CycleBox.mem_split {B : CycleBox} {c q : ℂ} (hB : B.Mem c q) (i : Fin 4) :
    (B.split i false).Mem c q ∨ (B.split i true).Mem c q := by
  fin_cases i
  · rcases Interval.mem_left_or_right hB.1.1 ((B.parameter.re.lo + B.parameter.re.hi) / 2) with hl | hr
    · exact Or.inl ⟨⟨hl, hB.1.2⟩, hB.2⟩
    · exact Or.inr ⟨⟨hr, hB.1.2⟩, hB.2⟩
  · rcases Interval.mem_left_or_right hB.1.2 ((B.parameter.im.lo + B.parameter.im.hi) / 2) with hl | hr
    · exact Or.inl ⟨⟨hB.1.1, hl⟩, hB.2⟩
    · exact Or.inr ⟨⟨hB.1.1, hr⟩, hB.2⟩
  · rcases Interval.mem_left_or_right hB.2.1 ((B.phase.re.lo + B.phase.re.hi) / 2) with hl | hr
    · exact Or.inl ⟨hB.1, ⟨hl, hB.2.2⟩⟩
    · exact Or.inr ⟨hB.1, ⟨hr, hB.2.2⟩⟩
  · rcases Interval.mem_left_or_right hB.2.2 ((B.phase.im.lo + B.phase.im.hi) / 2) with hl | hr
    · exact Or.inl ⟨hB.1, ⟨hB.2.1, hl⟩⟩
    · exact Or.inr ⟨hB.1, ⟨hB.2.1, hr⟩⟩

def BoxCovered (B : CycleBox) : Prop := ∀ c q : ℂ, B.Mem c q → CycleConstraints c q → CycleCovered c q

lemma BoxCovered.split {B : CycleBox} (i : Fin 4)
    (hl : BoxCovered (B.split i false)) (hr : BoxCovered (B.split i true)) : BoxCovered B := by
  intro c q hB h
  rcases B.mem_split hB i with hB | hB
  · exact hl c q hB h
  · exact hr c q hB h

inductive CoverTree where
  | leaf (test : CycleTest)
  | split (i : Fin 4) (left right : CoverTree)

def CoverTree.check (B : CycleBox) : CoverTree → Bool
  | .leaf test => test.check B
  | .split i left right => left.check (B.split i false) && right.check (B.split i true)

theorem CoverTree.sound {tree : CoverTree} {B : CycleBox} (h : tree.check B = true) : BoxCovered B := by
  induction tree generalizing B with
  | leaf test => exact fun _ _ hB hd => CycleTest.sound h hB hd
  | split i left right hl hr =>
    simp only [CoverTree.check, Bool.and_eq_true] at h
    exact BoxCovered.split i (hl h.1) (hr h.2)

/-- Parameter sector and the disk containing the least-modulus cycle phase. -/
def initialBox : CycleBox :=
  ⟨⟨⟨-2 * scale, 0⟩, ⟨0, 2 * scale⟩⟩,
    ⟨⟨-scale / 2, scale / 2⟩, ⟨-scale / 2, scale / 2⟩⟩⟩

lemma initialBox_mem {c q : ℂ} (hc : ‖c‖ ≤ 2) (hq : ‖q‖ ≤ 1 / 2)
    (hre : c.re ≤ 0) (him : 0 ≤ c.im) : initialBox.Mem c q := by
  have hcr := Complex.abs_re_le_norm c |>.trans hc
  have hci := Complex.abs_im_le_norm c |>.trans hc
  have hqr := Complex.abs_re_le_norm q |>.trans hq
  have hqi := Complex.abs_im_le_norm q |>.trans hq
  dsimp only [CycleBox.Mem, Rectangle.Mem, Interval.Mem, initialBox, real, scale]
  norm_num
  exact ⟨⟨⟨(abs_le.mp hcr).1, hre⟩, ⟨him, (abs_le.mp hci).2⟩⟩,
    ⟨abs_le.mp hqr, abs_le.mp hqi⟩⟩

end ExactIntervals
end Submission.Obl.localized_attachment_neutral_data
