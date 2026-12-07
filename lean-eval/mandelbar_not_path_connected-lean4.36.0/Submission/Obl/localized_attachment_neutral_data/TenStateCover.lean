import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_neutral_data.TenCycleTests

-- v4.36 port: noncomputable section
noncomputable section


/-! Cover certificates which retain the orbit enclosures computed at parent boxes. -/

open Complex Set Function
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.localized_attachment_neutral_data
open Submission.Obl.relative_characteristic_wake
namespace ExactIntervals

def tenRefineInput (B : CycleBox) (Z : Fin 10 → Rectangle) : Fin 10 → Rectangle :=
  Function.update Z 0 ((Z 0).inter B.phase)

lemma tenRefineInput_mem {B : CycleBox} {Z : Fin 10 → Rectangle} {c : ℂ} {z : Fin 10 → ℂ}
    (hB : B.Mem c (z 0)) (hZ : TenStateMem Z z) : TenStateMem (tenRefineInput B Z) z := by
  intro j
  by_cases hj : j = 0
  · subst j
    simp only [tenRefineInput, Function.update_self]
    exact Rectangle.mem_inter (hZ 0) hB.2
  · simpa only [tenRefineInput, Function.update_of_ne hj] using hZ j

abbrev TenRun := Bool × (Fin 10 → Rectangle)

def TenRun.Mem (R : TenRun) (z : Fin 10 → ℂ) : Prop := R.1 = false ∧ TenStateMem R.2 z

def tenRunBackward (C : Rectangle) (R : TenRun) (j : Fin 10) : TenRun :=
  if R.1 then R else
    let W := tenBackward C R.2 j
    ((W j).empty, W)

def tenRunForward (C : Rectangle) (R : TenRun) (j : Fin 10) : TenRun :=
  if R.1 then R else
    let W := tenForward C R.2 j
    ((W (tenNext j)).empty, W)

lemma tenRunBackward_mem {C : Rectangle} {R : TenRun} {c : ℂ} {z : Fin 10 → ℂ}
    (hc : C.Mem c) (hR : R.Mem z) (hs : ∀ j, Tantibar c (z j) = z (tenNext j))
    (j : Fin 10) : (tenRunBackward C R j).Mem z := by
  have hW := tenBackward_mem hc hR.2 hs j
  unfold tenRunBackward
  rw [hR.1]
  exact ⟨Rectangle.not_empty_of_mem (hW j), hW⟩

lemma tenRunForward_mem {C : Rectangle} {R : TenRun} {c : ℂ} {z : Fin 10 → ℂ}
    (hc : C.Mem c) (hR : R.Mem z) (hs : ∀ j, Tantibar c (z j) = z (tenNext j))
    (j : Fin 10) : (tenRunForward C R j).Mem z := by
  have hW := tenForward_mem hc hR.2 hs j
  unfold tenRunForward
  rw [hR.1]
  exact ⟨Rectangle.not_empty_of_mem (hW (tenNext j)), hW⟩

lemma tenRunFold_mem (op : TenRun → Fin 10 → TenRun) {z : Fin 10 → ℂ}
    (hop : ∀ R, R.Mem z → ∀ j, (op R j).Mem z) (l : List (Fin 10))
    {R : TenRun} (hR : R.Mem z) : (l.foldl op R).Mem z := by
  induction l generalizing R with
  | nil => exact hR
  | cons j l ih => exact ih (hop R hR j)

def tenRunOnce (C : Rectangle) (R : TenRun) : TenRun :=
  (List.finRange 10).foldl (tenRunForward C)
    ((List.finRange 10).reverse.foldl (tenRunBackward C) R)

lemma tenRunOnce_mem {C : Rectangle} {R : TenRun} {c : ℂ} {z : Fin 10 → ℂ}
    (hc : C.Mem c) (hR : R.Mem z) (hs : ∀ j, Tantibar c (z j) = z (tenNext j)) :
    (tenRunOnce C R).Mem z :=
  tenRunFold_mem _ (fun _ hr j => tenRunForward_mem hc hr hs j) _
    (tenRunFold_mem _ (fun _ hr j => tenRunBackward_mem hc hr hs j) _ hR)

def tenRefineRun (fwd : Bool) (B : CycleBox) (Z : Fin 10 → Rectangle) : TenRun :=
  let I := tenRefineInput B Z
  let R : TenRun := ((I 0).empty, I)
  tenRunOnce B.parameter (tenRunOnce B.parameter
    (if fwd then (List.finRange 10).foldl (tenRunForward B.parameter) R else R))

def tenRefineState (fwd : Bool) (B : CycleBox) (Z : Fin 10 → Rectangle) : Fin 10 → Rectangle :=
  (tenRefineRun fwd B Z).2

lemma tenRefineState_mem (fwd : Bool) {B : CycleBox} {Z : Fin 10 → Rectangle} {c : ℂ} {z : Fin 10 → ℂ}
    (hB : B.Mem c (z 0)) (hZ : TenStateMem Z z) (h : TenConstraints c z) :
    TenStateMem (tenRefineState fwd B Z) z := by
  have hI := tenRefineInput_mem hB hZ
  let R : TenRun := (((tenRefineInput B Z) 0).empty, tenRefineInput B Z)
  have hR : R.Mem z := ⟨Rectangle.not_empty_of_mem (hI 0), hI⟩
  have hpre : (if fwd then (List.finRange 10).foldl (tenRunForward B.parameter) R else R).Mem z := by
    cases fwd with
    | false => exact hR
    | true => exact tenRunFold_mem _ (fun _ hr j => tenRunForward_mem hB.1 hr h.step j) _ hR
  exact (tenRunOnce_mem hB.1 (tenRunOnce_mem hB.1 hpre h.step) h.step).2

def tenStateAgree (Z W : Fin 10 → Rectangle) : Bool := decide (∀ j, Z j = W j)

lemma tenStateAgree_sound {Z W : Fin 10 → Rectangle} (h : tenStateAgree Z W = true) :
    ∀ j, Z j = W j := of_decide_eq_true h

def TenStateBoxCovered (a b : ℕ) (B : CycleBox) (Z : Fin 10 → Rectangle) : Prop :=
  ∀ c : ℂ, ∀ z : Fin 10 → ℂ, B.Mem c (z 0) → TenConstraints c z → TenStateMem Z z → TenCovered a b z

lemma TenStateBoxCovered.leaf {fwd : Bool} {a b : ℕ} {B : CycleBox}
    {Z : Fin 10 → Rectangle} {test : TenTest}
    (hcheck : test.checkState a b B (tenRefineState fwd B Z) = true) : TenStateBoxCovered a b B Z := by
  intro c z hB h hZ
  exact TenTest.sound_state (tenRefineState_mem fwd hB hZ h) hcheck hB h

lemma TenStateBoxCovered.split {fwd : Bool} {a b : ℕ} {B : CycleBox} {Z : Fin 10 → Rectangle}
    (i : Fin 4) (W : Fin 10 → Rectangle) (hW : tenStateAgree (tenRefineState fwd B Z) W = true)
    (hl : TenStateBoxCovered a b (B.split i false) W)
    (hr : TenStateBoxCovered a b (B.split i true) W) : TenStateBoxCovered a b B Z := by
  intro c z hB h hZ
  have hR := tenRefineState_mem fwd hB hZ h
  have hm : TenStateMem W z := by
    intro j
    rw [← tenStateAgree_sound hW j]
    exact hR j
  rcases B.mem_split hB i with hB | hB
  · exact hl c z hB h hm
  · exact hr c z hB h hm

inductive TenStateTree where
  | leaf (test : TenTest)
  | split (i : Fin 4) (W : Fin 10 → Rectangle) (left right : TenStateTree)

def TenStateTree.check (fwd : Bool) (a b : ℕ) (B : CycleBox) (Z : Fin 10 → Rectangle) : TenStateTree → Bool
  | .leaf test => test.checkState a b B (tenRefineState fwd B Z)
  | .split i W left right => tenStateAgree (tenRefineState fwd B Z) W &&
      left.check fwd a b (B.split i false) W && right.check fwd a b (B.split i true) W

theorem TenStateTree.sound {fwd : Bool} {a b : ℕ} {tree : TenStateTree}
    {B : CycleBox} {Z : Fin 10 → Rectangle}
    (h : tree.check fwd a b B Z = true) : TenStateBoxCovered a b B Z := by
  induction tree generalizing B Z with
  | leaf test => exact TenStateBoxCovered.leaf h
  | split i W left right hl hr =>
    simp only [TenStateTree.check, Bool.and_eq_true] at h
    exact TenStateBoxCovered.split i W h.1.1 (hl h.1.2) (hr h.2)

def tenStartState (j : Fin 10) : Rectangle := tenPhaseBox (tenPhase j)

lemma TenStateBoxCovered.of_start {a b : ℕ} {B : CycleBox}
    (h : TenStateBoxCovered a b B tenStartState) : TenBoxCovered a b B :=
  fun c z hB hc => h c z hB hc hc.phase

def tenStartBox : CycleBox :=
  ⟨.diskBox (-1176600000) 178800000 10000000 1000000000,
    .diskBox 0 0 75000000 1000000000⟩

lemma tenStartBox_mem {c q : ℂ} (hc : ‖c - cW‖ ≤ 1 / 100) (hq : ‖q‖ ≤ 3 / 40) :
    tenStartBox.Mem c q := by
  constructor
  · apply Rectangle.mem_diskBox (by norm_num : (0 : ℤ) < 1000000000)
    convert hc using 1 <;> norm_num [cW]
  · apply Rectangle.mem_diskBox (by norm_num : (0 : ℤ) < 1000000000)
    simpa only [Int.cast_zero, Int.cast_ofNat, zero_div,
      show Complex.mk (0 : ℝ) 0 = (0 : ℂ) from rfl, sub_zero,
      show (75000000 : ℝ) / 1000000000 = 3 / 40 by norm_num] using hq

lemma TenBoxCovered.small_phases {c : ℂ} {z : Fin 10 → ℂ}
    (hcover : TenBoxCovered 1 729 tenStartBox) (h : TenConstraints c z) :
    ‖z 0‖ ≤ 1 / 27 ∧ ‖z 5‖ ≤ 1 / 27 := by
  have hb := hcover c z (tenStartBox_mem h.parameter h.small) h
  dsimp only [TenCovered] at hb
  constructor <;> norm_num at hb ⊢ <;> nlinarith [norm_nonneg (z 0), norm_nonneg (z 5)]

lemma TenBoxCovered.wide_phases {c : ℂ} {z : Fin 10 → ℂ}
    (hcover : TenBoxCovered 9 1600 tenStartBox) (h : TenConstraints c z) :
    ‖z 0‖ ≤ 3 / 40 ∧ ‖z 5‖ ≤ 3 / 40 := by
  have hb := hcover c z (tenStartBox_mem h.parameter h.small) h
  dsimp only [TenCovered] at hb
  constructor <;> norm_num at hb ⊢ <;> nlinarith [norm_nonneg (z 0), norm_nonneg (z 5)]

end ExactIntervals
end Submission.Obl.localized_attachment_neutral_data
