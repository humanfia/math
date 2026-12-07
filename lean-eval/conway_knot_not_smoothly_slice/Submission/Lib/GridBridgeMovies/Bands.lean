import Submission.Lib.GridMoveCalculus

namespace Submission.Lib.GridBridgeMovies

open Equiv Function Submission.Lib.GridMoveCalculus Submission.Lib.RectangularDiagrams

/-- A cap level, or a level on one of the strands at an intermediate height. -/
abbrev BandAxis (B C : Type*) (k : ℕ) := B ⊕ (Fin k × C × Bool)

namespace Bands

variable {B C R : Type*} {k : ℕ}

private def takeLabel (base : B ≃ C) (b : Bool) (cut : Fin (k+1)) :
    BandAxis B C k → (Fin (k+1) × C) ⊕ (Fin k × C)
  | .inl a => .inl (cut, base a)
  | .inr (j,c,s) => if s = b then .inl (cut.succAbove j,c) else .inr (j,c)

private def putLabel (base : B ≃ C) (b : Bool) (cut : Fin (k+1)) :
    (Fin (k+1) × C) ⊕ (Fin k × C) → BandAxis B C k
  | .inl (i,c) => ((finSuccEquiv' cut) i).elim (.inl (base.symm c)) (fun j => .inr (j,c,b))
  | .inr (j,c) => .inr (j,c,!b)

def axisEquiv (base : B ≃ C) (b : Bool) (cut : Fin (k+1)) :
    BandAxis B C k ≃ (Fin (k+1) × C) ⊕ (Fin k × C) where
  toFun := takeLabel base b cut
  invFun := putLabel base b cut
  left_inv := by
    rintro (a | ⟨j,c,s⟩)
    · simp [takeLabel,putLabel]
    · by_cases eq : s = b
      · simp [takeLabel,putLabel,eq]
      · have opp : s = !b := by cases s <;> cases b <;> simp_all
        simp [takeLabel,putLabel,opp]
  right_inv := by
    rintro (⟨i,c⟩ | ⟨j,c⟩)
    · induction i using Fin.succAboveCases cut <;> simp [takeLabel,putLabel]
    · simp [takeLabel,putLabel]

variable (D : Incidence C R)

def colAt (j : Fin (k+1)) (m : C × Bool) : BandAxis C C k :=
  ((finSuccEquiv' 0) j).elim (.inl m.1) (fun i => .inr (i,m))

def rowAt (j : Fin (k+1)) (m : C × Bool) : BandAxis R C k :=
  ((finSuccEquiv' (Fin.last k)) j).elim (.inl (D.markRow m.2 m.1)) (fun i => .inr (i,m))

def mark (b : Bool) : BandAxis C C k ≃ BandAxis R C k :=
  (axisEquiv (Equiv.refl C) b 0).trans (axisEquiv (D.markRow b).symm b (Fin.last k)).symm

theorem mark_colAt (j : Fin (k+1)) (m : C × Bool) : mark D m.2 (colAt j m) = rowAt D j m := by
  rcases m with ⟨c,b⟩
  have col : colAt j (c,b) = (axisEquiv (Equiv.refl C) b 0).symm (.inl (j,c)) := rfl
  rw [col,mark,trans_apply,apply_symm_apply]
  rfl

theorem mark_intermediate (j : Fin k) (m : C × Bool) :
    mark D (!m.2) (.inr (j,m)) = .inr (j,m) := by
  rcases m with ⟨c,b⟩
  simp [mark,axisEquiv,takeLabel,putLabel]

@[simp] theorem colAt_zero (m : C × Bool) : colAt (0 : Fin (k+1)) m = .inl m.1 := by
  simp [colAt]

@[simp] theorem colAt_succ (j : Fin k) (m : C × Bool) : colAt j.succ m = .inr (j,m) := by
  unfold colAt
  rw [← Fin.zero_succAbove j, finSuccEquiv'_succAbove]
  rfl

@[simp] theorem rowAt_last (m : C × Bool) : rowAt D (Fin.last k) m = .inl (D.markRow m.2 m.1) := by
  simp [rowAt]

@[simp] theorem rowAt_castSucc (j : Fin k) (m : C × Bool) : rowAt D j.castSucc m = .inr (j,m) := by
  unfold rowAt
  rw [finSuccEquiv'_below j.castSucc_lt_last]
  rfl

private theorem separated (a : BandAxis C C k) : mark D true a ≠ mark D false a := by
  rintro eq
  rcases a with c | ⟨j,c,b⟩
  · have val (s : Bool) : mark D (k := k) s (.inl c) = rowAt D (0 : Fin (k+1)) (c,s) := by
      simpa only [colAt_zero] using mark_colAt D (0 : Fin (k+1)) (c,s)
    rw [val,val] at eq
    cases k with
    | zero =>
      change Sum.inl (D.x c) = Sum.inl (D.o c) at eq
      exact D.separate _ (Sum.inl.inj eq)
    | succ n =>
      have h : (0 : Fin (n+1+1)) = (0 : Fin (n+1)).castSucc := rfl
      rw [h,rowAt_castSucc,rowAt_castSucc] at eq
      exact Bool.noConfusion (congrArg (fun p => p.2.2) (Sum.inr.inj eq))
  · have active : mark D b (.inr (j,c,b)) = rowAt D j.succ (c,b) := by
      simpa only [colAt_succ] using mark_colAt D j.succ (c,b)
    have other := mark_intermediate D j (c,b)
    have diff : rowAt D j.succ (c,b) ≠ .inr (j,c,b) := by
      induction h : j.succ using Fin.lastCases with
      | last => simp
      | cast i =>
        simp only [rowAt_castSucc, ne_eq, Sum.inr.injEq, Prod.mk.injEq, and_true]
        exact fun hij => by have := congrArg Fin.val h; simp [hij] at this
    cases b <;> simp_all

/-- The incidence of the folded picture. Each original corner gives a strand
with one column and one row in each intermediate band. -/
def diagram (k : ℕ) : Incidence (BandAxis C C k) (BandAxis R C k) :=
  ⟨mark D true,mark D false,separated D⟩

theorem diagram_mark (b : Bool) : (diagram D k).markRow b = mark D b := by cases b <;> rfl

end Bands

end Submission.Lib.GridBridgeMovies
