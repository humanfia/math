import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian
import Mathlib.Data.Fin.Tuple.Basic

namespace Geometry.Equichordal

/-- Full projective histories whose terminal phase lies on a specified parametrized curve. -/
def AnchoredProjectiveHistory {B : Type*} (b : ℂ) (φ : B → CP2) (n : ℕ) :=
  {p : B × CartesianProjectiveHistory b n // p.2.val (Fin.last n) = φ p.1}

instance anchoredProjectiveHistoryTopology {B : Type*} [TopologicalSpace B]
    (b : ℂ) (φ : B → CP2) (n : ℕ) :
    TopologicalSpace (AnchoredProjectiveHistory b φ n) :=
  inferInstanceAs (TopologicalSpace
    {p : B × CartesianProjectiveHistory b n | p.2.val (Fin.last n) = φ p.1})

def anchoredHistoryParameter {B : Type*} {b : ℂ} {φ : B → CP2} {n : ℕ}
    (x : AnchoredProjectiveHistory b φ n) : B := x.val.1

def anchoredHistoryPhase {B : Type*} {b : ℂ} {φ : B → CP2} {n : ℕ}
    (x : AnchoredProjectiveHistory b φ n) (i : Fin (n + 1)) : CP2 := x.val.2.val i

def anchoredHistoryZero {B : Type*} {b : ℂ} (φ : B → CP2) (z : B) :
    AnchoredProjectiveHistory b φ 0 :=
  ⟨(z, ⟨fun _ => φ z, fun i => Fin.elim0 i⟩), rfl⟩

/-- Add one predecessor without changing the remaining phases or the parameter. -/
def anchoredHistoryPrepend {B : Type*} {b : ℂ} {φ : B → CP2} {n : ℕ}
    (x : AnchoredProjectiveHistory b φ n) (p : CP2)
    (hp : CartesianProjectiveRelation b p (anchoredHistoryPhase x 0)) :
    AnchoredProjectiveHistory b φ (n + 1) :=
  ⟨(x.val.1, ⟨Fin.cons p x.val.2.val, by
      intro i
      induction i using Fin.cases with
      | zero => exact hp
      | succ i => exact x.val.2.property i⟩), x.property⟩

/-- Remove the first phase, retaining the same terminal parameter. -/
def anchoredHistoryDrop {B : Type*} {b : ℂ} {φ : B → CP2} (n : ℕ)
    (x : AnchoredProjectiveHistory b φ (n + 1)) : AnchoredProjectiveHistory b φ n :=
  ⟨(x.val.1, ⟨fun i => x.val.2.val i.succ, fun i => x.val.2.property i.succ⟩),
    x.property⟩

/-- Append the chosen terminal arrow and apply its map to the terminal parameter. -/
def anchoredHistoryAppend {B : Type*} {b : ℂ} {φ : B → CP2}
    (s : B → B) (h : ∀ z, CartesianProjectiveRelation b (φ z) (φ (s z)))
    (n : ℕ) (x : AnchoredProjectiveHistory b φ n) :
    AnchoredProjectiveHistory b φ (n + 1) :=
  ⟨(s x.val.1, ⟨Fin.snoc x.val.2.val (φ (s x.val.1)), by
      intro i
      induction i using Fin.lastCases with
      | last => simpa [x.property] using h x.val.1
      | cast i => simpa only [← Fin.castSucc_succ, Fin.snoc_castSucc] using x.val.2.property i⟩),
    by simp⟩

/-- The final arrow and terminal parameter of a positive-length anchored history. -/
def anchoredHistoryLastEdge {B : Type*} {b : ℂ} {φ : B → CP2} (n : ℕ)
    (x : AnchoredProjectiveHistory b φ (n + 1)) : AnchoredProjectiveHistory b φ 1 :=
  ⟨(x.val.1, ⟨![x.val.2.val (Fin.last n).castSucc, x.val.2.val (Fin.last (n + 1))], by
      intro i
      fin_cases i
      exact x.val.2.property (Fin.last n)⟩), by simpa using x.property⟩

end Geometry.Equichordal
