-- Adapted from: here:o060
import Mathlib

/-! # Collapsing the exit of an index pair

The quotient has a base point even for an empty exit. A continuous family on
a closed set of surviving orbits descends if its frontier maps into the exit.
-/

noncomputable section

namespace Submission.Lib.IsolatedRampIndex.ExitQuotient

open Set Topology
open scoped Classical

variable {X Y P Z : Type*}

inductive Rel (exit : Set X) : X ⊕ Unit → X ⊕ Unit → Prop
  | collapse (x : X) (hx : x ∈ exit) : Rel exit (.inl x) (.inr ())

abbrev Space (exit : Set X) := Quot (Rel exit)

def point (exit : Set X) : Space exit := Quot.mk _ (.inr ())
def includePoint (exit : Set X) (x : X) : Space exit := Quot.mk _ (.inl x)

theorem include_of_exit {exit : Set X} {x : X} (hx : x ∈ exit) :
    includePoint exit x = point exit := Quot.sound (.collapse x hx)

/-- Universal property with a distinguished image of the exit. -/
def lift (exit : Set X) (b : Z) (f : X → Z) (h : ∀ x ∈ exit, f x = b) : Space exit → Z :=
  Quot.lift (Sum.elim f (fun _ => b)) (by rintro _ _ ⟨x,hx⟩; exact h x hx)

theorem lift_point (exit : Set X) (b : Z) (f : X → Z) (h : ∀ x ∈ exit, f x = b) :
    lift exit b f h (point exit) = b := rfl

theorem lift_include (exit : Set X) (b : Z) (f : X → Z) (h : ∀ x ∈ exit, f x = b) (x : X) :
    lift exit b f h (includePoint exit x) = f x := rfl

/-- Read the original state at any point away from the collapsed exit. -/
def state (exit : Set X) : Space exit → Option X := by
  classical
  exact lift exit none (fun x => if x ∈ exit then none else some x) (by simp_all)

@[simp] theorem state_point (exit : Set X) : state exit (point exit) = none := rfl

theorem state_include (exit : Set X) (x : X) :
    state exit (includePoint exit x) = if x ∈ exit then none else some x := by
  classical rfl

theorem include_eq_point_iff {exit : Set X} {x : X} :
    includePoint exit x = point exit ↔ x ∈ exit := by
  classical
  refine ⟨fun h => ?_, include_of_exit⟩
  by_contra hx
  simpa [state_include, hx] using congrArg (state exit) h

theorem exists_representative {exit : Set X} {v : Space exit} (h : v ≠ point exit) :
    ∃ x ∉ exit, v = includePoint exit x := by
  induction v using Quot.ind with
  | _ q =>
    rcases q with x | ⟨⟩
    · exact ⟨x, fun hx => h (include_of_exit hx), rfl⟩
    · exact (h rfl).elim

variable [TopologicalSpace X] [TopologicalSpace Z]

theorem continuous_include (exit : Set X) : Continuous (includePoint exit) :=
  continuous_quot_mk.comp continuous_inl

theorem continuous_lift (exit : Set X) (b : Z) {f : X → Z} (hf : Continuous f)
    (h : ∀ x ∈ exit, f x = b) : Continuous (lift exit b f h) :=
  isQuotientMap_quot_mk.continuous_iff.mpr (hf.sumElim continuous_const)

variable [TopologicalSpace P] [LocallyCompactSpace P]

/-- Descend a parameterized family while keeping all exit states at the base point. -/
def family (exit : Set X) (b : Z) (f : C(P × X, Z)) (h : ∀ p x, x ∈ exit → f (p,x) = b) :
    C(P × Space exit, Z) := by
  let F : C(X, C(P,Z)) := (f.comp ⟨Prod.swap, continuous_swap⟩).curry
  have he : ∀ x ∈ exit, F x = ContinuousMap.const P b := by
    intro x hx
    ext p
    exact h p x hx
  let G : C(Space exit, C(P,Z)) :=
    ⟨lift exit (ContinuousMap.const P b) F he, continuous_lift _ _ F.continuous he⟩
  exact G.uncurry.comp ⟨Prod.swap, continuous_swap⟩

theorem family_point (exit : Set X) (b : Z) (f : C(P × X, Z))
    (h : ∀ p x, x ∈ exit → f (p,x) = b) (p : P) :
    family exit b f h (p, point exit) = b := rfl

theorem family_include (exit : Set X) (b : Z) (f : C(P × X, Z))
    (h : ∀ p x, x ∈ exit → f (p,x) = b) (p : P) (x : X) :
    family exit b f h (p, includePoint exit x) = f (p,x) := rfl

variable [TopologicalSpace Y]

/-- A time map on a closed survivor set, extended over its complement by
the exit point. At the frontier its image already represents the exit. -/
def stopped {D : Set X} (closed : IsClosed D) (exit : Set Y) (f : C(D,Y))
    (border : ∀ x : D, x.val ∉ interior D → f x ∈ exit) : C(X, Space exit) := by
  classical
  let F (x : X) := if hx : x ∈ D then includePoint exit (f ⟨x,hx⟩) else point exit
  refine ⟨F, ?_⟩
  have hc : ContinuousOn F D := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((continuous_include _).comp f.continuous).congr (fun x => by simp [F, x.property])
  have he : ContinuousOn F (interior D)ᶜ := by
    apply (continuousOn_const (c := point exit)).congr
    intro x hx
    by_cases h : x ∈ D
    · simpa [F, h] using include_of_exit (border ⟨x,h⟩ hx)
    · simp [F, h]
  have cover : D ∪ (interior D)ᶜ = univ :=
    eq_univ_of_forall fun x => or_iff_not_imp_right.mpr (fun h => interior_subset (not_not.mp h))
  exact continuousOn_univ.mp (cover ▸ hc.union_of_isClosed he closed isOpen_interior.isClosed_compl)

theorem stopped_mem {D : Set X} (closed : IsClosed D) (exit : Set Y) (f : C(D,Y))
    (border : ∀ x : D, x.val ∉ interior D → f x ∈ exit) {x : X} (hx : x ∈ D) :
    stopped closed exit f border x = includePoint exit (f ⟨x,hx⟩) := by simp [stopped,hx]

theorem stopped_out {D : Set X} (closed : IsClosed D) (exit : Set Y) (f : C(D,Y))
    (border : ∀ x : D, x.val ∉ interior D → f x ∈ exit) {x : X} (hx : x ∉ D) :
    stopped closed exit f border x = point exit := by simp [stopped,hx]

end Submission.Lib.IsolatedRampIndex.ExitQuotient
