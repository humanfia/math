-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/GeneralDiskWiring.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskWiring

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.GeneralDiskWiring

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.PackedDiskMatching Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSeamColors Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskWiring

open scoped Classical
noncomputable section

section Boundary

variable {X E D : Type*} (p : E → X)

private def liftPoint (x : X) (h : x ∈ Set.range p) : E := h.choose

private theorem lift_spec (x : X) (h : x ∈ Set.range p) : p (liftPoint p x h) = x := h.choose_spec

/-- A representative of the exposed component of a boundary port. This
gives a total interface also for input functions that are not matchings. -/
def componentRep (i : E) : E := liftPoint p (p i) ⟨i,rfl⟩

theorem componentRep_eq (i : E) : p (componentRep p i) = p i :=
  lift_spec p _ _

abbrev Internal := {x : X // x ∉ Set.range p}

variable [Finite X] (φ : E → D)

abbrev ColorFunction := {f : X → D // ∀ i, f (p i) = φ i}

private def extendColors (u : Fin (Nat.card (Internal p)) → D) (x : X) : D :=
  if h : x ∈ Set.range p then φ (liftPoint p x h) else u (Finite.equivFin _ ⟨x,h⟩)

/-- A coloring on the closed components and a compatible boundary coloring
specify a unique coloring of the whole finite component set. -/
def boundaryColors : ColorFunction p φ ≃
    {_u : Fin (Nat.card (Internal p)) → D // Respects (componentRep p) φ} where
  toFun f := ⟨fun i => f.val ((Finite.equivFin (Internal p)).symm i).val,fun i => by
    rw [← f.property (componentRep p i),componentRep_eq p i,f.property]⟩
  invFun u := ⟨extendColors p φ u.val,fun i => by
    rw [extendColors,dite_eq_left (show p i ∈ Set.range p from ⟨i,rfl⟩)]
    exact u.property i⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    by_cases h : x ∈ Set.range p
    · change extendColors p φ _ x = f.val x
      rw [extendColors,dite_eq_left h,← f.property (liftPoint p x h),lift_spec p x h]
    · change extendColors p φ _ x = f.val x
      rw [extendColors,dite_eq_right h]
      simp
  right_inv u := by
    apply Subtype.ext
    funext k
    let c := (Finite.equivFin (Internal p)).symm k
    change extendColors p φ u.val c.val = u.val k
    rw [extendColors,dite_eq_right c.property]
    exact congrArg u.val ((Finite.equivFin _).apply_symm_apply k)

end Boundary

variable (G : Layout) (p : Fin G.before → Fin G.before) (q : Fin 4 → Fin 4)

inductive Attach : Fin (Size G) → Fin (Size G) → Prop
  | wire {i j} : wireAt G i.val = j.val → Attach i j
  | left (k : Fin G.before) : Attach (old G k) (old G (p k))
  | right (k : Fin 4) : Attach (corner G k) (corner G (q k))

abbrev Components := Quot (Attach G p q)

variable (bound : ∀ k : Fin G.after, outputAt G k.val < Size G)

def atBoundary (k : Fin G.after) : Components G p q := Quot.mk _ ⟨outputAt G k.val,bound k⟩

abbrev Compatible {D : Type*} (φ : Fin G.after → D) :=
  {u : Extension G φ // Respects p (leftRead u) ∧ Respects q (rightRead u)}

private def read {D : Type*} {φ : Fin G.after → D} (u : Compatible G p q φ) :
    Components G p q → D :=
  Quot.lift u.val.val (by
    intro i j h
    cases h with
    | wire h => exact u.val.property.1 _ _ h
    | left k => exact (u.property.1 k).symm
    | right k => exact (u.property.2 k).symm)

def descend {D : Type*} (φ : Fin G.after → D) :
    Compatible G p q φ ≃ ColorFunction (atBoundary G p q bound) φ where
  toFun u := ⟨read G p q u,fun k => u.val.property.2 k _ rfl⟩
  invFun f := ⟨⟨fun i => f.val (Quot.mk _ i),fun i j h => congrArg f.val (Quot.sound (.wire h)),
    fun k i h => by
      have e : i = ⟨outputAt G k.val,bound k⟩ := Fin.ext h.symm
      exact e ▸ f.property k⟩,fun k => congrArg f.val (Quot.sound (.left k)).symm,
    fun k => congrArg f.val (Quot.sound (.right k)).symm⟩
  left_inv _ := rfl
  right_inv f := by
    apply Subtype.ext
    funext z
    induction z using Quot.ind with | _ i => rfl

/-- A chart for arbitrary input boundary functions. On recorded matchings
the packed forest chart supplies the specific mate and internal index. -/
def seamChart {D : Type*} (φ : Fin G.after → D) :
    Compatible G p q φ ≃
      {_u : Fin (Nat.card (Internal (atBoundary G p q bound))) → D //
        Respects (componentRep (atBoundary G p q bound)) φ} :=
  (descend G p q bound φ).trans (boundaryColors _ φ)

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.GeneralDiskWiring
