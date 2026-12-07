-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ResolutionGluing.lean.
import Mathlib

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ResolutionGluing

open scoped Classical

universe u
variable {P L R : Type u} (left : P → L) (right : P → R)

/-- Components of a tangle half are identified across each shared port. -/
inductive Join : L ⊕ R → L ⊕ R → Prop
  | port (p : P) : Join (.inl (left p)) (.inr (right p))

abbrev Glued := Quot (Join left right)

def leftComponent (a : L) : Glued left right := Quot.mk _ (.inl a)
def rightComponent (b : R) : Glued left right := Quot.mk _ (.inr b)

theorem at_port (p : P) : leftComponent left right (left p) = rightComponent left right (right p) :=
  Quot.sound (.port p)

def PortJoin (p q : P) : Prop := left p = left q ∨ right p = right q

abbrev Boundary := Quot (PortJoin left right)

abbrev Closed {C : Type u} (side : P → C) := {a : C // a ∉ Set.range side}

abbrev Blocks := Closed left ⊕ Closed right ⊕ Boundary left right

def external : Boundary left right → Glued left right :=
  Quot.lift (fun p => leftComponent left right (left p)) (by
    intro p q h
    rcases h with h | h
    · exact congrArg (leftComponent left right) h
    · exact (at_port left right p).trans ((congrArg (rightComponent left right) h).trans
        (at_port left right q).symm))

private noncomputable def classifyLeft (a : L) : Blocks left right :=
  if h : a ∈ Set.range left then Sum.inr (.inr (Quot.mk _ h.choose)) else .inl ⟨a,h⟩

private noncomputable def classifyRight (b : R) : Blocks left right :=
  if h : b ∈ Set.range right then Sum.inr (.inr (Quot.mk _ h.choose)) else .inr (.inl ⟨b,h⟩)

private theorem classifyLeft_port (p : P) :
    classifyLeft left right (left p) = .inr (.inr (Quot.mk _ p)) := by
  have h : left p ∈ Set.range left := ⟨p,rfl⟩
  rw [classifyLeft,dite_eq_left h]
  exact congrArg (fun (a : Boundary left right) => Sum.inr (Sum.inr a))
    (Quot.sound (r := PortJoin left right) (Or.inl h.choose_spec))

private theorem classifyRight_port (p : P) :
    classifyRight left right (right p) = .inr (.inr (Quot.mk _ p)) := by
  have h : right p ∈ Set.range right := ⟨p,rfl⟩
  rw [classifyRight,dite_eq_left h]
  exact congrArg (fun (a : Boundary left right) => Sum.inr (Sum.inr a))
    (Quot.sound (r := PortJoin left right) (Or.inr h.choose_spec))

private noncomputable def classify : Glued left right → Blocks left right :=
  Quot.lift (Sum.elim (classifyLeft left right) (classifyRight left right))
    (by rintro _ _ ⟨p⟩; exact (classifyLeft_port left right p).trans (classifyRight_port left right p).symm)

private def realize : Blocks left right → Glued left right :=
  Sum.elim (fun a => leftComponent left right a.val)
    (Sum.elim (fun b => rightComponent left right b.val) (external left right))

/-- The closed circles of either half persist. Every other circle consists of
boundary ports joined alternately by paths in the two halves. -/
noncomputable def circles : Glued left right ≃ Blocks left right where
  toFun := classify left right
  invFun := realize left right
  left_inv a := by
    induction a using Quot.inductionOn with
    | _ t =>
      rcases t with a | b
      · by_cases h : a ∈ Set.range left
        · obtain ⟨p,rfl⟩ := h
          change realize left right (classifyLeft left right (left p)) = _
          rw [classifyLeft_port]
          rfl
        · change realize left right (classifyLeft left right a) = _
          simp only [classifyLeft,dite_eq_right h]; rfl
      · by_cases h : b ∈ Set.range right
        · obtain ⟨p,rfl⟩ := h
          change realize left right (classifyRight left right (right p)) = _
          rw [classifyRight_port]
          exact at_port left right p
        · change realize left right (classifyRight left right b) = _
          simp only [classifyRight,dite_eq_right h]; rfl
  right_inv a := by
    rcases a with a | (b | u)
    · change classifyLeft left right a.val = _
      simp [classifyLeft,a.property]
    · change classifyRight left right b.val = _
      simp [classifyRight,b.property]
    · induction u using Quot.inductionOn with
      | _ p => exact classifyLeft_port left right p

theorem card_circles [Finite L] [Finite R] [Finite P] :
    Nat.card (Glued left right) =
      Nat.card (Closed left) + Nat.card (Closed right) + Nat.card (Boundary left right) := by
  rw [Nat.card_congr (circles left right),Nat.card_sum,Nat.card_sum,Nat.add_assoc]

section Finite

variable [Finite P] [Finite L] [Finite R]

noncomputable local instance {X : Type u} [Finite X] : Fintype X := Fintype.ofFinite X

/-- A product of circle weights factors into the closed left and right circles
and the circles crossing the cut. -/
theorem prod_on_circles {M : Type*} [CommMonoid M] (f : Glued left right → M) :
    (∏ c, f c) =
    (∏ a : Closed left, f (leftComponent left right a.val)) *
      ((∏ b : Closed right, f (rightComponent left right b.val)) *
        ∏ p : Boundary left right, f (external left right p)) := by
  rw [← (circles left right).symm.prod_comp f, Fintype.prod_sum_type,Fintype.prod_sum_type]
  rfl

/-- The same decomposition adds quantum weights and counts marked circles. -/
theorem sum_on_circles {M : Type*} [AddCommMonoid M] (f : Glued left right → M) :
    (∑ c, f c) =
    (∑ a : Closed left, f (leftComponent left right a.val)) +
      ((∑ b : Closed right, f (rightComponent left right b.val)) +
        ∑ p : Boundary left right, f (external left right p)) := by
  rw [← (circles left right).symm.sum_comp f,Fintype.sum_sum_type,Fintype.sum_sum_type]
  rfl

end Finite

/-- Compatible labelings of the two tangle halves are precisely the labelings of
the assembled circles. This applies both to monomial labels and to Lee colors. -/
def compatibleLabels (E : Type*) : (Glued left right → E) ≃
    {f : (L → E) × (R → E) // ∀ p, f.1 (left p) = f.2 (right p)} where
  toFun f := ⟨(f ∘ leftComponent left right, f ∘ rightComponent left right),
    fun p => congrArg f (at_port left right p)⟩
  invFun f := Quot.lift (Sum.elim f.val.1 f.val.2) (by rintro _ _ ⟨p⟩; exact f.property p)
  left_inv f := by
    funext c
    induction c using Quot.inductionOn with
    | _ t => cases t <;> rfl
  right_inv f := by apply Subtype.ext; exact Prod.ext rfl rfl

/-- A cut of the arc set into two overlapping pieces with one resolution
relation on each piece. Their common arcs are the boundary ports. -/
structure Cut (A : Type u) where
  onLeft : A → Prop
  onRight : A → Prop
  cover : ∀ a, onLeft a ∨ onRight a
  leftStep : A → A → Prop
  rightStep : A → A → Prop
  leftEnds : ∀ {a b}, leftStep a b → onLeft a ∧ onLeft b
  rightEnds : ∀ {a b}, rightStep a b → onRight a ∧ onRight b

namespace Cut

variable {A : Type u} (C : Cut A)

abbrev Port := {a : A // C.onLeft a ∧ C.onRight a}

abbrev Left := Quot (fun (a b : Subtype C.onLeft) => C.leftStep a.val b.val)
abbrev Right := Quot (fun (a b : Subtype C.onRight) => C.rightStep a.val b.val)
abbrev Full := Quot (fun (a b : A) => C.leftStep a b ∨ C.rightStep a b)

def leftPort (p : C.Port) : C.Left := Quot.mk _ ⟨p.val,p.property.1⟩
def rightPort (p : C.Port) : C.Right := Quot.mk _ ⟨p.val,p.property.2⟩

private abbrev Seen := Glued C.leftPort C.rightPort

private def seenLeft (p : Subtype C.onLeft) : C.Seen :=
  leftComponent C.leftPort C.rightPort (Quot.mk _ p)

private def seenRight (p : Subtype C.onRight) : C.Seen :=
  rightComponent C.leftPort C.rightPort (Quot.mk _ p)

private noncomputable def see (a : A) : C.Seen :=
  if h : C.onLeft a then C.seenLeft ⟨a,h⟩ else C.seenRight ⟨a,(C.cover a).resolve_left h⟩

private theorem see_left (a : A) (h : C.onLeft a) : C.see a = C.seenLeft ⟨a,h⟩ := by
  simp [see,h]

private theorem see_right (a : A) (h : C.onRight a) : C.see a = C.seenRight ⟨a,h⟩ := by
  by_cases hl : C.onLeft a
  · rw [see_left C a hl]
    exact at_port C.leftPort C.rightPort (⟨a,hl,h⟩ : C.Port)
  · simp [see,hl]

private noncomputable def toSeen : C.Full → C.Seen := Quot.lift C.see <| by
  intro a b h
  rcases h with h | h
  · obtain ⟨ha,hb⟩ := C.leftEnds h
    rw [see_left C a ha,see_left C b hb]
    exact congrArg (leftComponent C.leftPort C.rightPort) (Quot.sound h)
  · obtain ⟨ha,hb⟩ := C.rightEnds h
    rw [see_right C a ha,see_right C b hb]
    exact congrArg (rightComponent C.leftPort C.rightPort) (Quot.sound h)

private def readLeft : C.Left → C.Full :=
  Quot.lift (fun a : Subtype C.onLeft => Quot.mk _ a.val)
    (fun _ _ h => Quot.sound (Or.inl h))

private def readRight : C.Right → C.Full :=
  Quot.lift (fun a : Subtype C.onRight => Quot.mk _ a.val)
    (fun _ _ h => Quot.sound (Or.inr h))

private def fromSeen : C.Seen → C.Full :=
  (compatibleLabels C.leftPort C.rightPort C.Full).symm ⟨(C.readLeft,C.readRight),fun _ => rfl⟩

/-- Recover the original resolution quotient by joining its two partial
resolution quotients at their common arcs. -/
noncomputable def gluedEquiv : C.Full ≃ Glued C.leftPort C.rightPort where
  toFun := C.toSeen
  invFun := C.fromSeen
  left_inv c := by
    induction c using Quot.inductionOn with
    | _ a =>
      rcases C.cover a with h | h
      · change C.fromSeen (C.see a) = _
        rw [see_left C a h]; rfl
      · change C.fromSeen (C.see a) = _
        rw [see_right C a h]; rfl
  right_inv c := by
    induction c using Quot.inductionOn with
    | _ s =>
      rcases s with l | r
      · induction l using Quot.inductionOn with
        | _ a => exact C.see_left a.val a.property
      · induction r using Quot.inductionOn with
        | _ a => exact C.see_right a.val a.property

noncomputable def circleBlocks : C.Full ≃ Blocks C.leftPort C.rightPort :=
  C.gluedEquiv.trans (circles C.leftPort C.rightPort)

end Cut

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ResolutionGluing
