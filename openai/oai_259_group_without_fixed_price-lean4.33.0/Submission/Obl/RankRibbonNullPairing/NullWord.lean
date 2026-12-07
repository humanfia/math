import Mathlib

set_option autoImplicit false

namespace Submission.Obl.RankRibbonNullPairing

variable {A : Type*}

/-- A null word with an explicitly nested cancellation scheme. -/
inductive NullWord : List (A × Bool) → Prop
  | nil : NullWord []
  | pair (a : A × Bool) {u v : List (A × Bool)} :
      NullWord u → NullWord v → NullWord (a :: u ++ (a.1, !a.2) :: v)

/-- Equality to the identity can be witnessed entirely by deletions. -/
theorem mk_eq_one_iff_red_nil {w : List (A × Bool)} :
    FreeGroup.mk w = 1 ↔ FreeGroup.Red w [] := by
  rw [FreeGroup.one_eq_mk, FreeGroup.Red.exact]
  constructor
  · rintro ⟨v, hw, hv⟩
    simpa [FreeGroup.Red.nil_iff.mp hv] using hw
  · intro hw
    exact ⟨[], hw, FreeGroup.Red.refl⟩

/-- The nested scheme evaluates to the identity. -/
theorem NullWord.red {w : List (A × Bool)} (h : NullWord w) : FreeGroup.Red w [] := by
  induction h with
  | nil => exact FreeGroup.Red.refl
  | pair a hu hv ihu ihv =>
    have hu' := FreeGroup.Red.cons_cons (p := a) (FreeGroup.Red.append_append ihu
      (FreeGroup.Red.cons_cons (p := (a.1, !a.2)) ihv))
    exact hu'.trans FreeGroup.Red.Step.cons_not.to_red

/-- Concatenating cancellation schemes keeps them nested. -/
theorem NullWord.append {u v : List (A × Bool)} (hu : NullWord u) (hv : NullWord v) :
    NullWord (u ++ v) := by
  induction hu with
  | nil => simpa using hv
  | pair a hu hw ihu ihw =>
    simpa [List.append_assoc] using NullWord.pair a hu ihw

/-- Inserting an adjacent inverse pair preserves a nested scheme. -/
theorem NullWord.insert_pair {w : List (A × Bool)} (h : NullWord w)
    (p q : List (A × Bool)) (hw : w = p ++ q) (a : A × Bool) :
    NullWord (p ++ a :: (a.1, !a.2) :: q) := by
  induction h generalizing p q with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.nil_eq_append_iff.mp hw
    exact NullWord.pair a NullWord.nil NullWord.nil
  | @pair b u v hu hv ihu ihv =>
    cases p with
    | nil =>
      simp only [List.nil_append] at hw ⊢
      subst q
      exact (NullWord.pair a NullWord.nil NullWord.nil).append (NullWord.pair b hu hv)
    | cons c p =>
      simp only [List.cons_append, List.cons.injEq] at hw
      obtain ⟨rfl, hw⟩ := hw
      rcases List.append_eq_append_iff.mp hw.symm with
        ⟨t, ht, hq⟩ | ⟨t, hp, ht⟩
      · subst u
        subst q
        simpa [List.append_assoc] using NullWord.pair b (ihu p t rfl) hv
      · subst p
        cases t with
        | nil =>
          simp only [List.nil_append] at ht
          subst q
          simpa [List.append_assoc] using NullWord.pair b (ihu u [] (by simp)) hv
        | cons c t =>
          simp only [List.cons_append, List.cons.injEq] at ht
          obtain ⟨rfl, rfl⟩ := ht
          simpa [List.append_assoc] using NullWord.pair b hu (ihv t q rfl)

/-- Every freely null word has a nested cancellation scheme. -/
theorem nullWord_of_red_nil {w : List (A × Bool)} (h : FreeGroup.Red w []) :
    NullWord w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact NullWord.nil
  | head hstep _ ih =>
    obtain @⟨p, q, x, b⟩ := hstep
    exact ih.insert_pair p q rfl (x, b)

/-- Nested cancellation is precisely equality to one in the free group. -/
theorem nullWord_iff_mk_eq_one {w : List (A × Bool)} :
    NullWord w ↔ FreeGroup.mk w = 1 :=
  ⟨fun h => mk_eq_one_iff_red_nil.mpr h.red,
    fun h => nullWord_of_red_nil (mk_eq_one_iff_red_nil.mp h)⟩

end Submission.Obl.RankRibbonNullPairing
