import Submission.ExteriorWord

namespace Submission.TerminalFaceCheck

open Submission.ExteriorWord

abbrev Corner := Fin 4
abbrev Direction := Fin 4
abbrev FaceTerminal := Corner × Direction

instance : LinearOrder FaceTerminal :=
  LinearOrder.lift'
    (fun x : FaceTerminal => x.1.val * 4 + x.2.val)
    (by
      intro x y h
      rcases x with ⟨x₁, x₂⟩
      rcases y with ⟨y₁, y₂⟩
      change x₁.val * 4 + x₂.val = y₁.val * 4 + y₂.val at h
      have h₁ : x₁.val = y₁.val := by omega
      have h₂ : x₂.val = y₂.val := by omega
      exact Prod.ext (Fin.ext h₁) (Fin.ext h₂))

def faceBond : Fin 4 → FaceTerminal × FaceTerminal
  | ⟨0, _⟩ => ((0, 0), (1, 2))
  | ⟨1, _⟩ => ((1, 1), (3, 3))
  | ⟨2, _⟩ => ((2, 0), (3, 2))
  | ⟨3, _⟩ => ((0, 1), (2, 3))

def isFaceTerminal (x : FaceTerminal) : Bool :=
  (x == (faceBond 0).1) || (x == (faceBond 0).2) ||
    (x == (faceBond 1).1) || (x == (faceBond 1).2) ||
    (x == (faceBond 2).1) || (x == (faceBond 2).2) ||
    (x == (faceBond 3).1) || (x == (faceBond 3).2)

def faceConsistent (s : FaceTerminal → Bool) : Prop :=
  ∀ e : Fin 4, s (faceBond e).1 = s (faceBond e).2

def evenAtCorners (s : FaceTerminal → Bool) : Prop :=
  ∀ c : Corner, Even ((Finset.univ.filter fun d => s (c, d)).card)

def toggleFace (s : FaceTerminal → Bool) : FaceTerminal → Bool :=
  fun x => if isFaceTerminal x then !s x else s x

def localWord (s : FaceTerminal → Bool) (c : Corner) :
    List FaceTerminal :=
  match s (c, 0), s (c, 1), s (c, 2), s (c, 3) with
  | false, false, false, false =>
      [(c, 0), (c, 1), (c, 2), (c, 3)]
  | true, true, false, false => [(c, 2), (c, 3)]
  | true, false, true, false => [(c, 1), (c, 3)]
  | true, false, false, true => [(c, 1), (c, 2)]
  | false, true, true, false => [(c, 0), (c, 3)]
  | false, true, false, true => [(c, 0), (c, 2)]
  | false, false, true, true => [(c, 0), (c, 1)]
  | true, true, true, true => []
  | _, _, _, _ => []

def localWords (s : FaceTerminal → Bool) : List FaceTerminal :=
  (List.ofFn fun c : Corner => localWord s c).flatten

def selectedFaceWords (s : FaceTerminal → Bool) : List FaceTerminal :=
  (List.ofFn fun e : Fin 4 =>
    if s (faceBond e).1 then
      [(faceBond e).1, (faceBond e).2]
    else []).flatten

def faceMatchingWord (s : FaceTerminal → Bool) : List FaceTerminal :=
  localWords s ++ selectedFaceWords s

attribute [local instance] Fintype.decidableForallFintype

instance instDecidableFaceConsistent (s : FaceTerminal → Bool) :
    Decidable (faceConsistent s) := by
  unfold faceConsistent
  infer_instance

instance instDecidableEvenAtCorners (s : FaceTerminal → Bool) :
    Decidable (evenAtCorners s) := by
  unfold evenAtCorners
  infer_instance

private theorem even_fin_four_eq_one :
    ∀ f : Fin 4 → Bool,
      Even ((Finset.univ.filter fun d => f d).card) →
        f 1 = Bool.xor3 (f 0) (f 2) (f 3) := by
  decide

private theorem even_fin_four_eq_two :
    ∀ f : Fin 4 → Bool,
      Even ((Finset.univ.filter fun d => f d).card) →
        f 2 = Bool.xor3 (f 0) (f 1) (f 3) := by
  decide

private theorem even_fin_four_eq_three :
    ∀ f : Fin 4 → Bool,
      Even ((Finset.univ.filter fun d => f d).card) →
        f 3 = Bool.xor3 (f 0) (f 1) (f 2) := by
  decide

/-- The eight independent bits of a face-consistent even incidence pattern:
four boundary-bond bits and one internal bit at each corner. -/
def faceParameters (s : FaceTerminal → Bool) : Fin 8 → Bool
  | ⟨0, _⟩ => s (0, 0)
  | ⟨1, _⟩ => s (1, 1)
  | ⟨2, _⟩ => s (2, 0)
  | ⟨3, _⟩ => s (0, 1)
  | ⟨4, _⟩ => s (0, 2)
  | ⟨5, _⟩ => s (1, 0)
  | ⟨6, _⟩ => s (2, 1)
  | ⟨7, _⟩ => s (3, 0)

/-- Reconstruct a face-consistent even incidence pattern from its eight
independent bits. -/
def canonicalFaceState (v : Fin 8 → Bool) : FaceTerminal → Bool
  | (⟨0, _⟩, ⟨0, _⟩) => v 0
  | (⟨0, _⟩, ⟨1, _⟩) => v 3
  | (⟨0, _⟩, ⟨2, _⟩) => v 4
  | (⟨0, _⟩, ⟨3, _⟩) => Bool.xor3 (v 0) (v 3) (v 4)
  | (⟨1, _⟩, ⟨0, _⟩) => v 5
  | (⟨1, _⟩, ⟨1, _⟩) => v 1
  | (⟨1, _⟩, ⟨2, _⟩) => v 0
  | (⟨1, _⟩, ⟨3, _⟩) => Bool.xor3 (v 5) (v 1) (v 0)
  | (⟨2, _⟩, ⟨0, _⟩) => v 2
  | (⟨2, _⟩, ⟨1, _⟩) => v 6
  | (⟨2, _⟩, ⟨2, _⟩) => Bool.xor3 (v 2) (v 6) (v 3)
  | (⟨2, _⟩, ⟨3, _⟩) => v 3
  | (⟨3, _⟩, ⟨0, _⟩) => v 7
  | (⟨3, _⟩, ⟨1, _⟩) => Bool.xor3 (v 7) (v 2) (v 1)
  | (⟨3, _⟩, ⟨2, _⟩) => v 2
  | (⟨3, _⟩, ⟨3, _⟩) => v 1

theorem faceState_eq_canonical
    (s : FaceTerminal → Bool)
    (hconsistent : faceConsistent s)
    (heven : evenAtCorners s) :
    s = canonicalFaceState (faceParameters s) := by
  funext x
  rcases x with ⟨c, d⟩
  fin_cases c <;> fin_cases d
  · rfl
  · rfl
  · rfl
  · simpa [canonicalFaceState, faceParameters] using
      even_fin_four_eq_three (fun e => s (0, e)) (heven 0)
  · rfl
  · rfl
  · simpa [canonicalFaceState, faceParameters, faceBond] using
      (hconsistent 0).symm
  · have hbond : s (1, 2) = s (0, 0) := by
      simpa [faceBond] using (hconsistent 0).symm
    have hparity :=
      even_fin_four_eq_three (fun e => s (1, e)) (heven 1)
    rw [hbond] at hparity
    simpa [canonicalFaceState, faceParameters] using hparity
  · rfl
  · rfl
  · have hbond : s (2, 3) = s (0, 1) := by
      simpa [faceBond] using (hconsistent 3).symm
    have hparity :=
      even_fin_four_eq_two (fun e => s (2, e)) (heven 2)
    rw [hbond] at hparity
    simpa [canonicalFaceState, faceParameters] using hparity
  · simpa [canonicalFaceState, faceParameters, faceBond] using
      (hconsistent 3).symm
  · rfl
  · have hbondTwo : s (3, 2) = s (2, 0) := by
      simpa [faceBond] using (hconsistent 2).symm
    have hbondThree : s (3, 3) = s (1, 1) := by
      simpa [faceBond] using (hconsistent 1).symm
    have hparity :=
      even_fin_four_eq_one (fun e => s (3, e)) (heven 3)
    rw [hbondTwo, hbondThree] at hparity
    simpa [canonicalFaceState, faceParameters] using hparity
  · simpa [canonicalFaceState, faceParameters, faceBond] using
      (hconsistent 2).symm
  · simpa [canonicalFaceState, faceParameters, faceBond] using
      (hconsistent 1).symm

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem signedSort_faceMatchingWord_canonical :
    ∀ v : Fin 8 → Bool,
      signedSort (faceMatchingWord (canonicalFaceState v)) =
        signedSort
          (faceMatchingWord (toggleFace (canonicalFaceState v))) := by
  decide

/-- Toggling one plaquette preserves the exterior sign of its local matching.
Face consistency and corner parity reduce the kernel-checked truth table from
sixteen incidence bits to eight independent bits. -/
theorem signedSort_faceMatchingWord_toggle :
    ∀ s : FaceTerminal → Bool,
      faceConsistent s →
      evenAtCorners s →
      signedSort (faceMatchingWord s) =
        signedSort (faceMatchingWord (toggleFace s)) := by
  intro s hconsistent heven
  rw [faceState_eq_canonical s hconsistent heven]
  exact signedSort_faceMatchingWord_canonical (faceParameters s)

theorem wedgeWord_faceMatchingWord_toggle
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : FaceTerminal → V)
    (s : FaceTerminal → Bool)
    (hconsistent : faceConsistent s)
    (heven : evenAtCorners s) :
    wedgeWord f (faceMatchingWord s) =
      wedgeWord f (faceMatchingWord (toggleFace s)) :=
  wedgeWord_eq_of_signedSort_eq f
    (signedSort_faceMatchingWord_toggle s hconsistent heven)

end Submission.TerminalFaceCheck
