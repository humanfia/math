import Submission.Obl.TransferLabelledGraphing.Cocycle

namespace Submission.Obl.TransferLabelledGraphing

open scoped RightCocycle

variable {G I X V D : Type*} [Group G] [Group D]

/-- Path letters are free subgroup steps or signed paid steps. -/
abbrev PathLetter (J : Subgroup G) (I : Type*) := J ⊕ (I × Bool)

def stepLabel {J : Subgroup G} (g : I → G) : PathLetter J I → G
  | .inl j => j
  | .inr (i, true) => g i
  | .inr (i, false) => (g i)⁻¹

def stepValid {J : Subgroup G} (τ : G →* Equiv.Perm X) (g : I → G)
    (L : I → Set X) (x : X) : PathLetter J I → Prop
  | .inl _ => True
  | .inr (i, true) => x ∈ L i
  | .inr (i, false) => rightMove τ x (g i)⁻¹ ∈ L i

/-- Product of the group labels of a path template. -/
def pathLabel {J : Subgroup G} (g : I → G) (p : List (PathLetter J I)) : G :=
  (p.map (stepLabel g)).prod

@[simp] theorem pathLabel_nil {J : Subgroup G} (g : I → G) :
    pathLabel g ([] : List (PathLetter J I)) = 1 := rfl

@[simp] theorem pathLabel_cons {J : Subgroup G} (g : I → G) (s : PathLetter J I)
    (p : List (PathLetter J I)) : pathLabel g (s :: p) = stepLabel g s * pathLabel g p := rfl

/-- Validity uses the domain of an inverse step at the end of that step. -/
def pathValid {J : Subgroup G} (τ : G →* Equiv.Perm X) (g : I → G)
    (L : I → Set X) (x : X) : List (PathLetter J I) → Prop
  | [] => True
  | s :: p => stepValid τ g L x s ∧ pathValid τ g L (rightMove τ x (stepLabel g s)) p

@[simp] theorem pathValid_nil {J : Subgroup G} (τ : G →* Equiv.Perm X) (g : I → G)
    (L : I → Set X) (x : X) : pathValid τ g L x ([] : List (PathLetter J I)) := trivial

theorem pathValid_cons {J : Subgroup G} (τ : G →* Equiv.Perm X) (g : I → G)
    (L : I → Set X) (x : X) (s : PathLetter J I) (p : List (PathLetter J I)) :
    pathValid τ g L x (s :: p) ↔
      stepValid τ g L x s ∧ pathValid τ g L (rightMove τ x (stepLabel g s)) p := Iff.rfl

/-- Evaluating a path in an equivariant configuration commutes with every test. -/
theorem pathValid_pullback {J : Subgroup G} (τ : G →* Equiv.Perm X)
    (σ : G →* Equiv.Perm V) (ξ : V → X)
    (hξ : ∀ v q, ξ (rightMove σ v q) = rightMove τ (ξ v) q)
    (g : I → G) (L : I → Set X) (v : V) (p : List (PathLetter J I)) :
    pathValid τ g L (ξ v) p ↔ pathValid σ g (fun i => ξ ⁻¹' L i) v p := by
  induction p generalizing v with
  | nil => rfl
  | cons s p ih =>
    simp only [pathValid, ← hξ, ih]
    apply and_congr_left
    intro _
    cases s with
    | inl j => rfl
    | inr s => rcases s with ⟨i, b⟩; cases b <;> simp [stepValid, ← hξ]

/-- Every valid path has cocycle value in a subgroup containing its paid values. -/
theorem cocycle_mem_of_pathValid {J : Subgroup G} (σ : G →* Equiv.Perm V)
    (C : RightCocycle σ D) (hJ : ∀ j : J, ∀ v, C v j = 1)
    (g : I → G) (L : I → Set V) (H : Subgroup D)
    (hpaid : ∀ i v, v ∈ L i → C v (g i) ∈ H)
    (v : V) (p : List (PathLetter J I)) (hp : pathValid σ g L v p) :
    C v (pathLabel g p) ∈ H := by
  induction p generalizing v with
  | nil => simpa using H.one_mem
  | cons s p ih =>
    rw [pathLabel_cons, C.mul]
    apply H.mul_mem _ (ih _ hp.2)
    cases s with
    | inl j => simpa [stepLabel, hJ] using H.one_mem
    | inr s =>
      rcases s with ⟨i, b⟩
      cases b with
      | false =>
        rw [stepLabel, C.inv]
        exact H.inv_mem (hpaid i _ hp.1)
      | true => exact hpaid i v hp.1

def stepReverse {J : Subgroup G} : PathLetter J I → PathLetter J I
  | .inl j => .inl j⁻¹
  | .inr (i, b) => .inr (i, !b)

@[simp] theorem stepLabel_reverse {J : Subgroup G} (g : I → G) (s : PathLetter J I) :
    stepLabel g (stepReverse s) = (stepLabel g s)⁻¹ := by
  cases s with
  | inl j => rfl
  | inr s => rcases s with ⟨i, b⟩; cases b <;> simp [stepLabel, stepReverse]

theorem stepValid_reverse {J : Subgroup G} (τ : G →* Equiv.Perm X) (g : I → G)
    (L : I → Set X) (x : X) (s : PathLetter J I) :
    stepValid τ g L (rightMove τ x (stepLabel g s)) (stepReverse s) ↔
      stepValid τ g L x s := by
  cases s with
  | inl j => rfl
  | inr s => rcases s with ⟨i, b⟩; cases b <;> simp [stepLabel, stepReverse, stepValid]

theorem pathLabel_append {J : Subgroup G} (g : I → G) (p q : List (PathLetter J I)) :
    pathLabel g (p ++ q) = pathLabel g p * pathLabel g q := by
  simp only [pathLabel, List.map_append, List.prod_append]

theorem pathValid_append {J : Subgroup G} (τ : G →* Equiv.Perm X) (g : I → G)
    (L : I → Set X) (x : X) (p q : List (PathLetter J I)) :
    pathValid τ g L x (p ++ q) ↔
      pathValid τ g L x p ∧ pathValid τ g L (rightMove τ x (pathLabel g p)) q := by
  induction p generalizing x with
  | nil => simp [pathValid]
  | cons s p ih =>
    simp only [List.cons_append, pathValid, ih, pathLabel_cons, rightMove_mul, and_assoc]

def pathReverse {J : Subgroup G} (p : List (PathLetter J I)) : List (PathLetter J I) :=
  p.reverse.map stepReverse

theorem pathReverse_cons {J : Subgroup G} (s : PathLetter J I) (p : List (PathLetter J I)) :
    pathReverse (s :: p) = pathReverse p ++ [stepReverse s] := by
  simp [pathReverse]

@[simp] theorem pathLabel_reverse {J : Subgroup G} (g : I → G)
    (p : List (PathLetter J I)) : pathLabel g (pathReverse p) = (pathLabel g p)⁻¹ := by
  induction p with
  | nil => simp [pathReverse]
  | cons s p ih =>
    rw [pathReverse_cons, pathLabel_append]
    simp [ih, mul_inv_rev]

theorem pathValid_reverse {J : Subgroup G} (τ : G →* Equiv.Perm X) (g : I → G)
    (L : I → Set X) (x : X) (p : List (PathLetter J I)) (hp : pathValid τ g L x p) :
    pathValid τ g L (rightMove τ x (pathLabel g p)) (pathReverse p) := by
  induction p generalizing x with
  | nil => trivial
  | cons s p ih =>
    rw [pathReverse_cons, pathValid_append]
    constructor
    · simpa only [pathLabel_cons, rightMove_mul] using ih _ hp.2
    · have hmove : rightMove τ (rightMove τ x (pathLabel g (s :: p)))
          (pathLabel g (pathReverse p)) = rightMove τ x (stepLabel g s) := by
        rw [pathLabel_reverse, pathLabel_cons, rightMove_mul, rightMove_inv_cancel]
      rw [hmove]
      exact ⟨(stepValid_reverse τ g L x s).mpr hp.1, trivial⟩

end Submission.Obl.TransferLabelledGraphing
