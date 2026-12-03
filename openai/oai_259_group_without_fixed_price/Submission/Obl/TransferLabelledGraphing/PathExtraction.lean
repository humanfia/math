import Submission.Obl.TransferLabelledGraphing.PaidPath
import Mathlib.Logic.Relation

namespace Submission.Obl.TransferLabelledGraphing

variable {G I X : Type*} [Group G]

/-- Lift an endpoint path to a labelled valid path template. -/
theorem exists_path_of_eqvGen (J : Subgroup G) (τ : G →* Equiv.Perm X)
    (g : I → G) (L : I → Set X) (R : X → X → Prop)
    (hR : ∀ x y, R x y → ∃ s : PathLetter J I,
      stepValid τ g L x s ∧ rightMove τ x (stepLabel g s) = y)
    {x y : X} (hxy : Relation.EqvGen R x y) :
    ∃ p : List (PathLetter J I), pathValid τ g L x p ∧
      rightMove τ x (pathLabel g p) = y := by
  induction hxy with
  | rel x y h =>
    obtain ⟨s, hs, hsy⟩ := hR x y h
    exact ⟨[s], ⟨hs, trivial⟩, by simpa using hsy⟩
  | refl x => exact ⟨[], trivial, rightMove_one τ x⟩
  | symm x y _ ih =>
    obtain ⟨p, hp, he⟩ := ih
    refine ⟨pathReverse p, ?_, ?_⟩
    · rw [← he]
      exact pathValid_reverse τ g L x p hp
    · rw [← he, pathLabel_reverse, rightMove_inv_cancel]
  | trans x y z _ _ ih₁ ih₂ =>
    obtain ⟨p, hp, he⟩ := ih₁
    obtain ⟨q, hq, hf⟩ := ih₂
    refine ⟨p ++ q, ?_, ?_⟩
    · exact (pathValid_append τ g L x p q).mpr ⟨hp, by simpa only [he] using hq⟩
    · rw [pathLabel_append, rightMove_mul, he, hf]

/-- At a free source, equality of endpoints determines the exact group label. -/
theorem pathLabel_eq_of_free (τ : G →* Equiv.Perm X) (x : X)
    (hfree : ∀ q, rightMove τ x q = x → q = 1) {p q : G}
    (hpq : rightMove τ x p = rightMove τ x q) : p = q := by
  have h : rightMove τ x (p * q⁻¹) = x := by
    rw [rightMove_mul, hpq, rightMove_inv_cancel]
  exact mul_inv_eq_one.mp (hfree _ h)

/-- On a free configuration, a path to `x a` has exactly the label `a`. -/
theorem exists_exact_path_of_eqvGen (J : Subgroup G) (τ : G →* Equiv.Perm X)
    (g : I → G) (L : I → Set X) (R : X → X → Prop)
    (hR : ∀ x y, R x y → ∃ s : PathLetter J I,
      stepValid τ g L x s ∧ rightMove τ x (stepLabel g s) = y)
    (x : X) (a : G) (hfree : ∀ q, rightMove τ x q = x → q = 1)
    (hpath : Relation.EqvGen R x (rightMove τ x a)) :
    ∃ p : List (PathLetter J I), pathValid τ g L x p ∧ pathLabel g p = a := by
  obtain ⟨p, hp, he⟩ := exists_path_of_eqvGen J τ g L R hR hpath
  exact ⟨p, hp, pathLabel_eq_of_free τ x hfree he⟩

/-- Restrict a paid map to the configurations with a specified group displacement. -/
def displacementDomain (τ : G →* Equiv.Perm X) (dom : ℕ → Set X) (f : ℕ → X → X)
    (i : ℕ × G) : Set X := {x | x ∈ dom i.1 ∧ rightMove τ x i.2 = f i.1 x}

/-- Splitting partial maps by their displacements produces labelled path templates. -/
theorem exists_displacement_path (J : Subgroup G) (τ : G →* Equiv.Perm X)
    (dom : ℕ → Set X) (f : ℕ → X → X)
    (hdisp : ∀ i x, x ∈ dom i → ∃ a, rightMove τ x a = f i x)
    (x : X) (a : G) (hfree : ∀ q, rightMove τ x q = x → q = 1)
    (hpath : Relation.EqvGen (fun y z : X =>
      (∃ j : J, rightMove τ y (j : G) = z) ∨ ∃ i, y ∈ dom i ∧ f i y = z)
      x (rightMove τ x a)) :
    ∃ p : List (PathLetter J (ℕ × G)),
      pathValid τ Prod.snd (displacementDomain τ dom f) x p ∧ pathLabel Prod.snd p = a := by
  apply exists_exact_path_of_eqvGen J τ Prod.snd (displacementDomain τ dom f) _ _ x a hfree hpath
  intro y z hyz
  rcases hyz with ⟨j, hj⟩ | ⟨i, hi, hf⟩
  · exact ⟨.inl j, trivial, hj⟩
  · obtain ⟨b, hb⟩ := hdisp i y hi
    exact ⟨.inr ((i, b), true), ⟨hi, hb⟩, hb.trans hf⟩

/-- Distinct displacement pieces cannot overlap at a free point. -/
theorem displacementDomain_unique (τ : G →* Equiv.Perm X) (dom : ℕ → Set X)
    (f : ℕ → X → X) (x : X) (hfree : ∀ q, rightMove τ x q = x → q = 1)
    {i : ℕ} {a b : G} (ha : x ∈ displacementDomain τ dom f (i, a))
    (hb : x ∈ displacementDomain τ dom f (i, b)) : a = b :=
  pathLabel_eq_of_free τ x hfree (ha.2.trans hb.2.symm)

/-- A valid template gives a path in the group of labels, starting at any prefix. -/
theorem group_path_of_pathValid_at (J : Subgroup G) (τ : G →* Equiv.Perm X)
    (g : I → G) (L : I → Set X) (x : X) (p : List (PathLetter J I)) (h : G)
    (hp : pathValid τ g L (rightMove τ x h) p) :
    Relation.EqvGen (fun h q : G => (∃ j : J, q = h * (j : G)) ∨
      ∃ i : I, q = h * g i ∧ rightMove τ x h ∈ L i) h (h * pathLabel g p) := by
  induction p generalizing h with
  | nil => simpa using Relation.EqvGen.refl h
  | cons s p ih =>
    have hedge : Relation.EqvGen (fun h q : G => (∃ j : J, q = h * (j : G)) ∨
        ∃ i : I, q = h * g i ∧ rightMove τ x h ∈ L i) h (h * stepLabel g s) := by
      cases s with
      | inl j => exact Relation.EqvGen.rel _ _ (Or.inl ⟨j, rfl⟩)
      | inr s =>
        rcases s with ⟨i, b⟩
        cases b with
        | true => exact Relation.EqvGen.rel _ _ (Or.inr ⟨i, rfl, hp.1⟩)
        | false =>
          apply Relation.EqvGen.symm
          apply Relation.EqvGen.rel
          apply Or.inr
          refine ⟨i, by simp [stepLabel, mul_assoc], ?_⟩
          simpa only [stepLabel, stepValid, rightMove_mul] using hp.1
    have htail := ih (h * stepLabel g s) (by
      simpa only [rightMove_mul] using hp.2)
    simpa only [pathLabel_cons, mul_assoc] using Relation.EqvGen.trans _ _ _ hedge htail

/-- A valid template gives a path of exactly its label from the identity. -/
theorem group_path_of_pathValid (J : Subgroup G) (τ : G →* Equiv.Perm X)
    (g : I → G) (L : I → Set X) (x : X) (p : List (PathLetter J I))
    (hp : pathValid τ g L x p) :
    Relation.EqvGen (fun h q : G => (∃ j : J, q = h * (j : G)) ∨
      ∃ i : I, q = h * g i ∧ rightMove τ x h ∈ L i) 1 (pathLabel g p) := by
  simpa only [one_mul] using group_path_of_pathValid_at J τ g L x p 1
    (by simpa only [rightMove_one] using hp)

end Submission.Obl.TransferLabelledGraphing
