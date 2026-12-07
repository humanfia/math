import Submission.Obl.FixedPriceTransfer.ModelCocycle
import Submission.Obl.FixedPriceTransfer.PaidPath
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation

namespace Submission.Obl.FixedPriceTransfer

open scoped RightCocycle

variable {G V I D : Type*} [Group G] [Group D] [Fintype V] [Fintype I]

/-- All cocycle values of the paid edges used in a finite model. -/
noncomputable def paidGenerators (σ : G →* Equiv.Perm V) (C : RightCocycle σ D)
    (g : I → G) (L : I → Set V) : Finset D := by
  classical
  exact Finset.univ.biUnion fun i =>
    (Finset.univ.filter fun v => v ∈ L i).image fun v => C v (g i)

theorem mem_paidGenerators (σ : G →* Equiv.Perm V) (C : RightCocycle σ D)
    (g : I → G) (L : I → Set V) (i : I) (v : V) (hv : v ∈ L i) :
    C v (g i) ∈ paidGenerators σ C g L := by
  classical
  apply Finset.mem_biUnion.mpr
  refine ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ?_⟩
  exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩

theorem card_paidGenerators_le (σ : G →* Equiv.Perm V) (C : RightCocycle σ D)
    (g : I → G) (L : I → Set V) :
    (paidGenerators σ C g L).card ≤ ∑ i, (L i).ncard := by
  classical
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro i _
  simpa [Set.ncard_eq_toFinset_card'] using (Finset.card_image_le (s := Finset.univ.filter fun v => v ∈ L i)
    (f := fun v => C v (g i)))

/-- Add the original generators at sources where the chosen paths are unavailable. -/
noncomputable def modelGeneratingSet (u : Fin 100 → FreeGroup (Fin 100))
    (σ : FreeGroup (Fin 100) →* Equiv.Perm V)
    (g : I → FreeGroup (Fin 100)) (L : I → Set V) (P : Set V) :
    Finset (ModelGroup u σ) := by
  classical
  exact paidGenerators σ (modelCocycle u σ) g L ∪
    (Finset.univ.filter fun v => v ∉ P).image PresentedGroup.of

theorem modelGeneratingSet_card_le (u : Fin 100 → FreeGroup (Fin 100))
    (σ : FreeGroup (Fin 100) →* Equiv.Perm V)
    (g : I → FreeGroup (Fin 100)) (L : I → Set V) (P : Set V) :
    (modelGeneratingSet u σ g L P).card ≤ ∑ i, (L i).ncard + Pᶜ.ncard := by
  classical
  apply Finset.card_union_le _ _ |>.trans
  exact Nat.add_le_add (card_paidGenerators_le σ (modelCocycle u σ) g L)
    (Finset.card_image_le.trans_eq (by
      rw [Set.ncard_eq_toFinset_card']
      congr 1
      ext v
      simp))

/-- Valid paths with label `a`, together with the exceptional sources, generate `D_V`. -/
theorem modelGeneratingSet_generates (u : Fin 100 → FreeGroup (Fin 100))
    (hu : u = (fun i : Fin 100 => if i = 0 then 1 else FreeGroup.of i))
    (J : Subgroup (FreeGroup (Fin 100)))
    (hJ : J = Subgroup.closure (Set.range (Fin.lastCases (u 99 * FreeGroup.of 0)
      (fun i : Fin 99 => (FreeGroup.of 0)⁻¹ * (u i.castSucc)⁻¹ * u i.succ))))
    (σ : FreeGroup (Fin 100) →* Equiv.Perm V)
    (g : I → FreeGroup (Fin 100)) (L : I → Set V) (P : Set V)
    (hP : ∀ v ∈ P, ∃ p : List (PathLetter J I),
      pathValid σ g L v p ∧ pathLabel g p = FreeGroup.of 0) :
    Subgroup.closure (modelGeneratingSet u σ g L P : Set (ModelGroup u σ)) = ⊤ := by
  classical
  apply le_antisymm le_top
  rw [← PresentedGroup.closure_range_of (Set.range (modelRelator u σ))]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨v, rfl⟩
  by_cases hv : v ∈ P
  · obtain ⟨p, hp, hlabel⟩ := hP v hv
    have hpaid (i : I) (z : V) (hz : z ∈ L i) :
        modelCocycle u σ z (g i) ∈ Subgroup.closure
          (modelGeneratingSet u σ g L P : Set (ModelGroup u σ)) := by
      apply Subgroup.subset_closure
      exact Finset.mem_union_left _ (mem_paidGenerators σ (modelCocycle u σ) g L i z hz)
    have h := cocycle_mem_of_pathValid σ (modelCocycle u σ)
      (fun j z => modelCocycle_J u hu J hJ σ j.property z) g L _ hpaid v p hp
    simpa [hlabel] using h
  · apply Subgroup.subset_closure
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩

/-- Cardinal form of the deterministic half of the transfer argument. -/
theorem finite_model_generator_bound (u : Fin 100 → FreeGroup (Fin 100))
    (hu : u = (fun i : Fin 100 => if i = 0 then 1 else FreeGroup.of i))
    (J : Subgroup (FreeGroup (Fin 100)))
    (hJ : J = Subgroup.closure (Set.range (Fin.lastCases (u 99 * FreeGroup.of 0)
      (fun i : Fin 99 => (FreeGroup.of 0)⁻¹ * (u i.castSucc)⁻¹ * u i.succ))))
    (σ : FreeGroup (Fin 100) →* Equiv.Perm V)
    (g : I → FreeGroup (Fin 100)) (L : I → Set V) (P : Set V)
    (hP : ∀ v ∈ P, ∃ p : List (PathLetter J I),
      pathValid σ g L v p ∧ pathLabel g p = FreeGroup.of 0) :
    ∃ S : Finset (ModelGroup u σ), Subgroup.closure (S : Set (ModelGroup u σ)) = ⊤ ∧
      S.card ≤ ∑ i, (L i).ncard + Pᶜ.ncard :=
  ⟨modelGeneratingSet u σ g L P,
    modelGeneratingSet_generates u hu J hJ σ g L P hP,
    modelGeneratingSet_card_le u σ g L P⟩

/-- A version using paths in the group itself. This retains the labels even
when the sampled configurations have nontrivial stabilizers. -/
theorem finite_generator_bound_of_group_paths {X : Type*}
    (σ : G →* Equiv.Perm V) (J : Subgroup G) (a : G)
    (d : V → D) (C : RightCocycle σ D)
    (hd : Subgroup.closure (Set.range d) = ⊤)
    (ha : ∀ v, C v a = d v) (hJ : ∀ v (j : J), C v j = 1)
    (τ : G → X → X) (g : I → G) (L : I → Set X) (P : Set X)
    (hP : ∀ x ∈ P, Relation.EqvGen (fun h q : G =>
      (∃ j : J, q = h * (j : G)) ∨ ∃ i : I, q = h * g i ∧ τ h x ∈ L i) 1 a)
    (ξ : V → X) (hξ : ∀ v q, ξ (rightMove σ v q) = τ q (ξ v)) :
    ∃ S : Finset D, Subgroup.closure (S : Set D) = ⊤ ∧
      S.card ≤ (∑ i, Set.ncard {v : V | ξ v ∈ L i}) +
        Set.ncard {v : V | ξ v ∉ P} := by
  classical
  let L' : I → Set V := fun i => {v | ξ v ∈ L i}
  let S : Finset D := paidGenerators σ C g L' ∪
    (Finset.univ.filter fun v => ξ v ∉ P).image d
  let H : Subgroup D := Subgroup.closure (S : Set D)
  refine ⟨S, ?_, ?_⟩
  · apply le_antisymm le_top
    rw [← hd]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨v, rfl⟩
    by_cases hv : ξ v ∈ P
    · have hpaid (i : I) (z : V) (hz : ξ z ∈ L i) : C z (g i) ∈ H := by
        apply Subgroup.subset_closure
        exact Finset.mem_union_left _ (mem_paidGenerators σ C g L' i z hz)
      have hedge (h q : G)
          (hhq : (∃ j : J, q = h * (j : G)) ∨
            ∃ i : I, q = h * g i ∧ τ h (ξ v) ∈ L i) :
          C v h ∈ H ↔ C v q ∈ H := by
        rcases hhq with ⟨j, rfl⟩ | ⟨i, rfl, hi⟩
        · rw [C.mul, hJ, mul_one]
        · rw [C.mul]
          exact (H.mul_mem_cancel_right (hpaid i _ (by simpa only [hξ] using hi))).symm
      have hconn (h q : G) (hp : Relation.EqvGen (fun h q : G =>
          (∃ j : J, q = h * (j : G)) ∨ ∃ i : I, q = h * g i ∧ τ h (ξ v) ∈ L i) h q) :
          C v h ∈ H ↔ C v q ∈ H := by
        induction hp with
        | rel h q hhq => exact hedge h q hhq
        | refl h => exact Iff.rfl
        | symm h q _ ih => exact ih.symm
        | trans h q z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      rw [← ha v]
      exact (hconn 1 a (hP (ξ v) hv)).mp (by simpa using H.one_mem)
    · apply Subgroup.subset_closure
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
  · apply (Finset.card_union_le _ _).trans
    exact Nat.add_le_add (card_paidGenerators_le σ C g L')
      (by simpa [Set.ncard_eq_toFinset_card'] using (Finset.card_image_le
        (s := Finset.univ.filter fun v => ξ v ∉ P) (f := d)))

end Submission.Obl.FixedPriceTransfer
