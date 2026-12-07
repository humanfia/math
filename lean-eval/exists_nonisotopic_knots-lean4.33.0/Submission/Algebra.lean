import Submission.Invariant

namespace Submission.Algebra

abbrev TrefoilGenerator := Fin 2

def trefoilRelation : FreeGroup TrefoilGenerator :=
  FreeGroup.of 0 ^ 2 * (FreeGroup.of 1 ^ 3)⁻¹

def trefoilRelations : Set (FreeGroup TrefoilGenerator) := {trefoilRelation}

abbrev TrefoilPresentation := PresentedGroup trefoilRelations

abbrev relationSolutions (G : Type*) [Group G] := {p : G × G // p.1 ^ 2 = p.2 ^ 3}

theorem trefoilPresentation_relation :
    (PresentedGroup.of (rels := trefoilRelations) 0 : TrefoilPresentation) ^ 2 =
      PresentedGroup.of (rels := trefoilRelations) 1 ^ 3 := by
  apply eq_of_mul_inv_eq_one
  change PresentedGroup.mk trefoilRelations trefoilRelation = 1
  exact PresentedGroup.one_of_mem (Set.mem_singleton trefoilRelation)

def trefoilHomToSolutions (G : Type*) [Group G] :
    (TrefoilPresentation →* G) → relationSolutions G := fun h =>
  ⟨(h (PresentedGroup.of 0), h (PresentedGroup.of 1)), by
    rw [← map_pow, ← map_pow, trefoilPresentation_relation]⟩

def solutionGenerator {G : Type*} [Group G] (p : relationSolutions G) :
    TrefoilGenerator → G := fun i => if i = 0 then p.1.1 else p.1.2

theorem solutionGenerator_zero {G : Type*} [Group G] (p : relationSolutions G) :
    solutionGenerator p 0 = p.1.1 := by
  simp [solutionGenerator]

theorem solutionGenerator_one {G : Type*} [Group G] (p : relationSolutions G) :
    solutionGenerator p 1 = p.1.2 := by
  simp [solutionGenerator]

def solutionsToTrefoilHom {G : Type*} [Group G] (p : relationSolutions G) :
    TrefoilPresentation →* G :=
  PresentedGroup.toGroup (f := solutionGenerator p) fun r hr => by
    rw [Set.mem_singleton_iff.mp hr]
    simp only [trefoilRelation, map_mul, map_pow, FreeGroup.lift_apply_of, map_inv,
      mul_inv_eq_one]
    exact p.property

def trefoilHomEquivSolutions (G : Type*) [Group G] :
    (TrefoilPresentation →* G) ≃ relationSolutions G where
  toFun := trefoilHomToSolutions G
  invFun := solutionsToTrefoilHom
  left_inv := by
    intro h
    apply PresentedGroup.ext
    intro i
    fin_cases i
    · simp [solutionsToTrefoilHom, trefoilHomToSolutions, solutionGenerator_zero]
    · simp [solutionsToTrefoilHom, trefoilHomToSolutions, solutionGenerator_one]
  right_inv := by
    intro p
    apply Subtype.ext
    apply Prod.ext
    · simp [trefoilHomToSolutions, solutionsToTrefoilHom, solutionGenerator_zero]
    · simp [trefoilHomToSolutions, solutionsToTrefoilHom, solutionGenerator_one]

theorem d3_solution_card : Nat.card (relationSolutions (DihedralGroup 3)) = 12 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem trefoilPresentation_d3_hom_card :
    Nat.card (TrefoilPresentation →* DihedralGroup 3) = 12 := by
  rw [Nat.card_congr (trefoilHomEquivSolutions (DihedralGroup 3)), d3_solution_card]

theorem integers_d3_hom_card : Nat.card (Multiplicative ℤ →* DihedralGroup 3) = 6 := by
  rw [Nat.card_congr (zpowersHom (DihedralGroup 3)).symm, DihedralGroup.nat_card]

end Submission.Algebra
