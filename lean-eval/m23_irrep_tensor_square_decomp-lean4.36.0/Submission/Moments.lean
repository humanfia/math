import Submission.Transitivity
import Submission.FixedMoments
import Submission.Deleted

namespace Submission.M23.Design

open MulAction

attribute [local instance] Helpers.fixedByFintype

noncomputable abbrev fixCount (g : GroupType) : ℕ := Fintype.card (fixedBy Point g)

theorem fixCount_le (g : GroupType) : fixCount g ≤ 23 := by
  simpa [fixCount] using Fintype.card_le_of_injective
    (fun x : fixedBy Point g => x.1) (fun _ _ h => Subtype.ext h)

theorem fixCount_inv (g : GroupType) : fixCount g⁻¹ = fixCount g := by
  apply Fintype.card_congr
  exact
    { toFun := fun x => ⟨x.1, by
        change g • x.1 = x.1
        have h := x.property
        have hg := congrArg (fun y : Point => g • y) h
        simpa only [smul_inv_smul] using hg.symm⟩
      invFun := fun x => ⟨x.1, by
        change g⁻¹ • x.1 = x.1
        have h := x.property
        have hg := congrArg (fun y : Point => g⁻¹ • y) h
        simpa only [inv_smul_smul] using hg.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem sum_descFactorial (r : Fin 5) :
    ∑ g : GroupType, (fixCount g).descFactorial r.val = Fintype.card GroupType := by
  letI : Nonempty (Fin r.val ↪ Point) := Function.Embedding.nonempty_of_card_le (by
    simp [Fintype.card_fin, Point]
    omega)
  letI : IsMultiplyPretransitive GroupType Point r.val :=
    isMultiplyPretransitive_of_le_four r.val (by omega)
  simpa only [fixCount] using
    (FixedMoments.sum_descFactorial_eq_card
      (G := GroupType) (X := Point) r.val)

theorem sum_descFactorial_cast (r : Fin 5) :
    ∑ g : GroupType, ((fixCount g).descFactorial r.val : ℂ) =
      (Fintype.card GroupType : ℂ) := by
  exact_mod_cast sum_descFactorial r

private theorem centered_two (g : GroupType) :
    ((fixCount g : ℂ) - 1) ^ 2 =
      ((fixCount g).descFactorial 2 : ℂ) -
      ((fixCount g).descFactorial 1 : ℂ) +
      ((fixCount g).descFactorial 0 : ℂ) := by
  have h := fixCount_le g
  interval_cases hfc : fixCount g <;> norm_num [Nat.descFactorial] at *

private theorem centered_three (g : GroupType) :
    ((fixCount g : ℂ) - 1) ^ 3 =
      ((fixCount g).descFactorial 3 : ℂ) +
      ((fixCount g).descFactorial 1 : ℂ) -
      ((fixCount g).descFactorial 0 : ℂ) := by
  have h := fixCount_le g
  interval_cases hfc : fixCount g <;> norm_num [Nat.descFactorial] at *

private theorem centered_four (g : GroupType) :
    ((fixCount g : ℂ) - 1) ^ 4 =
      ((fixCount g).descFactorial 4 : ℂ) +
      2 * ((fixCount g).descFactorial 3 : ℂ) +
      ((fixCount g).descFactorial 2 : ℂ) -
      ((fixCount g).descFactorial 1 : ℂ) +
      ((fixCount g).descFactorial 0 : ℂ) := by
  have h := fixCount_le g
  interval_cases hfc : fixCount g <;> norm_num [Nat.descFactorial] at *

theorem sum_centered_two :
    ∑ g : GroupType, ((fixCount g : ℂ) - 1) ^ 2 =
      (Fintype.card GroupType : ℂ) := by
  have h0 : ∑ g : GroupType, ((fixCount g).descFactorial 0 : ℂ) =
      (Fintype.card GroupType : ℂ) := by
    exact sum_descFactorial_cast (0 : Fin 5)
  have h1 : ∑ g : GroupType, ((fixCount g).descFactorial 1 : ℂ) =
      (Fintype.card GroupType : ℂ) := by
    simpa using sum_descFactorial_cast (1 : Fin 5)
  have h2 : ∑ g : GroupType, ((fixCount g).descFactorial 2 : ℂ) =
      (Fintype.card GroupType : ℂ) := by
    simpa using sum_descFactorial_cast (2 : Fin 5)
  simp_rw [centered_two]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h2, h1, h0]
  ring

theorem sum_centered_three :
    ∑ g : GroupType, ((fixCount g : ℂ) - 1) ^ 3 =
      (Fintype.card GroupType : ℂ) := by
  have h0 : ∑ g : GroupType, ((fixCount g).descFactorial 0 : ℂ) =
      (Fintype.card GroupType : ℂ) := by
    exact sum_descFactorial_cast (0 : Fin 5)
  have h1 : ∑ g : GroupType, ((fixCount g).descFactorial 1 : ℂ) =
      (Fintype.card GroupType : ℂ) := by
    simpa using sum_descFactorial_cast (1 : Fin 5)
  have h3 : ∑ g : GroupType, ((fixCount g).descFactorial 3 : ℂ) =
      (Fintype.card GroupType : ℂ) := by
    simpa using sum_descFactorial_cast (3 : Fin 5)
  simp_rw [centered_three]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, h3, h1, h0]
  ring

theorem sum_centered_four :
    ∑ g : GroupType, ((fixCount g : ℂ) - 1) ^ 4 =
      4 * (Fintype.card GroupType : ℂ) := by
  have h0 : ∑ g : GroupType, ((fixCount g).descFactorial 0 : ℂ) =
      (Fintype.card GroupType : ℂ) := by
    exact sum_descFactorial_cast (0 : Fin 5)
  have h1 : ∑ g : GroupType, ((fixCount g).descFactorial 1 : ℂ) =
      (Fintype.card GroupType : ℂ) := by
    simpa using sum_descFactorial_cast (1 : Fin 5)
  have h2 : ∑ g : GroupType, ((fixCount g).descFactorial 2 : ℂ) =
      (Fintype.card GroupType : ℂ) := by
    simpa using sum_descFactorial_cast (2 : Fin 5)
  have h3 : ∑ g : GroupType, ((fixCount g).descFactorial 3 : ℂ) =
      (Fintype.card GroupType : ℂ) := by
    simpa using sum_descFactorial_cast (3 : Fin 5)
  have h4 : ∑ g : GroupType, ((fixCount g).descFactorial 4 : ℂ) =
      (Fintype.card GroupType : ℂ) := by
    simpa using sum_descFactorial_cast (4 : Fin 5)
  simp_rw [centered_four]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, h4, h3, h2, h1, h0]
  ring

end Submission.M23.Design
