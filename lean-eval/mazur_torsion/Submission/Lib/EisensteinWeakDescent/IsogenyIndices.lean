import Mathlib.GroupTheory.Index
import Mathlib.Tactic
namespace Submission.Lib.EisensteinWeakDescent.IsogenyIndices
variable {A B C : Type*} [CommGroup A] [CommGroup B] [CommGroup C]
private theorem card_mul_relIndex {H K : Subgroup A} (h : H ≤ K) :
    Nat.card H * H.relIndex K = Nat.card K := by
  simpa only [Subgroup.relIndex_bot_left] using Subgroup.relIndex_mul_relIndex (⊥ : Subgroup A) H K bot_le h
/-- The kernel of a composite is made up of the first kernel and exactly those
members of the second kernel which lift over the ground field. -/
theorem card_ker_comp (f : A →* B) (g : B →* C) :
    Nat.card f.ker * Nat.card (g.ker ⊓ f.range : Subgroup B) = Nat.card (g.comp f).ker := by
  have h := card_mul_relIndex (H := f.ker) (K := g.ker.comap f) (g.ker.ker_le_comap f)
  rw [Subgroup.relIndex_ker, Subgroup.map_comap_eq, inf_comm f.range] at h
  exact h
/-- The kernel and cokernel correction factors cancel when two isogenies are composed. -/
theorem index_comp_identity (f : A →* B) (g : B →* C) :
    (g.comp f).range.index * (Nat.card f.ker * Nat.card g.ker) =
      (f.range.index * g.range.index) * Nat.card (g.comp f).ker := by
  have h := card_mul_relIndex (H := g.ker ⊓ f.range) (K := g.ker) inf_le_left
  rw [Subgroup.inf_relIndex_left] at h
  have h' := Subgroup.relIndex_mul_index (show f.range ≤ f.range ⊔ g.ker from le_sup_left)
  rw [Subgroup.relIndex_sup_left] at h'
  rw [MonoidHom.range_comp, Subgroup.index_map, ← h, ← h', ← card_ker_comp f g]
  ac_rfl
theorem finite_ker_comp (f : A →* B) (g : B →* C) [Finite f.ker] [Finite g.ker] :
    Finite (g.comp f).ker := by
  have : Finite (g.ker ⊓ f.range : Subgroup B) :=
    Finite.of_injective (Subgroup.inclusion inf_le_left : (g.ker ⊓ f.range : Subgroup B) →* g.ker)
      (Subgroup.inclusion_injective _)
  apply Nat.finite_of_card_ne_zero
  rw [← card_ker_comp]
  exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'
theorem finiteIndex_range_comp (f : A →* B) (g : B →* C) [f.range.FiniteIndex] [g.range.FiniteIndex] :
    (g.comp f).range.FiniteIndex := by
  have H := Subgroup.finiteIndex_of_le (H := f.range) (K := f.range ⊔ g.ker) le_sup_left
  constructor
  rw [MonoidHom.range_comp, Subgroup.index_map]
  exact mul_ne_zero H.index_ne_zero Subgroup.FiniteIndex.index_ne_zero
/-- The rational cokernel-to-kernel ratio of successive isogenies multiplies,
even when intermediate kernel points fail to lift rationally. -/
theorem ratio_comp (f : A →* B) (g : B →* C) [Finite f.ker] [Finite g.ker] :
    ((g.comp f).range.index : ℚ) / Nat.card (g.comp f).ker =
      ((f.range.index : ℚ) / Nat.card f.ker) * ((g.range.index : ℚ) / Nat.card g.ker) := by
  have := finite_ker_comp f g
  have h₁ : (Nat.card f.ker:ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h₂ : (Nat.card g.ker:ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h₃ : (Nat.card (g.comp f).ker:ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [div_mul_div_comm, div_eq_div_iff h₃ (mul_ne_zero h₁ h₂)]
  exact_mod_cast index_comp_identity f g
end Submission.Lib.EisensteinWeakDescent.IsogenyIndices
