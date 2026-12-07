import Mathlib
set_option autoImplicit false
namespace Submission.Obl.k4_scalar_pair_atlas_assembly

/-- Enumerating the finite image of a tag map keeps a genuine original representative for
 every tag and does not increase the number of labels. -/
theorem finite_tag_representation {n : ℕ} {κ : Type} [DecidableEq κ]
    (tag : Fin n → κ) :
    ∃ (m : ℕ) (code : Fin n → Fin m) (rep : Fin m → Fin n) (value : Fin m → κ),
      m ≤ n ∧ (∀ i, value (code i) = tag i) ∧
      (∀ o, tag (rep o) = value o) ∧ Function.Injective value := by
  classical
  let S : Finset κ := Finset.univ.image tag
  let m := Fintype.card S
  let equiv : S ≃ Fin m := Fintype.equivFin S
  have hmem (i : Fin n) : tag i ∈ S :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  let code : Fin n → Fin m := fun i => equiv ⟨tag i, hmem i⟩
  let value : Fin m → κ := fun o => (equiv.symm o).val
  have hrep (o : Fin m) : ∃ i : Fin n, tag i = value o := by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (equiv.symm o).property
    exact ⟨i, hi⟩
  let rep : Fin m → Fin n := fun o => (hrep o).choose
  refine ⟨m, code, rep, value, ?_, ?_, ?_, ?_⟩
  · change Fintype.card S ≤ n
    rw [Fintype.card_coe]
    exact Finset.card_image_le.trans (by simp)
  · intro i
    simp [value, code]
  · intro o
    exact (hrep o).choose_spec
  · exact Subtype.val_injective.comp equiv.symm.injective

end Submission.Obl.k4_scalar_pair_atlas_assembly
