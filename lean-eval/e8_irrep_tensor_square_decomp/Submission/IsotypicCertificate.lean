import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.Data.Set.Card

namespace Submission.IsotypicCertificate

variable {R M I J : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- A spanning family of simple submodules has one isotypic component for each
isomorphism label represented in the family. -/
noncomputable def componentEquiv (S : J → Submodule R M)
    (simple : ∀ j, IsSimpleModule R (S j))
    (span : sSup (Set.range S) = ⊤)
    (label : J → I) (representative : I → J)
    (label_representative : ∀ i, label (representative i) = i)
    (classify : ∀ j k, Nonempty (S j ≃ₗ[R] S k) ↔ label j = label k) :
    isotypicComponents R M ≃ I := by
  letI (j : J) : IsSimpleModule R (S j) := simple j
  letI (N : Set.range S) : IsSimpleModule R N.1 := by
    obtain ⟨j, hj⟩ := N.2
    rw [← hj]
    exact simple j
  let component (i : I) : isotypicComponents R M :=
    ⟨isotypicComponent R M (S (representative i)),
      ⟨S (representative i), simple (representative i), rfl⟩⟩
  have component_injective : Function.Injective component := by
    intro i k hik
    have hle : S (representative i) ≤
        isotypicComponent R M (S (representative k)) := by
      change S (representative i) ≤ (component k).1
      rw [← hik]
      exact Submodule.le_isotypicComponent (S (representative i))
    have hiso : Nonempty (S (representative i) ≃ₗ[R] S (representative k)) :=
      isIsotypicOfType_submodule_iff.mp
        (IsIsotypicOfType.isotypicComponent R M (S (representative k)))
        (S (representative i)) hle
    have hlabel := (classify (representative i) (representative k)).mp hiso
    simpa [label_representative] using hlabel
  have component_surjective : Function.Surjective component := by
    rintro ⟨C, T, simpleT, rfl⟩
    letI : IsSimpleModule R T := simpleT
    obtain ⟨U, ⟨j, hj⟩, ⟨e⟩⟩ :=
      T.linearEquiv_of_sSup_eq_top (Set.range S) span
    subst U
    have erep : Nonempty (S j ≃ₗ[R] S (representative (label j))) :=
      (classify j (representative (label j))).mpr (label_representative (label j)).symm
    refine ⟨label j, Subtype.ext ?_⟩
    calc
      isotypicComponent R M (S (representative (label j))) =
          isotypicComponent R M (S j) :=
        erep.some.symm.isotypicComponent_eq
      _ = isotypicComponent R M T := e.symm.isotypicComponent_eq
  exact (Equiv.ofBijective component ⟨component_injective, component_surjective⟩).symm

theorem ncard_eq_card [Fintype I] (S : J → Submodule R M)
    (simple : ∀ j, IsSimpleModule R (S j))
    (span : sSup (Set.range S) = ⊤)
    (label : J → I) (representative : I → J)
    (label_representative : ∀ i, label (representative i) = i)
    (classify : ∀ j k, Nonempty (S j ≃ₗ[R] S k) ↔ label j = label k) :
    (isotypicComponents R M).ncard = Fintype.card I := by
  let e := componentEquiv S simple span label representative label_representative classify
  calc
    (isotypicComponents R M).ncard = (Set.univ : Set I).ncard :=
      Set.ncard_congr' (e.trans (Equiv.Set.univ I).symm)
    _ = Fintype.card I := by simp

theorem ncard_eq_fin (n : Nat) (S : J → Submodule R M)
    (simple : ∀ j, IsSimpleModule R (S j))
    (span : sSup (Set.range S) = ⊤)
    (label : J → Fin n) (representative : Fin n → J)
    (label_representative : ∀ i, label (representative i) = i)
    (classify : ∀ j k, Nonempty (S j ≃ₗ[R] S k) ↔ label j = label k) :
    (isotypicComponents R M).ncard = n := by
  simpa using ncard_eq_card S simple span label representative label_representative classify

end Submission.IsotypicCertificate
