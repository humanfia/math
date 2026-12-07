import Submission.EnvelopingModule
import Submission.IsotypicCertificate

open LeanEval.RepresentationTheory

namespace Submission.LieIsotypicCertificate

variable {R L M J : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

open Submission.EnvelopingModule

/-- A spanning family of irreducible Lie submodules gives an isotypic-component count. -/
theorem ncard_eq_fin (n : Nat) (S : J → LieSubmodule R L M)
    (simple : ∀ j, LieModule.IsIrreducible R L (S j))
    (span : sSup (Set.range S) = ⊤)
    (label : J → Fin n) (representative : Fin n → J)
    (label_representative : ∀ i, label (representative i) = i)
    (classify : ∀ j k, Nonempty (S j ≃ₗ⁅R,L⁆ S k) ↔ label j = label k) :
    (isotypicComponents (UniversalEnvelopingAlgebra R L) M).ncard = n := by
  let T : J → Submodule (UniversalEnvelopingAlgebra R L) M :=
    fun j ↦ toSubmodule (S j)
  have simpleT (j : J) : IsSimpleModule (UniversalEnvelopingAlgebra R L) (T j) := by
    letI : LieModule.IsIrreducible R L (S j) := simple j
    letI : Nontrivial (S j) := LieModule.nontrivial_of_isIrreducible R L (S j)
    exact toSubmodule_isSimple_of_isIrreducible (S j) (simple j)
  have spanT : sSup (Set.range T) = ⊤ := by
    let e := (submoduleOrderIso (R := R) (L := L) (M := M)).symm
    rw [sSup_range]
    calc
      ⨆ j, T j = e (⨆ j, S j) := (e.map_iSup S).symm
      _ = e (sSup (Set.range S)) := by rw [sSup_range]
      _ = e ⊤ := by rw [span]
      _ = ⊤ := e.map_top
  have classifyT (j k : J) :
      Nonempty (T j ≃ₗ[UniversalEnvelopingAlgebra R L] T k) ↔ label j = label k := by
    rw [← classify j k]
    constructor
    · rintro ⟨e⟩
      let eu : S j ≃ₗ[UniversalEnvelopingAlgebra R L] S k :=
        (lieSubmoduleEquivToSubmodule (S j)).trans
          (e.trans (lieSubmoduleEquivToSubmodule (S k)).symm)
      exact ⟨toLieModuleEquiv eu⟩
    · rintro ⟨e⟩
      exact ⟨(lieSubmoduleEquivToSubmodule (S j)).symm.trans
        ((toLinearEquiv e).trans (lieSubmoduleEquivToSubmodule (S k)))⟩
  exact Submission.IsotypicCertificate.ncard_eq_fin n T simpleT spanT label representative
    label_representative classifyT

end Submission.LieIsotypicCertificate
