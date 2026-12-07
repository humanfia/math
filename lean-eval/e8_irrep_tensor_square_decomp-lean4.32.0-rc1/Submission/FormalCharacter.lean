import Submission.Sl2Weyl
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Lie.Weights.Linear

namespace Submission.FormalCharacter

open LieModule

noncomputable section

variable {L M : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]
  [FiniteDimensional ℂ M]

variable {I : Type*} [Fintype I] (b : LieAlgebra.Basis I ℂ L)

/-- Multiplicity of a linear weight in a finite-dimensional module. -/
def weightMultiplicity (χ : Module.Dual ℂ b.cartan) : ℕ :=
  Module.finrank ℂ (genWeightSpace M χ)

/-- The finite set containing every linear weight with nonzero multiplicity. -/
def weightSupport : Finset (Module.Dual ℂ b.cartan) :=
  by
    classical
    exact Finset.univ.image fun χ : Weight ℂ b.cartan M =>
      (χ : Module.Dual ℂ b.cartan)

theorem mem_weightSupport_of_multiplicity_ne_zero (χ : Module.Dual ℂ b.cartan)
    (hχ : weightMultiplicity (M := M) b χ ≠ 0) : χ ∈ weightSupport (M := M) b := by
  classical
  have hne : genWeightSpace M χ ≠ ⊥ := by
    intro hbot
    apply hχ
    rw [weightMultiplicity, Module.finrank_zero_iff]
    rw [← not_nontrivial_iff_subsingleton,
      LieSubmodule.nontrivial_iff_ne_bot]
    intro hne
    exact hne hbot
  let w : Weight ℂ b.cartan M := ⟨χ, hne⟩
  exact Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩

/-- The formal character, with coefficients in `ℕ`, indexed by linear weights. -/
def character : Module.Dual ℂ b.cartan →₀ ℕ :=
  Finsupp.onFinset (weightSupport (M := M) b) (weightMultiplicity (M := M) b)
    (mem_weightSupport_of_multiplicity_ne_zero (M := M) b)

@[simp]
theorem character_apply (χ : Module.Dual ℂ b.cartan) :
    character (M := M) b χ = weightMultiplicity (M := M) b χ :=
  Finsupp.onFinset_apply

theorem character_simple_reflection (i : I) (χ : Module.Dual ℂ b.cartan) :
    character (M := M) b
        (Submission.Sl2Weyl.reflectWeight b.cartan (b.baseSupp i) χ (b.h' i)) =
      character (M := M) b χ := by
  simp only [character_apply, weightMultiplicity]
  exact Submission.Sl2Weyl.finrank_genWeightSpace_simple_reflect (M := M) b i χ

/-- The sum of the generalized-weight multiplicities is the dimension of the module. -/
theorem finrank_eq_sum_weightMultiplicity :
    Module.finrank ℂ M =
      ∑ χ : Weight ℂ b.cartan M, weightMultiplicity (M := M) b χ := by
  classical
  let A : Weight ℂ b.cartan M → Submodule ℂ M :=
    fun χ => genWeightSpace M χ
  have hds : DirectSum.IsInternal A :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (LieSubmodule.iSupIndep_toSubmodule.mpr <|
        iSupIndep_genWeightSpace' ℂ b.cartan M)
      (LieSubmodule.iSup_toSubmodule_eq_top.mpr <|
        iSup_genWeightSpace_eq_top' ℂ b.cartan M)
  letI : Fintype (Weight ℂ b.cartan M) := Fintype.ofFinite _
  let bχ := fun χ => Module.Free.chooseBasis ℂ (A χ)
  letI (χ : Weight ℂ b.cartan M) :
      Fintype (Module.Free.ChooseBasisIndex ℂ (A χ)) := Fintype.ofFinite _
  let basis := hds.collectedBasis bχ
  rw [Module.finrank_eq_card_basis basis, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro χ _
  exact (Module.finrank_eq_card_basis (bχ χ)).symm

end

end Submission.FormalCharacter
