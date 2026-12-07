import Submission.PrincipalBlockOddCore

namespace Submission

noncomputable section

private theorem brauerLiftValue_one (n : OddOrder) :
    brauerLiftValue n 1 = 1 := by
  let u : rootsOfUnity n.1 BrauerField := 1
  change brauerLiftValue n (((u : BrauerFieldˣ) : BrauerField)) = 1
  rw [brauerLiftValue_of_root]
  simp [u, brauerLiftOdd]

private theorem modularEigenvalues_eq_of_rho_eq_one
    {G : Type*} [Group G] (V : FDRep BrauerField G)
    (g : TwoRegularElements G) (hg : FDRep.ρ V (g : G) = 1) :
    modularEigenvalues V g =
      Module.finrank BrauerField V • ({1} : Multiset BrauerField) := by
  rw [modularEigenvalues, hg, LinearMap.charpoly_one,
    Polynomial.roots_pow]
  congr 1
  change (Polynomial.X - Polynomial.C (1 : BrauerField)).roots = {1}
  exact Polynomial.roots_X_sub_C 1

private theorem brauerCharacter_eq_finrank_of_rho_eq_one
    {G : Type*} [Group G] (V : FDRep BrauerField G)
    (g : TwoRegularElements G) (hg : FDRep.ρ V (g : G) = 1) :
    brauerCharacter V g = Module.finrank BrauerField V := by
  rw [brauerCharacter, modularEigenvalues_eq_of_rho_eq_one V g hg]
  rw [Multiset.map_nsmul, Multiset.sum_nsmul]
  simp [brauerLiftValue_one]

theorem principalBlock_brauerCharacter_eq_one_on_oddCore
    {G : Type*} [Group G] [Finite G]
    (φ : PrincipalBrauerIrrep G)
    (n : TwoRegularElements G) (hn : (n : G) ∈ oddCore G) :
    φ.1.character n = φ.1.character ⟨1, isTwoRegular_one⟩ := by
  change brauerCharacter φ.1.rep n =
    brauerCharacter φ.1.rep ⟨1, isTwoRegular_one⟩
  calc
    brauerCharacter φ.1.rep n = Module.finrank BrauerField φ.1.rep :=
      brauerCharacter_eq_finrank_of_rho_eq_one φ.1.rep n
        (principalBlock_brauerRep_oddCore_smul φ ⟨n, hn⟩)
    _ = brauerCharacter φ.1.rep ⟨1, isTwoRegular_one⟩ :=
      (brauerCharacter_eq_finrank_of_rho_eq_one φ.1.rep
        ⟨1, isTwoRegular_one⟩ (map_one (FDRep.ρ φ.1.rep))).symm

end
end Submission
