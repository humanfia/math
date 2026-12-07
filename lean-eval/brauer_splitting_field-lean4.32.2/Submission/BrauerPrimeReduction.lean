import Submission.BrauerCertificate

namespace Submission.Helpers

noncomputable section

section PrimewiseBrauerReduction

variable {G V : Type}
variable [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The exact prime-local content needed from Brauer induction: every prime
which divides the common monomial multiplicity divisor misses at least one
individual monomial multiplicity. -/
def HasPrimewiseBrauerWitness
    (rho : Representation ℂ G V) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ brauerMultiplicityGCD rho →
    ∃ a : BrauerAtom G, ¬p ∣ brauerMultiplicity rho a

omit [FiniteDimensional ℂ V] in
/-- Primewise nondivisibility of monomial multiplicities forces their finite
gcd to be one. -/
theorem brauerMultiplicityGCD_eq_one_of_primewise
    (rho : Representation ℂ G V)
    (h : HasPrimewiseBrauerWitness rho) :
    brauerMultiplicityGCD rho = 1 := by
  rw [Nat.eq_one_iff_not_exists_prime_dvd]
  intro p hp hpgcd
  obtain ⟨a, ha⟩ := h p hp hpgcd
  apply ha
  apply hpgcd.trans
  unfold brauerMultiplicityGCD
  exact Finset.gcd_dvd (Finset.mem_univ a)

end PrimewiseBrauerReduction

section CommutativeBaseCase

variable {G V : Type}
variable [Group G] [Fintype G] [IsMulCommutative G]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

omit [Fintype G] in
/-- For a commutative group, an irreducible representation itself supplies a
full-subgroup monomial atom of multiplicity one. -/
theorem exists_brauerAtom_multiplicity_eq_one_of_isMulCommutative
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho] :
    ∃ a : BrauerAtom G, brauerMultiplicity rho a = 1 := by
  classical
  have hdim : Module.finrank ℂ V = 1 :=
    Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative rho
  let b : Module.Basis Unit ℂ V :=
    Classical.choice ((finrank_eq_one_iff Unit).mp hdim)
  let e : ℂ ≃ₗ[ℂ] V :=
    (LinearEquiv.funUnique Unit ℂ ℂ).symm.trans b.equivFun.symm
  let chi : G →* ℂ := characterOfLinearEquiv rho e
  let a : BrauerAtom G :=
    { subgroup := ⊤
      character := chi.comp (⊤ : Subgroup G).subtype }
  have hweight :
      characterWeightSpace a.character
          (rho.comp a.subgroup.subtype) =
        ⊤ := by
    apply top_unique
    intro v _ h
    change rho (h : G) v = chi (h : G) • v
    have hinter :=
      characterOfLinearEquiv_intertwines
        rho e (h : G) (e.symm v)
    calc
      rho (h : G) v =
          e (scalarRepresentation chi (h : G) (e.symm v)) := by
        simpa using hinter.symm
      _ = chi (h : G) • v := by
        change e (chi (h : G) • e.symm v) = chi (h : G) • v
        rw [e.map_smul, e.apply_symm_apply]
  refine ⟨a, ?_⟩
  rw [brauerMultiplicity, BrauerAtom.multiplicity_eq_weightSpace,
    hweight, finrank_top, hdim]

/-- The primewise Brauer condition holds in the commutative base case. -/
theorem hasPrimewiseBrauerWitness_of_isMulCommutative
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho] :
    HasPrimewiseBrauerWitness rho := by
  obtain ⟨a, ha⟩ :=
    exists_brauerAtom_multiplicity_eq_one_of_isMulCommutative rho
  intro p hp _
  refine ⟨a, ?_⟩
  rw [ha]
  exact hp.not_dvd_one

/-- The monomial multiplicity gcd is one for irreducible representations of
finite commutative groups. -/
theorem brauerMultiplicityGCD_eq_one_of_isMulCommutative
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho] :
    brauerMultiplicityGCD rho = 1 :=
  brauerMultiplicityGCD_eq_one_of_primewise rho
    (hasPrimewiseBrauerWitness_of_isMulCommutative rho)

end CommutativeBaseCase

end

end Submission.Helpers
