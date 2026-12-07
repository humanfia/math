import Submission.InvolutionCenterTransferFixedPoints

namespace Submission

open scoped BigOperators

noncomputable section

attribute [local instance] Fintype.ofFinite

local instance involutionCenterTransferRemainderDecidableEq
    {α : Type*} : DecidableEq α := Classical.decEq α

local instance involutionCenterTransferRemainderDecidable
    (P : Prop) : Decidable P := Classical.propDecidable P

theorem involution_fixed_centralizerCoset_mk_iff
    {G : Type*} [Group G]
    (t : G) (ht : orderOf t = 2) (g : G) :
    t • (g : G ⧸ Subgroup.centralizer ({t} : Set G)) =
        (g : G ⧸ Subgroup.centralizer ({t} : Set G)) ↔
      (g⁻¹ * t * g) * t = t * (g⁻¹ * t * g) := by
  let C := Subgroup.centralizer ({t} : Set G)
  have htInv : t⁻¹ = t := inv_eq_self_of_orderOf_eq_two ht
  constructor
  · intro hfixed
    change ((t * g : G) : G ⧸ C) = (g : G ⧸ C) at hfixed
    have hmem : g⁻¹ * t * g ∈ C := by
      have hquotient := QuotientGroup.eq.mp hfixed
      simpa only [mul_inv_rev, htInv, mul_assoc] using hquotient
    exact (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mp hmem
  · intro hcomm
    change ((t * g : G) : G ⧸ C) = (g : G ⧸ C)
    apply QuotientGroup.eq.mpr
    have hmem : g⁻¹ * t * g ∈ C :=
      (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mpr hcomm
    simpa only [mul_inv_rev, htInv, mul_assoc] using hmem

theorem involutionCentralizerRestriction_brauerConjugationTraceTerm_one
    {G : Type*} [Group G] [Finite G]
    (t : G)
    (z : Subalgebra.center BrauerField
      (MonoidAlgebra BrauerField (Subgroup.centralizer ({t} : Set G)))) :
    involutionCentralizerRestriction t
        (brauerConjugationTraceTerm t z
          ((1 : G) : G ⧸ Subgroup.centralizer ({t} : Set G))) = z.1 := by
  ext c
  simp [brauerConjugationTraceTerm_mk, brauerCentralizerEmbedding]

noncomputable def involutionCentralizerFusionRemainder
    {G : Type*} [Group G] [Finite G]
    (t : G)
    (z : Subalgebra.center BrauerField
      (MonoidAlgebra BrauerField (Subgroup.centralizer ({t} : Set G)))) :
    MonoidAlgebra BrauerField (Subgroup.centralizer ({t} : Set G)) :=
  ∑ q ∈ (Finset.univ.filter (fun q :
      G ⧸ Subgroup.centralizer ({t} : Set G) ↦ t • q = q)).erase
        ((1 : G) : G ⧸ Subgroup.centralizer ({t} : Set G)),
    involutionCentralizerRestriction t
      (brauerConjugationTraceTerm t z q)

theorem involutionCentralizerRestriction_brauerConjugationTrace_eq_add_remainder
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2)
    (z : Subalgebra.center BrauerField
      (MonoidAlgebra BrauerField (Subgroup.centralizer ({t} : Set G)))) :
    involutionCentralizerRestriction t (brauerConjugationTrace t z) =
      z.1 + involutionCentralizerFusionRemainder t z := by
  let identityCoset : G ⧸ Subgroup.centralizer ({t} : Set G) :=
    ((1 : G) : G ⧸ Subgroup.centralizer ({t} : Set G))
  let fixedCosets := Finset.univ.filter (fun q :
    G ⧸ Subgroup.centralizer ({t} : Set G) ↦ t • q = q)
  let term := fun q : G ⧸ Subgroup.centralizer ({t} : Set G) ↦
    involutionCentralizerRestriction t
      (brauerConjugationTraceTerm t z q)
  have hidentityFixed : identityCoset ∈ fixedCosets := by
    dsimp only [identityCoset, fixedCosets]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      MulAction.Quotient.smul_mk]
    apply QuotientGroup.eq.mpr
    have htCentral : t ∈ Subgroup.centralizer ({t} : Set G) := by
      rw [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]
    simpa using (Subgroup.centralizer ({t} : Set G)).inv_mem htCentral
  calc
    involutionCentralizerRestriction t (brauerConjugationTrace t z) =
        ∑ q ∈ fixedCosets, term q := by
      exact involutionCentralizerRestriction_brauerConjugationTrace_eq_fixed_sum
        t ht z
    _ = term identityCoset + ∑ q ∈ fixedCosets.erase identityCoset, term q := by
      exact (Finset.add_sum_erase fixedCosets term hidentityFixed).symm
    _ = z.1 + involutionCentralizerFusionRemainder t z := by
      rw [show term identityCoset = z.1 from
        involutionCentralizerRestriction_brauerConjugationTraceTerm_one t z]
      rfl

end

end Submission
