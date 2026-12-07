import Submission.IsolatedInvolutionCenterTransfer

namespace Submission

open scoped BigOperators

noncomputable section

attribute [local instance] Fintype.ofFinite

local instance involutionCenterTransferFixedPointsDecidableEq
    {α : Type*} : DecidableEq α := Classical.decEq α

local instance involutionCenterTransferFixedPointsDecidable
    (P : Prop) : Decidable P := Classical.propDecidable P

theorem involutionCentralizerRestriction_brauerConjugationTraceTerm_smul
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2)
    (z : Subalgebra.center BrauerField
      (MonoidAlgebra BrauerField (Subgroup.centralizer ({t} : Set G))))
    (q : G ⧸ Subgroup.centralizer ({t} : Set G)) :
    involutionCentralizerRestriction t
        (brauerConjugationTraceTerm t z (t • q)) =
      involutionCentralizerRestriction t
        (brauerConjugationTraceTerm t z q) := by
  ext c
  simp only [involutionCentralizerRestriction_coeff]
  rw [brauerConjugationTraceTerm_smul]
  rw [MonoidAlgebra.coeff_mul_single_apply,
    MonoidAlgebra.coeff_single_mul_apply]
  simp only [one_mul, mul_one, inv_inv]
  congr 1
  have htSq : t * t = 1 := by
    simpa only [pow_two] using
      (show t ^ 2 = 1 by rw [← ht]; exact pow_orderOf_eq_one t)
  have htInv : t⁻¹ = t := inv_eq_self_of_orderOf_eq_two ht
  have hc : (c : G) * t = t * (c : G) :=
    (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mp c.property
  rw [htInv]
  calc
    t * ((c : G) * t) = t * (t * (c : G)) := by rw [hc]
    _ = (t * t) * (c : G) := by rw [mul_assoc]
    _ = (c : G) := by rw [htSq, one_mul]

theorem involutionCentralizerRestriction_brauerConjugationTrace_eq_fixed_sum
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2)
    (z : Subalgebra.center BrauerField
      (MonoidAlgebra BrauerField (Subgroup.centralizer ({t} : Set G)))) :
    involutionCentralizerRestriction t (brauerConjugationTrace t z) =
      ∑ q ∈ Finset.univ.filter (fun q :
          G ⧸ Subgroup.centralizer ({t} : Set G) ↦ t • q = q),
        involutionCentralizerRestriction t
          (brauerConjugationTraceTerm t z q) := by
  rw [brauerConjugationTrace, map_sum]
  let σ : (G ⧸ Subgroup.centralizer ({t} : Set G)) →
      (G ⧸ Subgroup.centralizer ({t} : Set G)) := fun q ↦ t • q
  let v : (G ⧸ Subgroup.centralizer ({t} : Set G)) →
      MonoidAlgebra BrauerField (Subgroup.centralizer ({t} : Set G)) :=
    fun q ↦ involutionCentralizerRestriction t
      (brauerConjugationTraceTerm t z q)
  have htSq : t * t = 1 := by
    simpa only [pow_two] using
      (show t ^ 2 = 1 by rw [← ht]; exact pow_orderOf_eq_one t)
  have hσ : Function.Involutive σ := by
    intro q
    dsimp only [σ]
    rw [← mul_smul, htSq, one_smul]
  have hv (q : G ⧸ Subgroup.centralizer ({t} : Set G)) :
      v (σ q) = v q := by
    exact involutionCentralizerRestriction_brauerConjugationTraceTerm_smul
      t ht z q
  obtain ⟨w, hsum⟩ :=
    @sum_eq_fixed_add_one_add_of_involution
      (G ⧸ Subgroup.centralizer ({t} : Set G))
      (MonoidAlgebra BrauerField (Subgroup.centralizer ({t} : Set G)))
      BrauerField
      (QuotientGroup.fintype (Subgroup.centralizer ({t} : Set G))) _ _ _
      σ hσ
      (LinearMap.id :
        MonoidAlgebra BrauerField
            (Subgroup.centralizer ({t} : Set G)) →ₗ[BrauerField]
          MonoidAlgebra BrauerField
            (Subgroup.centralizer ({t} : Set G)))
      v (by
        intro q
        simpa using hv q)
  rw [LinearMap.id_apply] at hsum
  have hcancel : w + w = 0 := by
    rw [← two_smul BrauerField w,
      show (2 : BrauerField) = 0 from CharP.cast_eq_zero BrauerField 2,
      zero_smul]
  have hsum' :
      (∑ q, v q) =
        ∑ q ∈ Finset.univ.filter (fun q ↦ σ q = q), v q + w + w := by
    convert hsum using 1
    apply congrArg (fun value ↦ value + w + w)
    apply Finset.sum_congr
    · ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    · intro q _
      rfl
  change (∑ q, v q) = _
  calc
    (∑ q, v q) =
        ∑ q ∈ Finset.univ.filter (fun q ↦ σ q = q), v q + w + w := hsum'
    _ = ∑ q ∈ Finset.univ.filter (fun q ↦ σ q = q), v q := by
      rw [add_assoc, hcancel, add_zero]
    _ = ∑ q ∈ Finset.univ.filter (fun q ↦ t • q = q),
          involutionCentralizerRestriction t
            (brauerConjugationTraceTerm t z q) := by rfl

end

end Submission
