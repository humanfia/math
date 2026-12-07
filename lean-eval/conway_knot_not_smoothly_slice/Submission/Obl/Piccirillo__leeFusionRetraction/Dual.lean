import Submission.Obl.Piccirillo__leeFusionRetraction.Oriented

namespace Submission.Obl.Piccirillo__leeFusionRetraction

open Submission.Lib.BraidLee Submission.Lib.LeeFiltered Module
open scoped Classical Matrix

noncomputable section

variable (b : KnotBraid)

local instance (i : ℤ) : Fintype (Basis b i) := Fintype.ofFinite _
local instance (s : Resolution b) : Fintype (Circle s) := Fintype.ofFinite _

private def vectorCombination : (Bool → ℚ) →ₗ[ℚ] Chain b 0 :=
  (Pi.basisFun ℚ Bool).constr ℚ (orientationVector b)

private def classCombination : (Bool → ℚ) →ₗ[ℚ] homology b :=
  (Pi.basisFun ℚ Bool).constr ℚ (orientationClass b)

private theorem combination_pairing :
    homologyCoordinates b ∘ₗ classCombination b =
      ((2 : ℚ) ^ b.strands) • LinearMap.id := by
  apply (Pi.basisFun ℚ Bool).ext
  intro u
  ext o
  simp [classCombination, coordinates_class, Pi.single_apply, eq_comm]

private theorem classCombination_surjective (hdim : finrank ℚ (homology b) = 2) :
    Function.Surjective (classCombination b) := by
  have hdim' : finrank ℚ (Bool → ℚ) = finrank ℚ (homology b) := by simp [hdim]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim').mp
  intro v w h
  have h' := congrArg (homologyCoordinates b) h
  change (homologyCoordinates b ∘ₗ classCombination b) v =
    (homologyCoordinates b ∘ₗ classCombination b) w at h'
  simpa [combination_pairing] using h'

/-- Degree-zero cocycles supported below the cutoff. They annihilate both the
incoming boundaries and the entire high coordinate subspace. -/
def lowCocycles : Submodule ℚ (Chain b 0) :=
  ((boundaries b ⊔ highSpace b).dualAnnihilator).comap
    (dotProductEquiv ℚ (Basis b 0)).toLinearMap

private theorem inMatrix_entry (z : Basis b 0) (a : Basis b (-1)) :
    inMatrix b z a = coefficient a.val z.val := rfl

theorem mem_lowCocycles (v : Chain b 0) :
    v ∈ lowCocycles b ↔
      (∀ a : Basis b (-1), ∑ z : Basis b 0, coefficient a.val z.val * v z = 0) ∧
      (∀ z : Basis b 0, 1 ≤ quantumDegree z.val → v z = 0) := by
  let l := dotProductEquiv ℚ (Basis b 0) v
  change l ∈ (boundaries b ⊔ highSpace b).dualAnnihilator ↔ _
  rw [Submodule.mem_dualAnnihilator]
  change boundaries b ⊔ highSpace b ≤ LinearMap.ker l ↔ _
  rw [sup_le_iff]
  apply and_congr
  · constructor
    · intro h a
      have ha := h (LinearMap.mem_range_self (incomingMap b) (Pi.single a 1))
      change dotProduct v ((inMatrix b) *ᵥ Pi.single a 1) = 0 at ha
      simpa [Matrix.mulVec_single_one, dotProduct, Matrix.col_apply, inMatrix_entry, mul_comm] using ha
    · rintro h _ ⟨w, rfl⟩
      change dotProduct v ((inMatrix b) *ᵥ w) = 0
      rw [Matrix.dotProduct_mulVec]
      have hv : v ᵥ* inMatrix b = 0 := by ext a; simpa [Matrix.vecMul, inMatrix_entry, dotProduct, mul_comm] using h a
      simp [hv]
  · constructor
    · intro h z hz
      have hs : Pi.single z (1 : ℚ) ∈ highSpace b := by
        change lowProjection b (Pi.single z (1 : ℚ)) = 0
        ext i
        change (Pi.single z 1 : Chain b 0) i.val = 0
        have hne : i.val ≠ z := by rintro rfl; exact (not_le.mpr i.property) hz
        exact Pi.single_eq_of_ne hne _
      have hd := h hs
      change dotProduct v (Pi.single z 1) = 0 at hd
      simpa using hd
    · intro h w hw
      change dotProduct v w = 0
      apply Finset.sum_eq_zero
      intro z _
      by_cases hz : 1 ≤ quantumDegree z.val
      · simp [h z hz]
      · have hh : lowProjection b w = 0 := hw
        have hzero : w z = 0 := congrFun hh (⟨z, lt_of_not_ge hz⟩ : Low b)
        simp [hzero]

private theorem evaluation_transpose :
    orientationEvaluation b =
      (dotProductEquiv ℚ Bool).symm.toLinearMap ∘ₗ
      (vectorCombination b).dualMap ∘ₗ (dotProductEquiv ℚ (Basis b 0)).toLinearMap := by
  apply LinearMap.ext
  intro v
  funext o
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, dotProductEquiv_symm_apply,
    LinearMap.dualMap_apply, dotProductEquiv_apply_apply, LinearMap.single_apply, ← Pi.basisFun_apply]
  rw [vectorCombination, Module.Basis.constr_basis]
  change (∑ z : Circle (vertical b) → Bool, character (orientationColor b o) z *
    v (orientedBasis b z)) = _
  simp [orientationVector, dotProduct_sum, mul_comm]

private def modHigh : homology b →ₗ[ℚ] Chain b 0 ⧸ (boundaries b ⊔ highSpace b) :=
  Submodule.factor (show boundaries b ≤ boundaries b ⊔ highSpace b from le_sup_left) ∘ₗ
    (homology b).subtype

private theorem modHigh_ker (hd : boundaries b ≤ cycles b) :
    (modHigh b).ker = filteredHomology b := by
  ext x
  rcases x with ⟨_, w, hw, rfl⟩
  change (boundaries b ⊔ highSpace b).mkQ w = 0 ↔
    (boundaries b).mkQ w ∈ (highSpace b ⊓ cycles b).map (boundaries b).mkQ
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_sup]
  constructor
  · rintro ⟨a, ha, p, hp, he⟩
    subst w
    exact ⟨p, ⟨hp, ((cycles b).add_mem_iff_right (hd ha)).mp hw⟩, by
      rw [map_add, show (boundaries b).mkQ a = 0 from (Submodule.Quotient.mk_eq_zero _).mpr ha, zero_add]⟩
  · rintro ⟨p, hp, he⟩
    have hwp := (Submodule.Quotient.eq (boundaries b)).mp he.symm
    exact ⟨w - p, hwp, p, hp.1, sub_add_cancel _ _⟩

/-- The dimension detected by the orientation evaluations on low cocycles
is the codimension of the image of high cycles in knot homology. -/
theorem finrank_evaluation_lowCocycles
    (hd : boundaries b ≤ cycles b) (hdim : finrank ℚ (homology b) = 2) :
    finrank ℚ ((lowCocycles b).map (orientationEvaluation b)) =
      finrank ℚ (homology b ⧸ filteredHomology b) := by
  let D := boundaries b ⊔ highSpace b
  have hcomp : D.mkQ ∘ₗ vectorCombination b = modHigh b ∘ₗ classCombination b := by
    apply (Pi.basisFun ℚ Bool).ext
    intro i
    simp only [vectorCombination, classCombination, LinearMap.comp_apply, Module.Basis.constr_basis]
    rfl
  rw [evaluation_transpose, Submodule.map_comp, LinearEquiv.finrank_map_eq, Submodule.map_comp,
    lowCocycles, Submodule.map_comap_eq_of_surjective (dotProductEquiv ℚ (Basis b 0)).surjective]
  change finrank ℚ (D.dualAnnihilator.map (vectorCombination b).dualMap) = _
  rw [← D.range_dualMap_mkQ_eq, ← LinearMap.range_comp, LinearMap.dualMap_comp_dualMap,
    LinearMap.finrank_range_dualMap_eq_finrank_range, hcomp,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (classCombination_surjective b hdim)),
    ← (modHigh b).quotKerEquivRange.finrank_eq, modHigh_ker b hd]

end

end Submission.Obl.Piccirillo__leeFusionRetraction
