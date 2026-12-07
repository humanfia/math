import Submission.VMVT.Padic.Dilation

noncomputable section

open scoped BigOperators ComplexConjugate

namespace Submission.VMVT.Padic

def residueSlice (p t : ℕ) [Fact p.Prime] (γ : Coeff)
    (η : ZMod (p ^ t)) : Coeff :=
  γ.filter fun y : ℤ => (y : ZMod (p ^ t)) = η

@[simp] lemma residueSlice_apply (p t : ℕ) [Fact p.Prime] (γ : Coeff)
    (η : ZMod (p ^ t)) (y : ℤ) :
    residueSlice p t γ η y = if (y : ZMod (p ^ t)) = η then γ y else 0 := by
  rw [residueSlice, Finsupp.filter_apply]

lemma residueSlice_support (p t : ℕ) [Fact p.Prime] (γ : Coeff)
    (η : ZMod (p ^ t)) :
    (residueSlice p t γ η).support =
      γ.support.filter fun y : ℤ => (y : ZMod (p ^ t)) = η := by
  exact Finsupp.support_filter _ _

lemma residueSlice_massSq (p t : ℕ) [Fact p.Prime] (γ : Coeff)
    (η : ZMod (p ^ t)) :
    massSq (residueSlice p t γ η) = residueMassSq p t γ η := by
  rw [massSq, residueMassSq, residueSlice_support]
  apply Finset.sum_congr rfl
  intro y hy
  simp only [Finset.mem_filter] at hy
  simp [hy.2]

lemma residueSlice_residueNumerator_zero (p Q t k : ℕ) [Fact p.Prime]
    (γ : Coeff) (ψ : Fin k → Polynomial ℤ)
    (β : Fin k → ZMod (p ^ Q)) (η : ZMod (p ^ t)) :
    residueNumerator p Q 0 k (residueSlice p t γ η) ψ β 0 =
      residueNumerator p Q t k γ ψ β η := by
  rw [residueNumerator_zero]
  unfold residueNumerator
  rw [residueSlice_support]
  apply Finset.sum_congr rfl
  intro y hy
  simp only [Finset.mem_filter] at hy
  simp [hy.2]

lemma normalizedResidueSum_residueSlice_zero (p Q t k : ℕ) [Fact p.Prime]
    (γ : Coeff) (ψ : Fin k → Polynomial ℤ)
    (β : Fin k → ZMod (p ^ Q)) (η : ZMod (p ^ t)) :
    normalizedResidueSum p Q 0 k (residueSlice p t γ η) ψ β 0 =
      normalizedResidueSum p Q t k γ ψ β η := by
  rw [normalizedResidueSum, normalizedResidueSum, residueMassSq_zero,
    residueSlice_massSq, residueSlice_residueNumerator_zero]

def refinedResidue (p h t : ℕ) [Fact p.Prime]
    (ξ : ℤ) (η : ZMod (p ^ t)) : ZMod (p ^ (h + t)) :=
  ((p ^ h : ℤ) * (η.val : ℤ) + ξ : ℤ)

lemma affine_cast_eq_refinedResidue_iff (p h t : ℕ) [Fact p.Prime]
    (ξ y : ℤ) (η : ZMod (p ^ t)) :
    (((p ^ h : ℤ) * y + ξ : ℤ) : ZMod (p ^ (h + t))) =
        refinedResidue p h t ξ η ↔
      (y : ZMod (p ^ t)) = η := by
  change (((p ^ h : ℤ) * y + ξ : ℤ) : ZMod (p ^ (h + t))) =
      (((p ^ h : ℤ) * (η.val : ℤ) + ξ : ℤ) : ZMod (p ^ (h + t))) ↔ _
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  simp only [Nat.cast_pow]
  have hpPow : (p ^ h : ℤ) ≠ 0 := by
    exact_mod_cast (pow_pos (Fact.out : p.Prime).pos h).ne'
  have hmodulus : (p ^ (h + t) : ℤ) = (p ^ h : ℤ) * (p ^ t : ℤ) := by
    rw [pow_add]
  rw [hmodulus]
  have hsub : (p ^ h : ℤ) * (η.val : ℤ) + ξ -
      ((p ^ h : ℤ) * y + ξ) = (p ^ h : ℤ) * ((η.val : ℤ) - y) := by ring
  rw [hsub, Int.mul_dvd_mul_iff_left hpPow]
  have hcast :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub y (η.val : ℤ) (p ^ t)).symm
  simp only [Nat.cast_pow] at hcast
  rw [hcast]
  simp

lemma translatedCoeff_residueSlice (p h t : ℕ) [Fact p.Prime]
    (γ : Coeff) (ξ : ℤ) (η : ZMod (p ^ t)) :
    translatedCoeff p h (residueSlice p (h + t) γ
      (refinedResidue p h t ξ η)) ξ =
      residueSlice p t (translatedCoeff p h γ ξ) η := by
  ext y
  rw [translatedCoeff_apply, residueSlice_apply, residueSlice_apply,
    translatedCoeff_apply]
  by_cases hy : (y : ZMod (p ^ t)) = η
  · rw [if_pos hy, if_pos ((affine_cast_eq_refinedResidue_iff
      p h t ξ y η).2 hy)]
  · rw [if_neg hy, if_neg (fun href => hy ((affine_cast_eq_refinedResidue_iff
      p h t ξ y η).1 href))]

lemma refinedResidue_reduces (p h t : ℕ) [Fact p.Prime]
    (ξ : ℤ) (η : ZMod (p ^ t)) :
    reduceResidue p h (h + t) (Nat.le_add_right h t)
        (refinedResidue p h t ξ η) = (ξ : ZMod (p ^ h)) := by
  rw [show refinedResidue p h t ξ η =
      (((p ^ h : ℤ) * (η.val : ℤ) + ξ : ℤ) : ZMod (p ^ (h + t))) by rfl]
  rw [reduceResidue_intCast]
  push_cast
  rw [← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  simp

lemma residueMassSq_residueSlice_of_refines (p a b : ℕ) [Fact p.Prime]
    (hab : a ≤ b) (γ : Coeff) (ξ : ZMod (p ^ a)) (ζ : ZMod (p ^ b))
    (hζ : reduceResidue p a b hab ζ = ξ) :
    residueMassSq p a (residueSlice p b γ ζ) ξ =
      residueMassSq p b γ ζ := by
  have hsupport : (residueSlice p b γ ζ).support.filter
      (fun n : ℤ => (n : ZMod (p ^ a)) = ξ) =
      γ.support.filter (fun n : ℤ => (n : ZMod (p ^ b)) = ζ) := by
    rw [residueSlice_support]
    ext n
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.1.2⟩
    · intro h
      refine ⟨⟨h.1, h.2⟩, ?_⟩
      calc
        (n : ZMod (p ^ a)) =
            reduceResidue p a b hab (n : ZMod (p ^ b)) := by
              rw [reduceResidue_intCast]
        _ = reduceResidue p a b hab ζ := congrArg _ h.2
        _ = ξ := hζ
  rw [residueMassSq, residueMassSq, hsupport]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [Finset.mem_filter] at hn
  rw [residueSlice_apply, if_pos hn.2]

lemma residueNumerator_residueSlice_of_refines (p B a b k : ℕ)
    [Fact p.Prime] (hab : a ≤ b) (γ : Coeff)
    (φ : Fin k → Polynomial ℤ) (α : Fin k → ZMod (p ^ B))
    (ξ : ZMod (p ^ a)) (ζ : ZMod (p ^ b))
    (hζ : reduceResidue p a b hab ζ = ξ) :
    residueNumerator p B a k (residueSlice p b γ ζ) φ α ξ =
      residueNumerator p B b k γ φ α ζ := by
  have hsupport : (residueSlice p b γ ζ).support.filter
      (fun n : ℤ => (n : ZMod (p ^ a)) = ξ) =
      γ.support.filter (fun n : ℤ => (n : ZMod (p ^ b)) = ζ) := by
    rw [residueSlice_support]
    ext n
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.1.2⟩
    · intro h
      refine ⟨⟨h.1, h.2⟩, ?_⟩
      calc
        (n : ZMod (p ^ a)) =
            reduceResidue p a b hab (n : ZMod (p ^ b)) := by
              rw [reduceResidue_intCast]
        _ = reduceResidue p a b hab ζ := congrArg _ h.2
        _ = ξ := hζ
  rw [residueNumerator, residueNumerator, hsupport]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [Finset.mem_filter] at hn
  rw [residueSlice_apply, if_pos hn.2]

lemma normalizedResidueSum_residueSlice_of_refines (p B a b k : ℕ)
    [Fact p.Prime] (hab : a ≤ b) (γ : Coeff)
    (φ : Fin k → Polynomial ℤ) (α : Fin k → ZMod (p ^ B))
    (ξ : ZMod (p ^ a)) (ζ : ZMod (p ^ b))
    (hζ : reduceResidue p a b hab ζ = ξ) :
    normalizedResidueSum p B a k (residueSlice p b γ ζ) φ α ξ =
      normalizedResidueSum p B b k γ φ α ζ := by
  rw [normalizedResidueSum, normalizedResidueSum,
    residueMassSq_residueSlice_of_refines p a b hab γ ξ ζ hζ,
    residueNumerator_residueSlice_of_refines p B a b k hab γ φ α ξ ζ hζ]

lemma translatedCoeff_refinedResidue_massSq (p h t : ℕ) [Fact p.Prime]
    (γ : Coeff) (ξ : ℤ) (η : ZMod (p ^ t)) :
    residueMassSq p t (translatedCoeff p h γ ξ) η =
      residueMassSq p (h + t) γ (refinedResidue p h t ξ η) := by
  rw [← residueSlice_massSq]
  rw [← translatedCoeff_residueSlice]
  rw [translatedCoeff_massSq]
  exact residueMassSq_residueSlice_of_refines p h (h + t)
    (Nat.le_add_right h t) γ (ξ : ZMod (p ^ h))
    (refinedResidue p h t ξ η) (refinedResidue_reduces p h t ξ η)

lemma phaseTwistedTranslatedCoeff_residueSlice (p B h t k : ℕ)
    [Fact p.Prime] (γ : Coeff) (φ : Fin k → Polynomial ℤ)
    (ξ : ℤ) (η : ZMod (p ^ t)) (α : Fin k → ZMod (p ^ B)) :
    phaseTwistedTranslatedCoeff p B h k
        (residueSlice p (h + t) γ (refinedResidue p h t ξ η)) φ ξ α =
      residueSlice p t (phaseTwistedTranslatedCoeff p B h k γ φ ξ α) η := by
  ext y
  rw [phaseTwistedTranslatedCoeff_apply, residueSlice_apply,
    phaseTwistedTranslatedCoeff_apply]
  have htranslated := congrArg (fun f : Coeff => f y)
    (translatedCoeff_residueSlice p h t γ ξ η)
  rw [residueSlice_apply] at htranslated
  by_cases hy : (y : ZMod (p ^ t)) = η
  · simp only [if_pos hy] at htranslated
    rw [htranslated]
    simp [hy]
  · simp only [if_neg hy] at htranslated
    rw [htranslated]
    simp [hy]

lemma phaseTwistedTranslatedCoeff_residueMassSq (p B h t k : ℕ)
    [Fact p.Prime] (γ : Coeff) (φ : Fin k → Polynomial ℤ)
    (ξ : ℤ) (α : Fin k → ZMod (p ^ B)) (η : ZMod (p ^ t)) :
    residueMassSq p t (phaseTwistedTranslatedCoeff p B h k γ φ ξ α) η =
      residueMassSq p t (translatedCoeff p h γ ξ) η := by
  unfold residueMassSq
  rw [phaseTwistedTranslatedCoeff_support]
  apply Finset.sum_congr rfl
  intro y hy
  rw [phaseTwistedTranslatedCoeff_apply, norm_mul, norm_phaseChar, mul_one]

lemma normalizedResidueSum_phaseTwisted_refined (p B Q h t k : ℕ)
    [Fact p.Prime] (γ : Coeff) (φ ψ : Fin k → Polynomial ℤ)
    (ξ : ℤ) (η : ZMod (p ^ t)) (α : Fin k → ZMod (p ^ B))
    (β : Fin k → ZMod (p ^ Q)) :
    normalizedResidueSum p Q t k
        (phaseTwistedTranslatedCoeff p B h k γ φ ξ α) ψ β η =
      normalizedResidueSum p Q 0 k
        (phaseTwistedTranslatedCoeff p B h k
          (residueSlice p (h + t) γ (refinedResidue p h t ξ η)) φ ξ α)
        ψ β 0 := by
  rw [← normalizedResidueSum_residueSlice_zero]
  rw [phaseTwistedTranslatedCoeff_residueSlice]

lemma normalizedResidueSum_phaseTwisted_refined_zero (p B Q h t k : ℕ)
    [Fact p.Prime] (γ : Coeff) (φ ψ : Fin k → Polynomial ℤ)
    (ξ : ℤ) (η : ZMod (p ^ t)) (α : Fin k → ZMod (p ^ B)) :
    normalizedResidueSum p Q t k
        (phaseTwistedTranslatedCoeff p B h k γ φ ξ α) ψ 0 η =
      normalizedResidueSum p B (h + t) k γ φ α
        (refinedResidue p h t ξ η) := by
  rw [normalizedResidueSum_phaseTwisted_refined]
  rw [normalizedResidueSum_twisted_zero]
  exact normalizedResidueSum_residueSlice_of_refines p B h (h + t) k
    (Nat.le_add_right h t) γ φ α (ξ : ZMod (p ^ h))
      (refinedResidue p h t ξ η) (refinedResidue_reduces p h t ξ η)

lemma padicAverage_localFiberMean_phaseTwisted_refined
    (p B Q h t s k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ ψ : Fin k → Polynomial ℤ) (ξ : ℤ)
    (η : ZMod (p ^ t))
    (hm : residueMassSq p (h + t) γ (refinedResidue p h t ξ η) ≠ 0)
    (himp : ∀ y z : Fin s → ℤ,
      tupleCongruent p B s k φ
          (fun i => (p ^ h : ℤ) * y i + ξ)
          (fun i => (p ^ h : ℤ) * z i + ξ) →
        tupleCongruent p Q s k ψ y z) :
    padicAverage p B k (fun α =>
        localFiberMean p Q t s k
          (phaseTwistedTranslatedCoeff p B h k γ φ ξ α) ψ η) =
      localFiberMean p B (h + t) s k γ φ (refinedResidue p h t ξ η) := by
  let γ' := residueSlice p (h + t) γ (refinedResidue p h t ξ η)
  have hm' : residueMassSq p h γ' ξ ≠ 0 := by
    rw [show residueMassSq p h γ' ξ =
        residueMassSq p (h + t) γ (refinedResidue p h t ξ η) by
      exact residueMassSq_residueSlice_of_refines p h (h + t)
        (Nat.le_add_right h t) γ (ξ : ZMod (p ^ h))
        (refinedResidue p h t ξ η) (refinedResidue_reduces p h t ξ η)]
    exact hm
  rw [localFiberMean]
  simp_rw [localFiberMean]
  rw [padicAverage_comm]
  calc
    padicAverage p Q k (fun β =>
        padicAverage p B k (fun α =>
          ‖normalizedResidueSum p Q t k
            (phaseTwistedTranslatedCoeff p B h k γ φ ξ α) ψ β η‖ ^ (2 * s))) =
      padicAverage p Q k (fun _β =>
        padicAverage p B k (fun α =>
          ‖normalizedResidueSum p Q t k
            (phaseTwistedTranslatedCoeff p B h k γ φ ξ α) ψ 0 η‖ ^ (2 * s))) := by
        apply congrArg
        funext β
        have havg := padicAverage_phaseTwisted_moment_eq_zero
          p B Q h s k γ' φ ψ ξ β hm' himp
        convert havg using 1
        · congr 1
          funext α
          rw [normalizedResidueSum_phaseTwisted_refined]
        · congr 1
          funext α
          rw [normalizedResidueSum_phaseTwisted_refined]
    _ = padicAverage p B k (fun α =>
        ‖normalizedResidueSum p Q t k
          (phaseTwistedTranslatedCoeff p B h k γ φ ξ α) ψ 0 η‖ ^ (2 * s)) := by
      rw [padicAverage_const]
    _ = padicAverage p B k (fun α =>
        ‖normalizedResidueSum p B (h + t) k γ φ α
          (refinedResidue p h t ξ η)‖ ^ (2 * s)) := by
      congr 1
      funext α
      rw [normalizedResidueSum_phaseTwisted_refined_zero]

lemma weighted_padicAverage_localFiberMean_phaseTwisted_refined
    (p B Q h t s k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ ψ : Fin k → Polynomial ℤ) (ξ : ℤ)
    (η : ZMod (p ^ t))
    (himp : ∀ y z : Fin s → ℤ,
      tupleCongruent p B s k φ
          (fun i => (p ^ h : ℤ) * y i + ξ)
          (fun i => (p ^ h : ℤ) * z i + ξ) →
        tupleCongruent p Q s k ψ y z) :
    residueMassSq p (h + t) γ (refinedResidue p h t ξ η) *
        padicAverage p B k (fun α =>
          localFiberMean p Q t s k
            (phaseTwistedTranslatedCoeff p B h k γ φ ξ α) ψ η) =
      residueMassSq p (h + t) γ (refinedResidue p h t ξ η) *
        localFiberMean p B (h + t) s k γ φ (refinedResidue p h t ξ η) := by
  by_cases hm : residueMassSq p (h + t) γ (refinedResidue p h t ξ η) = 0
  · simp [hm]
  · rw [padicAverage_localFiberMean_phaseTwisted_refined
      p B Q h t s k γ φ ψ ξ η hm himp]

lemma residueMassSq_mul_average_Ures_phaseTwisted
    (p B Q h t s k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ ψ : Fin k → Polynomial ℤ) (ξ : ℤ)
    (hmξ : residueMassSq p h γ ξ ≠ 0)
    (himp : ∀ y z : Fin s → ℤ,
      tupleCongruent p B s k φ
          (fun i => (p ^ h : ℤ) * y i + ξ)
          (fun i => (p ^ h : ℤ) * z i + ξ) →
        tupleCongruent p Q s k ψ y z) :
    residueMassSq p h γ ξ *
        padicAverage p B k (fun α =>
          Ures p Q t s k
            (phaseTwistedTranslatedCoeff p B h k γ φ ξ α) ψ) =
      ∑ η : ZMod (p ^ t),
        residueMassSq p (h + t) γ (refinedResidue p h t ξ η) *
          localFiberMean p B (h + t) s k γ φ (refinedResidue p h t ξ η) := by
  have hUres : ∀ α : Fin k → ZMod (p ^ B),
      Ures p Q t s k
          (phaseTwistedTranslatedCoeff p B h k γ φ ξ α) ψ =
        (residueMassSq p h γ ξ)⁻¹ *
          ∑ η : ZMod (p ^ t),
            residueMassSq p (h + t) γ (refinedResidue p h t ξ η) *
              localFiberMean p Q t s k
                (phaseTwistedTranslatedCoeff p B h k γ φ ξ α) ψ η := by
    intro α
    rw [Ures, phaseTwistedTranslatedCoeff_massSq, if_neg hmξ]
    congr 1
    apply Finset.sum_congr rfl
    intro η hη
    rw [phaseTwistedTranslatedCoeff_residueMassSq]
    rw [translatedCoeff_refinedResidue_massSq]
    rfl
  simp_rw [hUres]
  rw [padicAverage_smul, padicAverage_sum]
  simp_rw [padicAverage_smul]
  have hcancel : residueMassSq p h γ ξ * (residueMassSq p h γ ξ)⁻¹ = 1 :=
    mul_inv_cancel₀ hmξ
  rw [← mul_assoc, hcancel, one_mul]
  apply Finset.sum_congr rfl
  intro η hη
  exact weighted_padicAverage_localFiberMean_phaseTwisted_refined
    p B Q h t s k γ φ ψ ξ η himp

lemma residueMassSq_mul_average_Ures_phaseTwisted_general
    (p B Q h t s k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ ψ : Fin k → Polynomial ℤ) (ξ : ℤ)
    (himp : ∀ y z : Fin s → ℤ,
      tupleCongruent p B s k φ
          (fun i => (p ^ h : ℤ) * y i + ξ)
          (fun i => (p ^ h : ℤ) * z i + ξ) →
        tupleCongruent p Q s k ψ y z) :
    residueMassSq p h γ ξ *
        padicAverage p B k (fun α =>
          Ures p Q t s k
            (phaseTwistedTranslatedCoeff p B h k γ φ ξ α) ψ) =
      ∑ η : ZMod (p ^ t),
        residueMassSq p (h + t) γ (refinedResidue p h t ξ η) *
          localFiberMean p B (h + t) s k γ φ (refinedResidue p h t ξ η) := by
  by_cases hmξ : residueMassSq p h γ ξ = 0
  · have htranslated : translatedCoeff p h γ ξ = 0 := by
      by_contra hne
      have hpos := massSq_pos_of_ne_zero _ hne
      rw [translatedCoeff_massSq, hmξ] at hpos
      exact lt_irrefl 0 hpos
    have hrefined : ∀ η : ZMod (p ^ t),
        residueMassSq p (h + t) γ (refinedResidue p h t ξ η) = 0 := by
      intro η
      rw [← translatedCoeff_refinedResidue_massSq]
      simp [htranslated, residueMassSq]
    simp [hmξ, hrefined]
  · exact residueMassSq_mul_average_Ures_phaseTwisted
      p B Q h t s k γ φ ψ ξ hmξ himp

def refinedResidueToFiber (p h t : ℕ) [Fact p.Prime]
    (ξ : ℤ) (η : ZMod (p ^ t)) :
    ↥(refinementFiber p h (h + t) (Nat.le_add_right h t)
      (ξ : ZMod (p ^ h))) :=
  ⟨refinedResidue p h t ξ η, by
    simp [refinementFiber, refinedResidue_reduces]⟩

lemma refinedResidueToFiber_injective (p h t : ℕ) [Fact p.Prime]
    (ξ : ℤ) : Function.Injective (refinedResidueToFiber p h t ξ) := by
  intro η η' hη
  have href : refinedResidue p h t ξ η = refinedResidue p h t ξ η' :=
    congrArg Subtype.val hη
  have hcast := (affine_cast_eq_refinedResidue_iff
    p h t ξ (η.val : ℤ) η').1 (by simpa [refinedResidue] using href)
  simpa using hcast

def refinedResidueEquiv (p h t : ℕ) [Fact p.Prime] (ξ : ℤ) :
    ZMod (p ^ t) ≃ ↥(refinementFiber p h (h + t) (Nat.le_add_right h t)
      (ξ : ZMod (p ^ h))) := by
  apply Equiv.ofBijective (refinedResidueToFiber p h t ξ)
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨refinedResidueToFiber_injective p h t ξ, ?_⟩
  rw [ZMod.card, Fintype.card_coe,
    refinementFiber_card p h (h + t) (Nat.le_add_right h t)]
  simp

lemma sum_refinedResidue (p h t : ℕ) [Fact p.Prime] (ξ : ℤ)
    (F : ZMod (p ^ (h + t)) → ℝ) :
    ∑ η : ZMod (p ^ t), F (refinedResidue p h t ξ η) =
      ∑ ζ ∈ refinementFiber p h (h + t) (Nat.le_add_right h t)
        (ξ : ZMod (p ^ h)), F ζ := by
  rw [← (refinementFiber p h (h + t) (Nat.le_add_right h t)
    (ξ : ZMod (p ^ h))).sum_attach]
  apply Fintype.sum_equiv (refinedResidueEquiv p h t ξ)
  intro η
  rfl

lemma sum_refinementFibers (p a b : ℕ) [Fact p.Prime] (hab : a ≤ b)
    (F : ZMod (p ^ b) → ℝ) :
    ∑ ξ : ZMod (p ^ a), ∑ ζ ∈ refinementFiber p a b hab ξ, F ζ =
      ∑ ζ : ZMod (p ^ b), F ζ := by
  unfold refinementFiber
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ζ hζ
  simp

lemma average_twisted_terminal_eq_Ures
    (p B Q h t s k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ)
    (ψ : ZMod (p ^ h) → Fin k → Polynomial ℤ)
    (himp : ∀ ξ : ZMod (p ^ h), ∀ y z : Fin s → ℤ,
      tupleCongruent p B s k φ
          (fun i => (p ^ h : ℤ) * y i + (ξ.val : ℤ))
          (fun i => (p ^ h : ℤ) * z i + (ξ.val : ℤ)) →
        tupleCongruent p Q s k (ψ ξ) y z)
    (hM : massSq γ ≠ 0) :
    (massSq γ)⁻¹ * ∑ ξ : ZMod (p ^ h),
        residueMassSq p h γ ξ *
          padicAverage p B k (fun α =>
            Ures p Q t s k
              (phaseTwistedTranslatedCoeff p B h k γ φ (ξ.val : ℤ) α) (ψ ξ)) =
      Ures p B (h + t) s k γ φ := by
  rw [Ures, if_neg hM]
  congr 1
  calc
    (∑ ξ : ZMod (p ^ h),
        residueMassSq p h γ ξ *
          padicAverage p B k (fun α =>
            Ures p Q t s k
              (phaseTwistedTranslatedCoeff p B h k γ φ (ξ.val : ℤ) α) (ψ ξ))) =
      ∑ ξ : ZMod (p ^ h), ∑ η : ZMod (p ^ t),
        residueMassSq p (h + t) γ
            (refinedResidue p h t (ξ.val : ℤ) η) *
          localFiberMean p B (h + t) s k γ φ
            (refinedResidue p h t (ξ.val : ℤ) η) := by
        apply Finset.sum_congr rfl
        intro ξ hξ
        simpa using residueMassSq_mul_average_Ures_phaseTwisted_general
          p B Q h t s k γ φ (ψ ξ) (ξ.val : ℤ) (himp ξ)
    _ = ∑ ξ : ZMod (p ^ h),
        ∑ ζ ∈ refinementFiber p h (h + t) (Nat.le_add_right h t) ξ,
          residueMassSq p (h + t) γ ζ *
            localFiberMean p B (h + t) s k γ φ ζ := by
      apply Finset.sum_congr rfl
      intro ξ hξ
      simpa using sum_refinedResidue p h t (ξ.val : ℤ)
        (fun ζ => residueMassSq p (h + t) γ ζ *
          localFiberMean p B (h + t) s k γ φ ζ)
    _ = ∑ ζ : ZMod (p ^ (h + t)),
        residueMassSq p (h + t) γ ζ *
          localFiberMean p B (h + t) s k γ φ ζ :=
      sum_refinementFibers p h (h + t) (Nat.le_add_right h t) _
    _ = _ := by rfl

lemma natPow_rpow_div (x : ℝ) (a R K : ℕ) (hx : 0 ≤ x) (hR : 0 < R) :
    (x ^ (a * R)) ^ ((K : ℝ) / R) = x ^ (a * K) := by
  have hR0 : (R : ℝ) ≠ 0 := by positivity
  calc
    (x ^ (a * R)) ^ ((K : ℝ) / R) =
        (x ^ ((a * R : ℕ) : ℝ)) ^ ((K : ℝ) / R) := by
          rw [Real.rpow_natCast]
    _ = x ^ (((a * R : ℕ) : ℝ) * ((K : ℝ) / R)) := by
      rw [Real.rpow_mul hx]
    _ = x ^ ((a * K : ℕ) : ℝ) := by
      congr 1
      push_cast
      field_simp
    _ = x ^ (a * K) := Real.rpow_natCast x (a * K)

lemma sum_mixed_pow_le {ι : Type*} [Fintype ι]
    (A B : ι → ℝ) (K R : ℕ) (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (hR : 0 < R) (hRK : R < K) :
    (∑ i, A i ^ (2 * R) * B i ^ (2 * (K - R))) ≤
      (∑ i, A i ^ (2 * K)) ^ ((R : ℝ) / K) *
        (∑ i, B i ^ (2 * K)) ^ (((K - R : ℕ) : ℝ) / K) := by
  have hKR : 0 < K - R := Nat.sub_pos_of_lt hRK
  have hKreal : (0 : ℝ) < K := by exact_mod_cast hR.trans hRK
  have hp : (1 : ℝ) < (K : ℝ) / R := by
    rw [one_lt_div (by positivity : (0 : ℝ) < R)]
    exact_mod_cast hRK
  have hpq : ((K : ℝ) / R).HolderConjugate ((K : ℝ) / (K - R : ℕ)) := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨hp, ?_⟩
    have hR0 : (R : ℝ) ≠ 0 := by positivity
    have hKR0 : ((K - R : ℕ) : ℝ) ≠ 0 := by positivity
    have hK0 : (K : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub hRK.le]
    field_simp
    ring
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
    (f := fun i => A i ^ (2 * R)) (g := fun i => B i ^ (2 * (K - R))) hpq
    (fun i _ => pow_nonneg (hA i) _) (fun i _ => pow_nonneg (hB i) _)
  simpa only [Finset.filter_true, Finset.mem_univ, one_div, inv_div,
    natPow_rpow_div _ 2 R K (hA _) hR,
    natPow_rpow_div _ 2 (K - R) K (hB _) hKR] using hholder

lemma finiteAverage_mixed_pow_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (A B : ι → ℝ) (K R : ℕ) (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (hR : 0 < R) (hRK : R < K) :
    (∑ i, A i ^ (2 * R) * B i ^ (2 * (K - R))) / Fintype.card ι ≤
      ((∑ i, A i ^ (2 * K)) / Fintype.card ι) ^ ((R : ℝ) / K) *
        ((∑ i, B i ^ (2 * K)) / Fintype.card ι) ^
          (((K - R : ℕ) : ℝ) / K) := by
  let D : ℝ := Fintype.card ι
  let SA : ℝ := ∑ i, A i ^ (2 * K)
  let SB : ℝ := ∑ i, B i ^ (2 * K)
  let θ : ℝ := (R : ℝ) / K
  let θ' : ℝ := ((K - R : ℕ) : ℝ) / K
  have hD : 0 < D := by
    dsimp [D]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have hSA : 0 ≤ SA := Finset.sum_nonneg fun i _ => pow_nonneg (hA i) _
  have hSB : 0 ≤ SB := Finset.sum_nonneg fun i _ => pow_nonneg (hB i) _
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hR.trans hRK
  have hθ : 0 ≤ θ := div_nonneg (by positivity) hKpos.le
  have hθ' : 0 ≤ θ' := div_nonneg (by positivity) hKpos.le
  have hθsum : θ + θ' = 1 := by
    dsimp [θ, θ']
    rw [Nat.cast_sub hRK.le]
    have hK0 : (K : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hraw := div_le_div_of_nonneg_right
    (sum_mixed_pow_le A B K R hA hB hR hRK) hD.le
  change _ ≤ (SA / D) ^ θ * (SB / D) ^ θ'
  calc
    _ ≤ (SA ^ θ * SB ^ θ') / D := by simpa [SA, SB, θ, θ', D] using hraw
    _ = (SA / D) ^ θ * (SB / D) ^ θ' := by
      rw [Real.div_rpow hSA hD.le, Real.div_rpow hSB hD.le]
      rw [div_mul_div_comm]
      congr 1
      rw [← Real.rpow_add hD, hθsum, Real.rpow_one]

lemma padicAverage_mixed_moment_le (p B K k a b : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ)
    (ξ : ZMod (p ^ a)) (η : ZMod (p ^ b)) (R : ℕ)
    (hR : 0 < R) (hRK : R < K) :
    padicAverage p B k (fun α =>
        ‖normalizedResidueSum p B a k γ φ α ξ‖ ^ (2 * R) *
          ‖normalizedResidueSum p B b k γ φ α η‖ ^ (2 * K - 2 * R)) ≤
      (localFiberMean p B a K k γ φ ξ) ^ ((R : ℝ) / K) *
        (localFiberMean p B b K k γ φ η) ^ (((K - R : ℕ) : ℝ) / K) := by
  have hsub : 2 * K - 2 * R = 2 * (K - R) := by omega
  rw [hsub]
  unfold padicAverage localFiberMean
  exact finiteAverage_mixed_pow_le
    (fun α : Fin k → ZMod (p ^ B) =>
      ‖normalizedResidueSum p B a k γ φ α ξ‖)
    (fun α : Fin k → ZMod (p ^ B) =>
      ‖normalizedResidueSum p B b k γ φ α η‖)
    K R (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hR hRK

lemma mixedK_le_arith_Ures (p B a b c ν r K k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) (hγ : γ ≠ 0)
    (hR : 0 < triangular r) (hRK : triangular r < K) :
    mixedK p B a b c ν r K k γ φ ≤
      ((triangular r : ℕ) : ℝ) / K * Ures p B a K k γ φ +
        (((K - triangular r : ℕ) : ℝ) / K) * Ures p B b K k γ φ := by
  let R := triangular r
  let θ : ℝ := (R : ℝ) / K
  let θ' : ℝ := ((K - R : ℕ) : ℝ) / K
  have hMpos : 0 < massSq γ := massSq_pos_of_ne_zero γ hγ
  have hM : massSq γ ≠ 0 := hMpos.ne'
  have hθ : 0 ≤ θ := by positivity
  have hθ' : 0 ≤ θ' := by positivity
  have hθsum : θ + θ' = 1 := by
    dsimp [θ, θ']
    rw [Nat.cast_sub hRK.le]
    have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (hR.trans hRK).ne'
    field_simp
    ring
  have hterm : ∀ ξ : ZMod (p ^ a), ∀ η : ZMod (p ^ b),
      (if ((ξ.val : ℕ) : ZMod (p ^ ν)) = (η.val : ZMod (p ^ ν)) then 0
        else residueMassSq p a γ ξ * residueMassSq p b γ η *
          padicAverage p B k (fun α =>
            ‖normalizedResidueSum p B a k γ φ α ξ‖ ^ (2 * R) *
            ‖normalizedResidueSum p B b k γ φ α η‖ ^ (2 * K - 2 * R))) ≤
        residueMassSq p a γ ξ * residueMassSq p b γ η *
          (θ * localFiberMean p B a K k γ φ ξ +
            θ' * localFiberMean p B b K k γ φ η) := by
    intro ξ η
    have havg := padicAverage_mixed_moment_le p B K k a b γ φ ξ η R hR hRK
    have hlocal_nonneg_a : 0 ≤ localFiberMean p B a K k γ φ ξ :=
      padicAverage_nonneg p B k _ fun _ => by positivity
    have hlocal_nonneg_b : 0 ≤ localFiberMean p B b K k γ φ η :=
      padicAverage_nonneg p B k _ fun _ => by positivity
    have hamgm' := Real.geom_mean_le_arith_mean2_weighted hθ hθ'
      hlocal_nonneg_a hlocal_nonneg_b hθsum
    have hbound := havg.trans hamgm'
    by_cases heq : ((ξ.val : ℕ) : ZMod (p ^ ν)) = (η.val : ZMod (p ^ ν))
    · simp [heq, mul_nonneg (mul_nonneg (residueMassSq_nonneg p a γ ξ)
        (residueMassSq_nonneg p b γ η))
        (add_nonneg (mul_nonneg hθ hlocal_nonneg_a)
          (mul_nonneg hθ' hlocal_nonneg_b))]
    · rw [if_neg heq]
      exact mul_le_mul_of_nonneg_left hbound
        (mul_nonneg (residueMassSq_nonneg p a γ ξ)
          (residueMassSq_nonneg p b γ η))
  rw [mixedK, if_neg hM]
  have hsum :
      (∑ ξ : ZMod (p ^ a), ∑ η : ZMod (p ^ b),
        if ((ξ.val : ℕ) : ZMod (p ^ ν)) = (η.val : ZMod (p ^ ν)) then 0
        else residueMassSq p a γ ξ * residueMassSq p b γ η *
          padicAverage p B k (fun α =>
            ‖normalizedResidueSum p B a k γ φ α ξ‖ ^ (2 * R) *
            ‖normalizedResidueSum p B b k γ φ α η‖ ^ (2 * K - 2 * R))) ≤
      ∑ ξ : ZMod (p ^ a), ∑ η : ZMod (p ^ b),
        residueMassSq p a γ ξ * residueMassSq p b γ η *
          (θ * localFiberMean p B a K k γ φ ξ +
            θ' * localFiberMean p B b K k γ φ η) := by
    exact Finset.sum_le_sum fun ξ _ => Finset.sum_le_sum fun η _ => hterm ξ η
  have hdouble :
      (∑ ξ : ZMod (p ^ a), ∑ η : ZMod (p ^ b),
        residueMassSq p a γ ξ * residueMassSq p b γ η *
          (θ * localFiberMean p B a K k γ φ ξ +
            θ' * localFiberMean p B b K k γ φ η)) =
        θ * (∑ ξ : ZMod (p ^ a), residueMassSq p a γ ξ *
          localFiberMean p B a K k γ φ ξ) * massSq γ +
        θ' * massSq γ * (∑ η : ZMod (p ^ b), residueMassSq p b γ η *
          localFiberMean p B b K k γ φ η) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · calc
        (∑ ξ : ZMod (p ^ a), ∑ η : ZMod (p ^ b),
          residueMassSq p a γ ξ * residueMassSq p b γ η *
            (θ * localFiberMean p B a K k γ φ ξ)) =
          ∑ ξ : ZMod (p ^ a),
            (residueMassSq p a γ ξ *
              (θ * localFiberMean p B a K k γ φ ξ)) *
                ∑ η : ZMod (p ^ b), residueMassSq p b γ η := by
            apply Finset.sum_congr rfl
            intro ξ hξ
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro η hη
            ring
        _ = _ := by
          rw [sum_residueMassSq, Finset.mul_sum]
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro ξ hξ
          ring
    · calc
        (∑ ξ : ZMod (p ^ a), ∑ η : ZMod (p ^ b),
          residueMassSq p a γ ξ * residueMassSq p b γ η *
            (θ' * localFiberMean p B b K k γ φ η)) =
          ∑ ξ : ZMod (p ^ a), residueMassSq p a γ ξ *
            (∑ η : ZMod (p ^ b), residueMassSq p b γ η *
              (θ' * localFiberMean p B b K k γ φ η)) := by
            apply Finset.sum_congr rfl
            intro ξ hξ
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro η hη
            ring
        _ = _ := by
          rw [← Finset.sum_mul, sum_residueMassSq, Finset.mul_sum]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro η hη
          ring
  refine (mul_le_mul_of_nonneg_left hsum (sq_nonneg (massSq γ)⁻¹)).trans_eq ?_
  rw [hdouble]
  rw [Ures, if_neg hM, Ures, if_neg hM]
  simp only [localFiberMean, R, θ, θ']
  field_simp [hM]

lemma triangular_cast (r : ℕ) :
    (triangular r : ℝ) = (r : ℝ) * (r + 1) / 2 := by
  rw [triangular, Nat.cast_div (Submission.VMVT.two_dvd_criticalNumerator r)]
  · norm_num
  · norm_num

lemma triangular_pos {r : ℕ} (hr : 0 < r) : 0 < triangular r := by
  have : (0 : ℝ) < triangular r := by rw [triangular_cast]; positivity
  exact_mod_cast this

lemma triangular_lt_criticalIndex {r k : ℕ} (hrk : r < k) :
    triangular r < Submission.VMVT.criticalIndex k := by
  apply_mod_cast (show (triangular r : ℝ) < Submission.VMVT.criticalIndex k from ?_)
  rw [triangular_cast, Submission.VMVT.criticalIndex_cast]
  have hrkreal : (r : ℝ) < k := by exact_mod_cast hrk
  have hprod : 0 < ((k : ℝ) - r) * ((k : ℝ) + r + 1) := by positivity
  nlinarith

lemma normalizationExponent_mem_Icc {r k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k - 1) :
    ((k - 1 : ℕ) / ((r * (k - r) : ℕ) : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  have hrk' : r < k := by omega
  have hkr : 1 ≤ k - r := by omega
  have hden_nat : k - 1 ≤ r * (k - r) := by
    have hrreal : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hkrreal : (1 : ℝ) ≤ ((k - r : ℕ) : ℝ) := by exact_mod_cast hkr
    rw [Nat.cast_sub hrk'.le] at hkrreal
    have hprod : 0 ≤ ((r : ℝ) - 1) * ((k : ℝ) - r - 1) :=
      mul_nonneg (sub_nonneg.mpr hrreal) (sub_nonneg.mpr hkrreal)
    ring_nf at hprod
    have hreal : (((k - 1 : ℕ) : ℝ)) ≤ (r : ℝ) * ((k - r : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub hrk'.le]
      ring_nf
      nlinarith [hprod]
    exact_mod_cast hreal
  have hden : (0 : ℝ) < (r * (k - r) : ℕ) := by positivity
  constructor
  · exact div_nonneg (by positivity) hden.le
  · apply (div_le_one hden).2
    exact_mod_cast hden_nat

lemma mixedK_nonneg (p B a b c ν r s k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) :
    0 ≤ mixedK p B a b c ν r s k γ φ := by
  unfold mixedK
  split
  · exact le_rfl
  · apply mul_nonneg (sq_nonneg _)
    exact Finset.sum_nonneg fun ξ _ => Finset.sum_nonneg fun η _ => by
      split
      · exact le_rfl
      · apply mul_nonneg
          (mul_nonneg (residueMassSq_nonneg p a γ ξ)
            (residueMassSq_nonneg p b γ η))
        exact padicAverage_nonneg p B k _ fun α =>
          mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _)

end Submission.VMVT.Padic
namespace Submission.VMVT.Padic

theorem eventually_lambdaStar_lt_lambda_add {p k : ℕ} [Fact p.Prime]
    (s θ : ℕ) (ε : ℝ) (hk : 0 < k) (hkp : k < p) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      lambdaStar (p := p) (k := k) s θ (1 / (n + 1 : ℝ)) <
        lambda (p := p) (k := k) s θ + ε := by
  apply Filter.eventually_lt_add_pos_of_limsup_le
    (Filter.isBoundedUnder_of_eventually_le (Filter.Eventually.of_forall fun (n : ℕ) =>
      lambdaStar_le s θ (1 / (n + 1 : ℝ)) hk hkp))
    (by unfold lambda; exact le_rfl) hε

theorem exists_small_tau_lambdaStar_lt_lambda_add {p k : ℕ} [Fact p.Prime]
    (s θ : ℕ) (τ ε : ℝ) (hk : 0 < k) (hkp : k < p)
    (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < (1 / (n + 1 : ℝ)) ∧ (1 / (n + 1 : ℝ)) < τ ∧
      lambdaStar (p := p) (k := k) s θ (1 / (n + 1 : ℝ)) <
        lambda (p := p) (k := k) s θ + ε := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (eventually_lambdaStar_lt_lambda_add s θ ε hk hkp hε)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hτ
  let n := N + m
  refine ⟨n, by positivity, ?_, hN n (by simp [n])⟩
  have hdenom : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    norm_cast
    simp [n]
  exact (one_div_le_one_div_of_le (by positivity) hdenom).trans_lt hm
lemma ceil_sub_mul_div (B h k : ℕ) (hk : 0 < k) (hhB : k * h ≤ B) :
    Nat.ceil (((B - k * h : ℕ) : ℝ) / (k : ℝ)) =
      Nat.ceil ((B : ℝ) / (k : ℝ)) - h := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have heq : (((B - k * h : ℕ) : ℝ) / (k : ℝ)) =
      (B : ℝ) / (k : ℝ) - (h : ℝ) := by
    rw [Nat.cast_sub hhB, Nat.cast_mul]
    field_simp
  rw [heq, Nat.ceil_sub_natCast]

lemma RestrictedAdmissible.mul_depth_le_modulus
    (p c k B h H s : ℕ) [Fact p.Prime] (ε τ δ : ℝ)
    (γ : Coeff) (φ : Fin k → Polynomial ℤ)
    (A : RestrictedAdmissible p c k B h H s ε τ δ γ φ)
    (hB : 0 < B) : k * h ≤ B := by
  have hk : 0 < k := A.degree_pos
  have hH : H = Nat.ceil ((B : ℝ) / (k : ℝ)) := A.height_eq
  have hquot : 0 < (B : ℝ) / (k : ℝ) := by positivity
  have hHpos : 0 < H := by rw [hH]; exact Nat.ceil_pos.mpr hquot
  have hδ : 0 < δ := A.tau_pos.trans A.tau_lt_delta
  have hone : (1 - δ) * (H : ℝ) < H := by
    have hHreal : (0 : ℝ) < H := by exact_mod_cast hHpos
    nlinarith
  have hhHreal : (h : ℝ) < H := A.restricted_depth.trans_lt hone
  have hhH : h < H := by exact_mod_cast hhHreal
  have hhpred : h ≤ H - 1 := by omega
  have hpredlt : ((H - 1 : ℕ) : ℝ) < (B : ℝ) / (k : ℝ) := by
    apply (Nat.lt_ceil).mp
    rw [← hH]
    omega
  have hpredBreal : ((k * (H - 1) : ℕ) : ℝ) < B := by
    rw [Nat.cast_mul]
    simpa [mul_comm] using
      (lt_div_iff₀ (by positivity : (0 : ℝ) < k)).mp hpredlt
  have hpredB : k * (H - 1) < B := by exact_mod_cast hpredBreal
  exact (Nat.mul_le_mul_left k hhpred).trans hpredB.le

lemma exists_reduced_modulus_threshold (k T : ℕ) (δ : ℝ)
    (hk : 0 < k) (hδ : 0 < δ) (hδone : δ < 1) :
    ∃ B₀ : ℕ, ∀ B h H : ℕ, B₀ ≤ B →
      H = Nat.ceil ((B : ℝ) / (k : ℝ)) →
      (h : ℝ) ≤ (1 - δ) * H →
      T ≤ B - k * h := by
  obtain ⟨B₀, hB₀⟩ := exists_nat_gt
    (((T : ℝ) + (1 - δ) * k) / δ)
  refine ⟨B₀, ?_⟩
  intro B h H hB hH hh
  have hkreal : (0 : ℝ) < k := by exact_mod_cast hk
  have hBlarge : ((T : ℝ) + (1 - δ) * k) / δ < B :=
    hB₀.trans_le (by exact_mod_cast hB)
  have hquot_nonneg : 0 ≤ (B : ℝ) / (k : ℝ) := by positivity
  have hHlt : (H : ℝ) < (B : ℝ) / (k : ℝ) + 1 := by
    rw [hH]
    exact Nat.ceil_lt_add_one hquot_nonneg
  have hkh_lt : (k : ℝ) * h < (1 - δ) * (B + k) := by
    have honeδ : 0 < 1 - δ := sub_pos.mpr hδone
    have := mul_lt_mul_of_pos_left hHlt honeδ
    have hkh_le : (k : ℝ) * h ≤ (k : ℝ) * ((1 - δ) * H) :=
      mul_le_mul_of_nonneg_left hh hkreal.le
    calc
      (k : ℝ) * h ≤ (k : ℝ) * ((1 - δ) * H) := hkh_le
      _ = (1 - δ) * ((k : ℝ) * H) := by ring
      _ < (1 - δ) * ((k : ℝ) * ((B : ℝ) / k + 1)) := by
        exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hHlt hkreal) honeδ
      _ = (1 - δ) * (B + k) := by field_simp
  have htarget : (T : ℝ) < (B : ℝ) - k * h := by
    have hδB : (T : ℝ) + (1 - δ) * k < δ * B := by
      simpa [mul_comm] using (div_lt_iff₀ hδ).mp hBlarge
    nlinarith
  have hkhBreal : (k * h : ℕ) ≤ B := by
    have : ((k * h : ℕ) : ℝ) < B := by
      exact_mod_cast (show k * h < B by
        by_contra hnot
        have hle : B ≤ k * h := Nat.le_of_not_gt hnot
        have hcast : (B : ℝ) ≤ k * h := by exact_mod_cast hle
        linarith)
    exact (Nat.lt_of_lt_of_le (by exact_mod_cast this) (Nat.le_refl B)).le
  have hcast : (((B - k * h : ℕ) : ℝ)) = (B : ℝ) - k * h := by
    rw [Nat.cast_sub hkhBreal, Nat.cast_mul]
  rw [← hcast] at htarget
  exact_mod_cast htarget.le

lemma U_le_rpow_mul_Ures_of_worstRatio_lt
    (p Q t s k c : ℕ) [Fact p.Prime] (τ q : ℝ)
    (γ : Coeff) (φ : Fin k → Polynomial ℤ)
    (hk : 0 < k) (hkp : k < p) (ht : 0 < t)
    (hγ : γ ≠ 0)
    (hspaced : SpacedSystem p c k φ)
    (hspacing : Nat.ceil (τ * Q) ≤ c)
    (hworst : worstRatio p Q t s k τ < q) :
    U p Q s k γ φ ≤ ((p : ℝ) ^ t) ^ q * Ures p Q t s k γ φ := by
  have hmass : 0 < massSq γ := massSq_pos_of_ne_zero γ hγ
  by_cases hterminal : Ures p Q t s k γ φ = 0
  · have hcoarse := U_le_pow_mul_Ures p Q t s k γ φ hmass
    rw [hterminal, mul_zero] at hcoarse
    have hUzero : U p Q s k γ φ = 0 :=
      le_antisymm hcoarse (U_nonneg p Q s k γ φ)
    simp [hUzero, hterminal]
  have hterminal_pos : 0 < Ures p Q t s k γ φ :=
    lt_of_le_of_ne (Ures_nonneg p Q t s k γ φ) (Ne.symm hterminal)
  let datum : ConcentrationDatum p Q t s k τ :=
    { spacingDepth := c
      coeff := γ
      system := φ
      admissible :=
        { degree_pos := hk
          degree_lt_prime := hkp
          spaced := hspaced
          coeff_ne_zero := hγ }
      spacing := hspacing
      restrictedMean_pos := hterminal_pos }
  have hratio : rawConcentrationRatio p Q t s k γ φ < q :=
    (rawConcentrationRatio_le_worstRatio p Q t s k τ datum).trans_lt hworst
  exact (U_lt_rpow_mul_Ures_of_rawConcentrationRatio_lt
    p Q t s k γ φ q ht hterminal_pos hratio).le

end Submission.VMVT.Padic

namespace Submission.VMVT.Padic

lemma RestrictedAdmissible.depth_lt_height
    (p c k B h H s : ℕ) [Fact p.Prime] (ε τ δ : ℝ)
    (γ : Coeff) (φ : Fin k → Polynomial ℤ)
    (A : RestrictedAdmissible p c k B h H s ε τ δ γ φ)
    (hB : 0 < B) : h < H := by
  have hBreal : (0 : ℝ) < B := by exact_mod_cast hB
  have hkreal : (0 : ℝ) < k := by exact_mod_cast A.degree_pos
  have hquot : 0 < (B : ℝ) / (k : ℝ) := div_pos hBreal hkreal
  have hHpos : 0 < H := by rw [A.height_eq]; exact Nat.ceil_pos.mpr hquot
  have hδ : 0 < δ := A.tau_pos.trans A.tau_lt_delta
  have hone : (1 - δ) * (H : ℝ) < H := by
    have hHreal : (0 : ℝ) < H := by exact_mod_cast hHpos
    nlinarith
  exact_mod_cast A.restricted_depth.trans_lt hone

theorem uniform_restricted_estimate_one (p k s : ℕ) [Fact p.Prime]
    (ε τ δ : ℝ) (hkp : k < p) (hε : 0 < ε) (hτ : 0 < τ)
    (hτδ : τ < δ) (hδ : δ < 1) :
    ∃ B₀ : ℕ, ∀ (B c h H : ℕ) (γ : Coeff) (φ : Fin k → Polynomial ℤ),
        B₀ ≤ B → RestrictedAdmissible p c k B h H s ε τ δ γ φ →
          Ures p B h s k γ φ ≤
            ((p : ℝ) ^ (H - h)) ^
              (lambda (p := p) (k := k) s k + ε) *
                Ures p B H s k γ φ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨0, ?_⟩
    intro B c h H γ φ hB A
    have := A.degree_pos
    omega
  let ε₀ := ε / 3
  have hε₀ : 0 < ε₀ := by positivity
  obtain ⟨n, hτ₀, hτ₀τ, hlambdaStar⟩ :=
    exists_small_tau_lambdaStar_lt_lambda_add s k τ ε₀ hk hkp
      hτ hε₀
  let τ₀ : ℝ := 1 / (n + 1 : ℝ)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    (eventually_worstRatio_lt_lambdaStar_add s k τ₀ ε₀ hk hkp hε₀)
  obtain ⟨Bred, hBred⟩ := exists_reduced_modulus_threshold k T δ hk
    (hτ.trans hτδ) hδ
  refine ⟨max 1 Bred, ?_⟩
  intro B c h H γ φ hB A
  have hBone : 1 ≤ B := (Nat.le_max_left 1 Bred).trans hB
  have hBpos : 0 < B := hBone
  have hmul : k * h ≤ B := RestrictedAdmissible.mul_depth_le_modulus
    p c k B h H s ε τ δ γ φ A hBpos
  have hhH : h < H := RestrictedAdmissible.depth_lt_height
    p c k B h H s ε τ δ γ φ A hBpos
  let Q := B - k * h
  let t := H - h
  have ht : 0 < t := Nat.sub_pos_of_lt hhH
  have hheight : t = Nat.ceil ((Q : ℝ) / (k : ℝ)) := by
    simp only [t, Q]
    rw [ceil_sub_mul_div B h k hk hmul, ← A.height_eq]
  have hQT : T ≤ Q := hBred B h H ((Nat.le_max_right 1 Bred).trans hB)
    A.height_eq A.restricted_depth
  have hworst0 := hT Q hQT
  have hworst : worstRatio p Q t s k τ₀ <
      lambda (p := p) (k := k) s k + ε := by
    rw [← hheight] at hworst0
    have hεsplit : ε₀ + ε₀ < ε := by dsimp [ε₀]; linarith
    linarith
  have hQle : Q ≤ B := Nat.sub_le B (k * h)
  have hspacingReal : τ₀ * (Q : ℝ) ≤ τ * B := by
    have hτ₀le : τ₀ ≤ τ := hτ₀τ.le
    have hQnonneg : (0 : ℝ) ≤ Q := by positivity
    have hτnonneg : 0 ≤ τ := hτ.le
    calc
      τ₀ * (Q : ℝ) ≤ τ * Q := mul_le_mul_of_nonneg_right hτ₀le hQnonneg
      _ ≤ τ * B := mul_le_mul_of_nonneg_left (by exact_mod_cast hQle) hτnonneg
  have hspacing : Nat.ceil (τ₀ * (Q : ℝ)) ≤ c + h :=
    (Nat.ceil_mono hspacingReal).trans (A.depth_large.trans (Nat.le_add_right c h))
  have hc : 0 < c := by
    have hτB : 0 < τ * (B : ℝ) := mul_pos hτ (by exact_mod_cast hBpos)
    have hceil : 0 < Nat.ceil (τ * (B : ℝ)) := Nat.ceil_pos.mpr hτB
    exact lt_of_lt_of_le hceil A.depth_large
  have hM : massSq γ ≠ 0 := (massSq_pos_of_ne_zero γ A.coeff_ne_zero).ne'
  let spec : (ξ : ZMod (p ^ h)) →
      DilationSpec p B c h s k γ φ (ξ.val : ℤ) :=
    fun ξ => dilation_invariant p B c h s k γ φ (ξ.val : ℤ) hc A.spaced
  rw [Ures, if_neg hM]
  have hlocal : ∀ ξ : ZMod (p ^ h),
      residueMassSq p h γ ξ * localFiberMean p B h s k γ φ ξ ≤
        ((p : ℝ) ^ t) ^ (lambda (p := p) (k := k) s k + ε) *
          (residueMassSq p h γ ξ *
            padicAverage p B k (fun α =>
              Ures p Q t s k ((spec ξ).twistedCoeff α) (spec ξ).system)) := by
    intro ξ
    by_cases hmξ : residueMassSq p h γ ξ = 0
    · simp [hmξ]
    have htwisted : ∀ α, (spec ξ).twistedCoeff α ≠ 0 := by
      intro α hzero
      have hmass := (spec ξ).twistedCoeff_massSq α
      rw [hzero, massSq, Finsupp.support_zero, Finset.sum_empty] at hmass
      apply hmξ
      simpa using hmass.symm
    have hpoint : ∀ α, U p Q s k ((spec ξ).twistedCoeff α) (spec ξ).system ≤
        ((p : ℝ) ^ t) ^ (lambda (p := p) (k := k) s k + ε) *
          Ures p Q t s k ((spec ξ).twistedCoeff α) (spec ξ).system := by
      intro α
      exact U_le_rpow_mul_Ures_of_worstRatio_lt p Q t s k (c + h) τ₀
        (lambda (p := p) (k := k) s k + ε) _ _ hk hkp ht
        (htwisted α) (spec ξ).spaced hspacing hworst
    have hmean : localFiberMean p B h s k γ φ ξ =
        padicAverage p B k (fun α =>
          U p Q s k ((spec ξ).twistedCoeff α) (spec ξ).system) := by
      simpa using (spec ξ).localMean_eq
    rw [hmean]
    have havg := padicAverage_mono p B k _ _ hpoint
    rw [padicAverage_smul] at havg
    have hweighted := mul_le_mul_of_nonneg_left havg
      (residueMassSq_nonneg p h γ ξ)
    nlinarith [hweighted]
  have hsum :
      (∑ ξ : ZMod (p ^ h),
        residueMassSq p h γ ξ * localFiberMean p B h s k γ φ ξ) ≤
      ∑ ξ : ZMod (p ^ h),
        ((p : ℝ) ^ t) ^ (lambda (p := p) (k := k) s k + ε) *
          (residueMassSq p h γ ξ *
            padicAverage p B k (fun α =>
              Ures p Q t s k ((spec ξ).twistedCoeff α) (spec ξ).system)) := by
    exact Finset.sum_le_sum fun ξ _ => hlocal ξ
  rw [← Finset.mul_sum] at hsum
  have hterminal := average_twisted_terminal_eq_Ures p B Q h t s k γ φ
    (fun ξ => (spec ξ).system) (fun ξ => (spec ξ).congruence_imp) hM
  have htwist (ξ : ZMod (p ^ h)) (α : Fin k → ZMod (p ^ B)) :
      (spec ξ).twistedCoeff α =
        phaseTwistedTranslatedCoeff p B h k γ φ (ξ.val : ℤ) α := by
    rfl
  change (massSq γ)⁻¹ * ∑ ξ : ZMod (p ^ h),
      residueMassSq p h γ ξ * localFiberMean p B h s k γ φ ξ ≤
    ((p : ℝ) ^ t) ^ (lambda (p := p) (k := k) s k + ε) *
      Ures p B H s k γ φ
  calc
    (massSq γ)⁻¹ * ∑ ξ : ZMod (p ^ h),
        residueMassSq p h γ ξ * localFiberMean p B h s k γ φ ξ ≤
      (massSq γ)⁻¹ *
        (((p : ℝ) ^ t) ^ (lambda (p := p) (k := k) s k + ε) *
          ∑ ξ : ZMod (p ^ h), residueMassSq p h γ ξ *
            padicAverage p B k (fun α =>
              Ures p Q t s k ((spec ξ).twistedCoeff α) (spec ξ).system)) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (massSq_nonneg γ))
    _ = ((p : ℝ) ^ t) ^ (lambda (p := p) (k := k) s k + ε) *
        ((massSq γ)⁻¹ *
          ∑ ξ : ZMod (p ^ h), residueMassSq p h γ ξ *
            padicAverage p B k (fun α =>
              Ures p Q t s k ((spec ξ).twistedCoeff α) (spec ξ).system)) := by ring
    _ = ((p : ℝ) ^ t) ^ (lambda (p := p) (k := k) s k + ε) *
        Ures p B (h + t) s k γ φ := by
      simp_rw [htwist]
      rw [hterminal]
    _ = _ := by rw [show h + t = H by simp [t, Nat.add_sub_of_le hhH.le]]

theorem uniform_restricted_estimate (p k s : ℕ) [Fact p.Prime]
    (ε τ δ : ℝ) (hkp : k < p) (hε : 0 < ε) (hτ : 0 < τ)
    (hτδ : τ < δ) (hδ : δ < 1) :
    ∃ (C : ℝ) (B₀ : ℕ), 0 ≤ C ∧
      ∀ (B c h H : ℕ) (γ : Coeff) (φ : Fin k → Polynomial ℤ),
        B₀ ≤ B → RestrictedAdmissible p c k B h H s ε τ δ γ φ →
          Ures p B h s k γ φ ≤
            C * ((p : ℝ) ^ (H - h)) ^
              (lambda (p := p) (k := k) s k + ε) *
                Ures p B H s k γ φ := by
  obtain ⟨B₀, hB₀⟩ := uniform_restricted_estimate_one
    p k s ε τ δ hkp hε hτ hτδ hδ
  exact ⟨1, B₀, by norm_num, fun B c h H γ φ hB A => by
    simpa using hB₀ B c h H γ φ hB A⟩

theorem uniform_normalizedK_estimate (p k : ℕ) [Fact p.Prime]
    (ε τ δ : ℝ) (hkp : k < p) (hε : 0 < ε) (hτ : 0 < τ)
    (hτδ : τ < δ) (hδ : δ < 1) :
    ∃ (C : ℝ) (B₀ : ℕ), 0 ≤ C ∧
      ∀ (Δ : ℝ) (B c H a b ν r : ℕ) (γ : Coeff)
          (φ : Fin k → Polynomial ℤ),
        0 ≤ Δ →
        Δ ≤ lambda (p := p) (k := k) (Submission.VMVT.criticalIndex k) k + ε →
        B₀ ≤ B →
          MixedAdmissible p c k B H a b ν r
            (Submission.VMVT.criticalIndex k) τ δ γ φ →
          normalizedK p B H a b c ν r (Submission.VMVT.criticalIndex k) k Δ γ φ ≤
            C * ((p : ℝ) ^ H) ^
              ((lambda (p := p) (k := k) (Submission.VMVT.criticalIndex k) k + ε - Δ) *
                ((k - 1 : ℕ) / ((r * (k - r) : ℕ) : ℝ))) := by
  let K := Submission.VMVT.criticalIndex k
  obtain ⟨B₀, hrestricted⟩ := uniform_restricted_estimate_one
    p k K ε τ δ hkp hε hτ hτδ hδ
  refine ⟨1, B₀, by norm_num, ?_⟩
  intro Δ B c H a b ν r γ φ hΔ hΔq hB A
  have hr : 1 ≤ r := A.rank_pos
  have hrk : r ≤ k - 1 := A.rank_le
  have hrk' : r < k := by omega
  have hR : 0 < triangular r := triangular_pos hr
  have hRK : triangular r < K := triangular_lt_criticalIndex hrk'
  have haMax : (a : ℝ) ≤ max (a : ℝ) (b : ℝ) := le_max_left _ _
  have hbMax : (b : ℝ) ≤ max (a : ℝ) (b : ℝ) := le_max_right _ _
  have haHreal : (a : ℝ) ≤ (1 - δ) * H := haMax.trans A.terminal_depth
  have hbHreal : (b : ℝ) ≤ (1 - δ) * H := hbMax.trans A.terminal_depth
  let Aa : RestrictedAdmissible p c k B a H K ε τ δ γ φ :=
    { toBaseAdmissible := A.toBaseAdmissible
      epsilon_pos := hε
      tau_pos := hτ
      tau_lt_delta := hτδ
      delta_lt_one := hδ
      height_eq := A.height_eq
      depth_large := A.depth_large
      restricted_depth := haHreal
      terminalMean_pos := A.terminalMean_pos }
  let Ab : RestrictedAdmissible p c k B b H K ε τ δ γ φ :=
    { toBaseAdmissible := A.toBaseAdmissible
      epsilon_pos := hε
      tau_pos := hτ
      tau_lt_delta := hτδ
      delta_lt_one := hδ
      height_eq := A.height_eq
      depth_large := A.depth_large
      restricted_depth := hbHreal
      terminalMean_pos := A.terminalMean_pos }
  have ha := hrestricted B c a H γ φ hB Aa
  have hb := hrestricted B c b H γ φ hB Ab
  let q := lambda (p := p) (k := k) K k + ε
  let P := ((p : ℝ) ^ H) ^ q
  have hq : 0 ≤ q := add_nonneg
    (lambda_nonneg K k A.degree_pos hkp) hε.le
  have hpone : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hPa : ((p : ℝ) ^ (H - a)) ^ q ≤ P :=
    Real.rpow_le_rpow (by positivity)
      (pow_le_pow_right₀ hpone (Nat.sub_le H a)) hq
  have hPb : ((p : ℝ) ^ (H - b)) ^ q ≤ P :=
    Real.rpow_le_rpow (by positivity)
      (pow_le_pow_right₀ hpone (Nat.sub_le H b)) hq
  have hterminal_nonneg := Ures_nonneg p B H K k γ φ
  have haP : Ures p B a K k γ φ ≤ P * Ures p B H K k γ φ :=
    ha.trans (mul_le_mul_of_nonneg_right hPa hterminal_nonneg)
  have hbP : Ures p B b K k γ φ ≤ P * Ures p B H K k γ φ :=
    hb.trans (mul_le_mul_of_nonneg_right hPb hterminal_nonneg)
  have hmix := mixedK_le_arith_Ures p B a b c ν r K k γ φ
    A.coeff_ne_zero hR hRK
  let θ : ℝ := (triangular r : ℕ) / (K : ℝ)
  let θ' : ℝ := ((K - triangular r : ℕ) : ℝ) / K
  have hθ : 0 ≤ θ := by positivity
  have hθ' : 0 ≤ θ' := by positivity
  have hθsum : θ + θ' = 1 := by
    dsimp [θ, θ']
    rw [Nat.cast_sub hRK.le]
    have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (hR.trans hRK).ne'
    field_simp
    ring
  have hmixP : mixedK p B a b c ν r K k γ φ ≤
      P * Ures p B H K k γ φ := by
    have haW := mul_le_mul_of_nonneg_left haP hθ
    have hbW := mul_le_mul_of_nonneg_left hbP hθ'
    dsimp [θ, θ'] at haW hbW
    calc
      mixedK p B a b c ν r K k γ φ ≤
          ((triangular r : ℕ) : ℝ) / K * Ures p B a K k γ φ +
            (((K - triangular r : ℕ) : ℝ) / K) * Ures p B b K k γ φ := hmix
      _ ≤ θ * (P * Ures p B H K k γ φ) +
          θ' * (P * Ures p B H K k γ φ) := by
            dsimp [θ, θ']
            exact add_le_add haW hbW
      _ = P * Ures p B H K k γ φ := by rw [← add_mul, hθsum, one_mul]
  have hterminal : 0 < Ures p B H K k γ φ := A.terminalMean_pos
  let Q : ℝ := (p : ℝ) ^ H
  have hQpos : 0 < Q := by dsimp [Q]; positivity
  have hshift : 0 ≤ q - Δ := sub_nonneg.mpr hΔq
  have hdenpos : 0 < Q ^ Δ * Ures p B H K k γ φ :=
    mul_pos (Real.rpow_pos_of_pos hQpos Δ) hterminal
  have hratio_nonneg : 0 ≤ mixedK p B a b c ν r K k γ φ /
      (Q ^ Δ * Ures p B H K k γ φ) := div_nonneg
    (mixedK_nonneg p B a b c ν r K k γ φ) hdenpos.le
  have hratio : mixedK p B a b c ν r K k γ φ /
      (Q ^ Δ * Ures p B H K k γ φ) ≤ Q ^ (q - Δ) := by
    apply (div_le_iff₀ hdenpos).2
    calc
      mixedK p B a b c ν r K k γ φ ≤
          P * Ures p B H K k γ φ := hmixP
      _ = Q ^ (q - Δ) * (Q ^ Δ * Ures p B H K k γ φ) := by
        rw [← mul_assoc, ← Real.rpow_add hQpos]
        congr 2
        simp [P, Q]
  have he := normalizationExponent_mem_Icc hr hrk
  have hdenEq : (p : ℝ) ^ (Δ * (H : ℝ)) = Q ^ Δ := by
    symm
    calc
      Q ^ Δ = (((p : ℝ) ^ (H : ℝ)) : ℝ) ^ Δ := by
        rw [Real.rpow_natCast]
      _ = (p : ℝ) ^ ((H : ℝ) * Δ) :=
        (Real.rpow_mul (x := (p : ℝ)) (by positivity) (H : ℝ) Δ).symm
      _ = (p : ℝ) ^ (Δ * (H : ℝ)) := by ring_nf
  change normalizedK p B H a b c ν r K k Δ γ φ ≤
    1 * ((p : ℝ) ^ H) ^
      ((lambda (p := p) (k := k) K k + ε - Δ) *
        ((k - 1 : ℕ) / ((r * (k - r) : ℕ) : ℝ)))
  unfold normalizedK
  rw [hdenEq, if_neg hdenpos.ne']
  simp only [one_mul]
  calc
    (mixedK p B a b c ν r K k γ φ /
        (Q ^ Δ * Ures p B H K k γ φ)) ^
        ((k - 1 : ℕ) / ((r * (k - r) : ℕ) : ℝ)) ≤
      (Q ^ (q - Δ)) ^
        ((k - 1 : ℕ) / ((r * (k - r) : ℕ) : ℝ)) :=
        Real.rpow_le_rpow hratio_nonneg hratio he.1
    _ = ((p : ℝ) ^ H) ^
        ((lambda (p := p) (k := k) K k + ε - Δ) *
          ((k - 1 : ℕ) / ((r * (k - r) : ℕ) : ℝ))) := by
      rw [Real.rpow_mul hQpos.le]

end Submission.VMVT.Padic
