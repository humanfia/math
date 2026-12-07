import Submission.PeriodFinite
import Submission.PeriodOrbit

namespace Submission.UniformPeriod

open NumberField
open scoped ZMod

theorem algebraicPeriodOrbit_card_le_four_of_small_dilation_orbit
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) (S : Finset (ZMod p))
    (hnonempty : S.Nonempty) (hproper : S.card < p)
    (hhouse : house (PeriodOrbit.algebraicPeriod (K := K) p m S) <
      (76 : ℝ) / 33)
    (hsmall : PeriodEnergy.belowHouseFourthMomentThreshold S →
      (PeriodEnergy.nonzeroDilationOrbit S).card ≤ 4) :
    (PeriodOrbit.algebraicPeriodOrbit (K := K) p m S).card ≤ 4 := by
  let ι : K →+* ℂ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  have hupper (q : ZMod p) (hq : q ≠ 0) :
      ‖PeriodEnergy.periodValue (Cassels.phaseRoot_isPrimitive p m ι) S q‖ <
        (76 : ℝ) / 33 :=
    PeriodOrbit.periodValue_norm_lt_of_algebraicPeriod_house_lt
      p m hpm S hhouse ι q hq
  have hthreshold :=
    PeriodEnergy.belowHouseFourthMomentThreshold_of_period_norm_lt
      (Cassels.phaseRoot_isPrimitive p m ι) S hnonempty hproper hupper
  exact (PeriodOrbit.algebraicPeriodOrbit_card_le_nonzeroDilationOrbit_card
    (K := K) p m S).trans (hsmall hthreshold)

lemma five_le_algebraicPeriodOrbit_card
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m]
    [IsCyclotomicExtension {p * m} ℚ K]
    (S : Finset (ZMod p)) (g a b c : K ≃ₐ[ℚ] K)
    (hg : g (PeriodOrbit.algebraicPeriod (K := K) p m S) ≠
      PeriodOrbit.algebraicPeriod (K := K) p m S)
    (ha : a (PeriodOrbit.algebraicPeriod (K := K) p m S) ≠
      PeriodOrbit.algebraicPeriod (K := K) p m S)
    (hag : a (PeriodOrbit.algebraicPeriod (K := K) p m S) ≠
      g (PeriodOrbit.algebraicPeriod (K := K) p m S))
    (hb : b (PeriodOrbit.algebraicPeriod (K := K) p m S) ≠
      PeriodOrbit.algebraicPeriod (K := K) p m S)
    (hbg : b (PeriodOrbit.algebraicPeriod (K := K) p m S) ≠
      g (PeriodOrbit.algebraicPeriod (K := K) p m S))
    (hba : b (PeriodOrbit.algebraicPeriod (K := K) p m S) ≠
      a (PeriodOrbit.algebraicPeriod (K := K) p m S))
    (hc : c (PeriodOrbit.algebraicPeriod (K := K) p m S) ≠
      PeriodOrbit.algebraicPeriod (K := K) p m S)
    (hcg : c (PeriodOrbit.algebraicPeriod (K := K) p m S) ≠
      g (PeriodOrbit.algebraicPeriod (K := K) p m S))
    (hca : c (PeriodOrbit.algebraicPeriod (K := K) p m S) ≠
      a (PeriodOrbit.algebraicPeriod (K := K) p m S))
    (hcb : c (PeriodOrbit.algebraicPeriod (K := K) p m S) ≠
      b (PeriodOrbit.algebraicPeriod (K := K) p m S)) :
    5 ≤ (PeriodOrbit.algebraicPeriodOrbit (K := K) p m S).card := by
  classical
  let A : K := PeriodOrbit.algebraicPeriod (K := K) p m S
  let T : Finset K := {A, g A, a A, b A, c A}
  have hTcard : T.card = 5 := by
    dsimp [T, A]
    simp [Ne.symm hg, Ne.symm ha, Ne.symm hag, Ne.symm hb, Ne.symm hbg,
      Ne.symm hba, Ne.symm hc, Ne.symm hcg, Ne.symm hca, Ne.symm hcb]
  have hsubset : T ⊆
      PeriodOrbit.algebraicPeriodOrbit (K := K) p m S := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp [A]⟩
    · exact Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
  rw [← hTcard]
  exact Finset.card_le_card hsubset

theorem no_five_images_of_uniform_squarefree
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) {β d : K}
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (D : Finset (ZMod p)) (hDneg : PeriodEnergy.NegationStable D)
    (hperiod : ∀ S : Finset (ZMod p),
      PeriodEnergy.NegationStable S → S.card = D.card →
      house (PeriodOrbit.algebraicPeriod (K := K) p m S) < (76 : ℝ) / 33 →
        (PeriodOrbit.algebraicPeriodOrbit (K := K) p m S).card ≤ 4)
    (hdroot : IsOfFinOrder d)
    (hformula : β = ∑ r ∈ D,
      Cassels.squarefreeWeight (K := K) p m r * d)
    (g a b c : K ≃ₐ[ℚ] K)
    (hg_ne : g β ≠ β) (ha_ne : a β ≠ β) (hag_ne : a β ≠ g β)
    (hb_ne : b β ≠ β) (hbg_ne : b β ≠ g β) (hba_ne : b β ≠ a β)
    (hc_ne : c β ≠ β) (hcg_ne : c β ≠ g β)
    (hca_ne : c β ≠ a β) (hcb_ne : c β ≠ b β) : False := by
  let E : Finset (ZMod p) :=
    PeriodEnergy.dilate (Cassels.excludedPhase p m) D
  let A : K := PeriodOrbit.algebraicPeriod (K := K) p m E
  have hAweight :
      (∑ r ∈ D, Cassels.squarefreeWeight (K := K) p m r) = A := by
    simpa only [E, A] using
      PeriodOrbit.sum_squarefreeWeight_eq_algebraicPeriod_dilate
        (K := K) p m hpm D
  have hβA : β = A * d := by
    calc
      β = ∑ r ∈ D, Cassels.squarefreeWeight (K := K) p m r * d := hformula
      _ = (∑ r ∈ D, Cassels.squarefreeWeight (K := K) p m r) * d := by
        rw [Finset.sum_mul]
      _ = A * d := by rw [hAweight]
  have hβ_ne : β ≠ 0 := by
    intro hβ
    apply hg_ne
    rw [hβ, map_zero]
  have hd_ne : d ≠ 0 := by
    obtain ⟨k, hk, hdk⟩ := isOfFinOrder_iff_pow_eq_one.mp hdroot
    intro hd
    subst d
    simp [Nat.ne_zero_iff_zero_lt.mpr hk] at hdk
  have hA_ne : A ≠ 0 := by
    intro hA
    apply hβ_ne
    rw [hβA, hA, zero_mul]
  have hEneg : PeriodEnergy.NegationStable E :=
    PeriodOrbit.dilate_negationStable
      (Cassels.excludedPhase p m) D hDneg
  have hEcard : E.card = D.card :=
    PeriodOrbit.dilate_card_eq (Cassels.excludedPhase p m)
      (Cassels.excludedPhase_ne_zero p m hpm) D
  have hA_real : A ∈ NumberField.maximalRealSubfield K :=
    PeriodOrbit.algebraicPeriod_mem_maximalRealSubfield_of_negationStable
      p m E hEneg
  have hd_eq : d = A⁻¹ * β := by
    rw [hβA]
    field_simp [hA_ne]
  have hd_real : d ∈ NumberField.maximalRealSubfield K := by
    rw [hd_eq]
    exact mul_mem (inv_mem hA_real) hβ_real
  let ι : K →+* ℂ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  have hhouse_eq : house β = house A := by
    calc
      house β = house (d * A) := by rw [hβA]; congr 1; ring
      _ = house A := Cassels.house_mul_eq_of_isOfFinOrder hdroot
  have hhouseA : house A < (76 : ℝ) / 33 := by
    rw [← hhouse_eq]
    exact hβ_bounds.2
  have horbit_le :
      (PeriodOrbit.algebraicPeriodOrbit (K := K) p m E).card ≤ 4 := by
    exact hperiod E hEneg hEcard hhouseA
  rcases Cassels.eq_one_or_neg_one_of_isOfFinOrder_of_real
      hd_real hdroot ι with hd | hd
  · have hβeq : β = A := by simpa [hd] using hβA
    rw [hβeq] at hg_ne ha_ne hag_ne hb_ne hbg_ne hba_ne hc_ne hcg_ne hca_ne hcb_ne
    have horbit_ge := five_le_algebraicPeriodOrbit_card p m E g a b c
      hg_ne ha_ne hag_ne hb_ne hbg_ne hba_ne hc_ne hcg_ne hca_ne hcb_ne
    omega
  · have hβeq : β = -A := by simpa [hd] using hβA
    rw [hβeq] at hg_ne ha_ne hag_ne hb_ne hbg_ne hba_ne hc_ne hcg_ne hca_ne hcb_ne
    simp only [map_neg] at hg_ne ha_ne hag_ne hb_ne hbg_ne hba_ne hc_ne hcg_ne hca_ne hcb_ne
    have hgA : g A ≠ A := fun h => hg_ne (congrArg Neg.neg h)
    have haA : a A ≠ A := fun h => ha_ne (congrArg Neg.neg h)
    have hagA : a A ≠ g A := fun h => hag_ne (congrArg Neg.neg h)
    have hbA : b A ≠ A := fun h => hb_ne (congrArg Neg.neg h)
    have hbgA : b A ≠ g A := fun h => hbg_ne (congrArg Neg.neg h)
    have hbaA : b A ≠ a A := fun h => hba_ne (congrArg Neg.neg h)
    have hcA : c A ≠ A := fun h => hc_ne (congrArg Neg.neg h)
    have hcgA : c A ≠ g A := fun h => hcg_ne (congrArg Neg.neg h)
    have hcaA : c A ≠ a A := fun h => hca_ne (congrArg Neg.neg h)
    have hcbA : c A ≠ b A := fun h => hcb_ne (congrArg Neg.neg h)
    have horbit_ge := five_le_algebraicPeriodOrbit_card p m E g a b c
      hgA haA hagA hbA hbgA hbaA hcA hcgA hcaA hcbA
    omega

end Submission.UniformPeriod
