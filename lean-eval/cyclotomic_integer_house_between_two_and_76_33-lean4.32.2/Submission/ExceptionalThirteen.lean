import Submission.PeriodOrbit

namespace Submission.ExceptionalThirteen

open NumberField
open scoped ZMod

lemma five_le_algebraicPeriodOrbit_card
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {13 * m} ℚ K]
    (S : Finset (ZMod 13)) (g a b c : K ≃ₐ[ℚ] K)
    (hg : g (PeriodOrbit.algebraicPeriod (K := K) 13 m S) ≠
      PeriodOrbit.algebraicPeriod (K := K) 13 m S)
    (ha : a (PeriodOrbit.algebraicPeriod (K := K) 13 m S) ≠
      PeriodOrbit.algebraicPeriod (K := K) 13 m S)
    (hag : a (PeriodOrbit.algebraicPeriod (K := K) 13 m S) ≠
      g (PeriodOrbit.algebraicPeriod (K := K) 13 m S))
    (hb : b (PeriodOrbit.algebraicPeriod (K := K) 13 m S) ≠
      PeriodOrbit.algebraicPeriod (K := K) 13 m S)
    (hbg : b (PeriodOrbit.algebraicPeriod (K := K) 13 m S) ≠
      g (PeriodOrbit.algebraicPeriod (K := K) 13 m S))
    (hba : b (PeriodOrbit.algebraicPeriod (K := K) 13 m S) ≠
      a (PeriodOrbit.algebraicPeriod (K := K) 13 m S))
    (hc : c (PeriodOrbit.algebraicPeriod (K := K) 13 m S) ≠
      PeriodOrbit.algebraicPeriod (K := K) 13 m S)
    (hcg : c (PeriodOrbit.algebraicPeriod (K := K) 13 m S) ≠
      g (PeriodOrbit.algebraicPeriod (K := K) 13 m S))
    (hca : c (PeriodOrbit.algebraicPeriod (K := K) 13 m S) ≠
      a (PeriodOrbit.algebraicPeriod (K := K) 13 m S))
    (hcb : c (PeriodOrbit.algebraicPeriod (K := K) 13 m S) ≠
      b (PeriodOrbit.algebraicPeriod (K := K) 13 m S)) :
    5 ≤ (PeriodOrbit.algebraicPeriodOrbit (K := K) 13 m S).card := by
  classical
  let A : K := PeriodOrbit.algebraicPeriod (K := K) 13 m S
  let T : Finset K := {A, g A, a A, b A, c A}
  have hTcard : T.card = 5 := by
    dsimp [T, A]
    simp [Ne.symm hg, Ne.symm ha, Ne.symm hag, Ne.symm hb, Ne.symm hbg,
      Ne.symm hba, Ne.symm hc, Ne.symm hcg, Ne.symm hca, Ne.symm hcb]
  have hsubset : T ⊆ PeriodOrbit.algebraicPeriodOrbit (K := K) 13 m S := by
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

theorem no_five_images_of_uniform_squarefree_thirteen
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 13)]
    [IsCyclotomicExtension {13 * m} ℚ K]
    (hpm : Nat.Coprime 13 m) {β d : K}
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (D : Finset (ZMod 13)) (hDneg : PeriodEnergy.NegationStable D)
    (hDcard : D.card = 5 ∨ D.card = 6 ∨ D.card = 7)
    (hdroot : IsOfFinOrder d)
    (hformula : β = ∑ r ∈ D,
      Cassels.squarefreeWeight (K := K) 13 m r * d)
    (g a b c : K ≃ₐ[ℚ] K)
    (hg_ne : g β ≠ β) (ha_ne : a β ≠ β) (hag_ne : a β ≠ g β)
    (hb_ne : b β ≠ β) (hbg_ne : b β ≠ g β) (hba_ne : b β ≠ a β)
    (hc_ne : c β ≠ β) (hcg_ne : c β ≠ g β)
    (hca_ne : c β ≠ a β) (hcb_ne : c β ≠ b β) : False := by
  letI : NeZero 13 := ⟨by norm_num⟩
  let E : Finset (ZMod 13) :=
    PeriodEnergy.dilate (Cassels.excludedPhase 13 m) D
  let A : K := PeriodOrbit.algebraicPeriod (K := K) 13 m E
  have hAweight :
      (∑ r ∈ D, Cassels.squarefreeWeight (K := K) 13 m r) = A := by
    simpa only [E, A] using
      PeriodOrbit.sum_squarefreeWeight_eq_algebraicPeriod_dilate
        (K := K) 13 m hpm D
  have hβA : β = A * d := by
    calc
      β = ∑ r ∈ D, Cassels.squarefreeWeight (K := K) 13 m r * d := hformula
      _ = (∑ r ∈ D, Cassels.squarefreeWeight (K := K) 13 m r) * d := by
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
      (Cassels.excludedPhase 13 m) D hDneg
  have hEcard : E.card = D.card :=
    PeriodOrbit.dilate_card_eq (Cassels.excludedPhase 13 m)
      (Cassels.excludedPhase_ne_zero 13 m hpm) D
  have hA_real : A ∈ NumberField.maximalRealSubfield K := by
    exact PeriodOrbit.algebraicPeriod_mem_maximalRealSubfield_of_negationStable
      13 m E hEneg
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
  rcases Cassels.eq_one_or_neg_one_of_isOfFinOrder_of_real
      hd_real hdroot ι with hd | hd
  · have hβeq : β = A := by simpa [hd] using hβA
    have horbit_le := PeriodOrbit.algebraicPeriodOrbit_card_le_four_thirteen
      (K := K) m hpm E hEneg (by simpa [hEcard] using hDcard) hhouseA
    rw [hβeq] at hg_ne ha_ne hag_ne hb_ne hbg_ne hba_ne hc_ne hcg_ne hca_ne hcb_ne
    have horbit_ge := five_le_algebraicPeriodOrbit_card m E g a b c
      hg_ne ha_ne hag_ne hb_ne hbg_ne hba_ne hc_ne hcg_ne hca_ne hcb_ne
    omega
  · have hβeq : β = -A := by simpa [hd] using hβA
    have horbit_le := PeriodOrbit.algebraicPeriodOrbit_card_le_four_thirteen
      (K := K) m hpm E hEneg (by simpa [hEcard] using hDcard) hhouseA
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
    have horbit_ge := five_le_algebraicPeriodOrbit_card m E g a b c
      hgA haA hagA hbA hbgA hbaA hcA hcgA hcaA hcbA
    omega

end Submission.ExceptionalThirteen
