import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.Tactic

namespace Submission.Helpers

open NumberField

lemma cyclotomic_finrank_eq_one_of_le_two {K : Type*} [Field K] [NumberField K]
    [Algebra ℚ K] (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    (hn : n ≤ 2) : Module.finrank ℚ K = 1 := by
  rw [IsCyclotomicExtension.finrank K
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))]
  interval_cases n
  · exact (NeZero.ne 0 rfl).elim
  · exact Nat.totient_one
  · exact Nat.totient_two

lemma cyclotomic_algebraMap_bijective_of_le_two {K : Type*} [Field K]
    [NumberField K] [Algebra ℚ K] (n : ℕ) [NeZero n]
    [IsCyclotomicExtension {n} ℚ K] (hn : n ≤ 2) :
    Function.Bijective (algebraMap ℚ K) :=
  Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
    (cyclotomic_finrank_eq_one_of_le_two (K := K) n hn)

lemma no_int_abs_between_two_and_76_33 (z : ℤ) :
    ¬ (2 < ((|z| : ℤ) : ℝ) ∧ ((|z| : ℤ) : ℝ) < (76 : ℝ) / 33) := by
  intro h
  have hz2 : (2 : ℤ) < |z| := by
    exact_mod_cast h.1
  have hz3 : (3 : ℤ) ≤ |z| := by
    omega
  have hz3r : (3 : ℝ) ≤ ((|z| : ℤ) : ℝ) := by
    exact_mod_cast hz3
  nlinarith [h.2]

lemma embedding_fixed_by_conj_of_mem_maximalRealSubfield
    {K : Type*} [Field K] [NumberField K] {β : K}
    (hβ_real : β ∈ NumberField.maximalRealSubfield K) (σ : K →+* ℂ) :
    star (σ β) = σ β :=
  (NumberField.mem_maximalRealSubfield_iff β).mp hβ_real σ

lemma embedding_im_eq_zero_of_mem_maximalRealSubfield
    {K : Type*} [Field K] [NumberField K] {β : K}
    (hβ_real : β ∈ NumberField.maximalRealSubfield K) (σ : K →+* ℂ) :
    (σ β).im = 0 := by
  exact Complex.conj_eq_iff_im.mp
    (embedding_fixed_by_conj_of_mem_maximalRealSubfield hβ_real σ)

lemma embedding_norm_lt_of_house_lt
    {K : Type*} [Field K] [NumberField K] {β : K} {B : ℝ}
    (hβ_house : house β < B) (σ : K →+* ℂ) : ‖σ β‖ < B :=
  lt_of_le_of_lt (NumberField.norm_embedding_le_house β σ) hβ_house

lemma real_conjugates_bounded_of_house_between_two_and_76_33
    {K : Type*} [Field K] [NumberField K] {β : K}
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33) :
    ∀ σ : K →+* ℂ, star (σ β) = σ β ∧ ‖σ β‖ < (76 : ℝ) / 33 := by
  intro σ
  exact ⟨embedding_fixed_by_conj_of_mem_maximalRealSubfield hβ_real σ,
    embedding_norm_lt_of_house_lt hβ_bounds.2 σ⟩

lemma cyclotomic_aut_comm
    {K : Type*} [Field K] [NumberField K] [alg : Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    (σ τ : K ≃ₐ[ℚ] K) : σ * τ = τ * σ := by
  have halg : alg = (DivisionRing.toRatAlgebra : Algebra ℚ K) :=
    Subsingleton.elim _ _
  cases halg
  apply (IsCyclotomicExtension.Rat.galEquivZMod n K).injective
  simpa using mul_comm
    ((IsCyclotomicExtension.Rat.galEquivZMod n K) σ)
    ((IsCyclotomicExtension.Rat.galEquivZMod n K) τ)

lemma exists_aut_comp_eq_embedding
    {K : Type*} [Field K] [NumberField K] [alg : Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    (ι σ : K →+* ℂ) :
    ∃ g : K ≃ₐ[ℚ] K, ι.comp g.toRingHom = σ := by
  have halg : alg = (DivisionRing.toRatAlgebra : Algebra ℚ K) :=
    Subsingleton.elim _ _
  cases halg
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  let f : (K ≃ₐ[ℚ] K) → (K →+* ℂ) := fun g => ι.comp g.toRingHom
  have hf_inj : Function.Injective f := by
    intro g h hgh
    apply AlgEquiv.ext
    intro x
    apply ι.injective
    exact DFunLike.congr_fun hgh x
  have hcard : Fintype.card (K ≃ₐ[ℚ] K) = Fintype.card (K →+* ℂ) := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank,
      NumberField.Embeddings.card]
  have hf_surj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩ |>.2
  exact hf_surj σ

lemma house_algEquiv {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (g : K ≃ₐ[ℚ] K) (x : K) : house (g x) = house x := by
  apply le_antisymm
  · obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset (K →+* ℂ)).Nonempty)
      (fun σ : K →+* ℂ => ‖σ (g x)‖₊)
    calc
      house (g x) = ‖σ (g x)‖ := by rw [NumberField.house_eq_sup', hσ]; rfl
      _ = ‖(σ.comp g.toRingHom) x‖ := rfl
      _ ≤ house x := NumberField.norm_embedding_le_house x (σ.comp g.toRingHom)
  · obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset (K →+* ℂ)).Nonempty)
      (fun σ : K →+* ℂ => ‖σ x‖₊)
    let τ : K →+* ℂ := σ.comp g.symm.toRingHom
    have hτ : τ (g x) = σ x := by simp [τ]
    calc
      house x = ‖σ x‖ := by rw [NumberField.house_eq_sup', hσ]; rfl
      _ = ‖τ (g x)‖ := by rw [hτ]
      _ ≤ house (g x) := NumberField.norm_embedding_le_house (g x) τ

lemma eq_two_or_neg_two_of_mem_maximalRealSubfield_of_house_eq_two
    {K : Type*} [Field K] [NumberField K] {γ : K}
    (hγ_real : γ ∈ NumberField.maximalRealSubfield K)
    (hγ_house : house γ = 2) : γ = 2 ∨ γ = -2 := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty : (Finset.univ : Finset (K →+* ℂ)).Nonempty)
    (fun σ : K →+* ℂ => ‖σ γ‖₊)
  have hnorm : ‖σ γ‖ = 2 := by
    calc
      ‖σ γ‖ = house γ := by
        rw [NumberField.house_eq_sup', hσ]
        rfl
      _ = 2 := hγ_house
  have him : (σ γ).im = 0 :=
    embedding_im_eq_zero_of_mem_maximalRealSubfield hγ_real σ
  have hreal : σ γ = ((σ γ).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using him
  have habs : |(σ γ).re| = 2 := by
    rw [hreal, Complex.norm_real, Real.norm_eq_abs] at hnorm
    exact hnorm
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).mp habs with hre | hre
  · left
    apply σ.injective
    change σ γ = σ (2 : K)
    rw [hreal, hre]
    exact (map_ofNat σ 2).symm
  · right
    apply σ.injective
    change σ γ = σ (-2 : K)
    rw [hreal, hre]
    rw [map_neg, map_ofNat]
    norm_num

lemma cyclotomic_integer_house_between_two_and_76_33_of_le_two
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K] (hn : n ≤ 2)
    {β : K} (hβ_int : IsIntegral ℤ β) :
    (2 < house β ∧ house β < (76 : ℝ) / 33) →
      house β = (Real.sqrt 7 + Real.sqrt 3) / 2 ∨
      house β = Real.sqrt 5 ∨
      house β = 1 + 2 * Real.cos (2 * Real.pi / 7) ∨
      house β = (1 + Real.sqrt 5) / Real.sqrt 2 ∨
      house β = (1 + Real.sqrt 13) / 2 := by
  intro hβ_house
  exfalso
  obtain ⟨q, hq⟩ :=
    (cyclotomic_algebraMap_bijective_of_le_two (K := K) n hn).2 β
  rw [← hq] at hβ_int hβ_house
  have hq_int : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (A := ℚ) (B := K)
      (FaithfulSMul.algebraMap_injective ℚ K)).mp hβ_int
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
  rw [← hz] at hβ_house
  rw [show (algebraMap ℚ K) ((algebraMap ℤ ℚ) z) = (z : K) by norm_num,
    NumberField.house_intCast (K := K) z] at hβ_house
  exact no_int_abs_between_two_and_76_33 z hβ_house

end Submission.Helpers
