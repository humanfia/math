/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_rank2_pair
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.L1_ring_of_integers
import Formal.Cl3SecondMoment.L3_2_ids
import Formal.Cl3SecondMoment.L3_2_quad
import Formal.Cl3SecondMoment.L3_3
import Formal.Cl3SecondMoment.D_minkowski_red_ideal

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma ideal_eq_of_pow_three_eq {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (h : I ^ 3 = J ^ 3) : I = J := by
  classical
  have hI0 : I ≠ 0 := by rwa [Submodule.zero_eq_bot]
  have hJ0 : J ≠ 0 := by rwa [Submodule.zero_eq_bot]
  have hnsmul :
      3 • UniqueFactorizationMonoid.normalizedFactors I =
      3 • UniqueFactorizationMonoid.normalizedFactors J := by
    rw [← UniqueFactorizationMonoid.normalizedFactors_pow,
        ← UniqueFactorizationMonoid.normalizedFactors_pow, h]
  have hfac :
      UniqueFactorizationMonoid.normalizedFactors I =
      UniqueFactorizationMonoid.normalizedFactors J := by
    ext p
    have hcnt := congrArg (Multiset.count p) hnsmul
    simp only [Multiset.count_nsmul] at hcnt
    omega
  have hassoc : Associated I J :=
    (UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors hI0 hJ0).mpr hfac
  rcases hassoc with ⟨u, rfl⟩
  have hu : (u : Ideal R) = 1 := by
    rw [Ideal.one_eq_top, eq_top_iff, ← Ideal.one_eq_top, ← u.mul_inv]
    exact Ideal.mul_le_left
  change I = I * (u : Ideal R)
  rw [hu, mul_one]

private lemma rank2Pair_eq_of_same_D {D : ℕ} [Fact (IsNegFundDisc D)]
    {hgt₁ hgt₂ : 4 < D}
    {H₁ H₂ : Subgroup (ClassGroup (NumberField.RingOfIntegers (ImagQuadField D)))}
    {hH₁ : IsRank2Subgroup D H₁} {hH₂ : IsRank2Subgroup D H₂}
    (d₁ : Rank2Datum (Rank2Pair.mk D hgt₁ H₁ hH₁))
    (d₂ : Rank2Datum (Rank2Pair.mk D hgt₂ H₂ hH₂))
    (hw2 : d₁.w2 = d₂.w2) (hq2 : d₁.q2 = d₂.q2)
    (hw3 : d₁.w3 = d₂.w3) (hq3 : d₁.q3 = d₂.q3) :
    Rank2Pair.mk D hgt₁ H₁ hH₁ = Rank2Pair.mk D hgt₂ H₂ hH₂ := by
  rw [Rank2Pair.mk_eq_mk_iff]
  have halpha2 : d₁.alpha2 = d₂.alpha2 := Subtype.ext <| by
    show (d₁.alpha2 : ImagQuadField D) = (d₂.alpha2 : ImagQuadField D)
    rw [d₁.halpha2_eq, d₂.halpha2_eq, hw2, hq2]
  have halpha3 : d₁.alpha3 = d₂.alpha3 := Subtype.ext <| by
    show (d₁.alpha3 : ImagQuadField D) = (d₂.alpha3 : ImagQuadField D)
    rw [d₁.halpha3_eq, d₂.halpha3_eq, hw3, hq3]
  have ha2_pow : d₁.a2 ^ 3 = d₂.a2 ^ 3 := by
    rw [← d₁.halpha2_span, ← d₂.halpha2_span, halpha2]
  have ha3_pow : d₁.a3 ^ 3 = d₂.a3 ^ 3 := by
    rw [← d₁.halpha3_span, ← d₂.halpha3_span, halpha3]
  have ha2 : d₁.a2 = d₂.a2 :=
    ideal_eq_of_pow_three_eq d₁.ha2_prim.1 d₂.ha2_prim.1 ha2_pow
  have ha3 : d₁.a3 = d₂.a3 :=
    ideal_eq_of_pow_three_eq d₁.ha3_prim.1 d₂.ha3_prim.1 ha3_pow
  have hc2 : d₁.c2 = d₂.c2 := by
    rw [← d₁.ha2_class, ← d₂.ha2_class]
    congr 1
    exact Subtype.ext ha2
  have hc12 : d₁.c1 * d₁.c2 = d₂.c1 * d₂.c2 := by
    rw [← d₁.ha3_class, ← d₂.ha3_class]
    congr 1
    exact Subtype.ext ha3
  have hc1 : d₁.c1 = d₂.c1 := by
    rw [hc2] at hc12
    exact mul_right_cancel hc12
  have hH1 : H₁ = Subgroup.closure {d₁.c1, d₁.c2} := d₁.hH_gen
  have hH2 : H₂ = Subgroup.closure {d₂.c1, d₂.c2} := d₂.hH_gen
  rw [hH1, hH2, hc1, hc2]

theorem datum_unique_recovery {p₁ p₂ : Rank2Pair} (d₁ : Rank2Datum p₁) (d₂ : Rank2Datum p₂)
    (hv₁ : 1 ≤ d₁.v1) (hM₁ : d₁.M1 ≠ 0) (hn₁ : d₁.nVec ≠ (0, 0, 0))
    (hv₂ : 1 ≤ d₂.v1) (hM₂ : d₂.M1 ≠ 0) (hn₂ : d₂.nVec ≠ (0, 0, 0))
    (h_eq : d₁.sevenTuple = d₂.sevenTuple) :
    p₁ = p₂ := by
  simp only [Rank2Datum.sevenTuple, Prod.mk.injEq] at h_eq
  rcases h_eq with ⟨hv, hq2, hq3, hq4, hn2, hn3, hn4⟩
  have hM : d₁.M1 = d₂.M1 := by
    simp only [Rank2Datum.M1, hv, hq2, hq3, hq4]
  have hqF : ∀ i : Fin 3, d₁.qF i = d₂.qF i := by
    intro i
    fin_cases i <;> simp [hq2, hq3, hq4]
  have hnF : ∀ i : Fin 3, d₁.nF i = d₂.nF i := by
    intro i
    fin_cases i <;> simp [hn2, hn3, hn4]
  have hy_eq : ∀ j k l : Fin 3, j ≠ k → j ≠ l → k ≠ l → d₁.yF j = d₂.yF j := by
    intro j k l hjk hjl hkl
    have h1 := (datum_norm_and_quad_eq d₁ j k l hjk hjl hkl).2
    have h2 := (datum_norm_and_quad_eq d₂ j k l hjk hjl hkl).2
    have hmul : (d₁.yF j : ℤ) * d₁.M1 = (d₂.yF j : ℤ) * d₁.M1 := by
      calc (d₁.yF j : ℤ) * d₁.M1
          = d₁.qF j * d₁.nF k * d₁.nF l - d₁.v1 * d₁.nF j ^ 2 := h1.symm
        _ = d₂.qF j * d₂.nF k * d₂.nF l - d₂.v1 * d₂.nF j ^ 2 := by
            rw [hqF, hnF, hnF, hv, hnF]
        _ = (d₂.yF j : ℤ) * d₂.M1 := h2
        _ = (d₂.yF j : ℤ) * d₁.M1 := by rw [hM]
    exact Nat.cast_injective (mul_right_cancel₀ hM₁ hmul)
  have hy2 : d₁.y2 = d₂.y2 := hy_eq 0 1 2 (by decide) (by decide) (by decide)
  have hy3 : d₁.y3 = d₂.y3 := hy_eq 1 2 0 (by decide) (by decide) (by decide)
  have hy4 : d₁.y4 = d₂.y4 := hy_eq 2 0 1 (by decide) (by decide) (by decide)
  have hyF : ∀ i : Fin 3, d₁.yF i = d₂.yF i := by
    intro i
    fin_cases i <;> simp [hy2, hy3, hy4]
  have hex : ∃ j k l : Fin 3, j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ d₁.nF j ≠ 0 := by
    by_cases h2 : d₁.n2 = 0
    · by_cases h3 : d₁.n3 = 0
      · by_cases h4 : d₁.n4 = 0
        · exfalso
          exact hn₁ (by simp [Rank2Datum.nVec, h2, h3, h4])
        · exact ⟨2, 0, 1, by decide, by decide, by decide, h4⟩
      · exact ⟨1, 2, 0, by decide, by decide, by decide, h3⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h2⟩
  rcases hex with ⟨j, k, l, hjk, hjl, hkl, hnj⟩
  have hqj : d₁.qF j ≠ 0 := (datum_q_ne_zero_and_gcd d₁ j).1
  have hnorm1 := (datum_norm_and_quad_eq d₁ j k l hjk hjl hkl).1
  have hnorm2 := (datum_norm_and_quad_eq d₂ j k l hjk hjl hkl).1
  have hu1 : d₁.u1 = d₂.u1 := by
    simp only [← hv, ← hqF, ← hnF, ← hyF] at hnorm2
    have hmul : (d₁.nF j * d₁.qF j) * d₁.u1 = (d₁.nF j * d₁.qF j) * d₂.u1 := by
      linarith
    exact mul_left_cancel₀ (mul_ne_zero hnj hqj) hmul
  have hids1 := datum_syzygy_and_norms d₁
  have hids2 := datum_syzygy_and_norms d₂
  have hv1_ne : d₁.v1 ≠ 0 := by omega
  have hD : p₁.D = p₂.D := by
    have h1 := hids1.2.1.1.1
    have h2 := hids2.2.1.1.1
    rw [← hu1, ← hv, ← hy2, ← hy3, ← hy4] at h2
    have hmul : (p₁.D : ℤ) * d₁.v1 ^ 2 = (p₂.D : ℤ) * d₁.v1 ^ 2 := by linarith
    exact Nat.cast_injective (mul_right_cancel₀ (pow_ne_zero 2 hv1_ne) hmul)
  have hw2 : d₁.w2 = d₂.w2 := by
    have h1 := hids1.2.2.1.2.1.1
    have h2 := hids2.2.2.1.2.1.1
    rw [← hy2, ← hn2, ← hv, ← hu1, ← hq2] at h2
    have hmul : d₁.v1 * d₁.w2 = d₁.v1 * d₂.w2 := by linarith
    exact mul_left_cancel₀ hv1_ne hmul
  have hw3 : d₁.w3 = d₂.w3 := by
    have h1 := hids1.2.2.1.2.1.2.1
    have h2 := hids2.2.2.1.2.1.2.1
    rw [← hy3, ← hn3, ← hv, ← hu1, ← hq3] at h2
    have hmul : d₁.v1 * d₁.w3 = d₁.v1 * d₂.w3 := by linarith
    exact mul_left_cancel₀ hv1_ne hmul
  rcases p₁ with ⟨D₁, hgt₁, hfact₁, H₁, hH₁⟩
  rcases p₂ with ⟨D₂, hgt₂, hfact₂, H₂, hH₂⟩
  have := hfact₁
  dsimp only at hD
  subst hD
  exact rank2Pair_eq_of_same_D d₁ d₂ hw2 hq2 hw3 hq3

end Cl3SecondMoment
end
