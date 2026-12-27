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
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_rank2_pair
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.L1_ring_of_integers
import Formal.Cl3SecondMoment.L1_units_imag_quad
import Formal.Cl3SecondMoment.L1_ideal_norm_conj
import Formal.Cl3SecondMoment.L1_minkowski_red_exists

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma ringOfIntegers_eq_mkHalf {D : ℕ} [hD : Fact (IsNegFundDisc D)]
    (z : NumberField.RingOfIntegers (ImagQuadField D)) :
    ∃ u v : ℤ, (z : ImagQuadField D) = ImagQuadField.mkHalf D (u : ℚ) (v : ℚ) := by
  have hz : (z : ImagQuadField D) =
      ImagQuadField.mkHalf D (2 * (z : ImagQuadField D).re) (2 * (z : ImagQuadField D).im) := by
    ext <;> simp [ImagQuadField.mkHalf]
  have hmem : ImagQuadField.mkHalf D (2 * (z : ImagQuadField D).re)
      (2 * (z : ImagQuadField D).im) ∈ integralClosure ℤ (ImagQuadField D) := by
    rw [← hz]
    exact z.2
  rcases ((mem_ringOfIntegers_iff hD.out).1 (2 * (z : ImagQuadField D).re)
      (2 * (z : ImagQuadField D).im)).mp hmem with ⟨u, v, hu, hv, _⟩
  exact ⟨u, v, by rw [hz, hu, hv]⟩

private lemma conjIdeal_conjIdeal {D : ℕ} [Fact (IsNegFundDisc D)]
    (a : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) :
    conjIdeal (conjIdeal a) = a := by
  unfold conjIdeal
  rw [Ideal.map_map]
  have hcomp : (conjAut D).toRingHom.comp (conjAut D).toRingHom = RingHom.id _ :=
    RingHom.ext fun x => Subtype.ext (star_star x.1)
  rw [hcomp, Ideal.map_id]

private lemma conjIdeal_mul {D : ℕ} [Fact (IsNegFundDisc D)]
    (a b : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) :
    conjIdeal (a * b) = conjIdeal a * conjIdeal b := by
  unfold conjIdeal
  exact Ideal.map_mul (conjAut D).toRingHom a b

private lemma conjIdeal_pow {D : ℕ} [Fact (IsNegFundDisc D)]
    (a : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) (n : ℕ) :
    conjIdeal (a ^ n) = (conjIdeal a) ^ n := by
  unfold conjIdeal
  exact Ideal.map_pow (conjAut D).toRingHom a n

private lemma conjIdeal_span_singleton {D : ℕ} [Fact (IsNegFundDisc D)]
    (x : NumberField.RingOfIntegers (ImagQuadField D)) :
    conjIdeal (Ideal.span {x}) = Ideal.span {conjAut D x} := by
  unfold conjIdeal
  rw [Ideal.map_span, Set.image_singleton]
  rfl

private lemma ne_inv_of_ne_one_of_pow_three {G : Type*} [Group G] {c : G}
    (hc1 : c ≠ 1) (hc3 : c ^ 3 = 1) : c ≠ c⁻¹ := by
  intro h
  apply hc1
  have h2 : c ^ 2 = 1 := by
    rw [sq, ← mul_inv_cancel c]
    exact congrArg (c * ·) h
  calc c = c ^ 2 * c := by rw [h2, one_mul]
    _ = c ^ 3 := by rw [← pow_succ]
    _ = 1 := hc3

private lemma inv_eq_sq_of_pow_three {G : Type*} [Group G] {c : G}
    (hc3 : c ^ 3 = 1) : c⁻¹ = c ^ 2 := by
  apply eq_comm.mp
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ, hc3]

private lemma pow_mod_three_eq' {G : Type*} [Monoid G] {x : G} (hx : x ^ 3 = 1) (n : ℕ) :
    x ^ (n % 3) = x ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 3]
  rw [pow_add, pow_mul, hx, one_pow, one_mul]

private lemma generators_four_ne_one (p : Rank2Pair)
    (c1 c2 : ClassGroup (NumberField.RingOfIntegers (ImagQuadField p.D)))
    (hc1 : c1 ∈ p.H) (hc2 : c2 ∈ p.H)
    (hgen : p.H = Subgroup.closure
      ({c1, c2} : Set (ClassGroup (NumberField.RingOfIntegers (ImagQuadField p.D))))) :
    c1 ≠ 1 ∧ c2 ≠ 1 ∧ c1 * c2 ≠ 1 ∧ c1⁻¹ * c2 ≠ 1 := by
  have hc1_3 : c1 ^ 3 = 1 := p.pow_three_eq_one hc1
  have hc2_3 : c2 ^ 3 = 1 := p.pow_three_eq_one hc2
  let M : Subgroup (ClassGroup (NumberField.RingOfIntegers (ImagQuadField p.D))) :=
    { carrier := {g | ∃ i j : Fin 3, g = c1 ^ i.val * c2 ^ j.val}
      one_mem' := ⟨0, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨i1, j1, rfl⟩ ⟨i2, j2, rfl⟩
        refine ⟨⟨(i1.val + i2.val) % 3, Nat.mod_lt _ (by omega)⟩,
                ⟨(j1.val + j2.val) % 3, Nat.mod_lt _ (by omega)⟩, ?_⟩
        dsimp only
        rw [pow_mod_three_eq' hc1_3, pow_mod_three_eq' hc2_3, pow_add, pow_add]
        ac_rfl
      inv_mem' := by
        rintro _ ⟨i, j, rfl⟩
        refine ⟨⟨(3 - i.val) % 3, Nat.mod_lt _ (by omega)⟩,
                ⟨(3 - j.val) % 3, Nat.mod_lt _ (by omega)⟩, ?_⟩
        dsimp only
        apply eq_comm.mp
        apply eq_inv_of_mul_eq_one_left
        have hmul : ∀ (c : ClassGroup (NumberField.RingOfIntegers (ImagQuadField p.D)))
            (hc3 : c ^ 3 = 1) (k : Fin 3),
            c ^ ((3 - k.val) % 3) * c ^ k.val = 1 := by
          intro c hc3 k
          fin_cases k
          · simp
          · change c ^ 2 * c ^ 1 = 1
            rw [← pow_add]; exact hc3
          · change c ^ 1 * c ^ 2 = 1
            rw [← pow_add]; exact hc3
        calc (c1 ^ ((3 - i.val) % 3) * c2 ^ ((3 - j.val) % 3)) * (c1 ^ i.val * c2 ^ j.val)
            = (c1 ^ ((3 - i.val) % 3) * c1 ^ i.val) * (c2 ^ ((3 - j.val) % 3) * c2 ^ j.val) := by
              ac_rfl
          _ = 1 * 1 := by rw [hmul c1 hc1_3 i, hmul c2 hc2_3 j]
          _ = 1 := one_mul 1 }
  have hH_le_M : p.H ≤ M := by
    rw [hgen, Subgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  let f : Fin 3 × Fin 3 → p.H :=
    fun ij => ⟨c1 ^ ij.1.val * c2 ^ ij.2.val,
      p.H.mul_mem (p.H.pow_mem hc1 _) (p.H.pow_mem hc2 _)⟩
  have hf_surj : Function.Surjective f := by
    intro x
    rcases hH_le_M x.2 with ⟨i, j, hij⟩
    exact ⟨(i, j), Subtype.ext hij.symm⟩
  have hfin : _root_.Finite p.H := Finite.of_surjective f hf_surj
  let : Fintype p.H := Fintype.ofFinite p.H
  have hf_card : Fintype.card (Fin 3 × Fin 3) = Fintype.card p.H := by
    rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card, p.natCard_eq_nine]
  have hf_inj : Function.Injective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, hf_card⟩ |>.1
  have h00 : (f (0, 0)).1 = 1 := by simp [f]
  have hne : ∀ ij : Fin 3 × Fin 3, ij ≠ (0, 0) → (f ij).1 ≠ 1 := by
    intro ij hij h1
    apply hij
    apply hf_inj
    exact Subtype.ext (by rw [h1, h00])
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [f] using hne (1, 0) (by decide)
  · simpa [f] using hne (0, 1) (by decide)
  · simpa [f] using hne (1, 1) (by decide)
  · have h21 := hne (2, 1) (by decide)
    have hinv : c1⁻¹ = c1 ^ 2 := inv_eq_sq_of_pow_three hc1_3
    rw [hinv]
    simpa [f] using h21

private lemma ideal_mul_ne_bot {D : ℕ} [Fact (IsNegFundDisc D)]
    {I J : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (hI : I ≠ ⊥) (hJ : J ≠ ⊥) : I * J ≠ ⊥ := by
  have hnz : ∀ {K : Ideal (NumberField.RingOfIntegers (ImagQuadField D))},
      K ≠ ⊥ → ∃ x ∈ K, x ≠ 0 := by
    intro K hK
    by_contra h
    apply hK
    ext x
    simp only [Submodule.mem_bot]
    exact ⟨fun hx => Classical.byContradiction fun hx0 => h ⟨x, hx, hx0⟩,
           fun hx0 => hx0 ▸ K.zero_mem⟩
  intro hbot
  rcases hnz hI with ⟨x, hxI, hx0⟩
  rcases hnz hJ with ⟨y, hyJ, hy0⟩
  have hxy : x * y ∈ I * J := Ideal.mul_mem_mul hxI hyJ
  rw [hbot, Submodule.mem_bot] at hxy
  exact (mul_eq_zero.mp hxy).elim hx0 hy0

private lemma conjIdeal_ne_bot {D : ℕ} [Fact (IsNegFundDisc D)]
    {I : Ideal (NumberField.RingOfIntegers (ImagQuadField D))} (hI : I ≠ ⊥) :
    conjIdeal I ≠ ⊥ := by
  intro hbot
  apply hI
  rw [← conjIdeal_conjIdeal I, hbot]
  unfold conjIdeal
  exact Ideal.map_bot

private lemma mk0_mul {D : ℕ} [Fact (IsNegFundDisc D)]
    {I J : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    ClassGroup.mk0 ⟨I * J, ideal_mem_nonZeroDivisors_of_ne_bot (ideal_mul_ne_bot hI hJ)⟩ =
      ClassGroup.mk0 ⟨I, ideal_mem_nonZeroDivisors_of_ne_bot hI⟩ *
      ClassGroup.mk0 ⟨J, ideal_mem_nonZeroDivisors_of_ne_bot hJ⟩ := by
  rw [← map_mul]
  rfl

private lemma exists_principal_gen_of_mk0_eq_one {D : ℕ} [Fact (IsNegFundDisc D)]
    {I : Ideal (NumberField.RingOfIntegers (ImagQuadField D))} (hI : I ≠ ⊥)
    (h1 : ClassGroup.mk0 ⟨I, ideal_mem_nonZeroDivisors_of_ne_bot hI⟩ = 1) :
    ∃ β : NumberField.RingOfIntegers (ImagQuadField D), Ideal.span {β} = I := by
  have hprinc : I.IsPrincipal := (ClassGroup.mk0_eq_one_iff _).mp h1
  rcases hprinc with ⟨β, hβ⟩
  exact ⟨β, hβ.symm⟩

private lemma imagQuad_div_eq_field {D : ℕ} [Fact (IsNegFundDisc D)]
    (a b : ImagQuadField D) :
    a / b = @HDiv.hDiv (ImagQuadField D) (ImagQuadField D) (ImagQuadField D)
      (@instHDiv (ImagQuadField D)
        Field.toSemifield.toDivisionSemiring.toGroupWithZero.toDivInvMonoid.toDiv)
      a b := by
  have hnorm : QuadraticAlgebra.norm b = ImagQuadField.quadNorm b := by
    simp [QuadraticAlgebra.norm, ImagQuadField.quadNorm]
    ring
  change @Div.div (ImagQuadField D) QuadraticAlgebra.instDiv a b =
    a * ⟨b.re / ImagQuadField.quadNorm b, -b.im / ImagQuadField.quadNorm b⟩
  dsimp only [Div.div, QuadraticAlgebra.instDiv]
  ext <;> simp [div_eq_mul_inv, hnorm] <;> ring

private lemma extract_alpha {D : ℕ} [Fact (IsNegFundDisc D)]
    {x1 x2 x3 : NumberField.RingOfIntegers (ImagQuadField D)}
    {m1 m2 m3 : ℕ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hm3 : 0 < m3)
    {a : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (hspan : Ideal.span {x1 * x2 * x3} =
      Ideal.span {(m1 : NumberField.RingOfIntegers (ImagQuadField D)) *
        (m2 : NumberField.RingOfIntegers (ImagQuadField D)) *
        (m3 : NumberField.RingOfIntegers (ImagQuadField D))} * a ^ 3) :
    ∃ α : NumberField.RingOfIntegers (ImagQuadField D),
      (α : ImagQuadField D) =
        ((x1 : ImagQuadField D) * (x2 : ImagQuadField D) * (x3 : ImagQuadField D)) /
        ((m1 : ImagQuadField D) * (m2 : ImagQuadField D) * (m3 : ImagQuadField D)) ∧
      Ideal.span {α} = a ^ 3 := by
  let den : NumberField.RingOfIntegers (ImagQuadField D) :=
    (m1 : NumberField.RingOfIntegers (ImagQuadField D)) *
    (m2 : NumberField.RingOfIntegers (ImagQuadField D)) *
    (m3 : NumberField.RingOfIntegers (ImagQuadField D))
  have hmem : x1 * x2 * x3 ∈ Ideal.span {den} := by
    have hle : Ideal.span {x1 * x2 * x3} ≤ Ideal.span {den} := by
      rw [hspan]
      change Ideal.span {den} * a ^ 3 ≤ Ideal.span {den}
      exact Ideal.mul_le_left
    exact hle (Ideal.subset_span (Set.mem_singleton _))
  rcases Ideal.mem_span_singleton.mp hmem with ⟨α, hα⟩
  have hdenK : (den : ImagQuadField D) =
      (m1 : ImagQuadField D) * (m2 : ImagQuadField D) * (m3 : ImagQuadField D) := by
    simp [den]
  have hdenK_ne : (den : ImagQuadField D) ≠ 0 := by
    rw [hdenK]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (Nat.cast_ne_zero.mpr (by omega))) (Nat.cast_ne_zero.mpr (by omega))
  have hden_ne : den ≠ 0 := fun h0 => hdenK_ne (by simp [h0])
  have hspan_den_ne : Ideal.span {den} ≠ ⊥ := by
    intro hbot
    have hmem_bot : den ∈ (⊥ : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) :=
      hbot ▸ Ideal.subset_span (Set.mem_singleton den)
    rw [Submodule.mem_bot] at hmem_bot
    exact hden_ne hmem_bot
  refine ⟨α, ?_, ?_⟩
  · have hcast : ((x1 * x2 * x3 : NumberField.RingOfIntegers (ImagQuadField D)) :
        ImagQuadField D) =
        (den : ImagQuadField D) * (α : ImagQuadField D) := by
      exact_mod_cast hα
    have hnumK : ((x1 * x2 * x3 : NumberField.RingOfIntegers (ImagQuadField D)) :
        ImagQuadField D) =
        (x1 : ImagQuadField D) * (x2 : ImagQuadField D) * (x3 : ImagQuadField D) := by
      simp
    rw [← hdenK, imagQuad_div_eq_field, eq_div_iff hdenK_ne, mul_comm, ← hcast, hnumK]
  · have hmul : Ideal.span {den} * Ideal.span {α} = Ideal.span {den} * a ^ 3 := by
      rw [Ideal.span_singleton_mul_span_singleton, ← hα, hspan]
    exact mul_left_cancel₀ (by rwa [Submodule.zero_eq_bot]) hmul

private lemma extract_gamma {D : ℕ} [Fact (IsNegFundDisc D)]
    {x1 x2 : NumberField.RingOfIntegers (ImagQuadField D)}
    {m : ℕ} (hm : 0 < m)
    {J : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (hspan : Ideal.span {x1 * x2} =
      Ideal.span {(m : NumberField.RingOfIntegers (ImagQuadField D))} * J) :
    ∃ γ : NumberField.RingOfIntegers (ImagQuadField D),
      (γ : ImagQuadField D) =
        ((x1 : ImagQuadField D) * (x2 : ImagQuadField D)) / (m : ImagQuadField D) := by
  let den : NumberField.RingOfIntegers (ImagQuadField D) :=
    (m : NumberField.RingOfIntegers (ImagQuadField D))
  have hmem : x1 * x2 ∈ Ideal.span {den} := by
    have hle : Ideal.span {x1 * x2} ≤ Ideal.span {den} := by
      rw [hspan]
      change Ideal.span {den} * J ≤ Ideal.span {den}
      exact Ideal.mul_le_left
    exact hle (Ideal.subset_span (Set.mem_singleton _))
  rcases Ideal.mem_span_singleton.mp hmem with ⟨γ, hγ⟩
  have hdenK : (den : ImagQuadField D) = (m : ImagQuadField D) := by
    simp [den]
  have hdenK_ne : (den : ImagQuadField D) ≠ 0 := by
    rw [hdenK]
    exact Nat.cast_ne_zero.mpr (by omega)
  refine ⟨γ, ?_⟩
  have hcast : ((x1 * x2 : NumberField.RingOfIntegers (ImagQuadField D)) :
      ImagQuadField D) = (den : ImagQuadField D) * (γ : ImagQuadField D) := by
    exact_mod_cast hγ
  have hnumK : ((x1 * x2 : NumberField.RingOfIntegers (ImagQuadField D)) :
      ImagQuadField D) = (x1 : ImagQuadField D) * (x2 : ImagQuadField D) := by
    simp
  rw [← hdenK, imagQuad_div_eq_field, eq_div_iff hdenK_ne, mul_comm, ← hcast, hnumK]

private def minkIdeal {D : ℕ} [Fact (IsNegFundDisc D)]
    (c : ClassGroup (NumberField.RingOfIntegers (ImagQuadField D))) :
    Ideal (NumberField.RingOfIntegers (ImagQuadField D)) :=
  Classical.choose (exists_minkowski_reduced_ideal c)

private lemma minkIdeal_spec {D : ℕ} [Fact (IsNegFundDisc D)]
    (c : ClassGroup (NumberField.RingOfIntegers (ImagQuadField D))) :
    IsMinkowskiReducedIdeal (minkIdeal c) ∧
    IsPrimitiveIdeal (minkIdeal c) ∧
    ∀ ha₀ : minkIdeal c ∈ nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D))),
      ClassGroup.mk0 ⟨minkIdeal c, ha₀⟩ = c := by
  rcases Classical.choose_spec (exists_minkowski_reduced_ideal c) with
    ⟨_, _, _, _, _, hclass, hred, hprim, _⟩
  exact ⟨hred, hprim, fun _ => hclass⟩

private lemma minkIdeal_norm_inv {D : ℕ} [Fact (IsNegFundDisc D)]
    {c : ClassGroup (NumberField.RingOfIntegers (ImagQuadField D))}
    (hc1 : c ≠ 1) (hc3 : c ^ 3 = 1) :
    idealNorm (minkIdeal c⁻¹) = idealNorm (minkIdeal c) := by
  have hcinv : c ≠ c⁻¹ := ne_inv_of_ne_one_of_pow_three hc1 hc3
  have hcinv1 : c⁻¹ ≠ 1 := fun h => hc1 (inv_eq_one.mp h)
  have hcinv_inv : c⁻¹ ≠ (c⁻¹)⁻¹ := by
    rw [inv_inv]
    exact hcinv.symm
  rcases Classical.choose_spec (exists_minkowski_reduced_ideal c) with
    ⟨ha0, y, b, c', ω, hclass, hred, hprim, hy, hy1, hdisc, hbl, hbu, hyc, htie, hω, hset,
     hsqrt, hmin, hstrict⟩
  rcases hstrict hc1 hcinv with
    ⟨_, _, _, _, _, _, _, _, ⟨hca0, hca_class⟩, hca_red, _, _, hy_conj, _⟩
  rcases Classical.choose_spec (exists_minkowski_reduced_ideal c⁻¹) with
    ⟨ha0', y', b', c'', ω', _, _, _, _, _, _, _, _, _, _, _, _, _, _, hstrict'⟩
  rcases hstrict' hcinv1 hcinv_inv with
    ⟨_, _, _, _, _, _, huniq', _⟩
  have heq : conjIdeal (minkIdeal c) = minkIdeal c⁻¹ :=
    huniq' (conjIdeal (minkIdeal c)) hca0 hca_class hca_red
  rw [← heq]
  exact (ideal_mul_conj_eq_norm hprim.1).1.1

private lemma strict_minkowski_of_class (p : Rank2Pair)
    {c : ClassGroup (NumberField.RingOfIntegers (ImagQuadField p.D))}
    (hc1 : c ≠ 1) (hc3 : c ^ 3 = 1)
    {a : Ideal (NumberField.RingOfIntegers (ImagQuadField p.D))} {y : ℕ}
    (ha_red : IsMinkowskiReducedIdeal a) (ha_ne : a ≠ ⊥)
    (ha_class : ClassGroup.mk0 ⟨a, ideal_mem_nonZeroDivisors_of_ne_bot ha_ne⟩ = c)
    (hy : y = idealNorm a) :
    ∃ (b c' : ℤ) (ω : NumberField.RingOfIntegers (ImagQuadField p.D)),
      y = idealNorm a ∧
      b ^ 2 - 4 * (y : ℤ) * c' = -(p.D : ℤ) ∧
      0 < |b| ∧
      |b| < (y : ℤ) ∧
      (y : ℤ) < c' ∧
      1 < y ∧
      (y : ℝ) < Real.sqrt ((p.D : ℝ) / 3) ∧
      3 * y ^ 2 < p.D ∧
      (ω : ImagQuadField p.D) = ImagQuadField.mkHalf p.D (b : ℚ) 1 ∧
      (a : Set (NumberField.RingOfIntegers (ImagQuadField p.D))) =
        {x | ∃ s t : ℤ,
          x = (s : NumberField.RingOfIntegers (ImagQuadField p.D)) *
                (y : NumberField.RingOfIntegers (ImagQuadField p.D)) +
              (t : NumberField.RingOfIntegers (ImagQuadField p.D)) * ω} := by
  have hcinv : c ≠ c⁻¹ := ne_inv_of_ne_one_of_pow_three hc1 hc3
  rcases exists_minkowski_reduced_ideal (D := p.D) c with
    ⟨a0, ha0, y0, b, c', ω, hclass0, hred0, hprim0, hy0, hy1, hdisc, hbl, hbu, hyc, htie,
     hω, hset, hsqrt, hmin, hstrict⟩
  rcases hstrict hc1 hcinv with
    ⟨hy0_gt, hy0_lt_c', hb_pos, hb_lt, _, hy0_lt_sqrt, huniq, _⟩
  have ha_eq : a = a0 := huniq a (ideal_mem_nonZeroDivisors_of_ne_bot ha_ne) ha_class ha_red
  have hy0_eq : y0 = (y : ℤ) := by rw [hy0, ← ha_eq, ← hy]
  subst hy0_eq
  have hy_gt_nat : 1 < y := by exact_mod_cast hy0_gt
  have h3y2 : 3 * y ^ 2 < p.D := by
    have hbl' : -(y : ℤ) < b ∧ b < (y : ℤ) := abs_lt.mp hb_lt
    have hb2 : b ^ 2 < (y : ℤ) ^ 2 := by nlinarith
    have h4yc : 4 * (y : ℤ) ^ 2 < 4 * (y : ℤ) * c' := by nlinarith
    have hD_int : 3 * (y : ℤ) ^ 2 < (p.D : ℤ) := by linarith
    exact_mod_cast hD_int
  have hset' : (a : Set (NumberField.RingOfIntegers (ImagQuadField p.D))) =
      {x | ∃ s t : ℤ,
        x = (s : NumberField.RingOfIntegers (ImagQuadField p.D)) *
              (y : NumberField.RingOfIntegers (ImagQuadField p.D)) +
            (t : NumberField.RingOfIntegers (ImagQuadField p.D)) * ω} := by
    rw [ha_eq, hset]
    ext x
    simp [Int.cast_natCast]
  have hy_sqrt : (y : ℝ) < Real.sqrt ((p.D : ℝ) / 3) := by
    exact_mod_cast hy0_lt_sqrt
  exact ⟨b, c', ω, hy, hdisc, hb_pos, hb_lt, hy0_lt_c', hy_gt_nat, hy_sqrt, h3y2, hω, hset'⟩

theorem exists_rank2_datum (p : Rank2Pair) :
    Nonempty (Rank2Datum p) ∧
      ∀ (d : Rank2Datum p)
        (a : Ideal (NumberField.RingOfIntegers (ImagQuadField p.D))) (y : ℕ),
        ((a = d.a1 ∧ y = d.y1) ∨ (a = d.a2 ∧ y = d.y2) ∨
          (a = d.a3 ∧ y = d.y3) ∨ (a = d.a4 ∧ y = d.y4)) →
        ∃ (b c' : ℤ) (ω : NumberField.RingOfIntegers (ImagQuadField p.D)),
          y = idealNorm a ∧
          b ^ 2 - 4 * (y : ℤ) * c' = -(p.D : ℤ) ∧
          0 < |b| ∧
          |b| < (y : ℤ) ∧
          (y : ℤ) < c' ∧
          1 < y ∧
          (y : ℝ) < Real.sqrt ((p.D : ℝ) / 3) ∧
          3 * y ^ 2 < p.D ∧
          (ω : ImagQuadField p.D) = ImagQuadField.mkHalf p.D (b : ℚ) 1 ∧
          (a : Set (NumberField.RingOfIntegers (ImagQuadField p.D))) =
            {x | ∃ s t : ℤ,
              x = (s : NumberField.RingOfIntegers (ImagQuadField p.D)) *
                    (y : NumberField.RingOfIntegers (ImagQuadField p.D)) +
                  (t : NumberField.RingOfIntegers (ImagQuadField p.D)) * ω} := by
  constructor
  · -- Part 1: Existence of Rank2Datum p
    rcases p.hH.2 with ⟨e⟩
    let e1 : ClassGroup (NumberField.RingOfIntegers (ImagQuadField p.D)) :=
      (e.symm (Multiplicative.ofAdd ((1 : ZMod 3), (0 : ZMod 3)))).1
    let e2 : ClassGroup (NumberField.RingOfIntegers (ImagQuadField p.D)) :=
      (e.symm (Multiplicative.ofAdd ((0 : ZMod 3), (1 : ZMod 3)))).1
    have he1_mem : e1 ∈ p.H := (e.symm (Multiplicative.ofAdd ((1 : ZMod 3), (0 : ZMod 3)))).2
    have he2_mem : e2 ∈ p.H := (e.symm (Multiplicative.ofAdd ((0 : ZMod 3), (1 : ZMod 3)))).2
    have he1_3 : e1 ^ 3 = 1 := p.pow_three_eq_one he1_mem
    have he2_3 : e2 ^ 3 = 1 := p.pow_three_eq_one he2_mem
    have hgen_e : p.H = Subgroup.closure
        ({e1, e2} : Set (ClassGroup (NumberField.RingOfIntegers (ImagQuadField p.D)))) := by
      apply le_antisymm
      · intro x hx
        set ij := Multiplicative.toAdd (e ⟨x, hx⟩)
        have hij : e ⟨x, hx⟩ =
            Multiplicative.ofAdd ((1 : ZMod 3), (0 : ZMod 3)) ^ ij.1.val *
            Multiplicative.ofAdd ((0 : ZMod 3), (1 : ZMod 3)) ^ ij.2.val := by
          apply Multiplicative.toAdd.injective
          change ij = _
          simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, Prod.smul_mk, nsmul_eq_mul, mul_one,
            mul_zero, Prod.mk_add_mk, add_zero, zero_add, ZMod.natCast_zmod_val, Prod.mk.eta]
        have hx_eq : (⟨x, hx⟩ : p.H) =
            e.symm (Multiplicative.ofAdd ((1 : ZMod 3), (0 : ZMod 3))) ^ ij.1.val *
            e.symm (Multiplicative.ofAdd ((0 : ZMod 3), (1 : ZMod 3))) ^ ij.2.val := by
          have := congrArg e.symm hij
          simpa [map_mul, map_pow] using this
        have hx_val : x = e1 ^ ij.1.val * e2 ^ ij.2.val := congrArg Subtype.val hx_eq
        rw [hx_val]
        exact Subgroup.mul_mem _
          (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
          (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
      · rw [Subgroup.closure_le]
        intro x hx
        rcases hx with rfl | rfl
        · exact he1_mem
        · exact he2_mem
    have hfour_e := generators_four_ne_one p e1 e2 he1_mem he2_mem hgen_e
    have hg3_mem : e1 * e2 ∈ p.H := p.H.mul_mem he1_mem he2_mem
    have hg4_mem : e1⁻¹ * e2 ∈ p.H := p.H.mul_mem (p.H.inv_mem he1_mem) he2_mem
    let N1 := idealNorm (minkIdeal e1)
    let N2 := idealNorm (minkIdeal e2)
    let N3 := idealNorm (minkIdeal (e1 * e2))
    let N4 := idealNorm (minkIdeal (e1⁻¹ * e2))
    have hN2_inv : idealNorm (minkIdeal e2⁻¹) = N2 :=
      minkIdeal_norm_inv hfour_e.2.1 (p.pow_three_eq_one he2_mem)
    have hN3_inv : idealNorm (minkIdeal (e1 * e2)⁻¹) = N3 :=
      minkIdeal_norm_inv hfour_e.2.2.1 (p.pow_three_eq_one hg3_mem)
    have hN4_inv : idealNorm (minkIdeal (e1⁻¹ * e2)⁻¹) = N4 :=
      minkIdeal_norm_inv hfour_e.2.2.2 (p.pow_three_eq_one hg4_mem)
    have hchoose : ∃ c1 c2 : ClassGroup (NumberField.RingOfIntegers (ImagQuadField p.D)),
        c1 ∈ p.H ∧ c2 ∈ p.H ∧
        p.H = Subgroup.closure
          ({c1, c2} : Set (ClassGroup (NumberField.RingOfIntegers (ImagQuadField p.D)))) ∧
        idealNorm (minkIdeal c2) ≤ idealNorm (minkIdeal c1) ∧
        idealNorm (minkIdeal (c1 * c2)) ≤ idealNorm (minkIdeal c1) ∧
        idealNorm (minkIdeal (c1⁻¹ * c2)) ≤ idealNorm (minkIdeal c1) := by
      have hcases : (N2 ≤ N1 ∧ N3 ≤ N1 ∧ N4 ≤ N1) ∨
          (N1 ≤ N2 ∧ N3 ≤ N2 ∧ N4 ≤ N2) ∨
          (N1 ≤ N3 ∧ N2 ≤ N3 ∧ N4 ≤ N3) ∨
          (N1 ≤ N4 ∧ N2 ≤ N4 ∧ N3 ≤ N4) := by omega
      rcases hcases with ⟨h21, h31, h41⟩ | ⟨h12, h32, h42⟩ | ⟨h13, h23, h43⟩ | ⟨h14, h24, h34⟩
      · refine ⟨e1, e2, he1_mem, he2_mem, hgen_e, h21, h31, h41⟩
      · refine ⟨e2, e1, he2_mem, he1_mem, ?_, h12, ?_, ?_⟩
        · rw [hgen_e, Set.pair_comm]
        · rw [mul_comm]; exact h32
        · have heq : e2⁻¹ * e1 = (e1⁻¹ * e2)⁻¹ := by
            rw [mul_inv_rev, inv_inv]
          rw [heq, hN4_inv]; exact h42
      · refine ⟨e1 * e2, e1, hg3_mem, he1_mem, ?_, h13, ?_, ?_⟩
        · apply le_antisymm
          · rw [hgen_e, Subgroup.closure_le]
            intro x hx
            rcases hx with rfl | rfl
            · exact Subgroup.subset_closure (by simp)
            · have he2_eq : e2 = e1⁻¹ * (e1 * e2) := by simp
              rw [he2_eq]
              exact Subgroup.mul_mem _
                (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
                (Subgroup.subset_closure (by simp))
          · rw [Subgroup.closure_le]
            intro x hx
            rcases hx with rfl | rfl
            · exact hg3_mem
            · exact he1_mem
        · have heq : (e1 * e2) * e1 = e1⁻¹ * e2 := by
            rw [inv_eq_sq_of_pow_three he1_3, sq]
            ac_rfl
          rw [heq]; exact h43
        · have heq : (e1 * e2)⁻¹ * e1 = e2⁻¹ := by
            rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
          rw [heq, hN2_inv]; exact h23
      · refine ⟨e1⁻¹ * e2, e1, hg4_mem, he1_mem, ?_, h14, ?_, ?_⟩
        · apply le_antisymm
          · rw [hgen_e, Subgroup.closure_le]
            intro x hx
            rcases hx with rfl | rfl
            · exact Subgroup.subset_closure (by simp)
            · have he2_eq : e2 = e1 * (e1⁻¹ * e2) := by simp
              rw [he2_eq]
              exact Subgroup.mul_mem _
                (Subgroup.subset_closure (by simp))
                (Subgroup.subset_closure (by simp))
          · rw [Subgroup.closure_le]
            intro x hx
            rcases hx with rfl | rfl
            · exact hg4_mem
            · exact he1_mem
        · have heq : (e1⁻¹ * e2) * e1 = e2 := by
            rw [mul_comm (e1⁻¹) e2, mul_assoc, inv_mul_cancel, mul_one]
          rw [heq]; exact h24
        · have heq : (e1⁻¹ * e2)⁻¹ * e1 = (e1 * e2)⁻¹ := by
            rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc, ← sq, ← inv_eq_sq_of_pow_three he1_3]
          rw [heq, hN3_inv]; exact h34
    rcases hchoose with ⟨c1, c2, hc1, hc2, hH_gen, hy21, hy31, hy41⟩
    have hfour := generators_four_ne_one p c1 c2 hc1 hc2 hH_gen
    have hc1_3 : c1 ^ 3 = 1 := p.pow_three_eq_one hc1
    have hc2_3 : c2 ^ 3 = 1 := p.pow_three_eq_one hc2
    have hc3_mem : c1 * c2 ∈ p.H := p.H.mul_mem hc1 hc2
    have hc4_mem : c1⁻¹ * c2 ∈ p.H := p.H.mul_mem (p.H.inv_mem hc1) hc2
    have hc3_3 : (c1 * c2) ^ 3 = 1 := p.pow_three_eq_one hc3_mem
    have hc4_3 : (c1⁻¹ * c2) ^ 3 = 1 := p.pow_three_eq_one hc4_mem
    -- Set the four Minkowski-reduced ideals and their norms
    let a1 := minkIdeal c1
    let a2 := minkIdeal c2
    let a3 := minkIdeal (c1 * c2)
    let a4 := minkIdeal (c1⁻¹ * c2)
    have ha1_red : IsMinkowskiReducedIdeal a1 := (minkIdeal_spec c1).1
    have ha2_red : IsMinkowskiReducedIdeal a2 := (minkIdeal_spec c2).1
    have ha3_red : IsMinkowskiReducedIdeal a3 := (minkIdeal_spec (c1 * c2)).1
    have ha4_red : IsMinkowskiReducedIdeal a4 := (minkIdeal_spec (c1⁻¹ * c2)).1
    have ha1_prim : IsPrimitiveIdeal a1 := (minkIdeal_spec c1).2.1
    have ha2_prim : IsPrimitiveIdeal a2 := (minkIdeal_spec c2).2.1
    have ha3_prim : IsPrimitiveIdeal a3 := (minkIdeal_spec (c1 * c2)).2.1
    have ha4_prim : IsPrimitiveIdeal a4 := (minkIdeal_spec (c1⁻¹ * c2)).2.1
    have ha1_class : ClassGroup.mk0 ⟨a1, ideal_mem_nonZeroDivisors_of_ne_bot ha1_prim.1⟩ = c1 :=
      (minkIdeal_spec c1).2.2 _
    have ha2_class : ClassGroup.mk0 ⟨a2, ideal_mem_nonZeroDivisors_of_ne_bot ha2_prim.1⟩ = c2 :=
      (minkIdeal_spec c2).2.2 _
    have ha3_class :
        ClassGroup.mk0 ⟨a3, ideal_mem_nonZeroDivisors_of_ne_bot ha3_prim.1⟩ = c1 * c2 :=
      (minkIdeal_spec (c1 * c2)).2.2 _
    have ha4_class :
        ClassGroup.mk0 ⟨a4, ideal_mem_nonZeroDivisors_of_ne_bot ha4_prim.1⟩ = c1⁻¹ * c2 :=
      (minkIdeal_spec (c1⁻¹ * c2)).2.2 _
    let y1 := idealNorm a1
    let y2 := idealNorm a2
    let y3 := idealNorm a3
    let y4 := idealNorm a4
    have hst1 := strict_minkowski_of_class p hfour.1 hc1_3 ha1_red ha1_prim.1 ha1_class rfl
    have hst2 := strict_minkowski_of_class p hfour.2.1 hc2_3 ha2_red ha2_prim.1 ha2_class rfl
    have hst3 := strict_minkowski_of_class p hfour.2.2.1 hc3_3 ha3_red ha3_prim.1 ha3_class rfl
    have hst4 := strict_minkowski_of_class p hfour.2.2.2 hc4_3 ha4_red ha4_prim.1 ha4_class rfl
    rcases hst1 with ⟨_, _, _, _, _, _, _, _, hy1_gt, _, hy1_sq_lt, _⟩
    rcases hst2 with ⟨_, _, _, _, _, _, _, _, hy2_gt, _, hy2_sq_lt, _⟩
    rcases hst3 with ⟨_, _, _, _, _, _, _, _, hy3_gt, _, hy3_sq_lt, _⟩
    rcases hst4 with ⟨_, _, _, _, _, _, _, _, hy4_gt, _, hy4_sq_lt, _⟩
    -- Conjugate classes and norms
    have hca1_ne : conjIdeal a1 ≠ ⊥ := conjIdeal_ne_bot ha1_prim.1
    have hca2_ne : conjIdeal a2 ≠ ⊥ := conjIdeal_ne_bot ha2_prim.1
    have hca3_ne : conjIdeal a3 ≠ ⊥ := conjIdeal_ne_bot ha3_prim.1
    have hca4_ne : conjIdeal a4 ≠ ⊥ := conjIdeal_ne_bot ha4_prim.1
    have hca1_class : ClassGroup.mk0 ⟨conjIdeal a1, ideal_mem_nonZeroDivisors_of_ne_bot hca1_ne⟩ =
        c1⁻¹ := by
      rw [(ideal_mul_conj_eq_norm ha1_prim.1).2.2.1.2
        (ideal_mem_nonZeroDivisors_of_ne_bot ha1_prim.1)
        (ideal_mem_nonZeroDivisors_of_ne_bot hca1_ne), ha1_class]
    have hca2_class : ClassGroup.mk0 ⟨conjIdeal a2, ideal_mem_nonZeroDivisors_of_ne_bot hca2_ne⟩ =
        c2⁻¹ := by
      rw [(ideal_mul_conj_eq_norm ha2_prim.1).2.2.1.2
        (ideal_mem_nonZeroDivisors_of_ne_bot ha2_prim.1)
        (ideal_mem_nonZeroDivisors_of_ne_bot hca2_ne), ha2_class]
    have hca3_class : ClassGroup.mk0 ⟨conjIdeal a3, ideal_mem_nonZeroDivisors_of_ne_bot hca3_ne⟩ =
        (c1 * c2)⁻¹ := by
      rw [(ideal_mul_conj_eq_norm ha3_prim.1).2.2.1.2
        (ideal_mem_nonZeroDivisors_of_ne_bot ha3_prim.1)
        (ideal_mem_nonZeroDivisors_of_ne_bot hca3_ne), ha3_class]
    have hca4_class : ClassGroup.mk0 ⟨conjIdeal a4, ideal_mem_nonZeroDivisors_of_ne_bot hca4_ne⟩ =
        (c1⁻¹ * c2)⁻¹ := by
      rw [(ideal_mul_conj_eq_norm ha4_prim.1).2.2.1.2
        (ideal_mem_nonZeroDivisors_of_ne_bot ha4_prim.1)
        (ideal_mem_nonZeroDivisors_of_ne_bot hca4_ne), ha4_class]
    -- Principal ideal generators beta1..beta4
    have hI1_ne : a2 * a3 * a4 ≠ ⊥ :=
      ideal_mul_ne_bot (ideal_mul_ne_bot ha2_prim.1 ha3_prim.1) ha4_prim.1
    have hI2_ne : conjIdeal a1 * conjIdeal a3 * a4 ≠ ⊥ :=
      ideal_mul_ne_bot (ideal_mul_ne_bot hca1_ne hca3_ne) ha4_prim.1
    have hI3_ne : conjIdeal a1 * a2 * conjIdeal a4 ≠ ⊥ :=
      ideal_mul_ne_bot (ideal_mul_ne_bot hca1_ne ha2_prim.1) hca4_ne
    have hI4_ne : conjIdeal a1 * conjIdeal a2 * a3 ≠ ⊥ :=
      ideal_mul_ne_bot (ideal_mul_ne_bot hca1_ne hca2_ne) ha3_prim.1
    have hI1_cl : ClassGroup.mk0 ⟨a2 * a3 * a4, ideal_mem_nonZeroDivisors_of_ne_bot hI1_ne⟩ = 1 := by
      rw [mk0_mul (ideal_mul_ne_bot ha2_prim.1 ha3_prim.1) ha4_prim.1,
          mk0_mul ha2_prim.1 ha3_prim.1, ha2_class, ha3_class, ha4_class]
      calc c2 * (c1 * c2) * (c1⁻¹ * c2) = (c1 * c1⁻¹) * c2 ^ 3 := by
            rw [show c2 ^ 3 = c2 * c2 * c2 by rw [pow_succ, pow_succ, pow_one]]; ac_rfl
        _ = 1 * 1 := by rw [mul_inv_cancel, hc2_3]
        _ = 1 := one_mul 1
    have hI2_cl : ClassGroup.mk0 ⟨conjIdeal a1 * conjIdeal a3 * a4,
        ideal_mem_nonZeroDivisors_of_ne_bot hI2_ne⟩ = 1 := by
      rw [mk0_mul (ideal_mul_ne_bot hca1_ne hca3_ne) ha4_prim.1,
          mk0_mul hca1_ne hca3_ne, hca1_class, hca3_class, ha4_class]
      rw [mul_inv_rev]
      calc c1⁻¹ * (c2⁻¹ * c1⁻¹) * (c1⁻¹ * c2) = (c1 ^ 3)⁻¹ * (c2⁻¹ * c2) := by
            rw [show c1 ^ 3 = c1 * c1 * c1 by rw [pow_succ, pow_succ, pow_one],
                mul_inv_rev, mul_inv_rev]; ac_rfl
        _ = 1⁻¹ * 1 := by rw [hc1_3, inv_mul_cancel]
        _ = 1 := by simp
    have hI3_cl : ClassGroup.mk0 ⟨conjIdeal a1 * a2 * conjIdeal a4,
        ideal_mem_nonZeroDivisors_of_ne_bot hI3_ne⟩ = 1 := by
      rw [mk0_mul (ideal_mul_ne_bot hca1_ne ha2_prim.1) hca4_ne,
          mk0_mul hca1_ne ha2_prim.1, hca1_class, ha2_class, hca4_class]
      rw [mul_inv_rev, inv_inv]
      calc c1⁻¹ * c2 * (c2⁻¹ * c1) = (c1⁻¹ * c1) * (c2 * c2⁻¹) := by ac_rfl
        _ = 1 * 1 := by rw [inv_mul_cancel, mul_inv_cancel]
        _ = 1 := one_mul 1
    have hI4_cl : ClassGroup.mk0 ⟨conjIdeal a1 * conjIdeal a2 * a3,
        ideal_mem_nonZeroDivisors_of_ne_bot hI4_ne⟩ = 1 := by
      rw [mk0_mul (ideal_mul_ne_bot hca1_ne hca2_ne) ha3_prim.1,
          mk0_mul hca1_ne hca2_ne, hca1_class, hca2_class, ha3_class]
      calc c1⁻¹ * c2⁻¹ * (c1 * c2) = (c1⁻¹ * c1) * (c2⁻¹ * c2) := by ac_rfl
        _ = 1 * 1 := by rw [inv_mul_cancel, inv_mul_cancel]
        _ = 1 := one_mul 1
    rcases exists_principal_gen_of_mk0_eq_one hI1_ne hI1_cl with ⟨beta1_0, hbeta1_0_span⟩
    rcases exists_principal_gen_of_mk0_eq_one hI2_ne hI2_cl with ⟨beta2, hbeta2_span⟩
    rcases exists_principal_gen_of_mk0_eq_one hI3_ne hI3_cl with ⟨beta3, hbeta3_span⟩
    rcases exists_principal_gen_of_mk0_eq_one hI4_ne hI4_cl with ⟨beta4, hbeta4_span⟩
    rcases ringOfIntegers_eq_mkHalf beta1_0 with ⟨u1_0, v1_0, hbeta1_0_eq⟩
    rcases ringOfIntegers_eq_mkHalf beta2 with ⟨u2, v2, hbeta2_eq⟩
    rcases ringOfIntegers_eq_mkHalf beta3 with ⟨u3, v3, hbeta3_eq⟩
    rcases ringOfIntegers_eq_mkHalf beta4 with ⟨u4, v4, hbeta4_eq⟩
    have hbeta1_ne0 : ¬ (u1_0 = 0 ∧ v1_0 = 0) := by
      rintro ⟨hu0, hv0⟩
      apply hI1_ne
      rw [← hbeta1_0_span]
      have hb0 : beta1_0 = 0 := by
        apply Subtype.ext
        change (beta1_0 : ImagQuadField p.D) = 0
        rw [hbeta1_0_eq, hu0, hv0]
        ext <;> simp [ImagQuadField.mkHalf]
      rw [hb0, Ideal.span_singleton_zero]
    have hbeta1_norm : ∃ (beta1 : NumberField.RingOfIntegers (ImagQuadField p.D)) (u1 v1 : ℤ),
        (beta1 : ImagQuadField p.D) = ImagQuadField.mkHalf p.D (u1 : ℚ) (v1 : ℚ) ∧
        Ideal.span {beta1} = a2 * a3 * a4 ∧
        (0 < v1 ∨ (v1 = 0 ∧ 0 < u1)) := by
      by_cases hs : 0 < v1_0 ∨ (v1_0 = 0 ∧ 0 < u1_0)
      · exact ⟨beta1_0, u1_0, v1_0, hbeta1_0_eq, hbeta1_0_span, hs⟩
      · refine ⟨-beta1_0, -u1_0, -v1_0, ?_, ?_, by omega⟩
        · change -(beta1_0 : ImagQuadField p.D) = _
          rw [hbeta1_0_eq]
          ext <;> simp [ImagQuadField.mkHalf] <;> ring
        · rw [Ideal.span_singleton_neg, hbeta1_0_span]
    rcases hbeta1_norm with ⟨beta1, u1, v1, hbeta1_eq, hbeta1_span, hbeta1_sign⟩
    -- Ideal norm relations a_r * conjIdeal a_r = (y_r)
    have hnorm1 : a1 * conjIdeal a1 =
        Ideal.span {(y1 : NumberField.RingOfIntegers (ImagQuadField p.D))} :=
      (ideal_mul_conj_eq_norm ha1_prim.1).2.2.1.1
    have hnorm2 : a2 * conjIdeal a2 =
        Ideal.span {(y2 : NumberField.RingOfIntegers (ImagQuadField p.D))} :=
      (ideal_mul_conj_eq_norm ha2_prim.1).2.2.1.1
    have hnorm3 : a3 * conjIdeal a3 =
        Ideal.span {(y3 : NumberField.RingOfIntegers (ImagQuadField p.D))} :=
      (ideal_mul_conj_eq_norm ha3_prim.1).2.2.1.1
    have hnorm4 : a4 * conjIdeal a4 =
        Ideal.span {(y4 : NumberField.RingOfIntegers (ImagQuadField p.D))} :=
      (ideal_mul_conj_eq_norm ha4_prim.1).2.2.1.1
    -- Conjugate beta spans
    have hcbeta2_span : Ideal.span {conjAut p.D beta2} = a1 * a3 * conjIdeal a4 := by
      rw [← conjIdeal_span_singleton, hbeta2_span, conjIdeal_mul, conjIdeal_mul,
          conjIdeal_conjIdeal, conjIdeal_conjIdeal]
    have hcbeta3_span : Ideal.span {conjAut p.D beta3} = a1 * conjIdeal a2 * a4 := by
      rw [← conjIdeal_span_singleton, hbeta3_span, conjIdeal_mul, conjIdeal_mul,
          conjIdeal_conjIdeal, conjIdeal_conjIdeal]
    have hcbeta4_span : Ideal.span {conjAut p.D beta4} = a1 * a2 * conjIdeal a3 := by
      rw [← conjIdeal_span_singleton, hbeta4_span, conjIdeal_mul, conjIdeal_mul,
          conjIdeal_conjIdeal, conjIdeal_conjIdeal]
    -- Cube generators alpha2, alpha3, alpha4
    have hnum2_span : Ideal.span {beta1 * beta3 * conjAut p.D beta4} =
        Ideal.span {(y1 : NumberField.RingOfIntegers (ImagQuadField p.D)) *
          (y3 : NumberField.RingOfIntegers (ImagQuadField p.D)) *
          (y4 : NumberField.RingOfIntegers (ImagQuadField p.D))} * a2 ^ 3 := by
      rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
          hbeta1_span, hbeta3_span, hcbeta4_span,
          ← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
          ← hnorm1, ← hnorm3, ← hnorm4, show a2 ^ 3 = a2 * a2 * a2 by ring]
      ac_rfl
    have hnum3_span : Ideal.span {beta1 * conjAut p.D beta2 * beta4} =
        Ideal.span {(y1 : NumberField.RingOfIntegers (ImagQuadField p.D)) *
          (y2 : NumberField.RingOfIntegers (ImagQuadField p.D)) *
          (y4 : NumberField.RingOfIntegers (ImagQuadField p.D))} * a3 ^ 3 := by
      rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
          hbeta1_span, hcbeta2_span, hbeta4_span,
          ← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
          ← hnorm1, ← hnorm2, ← hnorm4, show a3 ^ 3 = a3 * a3 * a3 by ring]
      ac_rfl
    have hnum4_span : Ideal.span {beta1 * beta2 * conjAut p.D beta3} =
        Ideal.span {(y1 : NumberField.RingOfIntegers (ImagQuadField p.D)) *
          (y2 : NumberField.RingOfIntegers (ImagQuadField p.D)) *
          (y3 : NumberField.RingOfIntegers (ImagQuadField p.D))} * a4 ^ 3 := by
      rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
          hbeta1_span, hbeta2_span, hcbeta3_span,
          ← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
          ← hnorm1, ← hnorm2, ← hnorm3, show a4 ^ 3 = a4 * a4 * a4 by ring]
      ac_rfl
    rcases extract_alpha (by omega : 0 < y1) (by omega : 0 < y3) (by omega : 0 < y4)
        hnum2_span with ⟨alpha2, halpha2_def, halpha2_span⟩
    rcases extract_alpha (by omega : 0 < y1) (by omega : 0 < y2) (by omega : 0 < y4)
        hnum3_span with ⟨alpha3, halpha3_def, halpha3_span⟩
    rcases extract_alpha (by omega : 0 < y1) (by omega : 0 < y2) (by omega : 0 < y3)
        hnum4_span with ⟨alpha4, halpha4_def, halpha4_span⟩
    rcases ringOfIntegers_eq_mkHalf alpha2 with ⟨w2, q2, halpha2_eq⟩
    rcases ringOfIntegers_eq_mkHalf alpha3 with ⟨w3, q3, halpha3_eq⟩
    rcases ringOfIntegers_eq_mkHalf alpha4 with ⟨w4, q4, halpha4_eq⟩
    -- Cross-elements gamma2, gamma3, gamma4
    have hgnum2_span : Ideal.span {beta1 * conjAut p.D alpha2} =
        Ideal.span {(y2 : NumberField.RingOfIntegers (ImagQuadField p.D))} *
          (a3 * a4 * (conjIdeal a2) ^ 2) := by
      rw [← Ideal.span_singleton_mul_span_singleton, hbeta1_span, ← conjIdeal_span_singleton,
          halpha2_span, conjIdeal_pow, ← hnorm2,
          show (conjIdeal a2) ^ 3 = conjIdeal a2 * (conjIdeal a2) ^ 2 by ring]
      ac_rfl
    have hgnum3_span : Ideal.span {beta1 * conjAut p.D alpha3} =
        Ideal.span {(y3 : NumberField.RingOfIntegers (ImagQuadField p.D))} *
          (a2 * a4 * (conjIdeal a3) ^ 2) := by
      rw [← Ideal.span_singleton_mul_span_singleton, hbeta1_span, ← conjIdeal_span_singleton,
          halpha3_span, conjIdeal_pow, ← hnorm3,
          show (conjIdeal a3) ^ 3 = conjIdeal a3 * (conjIdeal a3) ^ 2 by ring]
      ac_rfl
    have hgnum4_span : Ideal.span {beta1 * conjAut p.D alpha4} =
        Ideal.span {(y4 : NumberField.RingOfIntegers (ImagQuadField p.D))} *
          (a2 * a3 * (conjIdeal a4) ^ 2) := by
      rw [← Ideal.span_singleton_mul_span_singleton, hbeta1_span, ← conjIdeal_span_singleton,
          halpha4_span, conjIdeal_pow, ← hnorm4,
          show (conjIdeal a4) ^ 3 = conjIdeal a4 * (conjIdeal a4) ^ 2 by ring]
      ac_rfl
    rcases extract_gamma (by omega : 0 < y2) hgnum2_span with ⟨gamma2, hgamma2_def⟩
    rcases extract_gamma (by omega : 0 < y3) hgnum3_span with ⟨gamma3, hgamma3_def⟩
    rcases extract_gamma (by omega : 0 < y4) hgnum4_span with ⟨gamma4, hgamma4_def⟩
    rcases ringOfIntegers_eq_mkHalf gamma2 with ⟨r2, n2, hgamma2_eq⟩
    rcases ringOfIntegers_eq_mkHalf gamma3 with ⟨r3, n3, hgamma3_eq⟩
    rcases ringOfIntegers_eq_mkHalf gamma4 with ⟨r4, n4, hgamma4_eq⟩
    exact ⟨{
      c1 := c1, c2 := c2, hc1 := hc1, hc2 := hc2, hH_gen := hH_gen
      a1 := a1, a2 := a2, a3 := a3, a4 := a4
      ha1_red := ha1_red, ha2_red := ha2_red, ha3_red := ha3_red, ha4_red := ha4_red
      ha1_prim := ha1_prim, ha2_prim := ha2_prim, ha3_prim := ha3_prim, ha4_prim := ha4_prim
      ha1_class := ha1_class, ha2_class := ha2_class, ha3_class := ha3_class, ha4_class := ha4_class
      y1 := y1, y2 := y2, y3 := y3, y4 := y4
      hy1_def := rfl, hy2_def := rfl, hy3_def := rfl, hy4_def := rfl
      hy1_gt := hy1_gt, hy2_gt := hy2_gt, hy3_gt := hy3_gt, hy4_gt := hy4_gt
      hy1_sq := hy1_sq_lt.le, hy2_sq := hy2_sq_lt.le, hy3_sq := hy3_sq_lt.le, hy4_sq := hy4_sq_lt.le
      hy2_le_y1 := hy21, hy3_le_y1 := hy31, hy4_le_y1 := hy41
      beta1 := beta1, beta2 := beta2, beta3 := beta3, beta4 := beta4
      u1 := u1, u2 := u2, u3 := u3, u4 := u4
      v1 := v1, v2 := v2, v3 := v3, v4 := v4
      hbeta1_eq := hbeta1_eq, hbeta2_eq := hbeta2_eq, hbeta3_eq := hbeta3_eq, hbeta4_eq := hbeta4_eq
      hbeta1_span := hbeta1_span, hbeta2_span := hbeta2_span,
      hbeta3_span := hbeta3_span, hbeta4_span := hbeta4_span
      hbeta1_sign := hbeta1_sign
      alpha2 := alpha2, alpha3 := alpha3, alpha4 := alpha4
      halpha2_def := halpha2_def, halpha3_def := halpha3_def, halpha4_def := halpha4_def
      w2 := w2, w3 := w3, w4 := w4, q2 := q2, q3 := q3, q4 := q4
      halpha2_eq := halpha2_eq, halpha3_eq := halpha3_eq, halpha4_eq := halpha4_eq
      halpha2_span := halpha2_span, halpha3_span := halpha3_span, halpha4_span := halpha4_span
      gamma2 := gamma2, gamma3 := gamma3, gamma4 := gamma4
      hgamma2_def := hgamma2_def, hgamma3_def := hgamma3_def, hgamma4_def := hgamma4_def
      r2 := r2, r3 := r3, r4 := r4, n2 := n2, n3 := n3, n4 := n4
      hgamma2_eq := hgamma2_eq, hgamma3_eq := hgamma3_eq, hgamma4_eq := hgamma4_eq
    }⟩
  · -- Part 2: Strict Minkowski-reduced inequalities for any datum
    intro d a y hcases
    have hfour := generators_four_ne_one p d.c1 d.c2 d.hc1 d.hc2 d.hH_gen
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact strict_minkowski_of_class p hfour.1 (p.pow_three_eq_one d.hc1)
        d.ha1_red d.ha1_prim.1 d.ha1_class d.hy1_def
    · exact strict_minkowski_of_class p hfour.2.1 (p.pow_three_eq_one d.hc2)
        d.ha2_red d.ha2_prim.1 d.ha2_class d.hy2_def
    · exact strict_minkowski_of_class p hfour.2.2.1
        (p.pow_three_eq_one (p.H.mul_mem d.hc1 d.hc2))
        d.ha3_red d.ha3_prim.1 d.ha3_class d.hy3_def
    · exact strict_minkowski_of_class p hfour.2.2.2
        (p.pow_three_eq_one (p.H.mul_mem (p.H.inv_mem d.hc1) d.hc2))
        d.ha4_red d.ha4_prim.1 d.ha4_class d.hy4_def

end Cl3SecondMoment
end
