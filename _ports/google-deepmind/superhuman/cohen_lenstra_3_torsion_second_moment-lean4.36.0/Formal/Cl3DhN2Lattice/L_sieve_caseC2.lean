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
import Formal.Cl3DhN2Lattice.D_disc
import Formal.Cl3DhN2Lattice.D_quad_field
import Formal.Cl3DhN2Lattice.D_quad_order
import Formal.Cl3DhN2Lattice.D_syzygy
import Formal.Cl3DhN2Lattice.D_psi
import Formal.Cl3DhN2Lattice.D_W_Sfund
import Formal.Cl3DhN2Lattice.D_sieve
import Formal.Cl3DhN2Lattice.L_disc_factor
import Formal.Cl3DhN2Lattice.L_quad_field_basis
import Formal.Cl3DhN2Lattice.L_quad_order_basis
import Formal.Cl3DhN2Lattice.L_norm_eq_index
import Formal.Cl3DhN2Lattice.L_ideals_of_norm_le_tau
import Formal.Cl3DhN2Lattice.L_syzygy_a
import Formal.Cl3DhN2Lattice.L_zeta_moebius
import Formal.Cl3DhN2Lattice.L_divisor_1
import Formal.Cl3DhN2Lattice.L_sieve_params
import Formal.Cl3DhN2Lattice.D_Dp
import Formal.Cl3DhN2Lattice.D_local_U
import Formal.Cl3DhN2Lattice.D_local_quad
import Formal.Cl3DhN2Lattice.D_mobius_R
import Formal.Cl3DhN2Lattice.D_padic_meas
import Formal.Cl3DhN2Lattice.D_rescaled
import Formal.Cl3DhN2Lattice.D_valid

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma isNegDisc_of_isNegFundDisc {D₀ : ℕ} (hD₀ : IsNegFundDisc D₀) : IsNegDisc D₀ := by
  rcases hD₀ with ⟨hmod, _⟩ | ⟨m, rfl, hm, _⟩
  · exact ⟨by omega, Or.inr hmod⟩
  · exact ⟨by omega, Or.inl (by omega)⟩

private lemma card_sol_u1_v1_le (D f D₀ M : ℕ) (hD₀ : IsNegFundDisc D₀)
    (hf : 1 ≤ f) (hfac : D = f ^ 2 * D₀) (hM : 1 ≤ M)
    (S : Finset (ℤ × ℤ))
    (hS : ∀ q ∈ S, q.1 ^ 2 + (D : ℤ) * q.2 ^ 2 = (M : ℤ)) :
    S.card ≤ 6 * (Nat.divisors M).card := by
  have hD₀_disc : IsNegDisc D₀ := isNegDisc_of_isNegFundDisc hD₀
  have hD₀_pos : 1 ≤ D₀ := hD₀_disc.1
  obtain ⟨e, he⟩ := (quadField_ringOfIntegers_eq.2.1 D₀ hD₀).1
  obtain ⟨b₀, hb₀0, hb₀1⟩ :=
    (quadOrder_mem_iff D₀ 1 D₀ hD₀_disc hD₀ le_rfl (by ring)).1.2.2.1
  have hb₀0_eq : b₀ 0 = 1 := Subtype.ext hb₀0
  let eLin : quadOrder D₀ ≃ₗ[ℤ] quadInt D₀ :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := fun n x => by
        change e (n • x) = n • e x
        exact map_zsmul e n x }
  let b : Module.Basis (Fin 2) ℤ (quadInt D₀) := b₀.map eLin
  have hb_eq : ∀ i : Fin 2, b i = e (b₀ i) := fun i => by
    rw [Module.Basis.map_apply]
    rfl
  have hb0 : b 0 = 1 := by
    rw [hb_eq, hb₀0_eq, map_one]
  let mkElt : ℤ × ℤ → quadInt D₀ := fun q =>
    (q.1 - (f : ℤ) * q.2 * (D₀ : ℤ)) • b 0 + (2 * (f : ℤ) * q.2) • b 1
  have hcoe_smul : ∀ (n : ℤ) (x : quadOrder D₀),
      ((n • x : quadOrder D₀) : ℂ) = (n : ℂ) * (x : ℂ) := by
    intro n x
    rw [AddSubgroupClass.coe_zsmul, zsmul_eq_mul]
  have hmk_coe : ∀ q : ℤ × ℤ,
      ((algebraMap (quadInt D₀) (quadField D₀) (mkElt q) : quadField D₀) : ℂ) =
        (q.1 : ℂ) + ((f : ℤ) * q.2 : ℂ) * (Complex.I * (Real.sqrt D₀ : ℂ)) := by
    intro q
    have hpre : mkElt q =
        e ((q.1 - (f : ℤ) * q.2 * (D₀ : ℤ)) • b₀ 0 + (2 * (f : ℤ) * q.2) • b₀ 1) := by
      simp only [mkElt, hb_eq, map_add, map_zsmul]
    rw [hpre, he, Subring.coe_add, hcoe_smul, hcoe_smul, hb₀0, hb₀1]
    push_cast
    ring
  have hmk_inj : Function.Injective mkElt := by
    intro q₁ q₂ hq
    have hc := congrArg
      (fun ξ : quadInt D₀ => ((algebraMap (quadInt D₀) (quadField D₀) ξ : quadField D₀) : ℂ)) hq
    rw [hmk_coe, hmk_coe] at hc
    have hrat :
        ((q₁.1 : ℚ) : ℂ) + ((((f : ℤ) * q₁.2 : ℤ) : ℚ) : ℂ) * (Complex.I * (Real.sqrt D₀ : ℂ)) =
        ((q₂.1 : ℚ) : ℂ) + ((((f : ℤ) * q₂.2 : ℤ) : ℚ) : ℂ) * (Complex.I * (Real.sqrt D₀ : ℂ)) := by
      simpa using hc
    have huniq := (quadField_ringOfIntegers_eq.1 D₀ hD₀_pos).2.2.2.1 _ _ _ _ hrat
    have h1 : q₁.1 = q₂.1 := by exact_mod_cast huniq.1
    have h2' : (f : ℤ) * q₁.2 = (f : ℤ) * q₂.2 := by exact_mod_cast huniq.2
    have hfZ : (f : ℤ) ≠ 0 := by omega
    have h2 : q₁.2 = q₂.2 := mul_left_cancel₀ hfZ h2'
    exact Prod.ext h1 h2
  have hk_exists : ∃ k : ℤ, 2 * k = (D₀ : ℤ) * ((D₀ : ℤ) + 1) := by
    refine ⟨(D₀ : ℤ) * ((D₀ : ℤ) + 1) / 2, ?_⟩
    have hmod : ((D₀ : ℤ) * ((D₀ : ℤ) + 1)) % 2 = 0 := by
      rcases Int.emod_two_eq_zero_or_one (D₀ : ℤ) with h | h <;>
        simp [Int.mul_emod, Int.add_emod, h]
    omega
  obtain ⟨k, hk⟩ := hk_exists
  have hmk_norm : ∀ q : ℤ × ℤ, Algebra.norm ℤ (mkElt q) = q.1 ^ 2 + (D : ℤ) * q.2 ^ 2 := by
    intro q
    have hmul0 : mkElt q * b 0 =
        (q.1 - (f : ℤ) * q.2 * (D₀ : ℤ)) • b 0 + (2 * (f : ℤ) * q.2) • b 1 := by
      calc mkElt q * b 0 = mkElt q * 1 := by rw [hb0]
        _ = mkElt q := mul_one _
    have hmul1 : mkElt q * b 1 =
        (-(f : ℤ) * q.2 * k) • b 0 + (q.1 + (f : ℤ) * q.2 * (D₀ : ℤ)) • b 1 := by
      apply e.symm.injective
      have hL : e.symm (mkElt q * b 1) =
          ((q.1 - (f : ℤ) * q.2 * (D₀ : ℤ)) • b₀ 0 + (2 * (f : ℤ) * q.2) • b₀ 1) * b₀ 1 := by
        simp only [mkElt, hb_eq, map_mul, map_add, map_zsmul, RingEquiv.symm_apply_apply]
      have hR : e.symm ((-(f : ℤ) * q.2 * k) • b 0 + (q.1 + (f : ℤ) * q.2 * (D₀ : ℤ)) • b 1) =
          (-(f : ℤ) * q.2 * k) • b₀ 0 + (q.1 + (f : ℤ) * q.2 * (D₀ : ℤ)) • b₀ 1 := by
        simp only [hb_eq, map_add, map_zsmul, RingEquiv.symm_apply_apply]
      rw [hL, hR]
      apply Subtype.ext
      simp only [Subring.coe_mul, Subring.coe_add, hcoe_smul, hb₀0, hb₀1]
      push_cast
      have hsqR : (Real.sqrt D₀ : ℂ) ^ 2 = (D₀ : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg D₀), Complex.ofReal_natCast]
      have hkC : (2 : ℂ) * (k : ℂ) = (D₀ : ℂ) * ((D₀ : ℂ) + 1) := by exact_mod_cast hk
      linear_combination
        ((f : ℂ) * (q.2 : ℂ) / 2) * (Real.sqrt D₀ : ℂ) ^ 2 * Complex.I_sq -
        ((f : ℂ) * (q.2 : ℂ) / 2) * hsqR +
        ((f : ℂ) * (q.2 : ℂ) / 2) * hkC
    rw [Algebra.norm_eq_matrix_det b, Matrix.det_fin_two]
    simp only [Algebra.leftMulMatrix_eq_repr_mul, hmul0, hmul1, map_add, map_zsmul,
      Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Module.Basis.repr_self, Finsupp.single_eq_same]
    have h01 : (Finsupp.single (0 : Fin 2) (1 : ℤ)) 1 = 0 := by simp
    have h10 : (Finsupp.single (1 : Fin 2) (1 : ℤ)) 0 = 0 := by simp
    rw [h01, h10]
    have hDZ : (D : ℤ) = (f : ℤ) ^ 2 * (D₀ : ℤ) := by exact_mod_cast hfac
    rw [hDZ]
    linear_combination (f : ℤ) ^ 2 * q.2 ^ 2 * hk
  obtain ⟨hfin, hcard⟩ := (quadInt_card_norm_le_six_tau D₀ hD₀ M hM).2
  have : Finite {ξ : quadInt D₀ // Algebra.norm ℤ ξ = (M : ℤ)} := hfin
  let φ : S → {ξ : quadInt D₀ // Algebra.norm ℤ ξ = (M : ℤ)} := fun q =>
    ⟨mkElt q.1, by rw [hmk_norm]; exact hS q.1 q.2⟩
  have hφ_inj : Function.Injective φ := fun a b hab =>
    Subtype.ext (hmk_inj (congrArg Subtype.val hab))
  calc S.card = Fintype.card S := (Fintype.card_coe S).symm
    _ = Nat.card S := (Nat.card_eq_fintype_card).symm
    _ ≤ Nat.card {ξ : quadInt D₀ // Algebra.norm ℤ ξ = (M : ℤ)} :=
        Nat.card_le_card_of_injective φ hφ_inj
    _ ≤ 6 * (Nat.divisors M).card := hcard

private structure TupleInfo (X T : ℝ) (s : ℕ) (x : Fin 4 → ℤ) where
  y : ℤ
  z : ℤ
  r : ℤ
  D : ℤ
  u₁ : ℤ
  hy_div : (x 0 ^ 2 + x 1 * x 2) / (s : ℤ) ^ 2 = y
  hz_div : (x 1 ^ 2 + x 0 * x 3) / (s : ℤ) ^ 2 = z
  hr_div : (x 2 * x 3 - x 0 * x 1) / (s : ℤ) ^ 2 = r
  hD_div : Dnum x / (s : ℤ) ^ 6 = D
  hz_mul : x 1 ^ 2 + x 0 * x 3 = z * (s : ℤ) ^ 2
  hD_mul : 4 * y * z - r ^ 2 = D * (s : ℤ) ^ 2
  hu₁_mul : z * x 2 + y * x 1 = u₁ * (s : ℤ)
  hu₁_div : (z * x 2 + y * x 1) / (s : ℤ) = u₁
  hdiff : z * x 2 - y * x 1 = x 0 * r
  hnorm : u₁ ^ 2 + D * x 0 ^ 2 = 4 * y ^ 2 * z
  hD_gt4 : 4 < D
  hD_disc : IsNegDisc D.toNat
  hy_ge1 : 1 ≤ y
  hz_ge1 : 1 ≤ z
  hy_lt : (y : ℝ) < Real.sqrt 2 * T * X ^ (1 / 2 : ℝ)
  hz_lt : (z : ℝ) < Real.sqrt 2 * T * X ^ (1 / 2 : ℝ)

private lemma mk_tupleInfo (X T : ℝ) (s : ℕ) (hs : 1 ≤ s) (x : Fin 4 → ℤ)
    (y z r D u₁ : ℤ)
    (hy : (y : ℚ) = syzygyY (fun i => (x i : ℚ)) (s : ℚ))
    (hz : (z : ℚ) = syzygyZ (fun i => (x i : ℚ)) (s : ℚ))
    (hr : (r : ℚ) = syzygyR (fun i => (x i : ℚ)) (s : ℚ))
    (hD : (D : ℚ) = syzygyD (fun i => (x i : ℚ)) (s : ℚ))
    (hu₁ : (u₁ : ℚ) = syzygyU1 (fun i => (x i : ℚ)) (s : ℚ))
    (hDnum : (D : ℚ) = ((Dnum x : ℤ) : ℚ) / (s : ℚ) ^ 6)
    (hD_gt4 : 4 < D) (hD_disc : IsNegDisc D.toNat)
    (hy_ge1 : 1 ≤ y) (hz_ge1 : 1 ≤ z)
    (hy_lt : (y : ℝ) < Real.sqrt 2 * T * X ^ (1 / 2 : ℝ))
    (hz_lt : (z : ℝ) < Real.sqrt 2 * T * X ^ (1 / 2 : ℝ)) :
    Nonempty (TupleInfo X T s x) := by
  have hsQ : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsZ : (s : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  have hy_mul : x 0 ^ 2 + x 1 * x 2 = y * (s : ℤ) ^ 2 := by
    have hq : ((x 0 ^ 2 + x 1 * x 2 : ℤ) : ℚ) = ((y * (s : ℤ) ^ 2 : ℤ) : ℚ) := by
      push_cast; rw [hy]; unfold syzygyY; field_simp
    exact_mod_cast hq
  have hz_mul : x 1 ^ 2 + x 0 * x 3 = z * (s : ℤ) ^ 2 := by
    have hq : ((x 1 ^ 2 + x 0 * x 3 : ℤ) : ℚ) = ((z * (s : ℤ) ^ 2 : ℤ) : ℚ) := by
      push_cast; rw [hz]; unfold syzygyZ; field_simp
    exact_mod_cast hq
  have hr_mul : x 2 * x 3 - x 0 * x 1 = r * (s : ℤ) ^ 2 := by
    have hq : ((x 2 * x 3 - x 0 * x 1 : ℤ) : ℚ) = ((r * (s : ℤ) ^ 2 : ℤ) : ℚ) := by
      push_cast; rw [hr]; unfold syzygyR; field_simp
    exact_mod_cast hq
  have hDnum_mul : Dnum x = D * (s : ℤ) ^ 6 := by
    have hq : ((Dnum x : ℤ) : ℚ) = ((D * (s : ℤ) ^ 6 : ℤ) : ℚ) := by
      push_cast; rw [hDnum]; field_simp
    exact_mod_cast hq
  have hD_mul : 4 * y * z - r ^ 2 = D * (s : ℤ) ^ 2 := by
    have hq : ((4 * y * z - r ^ 2 : ℤ) : ℚ) = ((D * (s : ℤ) ^ 2 : ℤ) : ℚ) := by
      push_cast; rw [hD]; unfold syzygyD; rw [← hy, ← hz, ← hr]; field_simp
    exact_mod_cast hq
  have hu₁_mul : z * x 2 + y * x 1 = u₁ * (s : ℤ) := by
    have hq : ((z * x 2 + y * x 1 : ℤ) : ℚ) = ((u₁ * (s : ℤ) : ℤ) : ℚ) := by
      push_cast; rw [hu₁]; unfold syzygyU1; rw [← hy, ← hz]; field_simp
    exact_mod_cast hq
  have hdiff : z * x 2 - y * x 1 = x 0 * r := by
    have hq : ((z * x 2 - y * x 1 : ℤ) : ℚ) = ((x 0 * r : ℤ) : ℚ) := by
      push_cast; rw [hy, hz, hr]; unfold syzygyY syzygyZ syzygyR; field_simp; ring
    exact_mod_cast hq
  have hnorm : u₁ ^ 2 + D * x 0 ^ 2 = 4 * y ^ 2 * z := by
    have hq : ((u₁ ^ 2 + D * x 0 ^ 2 : ℤ) : ℚ) = ((4 * y ^ 2 * z : ℤ) : ℚ) := by
      push_cast; rw [hu₁, hD, hy, hz]
      unfold syzygyU1 syzygyD syzygyY syzygyZ syzygyR
      field_simp; ring
    exact_mod_cast hq
  exact ⟨{
    y := y
    z := z
    r := r
    D := D
    u₁ := u₁
    hy_div := by rw [hy_mul, Int.mul_ediv_cancel _ (pow_ne_zero 2 hsZ)]
    hz_div := by rw [hz_mul, Int.mul_ediv_cancel _ (pow_ne_zero 2 hsZ)]
    hr_div := by rw [hr_mul, Int.mul_ediv_cancel _ (pow_ne_zero 2 hsZ)]
    hD_div := by rw [hDnum_mul, Int.mul_ediv_cancel _ (pow_ne_zero 6 hsZ)]
    hz_mul := hz_mul
    hD_mul := hD_mul
    hu₁_mul := hu₁_mul
    hu₁_div := by rw [hu₁_mul, Int.mul_ediv_cancel _ hsZ]
    hdiff := hdiff
    hnorm := hnorm
    hD_gt4 := hD_gt4
    hD_disc := hD_disc
    hy_ge1 := hy_ge1
    hz_ge1 := hz_ge1
    hy_lt := hy_lt
    hz_lt := hz_lt
  }⟩

private lemma prime_dvd_r {p : ℕ} (hp : p.Prime) {y z r D s : ℤ}
    (hpy : (p : ℤ) ∣ y) (hpz : (p : ℤ) ∣ z) (hpD : (p : ℤ) ^ 2 ∣ D)
    (heq : 4 * y * z - r ^ 2 = D * s ^ 2) : (p : ℤ) ∣ r := by
  obtain ⟨y', hy'⟩ := hpy
  obtain ⟨z', hz'⟩ := hpz
  obtain ⟨D', hD'⟩ := hpD
  have hdiv : (p : ℤ) ∣ r ^ 2 := ⟨(p : ℤ) * (4 * y' * z' - D' * s ^ 2), by
    linear_combination -heq + 4 * y' * (p : ℤ) * hz' + 4 * z * hy' - s ^ 2 * hD'⟩
  exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hdiv

private lemma card_triples_le (H : ℝ) (hH : 8 ≤ H) :
    (((Finset.Icc (1 : ℤ) ⌊Real.sqrt 2 * H⌋) ×ˢ
      ((Finset.Icc (1 : ℤ) ⌊Real.sqrt 2 * H⌋) ×ˢ
        (Finset.Icc (-⌊2 * Real.sqrt 2 * H⌋) ⌊2 * Real.sqrt 2 * H⌋))).card : ℝ) ≤
      14 * H ^ 3 := by
  set a : ℤ := ⌊Real.sqrt 2 * H⌋
  set b : ℤ := ⌊2 * Real.sqrt 2 * H⌋
  have hsq2_pos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have ha_nonneg : 0 ≤ a := Int.floor_nonneg.mpr (by positivity)
  have hb_nonneg : 0 ≤ b := Int.floor_nonneg.mpr (by positivity)
  have hcard_a : ((Finset.Icc (1 : ℤ) a).card : ℝ) ≤ Real.sqrt 2 * H := by
    rw [Int.card_Icc]
    have h1 : (a + 1 - 1).toNat = a.toNat := by ring_nf
    rw [h1]
    have h2 : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg ha_nonneg]
    rw [h2]
    exact Int.floor_le (Real.sqrt 2 * H)
  have hcard_b : ((Finset.Icc (-b) b).card : ℝ) ≤ 4 * Real.sqrt 2 * H + 1 := by
    rw [Int.card_Icc]
    have h1 : b + 1 - -b = 2 * b + 1 := by ring
    rw [h1]
    have h2 : (((2 * b + 1).toNat : ℕ) : ℝ) = ((2 * b + 1 : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [h2]
    push_cast
    linarith only [Int.floor_le (2 * Real.sqrt 2 * H)]
  have hsq2_lt : Real.sqrt 2 < 3 / 2 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hb_le : 4 * Real.sqrt 2 * H + 1 ≤ 7 * H := by nlinarith only [hsq2_lt, hH]
  have hprod_a : (Real.sqrt 2 * H) * (Real.sqrt 2 * H) = 2 * H ^ 2 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [Finset.card_product, Nat.cast_mul]
  calc ((Finset.Icc (1 : ℤ) a).card : ℝ) *
        (((Finset.Icc (1 : ℤ) a).card : ℝ) * ((Finset.Icc (-b) b).card : ℝ))
      ≤ (Real.sqrt 2 * H) * ((Real.sqrt 2 * H) * (7 * H)) := by
        gcongr
        exact hcard_b.trans hb_le
    _ = ((Real.sqrt 2 * H) * (Real.sqrt 2 * H)) * (7 * H) := by ring
    _ = (2 * H ^ 2) * (7 * H) := by rw [hprod_a]
    _ = 14 * H ^ 3 := by ring

private lemma card_fiber_le {X T C_div : ℝ} (hX_pos : 0 < X)
    (hT : T = X ^ (1 / 400 : ℝ))
    (hM_bound : 8 * Real.sqrt 2 * X ^ (603 / 400 : ℝ) ≤ X ^ 2)
    (hC_div_ge : 1 ≤ C_div)
    (hC_div : ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ C_div * (n : ℝ) ^ (1 / 200 : ℝ))
    {s p : ℕ} (hs1 : 1 ≤ s) (hp : p.Prime)
    (F : Finset (Fin 4 → ℤ))
    (hF_info : ∀ x ∈ F, Nonempty (TupleInfo X T s x))
    (hF_nz : ∀ x ∈ F, x 0 ≠ 0)
    (hF_div : ∀ x ∈ F,
      (p : ℤ) ^ 2 ∣ (Dnum x / (s : ℤ) ^ 6) ∧
      (p : ℤ) ∣ ((x 0 ^ 2 + x 1 * x 2) / (s : ℤ) ^ 2) ∧
      (p : ℤ) ∣ ((x 1 ^ 2 + x 0 * x 3) / (s : ℤ) ^ 2))
    (hF_proj : ∀ x₁ ∈ F, ∀ x₂ ∈ F,
      ((x₁ 0 ^ 2 + x₁ 1 * x₁ 2) / (s : ℤ) ^ 2 / (p : ℤ),
       (x₁ 1 ^ 2 + x₁ 0 * x₁ 3) / (s : ℤ) ^ 2 / (p : ℤ),
       (x₁ 2 * x₁ 3 - x₁ 0 * x₁ 1) / (s : ℤ) ^ 2 / (p : ℤ)) =
      ((x₂ 0 ^ 2 + x₂ 1 * x₂ 2) / (s : ℤ) ^ 2 / (p : ℤ),
       (x₂ 1 ^ 2 + x₂ 0 * x₂ 3) / (s : ℤ) ^ 2 / (p : ℤ),
       (x₂ 2 * x₂ 3 - x₂ 0 * x₂ 1) / (s : ℤ) ^ 2 / (p : ℤ))) :
    (F.card : ℝ) ≤ 6 * C_div * X ^ (1 / 100 : ℝ) := by
  classical
  by_cases hne : F.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨I₀⟩ := hF_info x₀ hx₀
    have hdiv₀ := hF_div x₀ hx₀
    have hpy0 : (p : ℤ) ∣ I₀.y := by rw [← I₀.hy_div]; exact hdiv₀.2.1
    have hpz0 : (p : ℤ) ∣ I₀.z := by rw [← I₀.hz_div]; exact hdiv₀.2.2
    have hpD0 : (p : ℤ) ^ 2 ∣ I₀.D := by rw [← I₀.hD_div]; exact hdiv₀.1
    have hpr0 : (p : ℤ) ∣ I₀.r := prime_dvd_r hp hpy0 hpz0 hpD0 I₀.hD_mul
    set Dnat : ℕ := I₀.D.toNat
    have hDnat_eq : (Dnat : ℤ) = I₀.D := Int.toNat_of_nonneg (by have := I₀.hD_gt4; omega)
    have hDnat_pos : 1 ≤ Dnat := by have := I₀.hD_gt4; omega
    obtain ⟨⟨f, D₀⟩, ⟨hf1, hD₀_fund, hD_fac⟩, _⟩ :=
      (disc_unique_factorization Dnat hDnat_pos).2.1 I₀.hD_disc
    set M_int : ℤ := 4 * I₀.y ^ 2 * I₀.z
    have hM_int_ge : 4 ≤ M_int := by
      have hy1 := I₀.hy_ge1
      have hz1 := I₀.hz_ge1
      have hsq : 1 ≤ I₀.y ^ 2 := by nlinarith only [hy1]
      nlinarith only [hsq, hz1]
    set M : ℕ := M_int.toNat
    have hM_eq : (M : ℤ) = 4 * I₀.y ^ 2 * I₀.z := Int.toNat_of_nonneg (by omega)
    have hM_ge1 : 1 ≤ M := by omega
    have hsame : ∀ x ∈ F,
        ∃ u₁ : ℤ,
          x 1 ^ 2 + x 0 * x 3 = I₀.z * (s : ℤ) ^ 2 ∧
          I₀.z * x 2 + I₀.y * x 1 = u₁ * (s : ℤ) ∧
          (I₀.z * x 2 + I₀.y * x 1) / (s : ℤ) = u₁ ∧
          I₀.z * x 2 - I₀.y * x 1 = x 0 * I₀.r ∧
          u₁ ^ 2 + (Dnat : ℤ) * x 0 ^ 2 = (M : ℤ) := by
      intro x hx
      obtain ⟨Ix⟩ := hF_info x hx
      have hdiv := hF_div x hx
      have hpy : (p : ℤ) ∣ Ix.y := by rw [← Ix.hy_div]; exact hdiv.2.1
      have hpz : (p : ℤ) ∣ Ix.z := by rw [← Ix.hz_div]; exact hdiv.2.2
      have hpD : (p : ℤ) ^ 2 ∣ Ix.D := by rw [← Ix.hD_div]; exact hdiv.1
      have hpr : (p : ℤ) ∣ Ix.r := prime_dvd_r hp hpy hpz hpD Ix.hD_mul
      have hproj := hF_proj x hx x₀ hx₀
      rw [Ix.hy_div, Ix.hz_div, Ix.hr_div, I₀.hy_div, I₀.hz_div, I₀.hr_div] at hproj
      have hy_div : Ix.y / (p : ℤ) = I₀.y / (p : ℤ) := congrArg Prod.fst hproj
      have hz_div : Ix.z / (p : ℤ) = I₀.z / (p : ℤ) := congrArg (fun w => w.2.1) hproj
      have hr_div : Ix.r / (p : ℤ) = I₀.r / (p : ℤ) := congrArg (fun w => w.2.2) hproj
      have hy_eq : Ix.y = I₀.y := by
        rw [← Int.mul_ediv_cancel' hpy, ← Int.mul_ediv_cancel' hpy0, hy_div]
      have hz_eq : Ix.z = I₀.z := by
        rw [← Int.mul_ediv_cancel' hpz, ← Int.mul_ediv_cancel' hpz0, hz_div]
      have hr_eq : Ix.r = I₀.r := by
        rw [← Int.mul_ediv_cancel' hpr, ← Int.mul_ediv_cancel' hpr0, hr_div]
      have hD_eq : Ix.D = I₀.D := by
        have hs2 : (s : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.natCast_ne_zero.mpr (by omega))
        have h1 : Ix.D * (s : ℤ) ^ 2 = I₀.D * (s : ℤ) ^ 2 := by
          rw [← Ix.hD_mul, ← I₀.hD_mul, hy_eq, hz_eq, hr_eq]
        exact mul_right_cancel₀ hs2 h1
      refine ⟨Ix.u₁, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hz_eq]; exact Ix.hz_mul
      · rw [← hy_eq, ← hz_eq]; exact Ix.hu₁_mul
      · rw [← hy_eq, ← hz_eq]; exact Ix.hu₁_div
      · rw [← hy_eq, ← hz_eq, ← hr_eq]; exact Ix.hdiff
      · rw [hDnat_eq, hM_eq, ← hD_eq, ← hy_eq, ← hz_eq]; exact Ix.hnorm
    let pairMap : (Fin 4 → ℤ) → ℤ × ℤ := fun x =>
      ((I₀.z * x 2 + I₀.y * x 1) / (s : ℤ), x 0)
    have hpair_inj : Set.InjOn pairMap (F : Set (Fin 4 → ℤ)) := by
      intro x₁ hx₁ x₂ hx₂ heq
      obtain ⟨u₁, h1z, h1add, h1div, h1sub, _⟩ := hsame x₁ hx₁
      obtain ⟨u₂, h2z, h2add, h2div, h2sub, _⟩ := hsame x₂ hx₂
      have h0 : x₁ 0 = x₂ 0 := congrArg Prod.snd heq
      have hu : u₁ = u₂ := by
        have h := congrArg Prod.fst heq
        simpa only [pairMap, h1div, h2div] using h
      have h2 : x₁ 2 = x₂ 2 := by
        have h : 2 * I₀.z * x₁ 2 = 2 * I₀.z * x₂ 2 := by
          linear_combination h1add + h1sub - h2add - h2sub + (s : ℤ) * hu + I₀.r * h0
        have hzne : 2 * I₀.z ≠ 0 := by have := I₀.hz_ge1; omega
        exact mul_left_cancel₀ hzne h
      have h1 : x₁ 1 = x₂ 1 := by
        have h : 2 * I₀.y * x₁ 1 = 2 * I₀.y * x₂ 1 := by
          linear_combination h1add - h1sub - h2add + h2sub + (s : ℤ) * hu - I₀.r * h0
        have hyne : 2 * I₀.y ≠ 0 := by have := I₀.hy_ge1; omega
        exact mul_left_cancel₀ hyne h
      have h3 : x₁ 3 = x₂ 3 := by
        have h : x₁ 0 * x₁ 3 = x₁ 0 * x₂ 3 := by
          linear_combination h1z - h2z - (x₁ 1 + x₂ 1) * h1 - x₂ 3 * h0
        exact mul_left_cancel₀ (hF_nz x₁ hx₁) h
      ext i
      fin_cases i <;> assumption
    have hcard_le : F.card ≤ 6 * (Nat.divisors M).card := by
      calc F.card = (F.image pairMap).card := (Finset.card_image_of_injOn hpair_inj).symm
        _ ≤ 6 * (Nat.divisors M).card := by
            refine card_sol_u1_v1_le Dnat f D₀ M hD₀_fund hf1 hD_fac hM_ge1 _ ?_
            intro q hq
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
            obtain ⟨u₁, _, _, hdiv, _, hnorm⟩ := hsame x hx
            simpa only [pairMap, hdiv] using hnorm
    have hM_le_X2 : (M : ℝ) ≤ X ^ 2 := by
      have hM_real : (M : ℝ) = 4 * (I₀.y : ℝ) ^ 2 * (I₀.z : ℝ) := by
        exact_mod_cast hM_eq
      set U : ℝ := Real.sqrt 2 * T * X ^ (1 / 2 : ℝ)
      have hy₀_nn : 0 ≤ (I₀.y : ℝ) := by
        have := I₀.hy_ge1; exact_mod_cast (by omega : (0 : ℤ) ≤ I₀.y)
      have hz₀_nn : 0 ≤ (I₀.z : ℝ) := by
        have := I₀.hz_ge1; exact_mod_cast (by omega : (0 : ℤ) ≤ I₀.z)
      have hy_lt : (I₀.y : ℝ) < U := I₀.hy_lt
      have hz_lt : (I₀.z : ℝ) < U := I₀.hz_lt
      have hsq : (I₀.y : ℝ) ^ 2 < U ^ 2 := by nlinarith only [hy_lt, hy₀_nn]
      have hcube : (M : ℝ) < 4 * U ^ 2 * U := by
        rw [hM_real]
        nlinarith only [hsq, hz_lt, hz₀_nn, hy₀_nn]
      have hexp : 4 * U ^ 2 * U = 8 * Real.sqrt 2 * X ^ (603 / 400 : ℝ) := by
        have hT3 : T ^ 3 = X ^ (3 / 400 : ℝ) := by
          rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
          norm_num
        have hX3 : (X ^ (1 / 2 : ℝ)) ^ 3 = X ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
          norm_num
        have hadd : X ^ (3 / 400 : ℝ) * X ^ (3 / 2 : ℝ) = X ^ (603 / 400 : ℝ) := by
          rw [← Real.rpow_add hX_pos]
          norm_num
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        calc 4 * U ^ 2 * U
            = 4 * Real.sqrt 2 ^ 2 * Real.sqrt 2 * (T ^ 3 * (X ^ (1 / 2 : ℝ)) ^ 3) := by
              simp only [U]; ring
          _ = 8 * Real.sqrt 2 * (X ^ (3 / 400 : ℝ) * X ^ (3 / 2 : ℝ)) := by
              rw [hsq2, hT3, hX3]; ring
          _ = 8 * Real.sqrt 2 * X ^ (603 / 400 : ℝ) := by rw [hadd]
      linarith only [hcube, hexp, hM_bound]
    have hM_rpow : (M : ℝ) ^ (1 / 200 : ℝ) ≤ X ^ (1 / 100 : ℝ) := by
      calc (M : ℝ) ^ (1 / 200 : ℝ)
          ≤ (X ^ (2 : ℝ)) ^ (1 / 200 : ℝ) := by
            refine Real.rpow_le_rpow (Nat.cast_nonneg M) ?_ (by norm_num)
            simpa [Real.rpow_two] using hM_le_X2
        _ = X ^ (1 / 100 : ℝ) := by
            rw [← Real.rpow_mul hX_pos.le]
            norm_num
    calc (F.card : ℝ) ≤ 6 * ((Nat.divisors M).card : ℝ) := by exact_mod_cast hcard_le
      _ ≤ 6 * (C_div * (M : ℝ) ^ (1 / 200 : ℝ)) := by gcongr; exact hC_div M hM_ge1
      _ ≤ 6 * (C_div * X ^ (1 / 100 : ℝ)) := by gcongr
      _ = 6 * C_div * X ^ (1 / 100 : ℝ) := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

private lemma card_C2p_le {X T C_div : ℝ} (hX_pos : 0 < X) (hT_ge8 : 8 ≤ T)
    (hT : T = X ^ (1 / 400 : ℝ))
    (hM_bound : 8 * Real.sqrt 2 * X ^ (603 / 400 : ℝ) ≤ X ^ 2)
    (hC_div_ge : 1 ≤ C_div)
    (hC_div : ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ C_div * (n : ℝ) ^ (1 / 200 : ℝ))
    {s p : ℕ} (hs1 : 1 ≤ s) (hp : p.Prime) (hphi : (p : ℝ) < X ^ (1 / 2 : ℝ))
    (C2p : Finset (Fin 4 → ℤ))
    (hinfo : ∀ x ∈ C2p, Nonempty (TupleInfo X T s x))
    (hnz : ∀ x ∈ C2p, x 0 ≠ 0)
    (hdiv : ∀ x ∈ C2p,
      (p : ℤ) ^ 2 ∣ (Dnum x / (s : ℤ) ^ 6) ∧
      (p : ℤ) ∣ ((x 0 ^ 2 + x 1 * x 2) / (s : ℤ) ^ 2) ∧
      (p : ℤ) ∣ ((x 1 ^ 2 + x 0 * x 3) / (s : ℤ) ^ 2)) :
    (C2p.card : ℝ) ≤
      84 * C_div * (T * X ^ (1 / 2 : ℝ)) ^ 3 * X ^ (1 / 100 : ℝ) * (1 / (p : ℝ) ^ 3) := by
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpZ_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
  set H : ℝ := T * X ^ (1 / 2 : ℝ) / (p : ℝ)
  have hH_ge8 : 8 ≤ H := by
    have h1 : 1 < X ^ (1 / 2 : ℝ) / (p : ℝ) := (one_lt_div hp_pos).mpr hphi
    have h2 : H = T * (X ^ (1 / 2 : ℝ) / (p : ℝ)) := by ring
    nlinarith only [hT_ge8, h1, h2]
  let Triples : Finset (ℤ × ℤ × ℤ) :=
    (Finset.Icc (1 : ℤ) ⌊Real.sqrt 2 * H⌋) ×ˢ
      ((Finset.Icc (1 : ℤ) ⌊Real.sqrt 2 * H⌋) ×ˢ
        (Finset.Icc (-⌊2 * Real.sqrt 2 * H⌋) ⌊2 * Real.sqrt 2 * H⌋))
  let proj : (Fin 4 → ℤ) → ℤ × ℤ × ℤ := fun x =>
    ((x 0 ^ 2 + x 1 * x 2) / (s : ℤ) ^ 2 / (p : ℤ),
     (x 1 ^ 2 + x 0 * x 3) / (s : ℤ) ^ 2 / (p : ℤ),
     (x 2 * x 3 - x 0 * x 1) / (s : ℤ) ^ 2 / (p : ℤ))
  let Fiber : ℤ × ℤ × ℤ → Finset (Fin 4 → ℤ) := fun t => C2p.filter (fun x => proj x = t)
  have hC2p_sub : C2p ⊆ Triples.biUnion Fiber := by
    intro x hx
    obtain ⟨Ix⟩ := hinfo x hx
    have hxd := hdiv x hx
    have hpy : (p : ℤ) ∣ Ix.y := by rw [← Ix.hy_div]; exact hxd.2.1
    have hpz : (p : ℤ) ∣ Ix.z := by rw [← Ix.hz_div]; exact hxd.2.2
    have hpD : (p : ℤ) ^ 2 ∣ Ix.D := by rw [← Ix.hD_div]; exact hxd.1
    have hpr : (p : ℤ) ∣ Ix.r := prime_dvd_r hp hpy hpz hpD Ix.hD_mul
    set y' : ℤ := Ix.y / (p : ℤ)
    set z' : ℤ := Ix.z / (p : ℤ)
    set r' : ℤ := Ix.r / (p : ℤ)
    have hy_eq : (p : ℤ) * y' = Ix.y := Int.mul_ediv_cancel' hpy
    have hz_eq : (p : ℤ) * z' = Ix.z := Int.mul_ediv_cancel' hpz
    have hr_eq : (p : ℤ) * r' = Ix.r := Int.mul_ediv_cancel' hpr
    have hy'_ge1 : 1 ≤ y' := by
      have hy1 := Ix.hy_ge1
      nlinarith only [hy_eq, hy1, hpZ_pos]
    have hz'_ge1 : 1 ≤ z' := by
      have hz1 := Ix.hz_ge1
      nlinarith only [hz_eq, hz1, hpZ_pos]
    have hpH : (p : ℝ) * (Real.sqrt 2 * H) = Real.sqrt 2 * T * X ^ (1 / 2 : ℝ) := by
      simp only [H]; field_simp
    have hy'_lt : (y' : ℝ) < Real.sqrt 2 * H := by
      have h1 : (p : ℝ) * (y' : ℝ) = (Ix.y : ℝ) := by exact_mod_cast hy_eq
      exact lt_of_mul_lt_mul_left (by linarith only [h1, hpH, Ix.hy_lt]) hp_pos.le
    have hz'_lt : (z' : ℝ) < Real.sqrt 2 * H := by
      have h1 : (p : ℝ) * (z' : ℝ) = (Ix.z : ℝ) := by exact_mod_cast hz_eq
      exact lt_of_mul_lt_mul_left (by linarith only [h1, hpH, Ix.hz_lt]) hp_pos.le
    have hr'_sq : r' ^ 2 < 4 * y' * z' := by
      have hsZ_pos : (0 : ℤ) < (s : ℤ) := Int.natCast_pos.mpr hs1
      have hD_pos : 0 < Ix.D := by have := Ix.hD_gt4; omega
      have hDs2 : 0 < Ix.D * (s : ℤ) ^ 2 := mul_pos hD_pos (sq_pos_of_pos hsZ_pos)
      have h1 : Ix.r ^ 2 < 4 * Ix.y * Ix.z := by linarith only [Ix.hD_mul, hDs2]
      have hl : Ix.r ^ 2 = (p : ℤ) ^ 2 * r' ^ 2 := by rw [← hr_eq]; ring
      have hr'' : 4 * Ix.y * Ix.z = (p : ℤ) ^ 2 * (4 * y' * z') := by
        rw [← hy_eq, ← hz_eq]; ring
      have h2 : (p : ℤ) ^ 2 * r' ^ 2 < (p : ℤ) ^ 2 * (4 * y' * z') := by linarith only [h1, hl, hr'']
      exact lt_of_mul_lt_mul_left h2 (sq_nonneg (p : ℤ))
    have hr'_lt : -(2 * Real.sqrt 2 * H) < (r' : ℝ) ∧ (r' : ℝ) < 2 * Real.sqrt 2 * H := by
      have h1 : (r' : ℝ) ^ 2 < 4 * (y' : ℝ) * (z' : ℝ) := by exact_mod_cast hr'_sq
      have hy'_nn : 0 ≤ (y' : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ y')
      have hz'_nn : 0 ≤ (z' : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ z')
      have hprod : (y' : ℝ) * (z' : ℝ) < (Real.sqrt 2 * H) * (Real.sqrt 2 * H) :=
        mul_lt_mul'' hy'_lt hz'_lt hy'_nn hz'_nn
      have h3 : (r' : ℝ) ^ 2 < (2 * Real.sqrt 2 * H) ^ 2 := by linarith only [h1, hprod]
      have h2H_nn : 0 ≤ 2 * Real.sqrt 2 * H := by positivity
      constructor <;> nlinarith only [h3, h2H_nn]
    rw [Finset.mem_biUnion]
    refine ⟨(y', z', r'), ?_, ?_⟩
    · simp only [Triples, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨hy'_ge1, Int.le_floor.mpr hy'_lt.le⟩,
        ⟨hz'_ge1, Int.le_floor.mpr hz'_lt.le⟩,
        ⟨?_, Int.le_floor.mpr hr'_lt.2.le⟩⟩
      have hneg : -r' ≤ ⌊2 * Real.sqrt 2 * H⌋ :=
        Int.le_floor.mpr (by push_cast; linarith only [hr'_lt.1])
      omega
    · rw [Finset.mem_filter]
      refine ⟨hx, ?_⟩
      simp only [proj, Ix.hy_div, Ix.hz_div, Ix.hr_div, y', z', r']
  have hfiber_card : ∀ t ∈ Triples, ((Fiber t).card : ℝ) ≤ 6 * C_div * X ^ (1 / 100 : ℝ) := by
    intro t _ht
    refine card_fiber_le hX_pos hT hM_bound hC_div_ge hC_div hs1 hp (Fiber t) ?_ ?_ ?_ ?_
    · intro x hx; exact hinfo x (Finset.mem_filter.mp hx).1
    · intro x hx; exact hnz x (Finset.mem_filter.mp hx).1
    · intro x hx; exact hdiv x (Finset.mem_filter.mp hx).1
    · intro x₁ hx₁ x₂ hx₂
      exact (Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm
  have hC2p_card : (C2p.card : ℝ) ≤ (Triples.card : ℝ) * (6 * C_div * X ^ (1 / 100 : ℝ)) := by
    have h1 : C2p.card ≤ ∑ t ∈ Triples, (Fiber t).card :=
      (Finset.card_le_card hC2p_sub).trans Finset.card_biUnion_le
    calc (C2p.card : ℝ) ≤ ∑ t ∈ Triples, ((Fiber t).card : ℝ) := by exact_mod_cast h1
      _ ≤ ∑ _t ∈ Triples, (6 * C_div * X ^ (1 / 100 : ℝ)) := Finset.sum_le_sum hfiber_card
      _ = (Triples.card : ℝ) * (6 * C_div * X ^ (1 / 100 : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  calc (C2p.card : ℝ)
      ≤ (14 * H ^ 3) * (6 * C_div * X ^ (1 / 100 : ℝ)) := by
        refine hC2p_card.trans ?_
        gcongr
        exact card_triples_le H hH_ge8
    _ = 84 * C_div * (T * X ^ (1 / 2 : ℝ)) ^ 3 * X ^ (1 / 100 : ℝ) * (1 / (p : ℝ) ^ 3) := by
        simp only [H]; ring

private lemma sum_inv_cube_primes_le (u : ℝ) (hu : 1 ≤ u) (P : Finset ℕ)
    (hP : ∀ p ∈ P, u < (p : ℝ)) :
    (∑ p ∈ P, 1 / (p : ℝ) ^ 3) ≤ 2 / u ^ 2 := (by
  have htail := (hasSum_moebius_div_sq.2.2.2.1 u hu).2
  let e : ↥P ↪ {d : ℕ // u < (d : ℝ)} :=
    ⟨fun p => ⟨p.val, hP p.val p.property⟩,
      fun x₁ x₂ h => Subtype.ext (by
        have h' := congrArg (fun q : {d : ℕ // u < (d : ℝ)} => q.val) h
        simpa using h')⟩
  have hbound := htail.1.sum_le_tsum (P.attach.map e) (fun d _ => by positivity)
  rw [Finset.sum_map] at hbound
  rw [← Finset.sum_attach P (fun p => 1 / (p : ℝ) ^ 3)]
  exact hbound.trans htail.2
  )

theorem sieve_caseC2_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X T : ℝ), X1 ≤ X → T = X ^ (1 / 400 : ℝ) →
        ∀ η : ℝ → ℝ, Measurable η →
          (∀ u : ℝ, 0 ≤ η u ∧ η u ≤ 1) →
          tsupport η ⊆ Set.Icc (1 / 4 : ℝ) 2 →
          ∃ S : ℕ → ℝ,
            (∀ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
              HasSum
                (fun x : Fin 4 → ℤ =>
                  open Classical in
                  if x ∈ Ubase s ∧ x 0 * x 1 ≠ 0 ∧
                      0 < archWeight X T s η (fun i => (x i : ℝ)) ∧
                      (∃ p : ℕ, p.Prime ∧
                        X ^ (1 / 3 : ℝ) < (p : ℝ) ∧ (p : ℝ) < X ^ (1 / 2 : ℝ) ∧
                        (p : ℤ) ^ 2 ∣ (Dnum x / (s : ℤ) ^ 6) ∧
                        (p : ℤ) ∣ ((x 0 ^ 2 + x 1 * x 2) / (s : ℤ) ^ 2) ∧
                        (p : ℤ) ∣ ((x 1 ^ 2 + x 0 * x 3) / (s : ℤ) ^ 2)) then
                    archWeight X T s η (fun i => (x i : ℝ))
                  else
                    0)
                (S s)) ∧
            (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, S s) ≤ C * X ^ (0.85 : ℝ) := by
  classical
  obtain ⟨C_div, hC_div_ge, hC_div⟩ := tau_le_const_rpow.1 (1 / 200 : ℝ) (by norm_num)
  set psiSup : ℝ := ⨆ u : ℝ, |psi u|
  refine ⟨336 * (psiSup ^ 2 + 1) * C_div, by positivity, ?_⟩
  intro X T hX hT η _hη_meas hη_bnd hη_supp
  have hX_one : 1 ≤ X := by
    have : (1 : ℝ) ≤ X1 := by unfold X1; exact one_le_pow₀ (by norm_num)
    linarith only [this, hX]
  have hX_pos : 0 < X := by linarith only [hX_one]
  have hη_zero : ∀ u : ℝ, u ∉ Set.Icc (1 / 4 : ℝ) 2 → η u = 0 := by
    intro u hu
    by_contra hne
    exact hu (hη_supp (subset_tsupport η hne))
  set D₁ : ℝ := X ^ (1 / 32 : ℝ)
  set B : ℝ := 3 * T ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ)
  have hparams := sieve_param_bounds X T D₁ B hX hT rfl rfl
  have hT_ge8 : 8 ≤ T := hparams.1.1
  have hT_pos : 0 < T := by linarith only [hT_ge8]
  have hM_bound : 8 * Real.sqrt 2 * X ^ (603 / 400 : ℝ) ≤ X ^ 2 :=
    hparams.1.2.2.2.2.2.2.2
  have htuple := fun (s : ℕ) (x : Fin 4 → ℤ) hs1 hs_lt hxu hW =>
    hparams.2 η s x hη_bnd hη_zero hs1 hs_lt hxu hW
  let cond : ℕ → (Fin 4 → ℤ) → Prop := fun s x =>
    x ∈ Ubase s ∧ x 0 * x 1 ≠ 0 ∧
      0 < archWeight X T s η (fun i => (x i : ℝ)) ∧
      (∃ p : ℕ, p.Prime ∧
        X ^ (1 / 3 : ℝ) < (p : ℝ) ∧ (p : ℝ) < X ^ (1 / 2 : ℝ) ∧
        (p : ℤ) ^ 2 ∣ (Dnum x / (s : ℤ) ^ 6) ∧
        (p : ℤ) ∣ ((x 0 ^ 2 + x 1 * x 2) / (s : ℤ) ^ 2) ∧
        (p : ℤ) ∣ ((x 1 ^ 2 + x 0 * x 3) / (s : ℤ) ^ 2))
  let box : Finset (Fin 4 → ℤ) :=
    Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-(⌈B⌉₊ : ℤ)) (⌈B⌉₊ : ℤ))
  let C2 : ℕ → Finset (Fin 4 → ℤ) := fun s => box.filter (cond s)
  let S : ℕ → ℝ := fun s => ∑ x ∈ C2 s, archWeight X T s η (fun i => (x i : ℝ))
  have hmem_C2 : ∀ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, ∀ x : Fin 4 → ℤ, cond s x → x ∈ C2 s := by
    intro s hs x hx
    rw [Finset.mem_Ico] at hs
    have hs_lt : (s : ℝ) < 2 * T := Nat.lt_ceil.mp hs.2
    obtain ⟨_, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hx_norm, _⟩ :=
      htuple s x hs.1 hs_lt hx.1 hx.2.2.1
    rw [Finset.mem_filter]
    refine ⟨?_, hx⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hi : |(x i : ℝ)| < B := by
      have h1 : ‖(x i : ℝ)‖ ≤ ‖(fun j => (x j : ℝ))‖ := norm_le_pi_norm (fun j => (x j : ℝ)) i
      rw [Real.norm_eq_abs] at h1
      linarith only [h1, hx_norm]
    have hB_le : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
    have hup : (x i : ℝ) ≤ (⌈B⌉₊ : ℝ) := by linarith only [(abs_lt.mp hi).2, hB_le]
    have hlo : -((⌈B⌉₊ : ℤ) : ℝ) ≤ (x i : ℝ) := by
      push_cast; linarith only [(abs_lt.mp hi).1, hB_le]
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hup⟩
  refine ⟨S, ?_, ?_⟩
  · intro s hs
    have hsum : HasSum
        (fun x : Fin 4 → ℤ =>
          if cond s x then archWeight X T s η (fun i => (x i : ℝ)) else 0)
        (∑ x ∈ C2 s, if cond s x then archWeight X T s η (fun i => (x i : ℝ)) else 0) := by
      apply hasSum_sum_of_ne_finset_zero
      intro x hx
      have hnot : ¬ cond s x := fun h => hx (hmem_C2 s hs x h)
      simp [hnot]
    have hSeq : (∑ x ∈ C2 s, if cond s x then archWeight X T s η (fun i => (x i : ℝ)) else 0) =
        S s := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp [(Finset.mem_filter.mp hx).2]
    rw [hSeq] at hsum
    convert hsum using 1
  · let P : Finset ℕ := (Finset.Icc 1 ⌈X ^ (1 / 2 : ℝ)⌉₊).filter
      (fun p => p.Prime ∧ X ^ (1 / 3 : ℝ) < (p : ℝ) ∧ (p : ℝ) < X ^ (1 / 2 : ℝ))
    have hS_bound : ∀ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
        S s ≤ (psiSup ^ 2 * T ^ (-2 : ℤ)) *
          (84 * C_div * (T * X ^ (1 / 2 : ℝ)) ^ 3 * X ^ (1 / 100 : ℝ) *
            (2 / (X ^ (1 / 3 : ℝ)) ^ 2)) := by
      intro s hs
      have hs' := Finset.mem_Ico.mp hs
      have hs1 : 1 ≤ s := hs'.1
      have hs_lt : (s : ℝ) < 2 * T := Nat.lt_ceil.mp hs'.2
      have hS_le_card : S s ≤ ((C2 s).card : ℝ) * (psiSup ^ 2 * T ^ (-2 : ℤ)) := by
        calc S s = ∑ x ∈ C2 s, archWeight X T s η (fun i => (x i : ℝ)) := rfl
          _ ≤ ∑ _x ∈ C2 s, (psiSup ^ 2 * T ^ (-2 : ℤ)) := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hcx := (Finset.mem_filter.mp hx).2
              obtain ⟨_, _, _, _, _, _, _, _,
                _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hW⟩ :=
                htuple s x hs1 hs_lt hcx.1 hcx.2.2.1
              exact hW
          _ = ((C2 s).card : ℝ) * (psiSup ^ 2 * T ^ (-2 : ℤ)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      let C2p : ℕ → Finset (Fin 4 → ℤ) := fun p =>
        (C2 s).filter (fun x =>
          (p : ℤ) ^ 2 ∣ (Dnum x / (s : ℤ) ^ 6) ∧
          (p : ℤ) ∣ ((x 0 ^ 2 + x 1 * x 2) / (s : ℤ) ^ 2) ∧
          (p : ℤ) ∣ ((x 1 ^ 2 + x 0 * x 3) / (s : ℤ) ^ 2))
      have hC2_sub : C2 s ⊆ P.biUnion C2p := by
        intro x hx
        have hcx := (Finset.mem_filter.mp hx).2
        obtain ⟨p, hp, hplo, hphi, hpD, hpy, hpz⟩ := hcx.2.2.2
        rw [Finset.mem_biUnion]
        refine ⟨p, ?_, Finset.mem_filter.mpr ⟨hx, hpD, hpy, hpz⟩⟩
        rw [Finset.mem_filter, Finset.mem_Icc]
        have hp_le : p ≤ ⌈X ^ (1 / 2 : ℝ)⌉₊ := by
          have : (p : ℝ) ≤ (⌈X ^ (1 / 2 : ℝ)⌉₊ : ℝ) := hphi.le.trans (Nat.le_ceil _)
          exact_mod_cast this
        exact ⟨⟨hp.one_le, hp_le⟩, hp, hplo, hphi⟩
      have hC2_info : ∀ x ∈ C2 s, Nonempty (TupleInfo X T s x) := by
        intro x hx
        have hcx := (Finset.mem_filter.mp hx).2
        obtain ⟨y, z, r, D, u₁, _, _, _,
          hy, hz, hr, hD, hu₁, _, _, _, hDnum, _, _, hD4, _, hD_disc, _, _, _,
          hy1, hz1, hy_lt, hz_lt, _, _⟩ :=
          htuple s x hs1 hs_lt hcx.1 hcx.2.2.1
        exact mk_tupleInfo X T s hs1 x y z r D u₁ hy hz hr hD hu₁ hDnum
          hD4 hD_disc hy1 hz1 hy_lt hz_lt
      have hcard_C2p : ∀ p ∈ P,
          ((C2p p).card : ℝ) ≤
            84 * C_div * (T * X ^ (1 / 2 : ℝ)) ^ 3 * X ^ (1 / 100 : ℝ) * (1 / (p : ℝ) ^ 3) := by
        intro p hpP
        have hp_info := (Finset.mem_filter.mp hpP).2
        refine card_C2p_le hX_pos hT_ge8 hT hM_bound hC_div_ge hC_div hs1 hp_info.1 hp_info.2.2
          (C2p p) ?_ ?_ ?_
        · intro x hx; exact hC2_info x (Finset.mem_filter.mp hx).1
        · intro x hx
          have hcx := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
          exact left_ne_zero_of_mul hcx.2.1
        · intro x hx; exact (Finset.mem_filter.mp hx).2
      have hcard_C2 : ((C2 s).card : ℝ) ≤
          84 * C_div * (T * X ^ (1 / 2 : ℝ)) ^ 3 * X ^ (1 / 100 : ℝ) *
            (2 / (X ^ (1 / 3 : ℝ)) ^ 2) := by
        have h1 : (C2 s).card ≤ ∑ p ∈ P, (C2p p).card :=
          (Finset.card_le_card hC2_sub).trans Finset.card_biUnion_le
        have hu : 1 ≤ X ^ (1 / 3 : ℝ) := Real.one_le_rpow hX_one (by norm_num)
        have hP_gt : ∀ p ∈ P, X ^ (1 / 3 : ℝ) < (p : ℝ) := fun p hp =>
          (Finset.mem_filter.mp hp).2.2.1
        calc ((C2 s).card : ℝ) ≤ ∑ p ∈ P, ((C2p p).card : ℝ) := by exact_mod_cast h1
          _ ≤ ∑ p ∈ P,
                (84 * C_div * (T * X ^ (1 / 2 : ℝ)) ^ 3 * X ^ (1 / 100 : ℝ) * (1 / (p : ℝ) ^ 3)) :=
              Finset.sum_le_sum hcard_C2p
          _ = 84 * C_div * (T * X ^ (1 / 2 : ℝ)) ^ 3 * X ^ (1 / 100 : ℝ) *
                (∑ p ∈ P, 1 / (p : ℝ) ^ 3) := by rw [Finset.mul_sum]
          _ ≤ 84 * C_div * (T * X ^ (1 / 2 : ℝ)) ^ 3 * X ^ (1 / 100 : ℝ) *
                (2 / (X ^ (1 / 3 : ℝ)) ^ 2) := by
              gcongr
              exact sum_inv_cube_primes_le (X ^ (1 / 3 : ℝ)) hu P hP_gt
      calc S s ≤ ((C2 s).card : ℝ) * (psiSup ^ 2 * T ^ (-2 : ℤ)) := hS_le_card
        _ = (psiSup ^ 2 * T ^ (-2 : ℤ)) * ((C2 s).card : ℝ) := mul_comm _ _
        _ ≤ (psiSup ^ 2 * T ^ (-2 : ℤ)) *
              (84 * C_div * (T * X ^ (1 / 2 : ℝ)) ^ 3 * X ^ (1 / 100 : ℝ) *
                (2 / (X ^ (1 / 3 : ℝ)) ^ 2)) := by gcongr
    have hcard_s : ((Finset.Ico 1 ⌈2 * T⌉₊).card : ℝ) ≤ 2 * T := by
      rw [Nat.card_Ico]
      have hceil_pos : 1 ≤ ⌈2 * T⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
        intro h
        have hle := Nat.le_ceil (2 * T)
        rw [h] at hle
        norm_num at hle
        linarith only [hle, hT_pos])
      have hsub : ((⌈2 * T⌉₊ - 1 : ℕ) : ℝ) = (⌈2 * T⌉₊ : ℝ) - 1 := by
        rw [Nat.cast_sub hceil_pos, Nat.cast_one]
      rw [hsub]
      linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * T)]
    have hexp_final :
        (2 * T) * (psiSup ^ 2 * T ^ (-2 : ℤ)) *
          (84 * C_div * (T * X ^ (1 / 2 : ℝ)) ^ 3 * X ^ (1 / 100 : ℝ) *
            (2 / (X ^ (1 / 3 : ℝ)) ^ 2)) =
        336 * psiSup ^ 2 * C_div * X ^ (509 / 600 : ℝ) := by
      have hT_simp : T * T ^ (-2 : ℤ) * T ^ 3 = T ^ 2 := by
        rw [zpow_neg, zpow_two]
        field_simp
      have hT2 : T ^ 2 = X ^ (1 / 200 : ℝ) := by
        rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
        norm_num
      have hX32 : (X ^ (1 / 2 : ℝ)) ^ 3 = X ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
        norm_num
      have hXneg : 1 / (X ^ (1 / 3 : ℝ)) ^ 2 = X ^ (-2 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le, one_div, ← Real.rpow_neg hX_pos.le]
        norm_num
      have hXcomb : X ^ (1 / 200 : ℝ) * X ^ (3 / 2 : ℝ) * X ^ (1 / 100 : ℝ) * X ^ (-2 / 3 : ℝ) =
          X ^ (509 / 600 : ℝ) := by
        rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
        norm_num
      calc (2 * T) * (psiSup ^ 2 * T ^ (-2 : ℤ)) *
            (84 * C_div * (T * X ^ (1 / 2 : ℝ)) ^ 3 * X ^ (1 / 100 : ℝ) *
              (2 / (X ^ (1 / 3 : ℝ)) ^ 2))
          = 336 * psiSup ^ 2 * C_div *
              ((T * T ^ (-2 : ℤ) * T ^ 3) * (X ^ (1 / 2 : ℝ)) ^ 3 *
                X ^ (1 / 100 : ℝ) * (1 / (X ^ (1 / 3 : ℝ)) ^ 2)) := by ring
        _ = 336 * psiSup ^ 2 * C_div *
              (X ^ (1 / 200 : ℝ) * X ^ (3 / 2 : ℝ) * X ^ (1 / 100 : ℝ) * X ^ (-2 / 3 : ℝ)) := by
              rw [hT_simp, hT2, hX32, hXneg]
        _ = 336 * psiSup ^ 2 * C_div * X ^ (509 / 600 : ℝ) := by rw [hXcomb]
    calc ∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, S s
        ≤ ∑ _s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
            ((psiSup ^ 2 * T ^ (-2 : ℤ)) *
              (84 * C_div * (T * X ^ (1 / 2 : ℝ)) ^ 3 * X ^ (1 / 100 : ℝ) *
                (2 / (X ^ (1 / 3 : ℝ)) ^ 2))) := Finset.sum_le_sum hS_bound
      _ = ((Finset.Ico 1 ⌈2 * T⌉₊).card : ℝ) *
            ((psiSup ^ 2 * T ^ (-2 : ℤ)) *
              (84 * C_div * (T * X ^ (1 / 2 : ℝ)) ^ 3 * X ^ (1 / 100 : ℝ) *
                (2 / (X ^ (1 / 3 : ℝ)) ^ 2))) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * T) *
            ((psiSup ^ 2 * T ^ (-2 : ℤ)) *
              (84 * C_div * (T * X ^ (1 / 2 : ℝ)) ^ 3 * X ^ (1 / 100 : ℝ) *
                (2 / (X ^ (1 / 3 : ℝ)) ^ 2))) := by gcongr
      _ = 336 * psiSup ^ 2 * C_div * X ^ (509 / 600 : ℝ) := by
            rw [← mul_assoc]; exact hexp_final
      _ ≤ 336 * (psiSup ^ 2 + 1) * C_div * X ^ (0.85 : ℝ) := by
            have hrpow : X ^ (509 / 600 : ℝ) ≤ X ^ (0.85 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hX_one (by norm_num)
            have hconst : 336 * psiSup ^ 2 * C_div ≤ 336 * (psiSup ^ 2 + 1) * C_div := by
              nlinarith only [hC_div_ge]
            exact mul_le_mul hconst hrpow (by positivity) (by positivity)

end Cl3DhN2Lattice
end
