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
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_rank2_pair
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_fourth_ideal
import Formal.Cl3SecondMoment.D_arith_funcs
import Formal.Cl3SecondMoment.L1_ring_of_integers
import Formal.Cl3SecondMoment.L1_ideal_norm_conj
import Formal.Cl3SecondMoment.L1_minkowski_red_exists
import Formal.Cl3SecondMoment.L3_2_ids
import Formal.Cl3SecondMoment.D_cl_torsion

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma imagQuad_natCast {D : ℕ} (n : ℕ) :
    (n : ImagQuadField D) = ⟨(n : ℚ), 0⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ, ih]
    ext <;> simp <;> rfl

private lemma imagQuad_intCast {D : ℕ} (n : ℤ) :
    (n : ImagQuadField D) = ⟨(n : ℚ), 0⟩ := by
  cases n with
  | ofNat k =>
    have h : Int.ofNat k = (k : ℤ) := rfl
    rw [h, Int.cast_natCast, Int.cast_natCast]
    exact imagQuad_natCast k
  | negSucc k =>
    have h : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := by omega
    rw [h, Int.cast_neg, Int.cast_neg, Int.cast_natCast, Int.cast_natCast,
      imagQuad_natCast (k + 1)]
    ext <;> simp <;> rfl

private lemma ringOfIntegers_coe_intCast {D : ℕ} [Fact (IsNegFundDisc D)] (n : ℤ) :
    ((n : NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D) =
      (n : ImagQuadField D) := by
  have h2 := map_zsmul (ringOfIntegersCoeAddHom D) n 1
  simp only [ringOfIntegersCoeAddHom_apply, zsmul_eq_mul, mul_one] at h2
  exact h2.trans (mul_one (n : ImagQuadField D))

private lemma ringOfIntegers_coe_natCast {D : ℕ} [Fact (IsNegFundDisc D)] (n : ℕ) :
    ((n : NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D) =
      (n : ImagQuadField D) := by
  have h2 := map_nsmul (ringOfIntegersCoeAddHom D) n 1
  simp only [ringOfIntegersCoeAddHom_apply, nsmul_eq_mul, mul_one] at h2
  exact h2.trans (mul_one (n : ImagQuadField D))

private lemma ringOfIntegers_coe_lincomb {D : ℕ} [Fact (IsNegFundDisc D)]
    (p0 q0 : ℤ) (y1 : ℕ) (ω1 : NumberField.RingOfIntegers (ImagQuadField D)) :
    (((p0 : NumberField.RingOfIntegers (ImagQuadField D)) *
        (y1 : NumberField.RingOfIntegers (ImagQuadField D)) +
      (q0 : NumberField.RingOfIntegers (ImagQuadField D)) * ω1 :
        NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D) =
      (p0 : ImagQuadField D) * (y1 : ImagQuadField D) +
        (q0 : ImagQuadField D) * (ω1 : ImagQuadField D) := by
  change ((p0 : NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D) *
      ((y1 : NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D) +
    ((q0 : NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D) *
      (ω1 : ImagQuadField D) = _
  rw [ringOfIntegers_coe_intCast, ringOfIntegers_coe_intCast, ringOfIntegers_coe_natCast]

private lemma imagQuad_inv_nat {D : ℕ} [Fact (IsNegFundDisc D)]
    {y : ℕ} (hy : y ≠ 0) :
    (y : ImagQuadField D)⁻¹ = ⟨(y : ℚ)⁻¹, 0⟩ := by
  have hyq : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy
  rw [imagQuad_natCast]
  change (QuadraticAlgebra.norm (⟨(y : ℚ), 0⟩ : ImagQuadField D))⁻¹ •
      star (⟨(y : ℚ), 0⟩ : ImagQuadField D) = ⟨(y : ℚ)⁻¹, 0⟩
  ext <;> simp [QuadraticAlgebra.norm, hyq]

private lemma imagQuad_div_nat {D : ℕ} [Fact (IsNegFundDisc D)]
    (z : ImagQuadField D) {y : ℕ} (hy : y ≠ 0) :
    z / (y : ImagQuadField D) = ⟨z.re / (y : ℚ), z.im / (y : ℚ)⟩ := by
  have hdiv : z / (y : ImagQuadField D) = z * (y : ImagQuadField D)⁻¹ := rfl
  rw [hdiv, imagQuad_inv_nat hy]
  ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    mul_zero, zero_mul, add_zero, zero_add, div_eq_mul_inv]

private lemma imagQuad_mul_div_cancel_left {D : ℕ} [Fact (IsNegFundDisc D)]
    {y : ℕ} (hy : y ≠ 0) (η : ImagQuadField D) :
    ((y : ImagQuadField D) * η) / (y : ImagQuadField D) = η := by
  have hyq : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy
  rw [imagQuad_div_nat _ hy, imagQuad_natCast]
  ext <;> simp [hyq]

private lemma imagQuad_mkHalf_mul {D : ℕ} (x1 y1 x2 y2 : ℚ) :
    ImagQuadField.mkHalf D x1 y1 * ImagQuadField.mkHalf D x2 y2 =
      ⟨(x1 * x2 - (D : ℚ) * y1 * y2) / 4, (x1 * y2 + y1 * x2) / 4⟩ := by
  ext <;> simp [ImagQuadField.mkHalf] <;> ring

private lemma normIm_mkHalf_mul_div_nat {D : ℕ} [Fact (IsNegFundDisc D)]
    (u v X Y : ℚ) {y : ℕ} (hy : y ≠ 0) :
    ImagQuadField.normIm
      ((ImagQuadField.mkHalf D u v * ImagQuadField.mkHalf D X Y) / (y : ImagQuadField D)) =
      (v * X + u * Y) / (2 * (y : ℚ)) := by
  have hyq : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy
  rw [imagQuad_mkHalf_mul, imagQuad_div_nat _ hy]
  simp only [ImagQuadField.normIm]
  field_simp
  ring

private lemma datum_c1_ne_one_and_ne_inv {p : Rank2Pair} (d : Rank2Datum p) :
    d.c1 ≠ 1 ∧ d.c1 ≠ d.c1⁻¹ := by
  have hc1_ne1 : d.c1 ≠ 1 := by
    intro hc1
    have hc2_3 : d.c2 ^ 3 = 1 := p.pow_three_eq_one d.hc2
    have hpow_mod : ∀ n : ℕ, d.c2 ^ (n % 3) = d.c2 ^ n := by
      intro n
      conv_rhs => rw [← Nat.div_add_mod n 3]
      rw [pow_add, pow_mul, hc2_3, one_pow, one_mul]
    have hmem : ∀ x ∈ p.H, ∃ k : Fin 3, x = d.c2 ^ k.val := by
      intro x hx
      rw [d.hH_gen] at hx
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
      · rintro y (rfl | rfl)
        · exact ⟨0, by simp [hc1]⟩
        · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
      · rintro _ _ _ _ ⟨k1, rfl⟩ ⟨k2, rfl⟩
        refine ⟨⟨(k1.val + k2.val) % 3, Nat.mod_lt _ (by omega)⟩, ?_⟩
        rw [← pow_add, hpow_mod]
      · rintro _ _ ⟨k, rfl⟩
        fin_cases k
        · exact ⟨0, by simp⟩
        · refine ⟨2, inv_eq_of_mul_eq_one_right ?_⟩
          simpa [pow_succ, pow_one, mul_assoc] using hc2_3
        · refine ⟨1, inv_eq_of_mul_eq_one_right ?_⟩
          simpa [pow_succ, pow_one, mul_assoc] using hc2_3
    let f : p.H → Fin 3 := fun x => Classical.choose (hmem x.1 x.2)
    have hf_inj : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      have hx : x.1 = d.c2 ^ (f x).val := Classical.choose_spec (hmem x.1 x.2)
      have hy : y.1 = d.c2 ^ (f y).val := Classical.choose_spec (hmem y.1 y.2)
      rw [hx, hy, hxy]
    have hle : Nat.card p.H ≤ Nat.card (Fin 3) := Nat.card_le_card_of_injective f hf_inj
    rw [p.natCard_eq_nine, Nat.card_fin] at hle
    omega
  refine ⟨hc1_ne1, ?_⟩
  intro hinv
  have hc1_3 : d.c1 ^ 3 = 1 := p.pow_three_eq_one d.hc1
  have hc1_2 : d.c1 ^ 2 = 1 := by
    rw [sq]
    conv_rhs => rw [← mul_inv_cancel d.c1]
    exact congrArg (d.c1 * ·) hinv
  apply hc1_ne1
  calc d.c1 = d.c1 ^ 2 * d.c1 := by rw [hc1_2, one_mul]
    _ = d.c1 ^ 3 := by rw [← pow_succ]
    _ = 1 := hc1_3

private lemma datum_a1_minkowski_basis {p : Rank2Pair} (d : Rank2Datum p) :
    ∃ (b1 c1' : ℤ) (ω1 : NumberField.RingOfIntegers (ImagQuadField p.D)),
      b1 ^ 2 - 4 * (d.y1 : ℤ) * c1' = -(p.D : ℤ) ∧
      0 < |b1| ∧
      |b1| < (d.y1 : ℤ) ∧
      (d.y1 : ℤ) < c1' ∧
      (ω1 : ImagQuadField p.D) = ImagQuadField.mkHalf p.D (b1 : ℚ) 1 ∧
      (d.a1 : Set (NumberField.RingOfIntegers (ImagQuadField p.D))) =
        {ξ | ∃ p0 q0 : ℤ,
          ξ = (p0 : NumberField.RingOfIntegers (ImagQuadField p.D)) *
                (d.y1 : NumberField.RingOfIntegers (ImagQuadField p.D)) +
              (q0 : NumberField.RingOfIntegers (ImagQuadField p.D)) * ω1} := by
  obtain ⟨hc1_ne1, hc1_ne_inv⟩ := datum_c1_ne_one_and_ne_inv d
  obtain ⟨a, _, y, b1, c1', ω1,
    _, _, _, hy_eq, _, hdisc, _, _, _, _, hω1, ha_set, _, _, hstrict⟩ :=
    exists_minkowski_reduced_ideal d.c1
  obtain ⟨_, hy_lt_c1', hb1_pos, hb1_lt_y, _, _, ha_uniq, _⟩ := hstrict hc1_ne1 hc1_ne_inv
  have ha1_eq : d.a1 = a :=
    ha_uniq d.a1 (ideal_mem_nonZeroDivisors_of_ne_bot d.ha1_prim.1) d.ha1_class d.ha1_red
  have hy_eq_y1 : y = (d.y1 : ℤ) := by
    rw [hy_eq, ← ha1_eq, ← d.hy1_def]
  rw [hy_eq_y1] at hdisc hy_lt_c1' hb1_lt_y ha_set
  refine ⟨b1, c1', ω1, hdisc, hb1_pos, hb1_lt_y, hy_lt_c1', hω1, ?_⟩
  rw [ha1_eq, ha_set]
  simp only [Int.cast_natCast]

private lemma fourth_ideal_part0 {p : Rank2Pair} (d : Rank2Datum p) :
    (∀ ξ ∈ d.a1, ∀ i : Fin 3,
      ∃ η : NumberField.RingOfIntegers (ImagQuadField p.D),
        (η : ImagQuadField p.D) =
          ((d.betaF i : ImagQuadField p.D) * (ξ : ImagQuadField p.D)) /
            (d.y1 : ImagQuadField p.D)) ∧
    (∀ ξ ∈ d.a1, fourthIdealMap d (ξ : ImagQuadField p.D) ∈ Set.range intCastVec3) ∧
    ∃ φZ : d.a1 →ₗ[ℤ] (Fin 3 → ℤ),
      (∀ ξ : d.a1,
        intCastVec3 (φZ ξ) =
          fourthIdealMap d
            ((ξ : NumberField.RingOfIntegers (ImagQuadField p.D)) : ImagQuadField p.D)) ∧
      Set.range φZ = (fourthIdealImage d : Set (Fin 3 → ℤ)) := by
  have hy1_ne : d.y1 ≠ 0 := by have := d.hy1_gt; omega
  have hmul_conj :
      d.a1 * conjIdeal d.a1 =
        Ideal.span {(d.y1 : NumberField.RingOfIntegers (ImagQuadField p.D))} := by
    have h := (ideal_mul_conj_eq_norm d.ha1_prim.1).2.2.1.1
    rwa [← d.hy1_def] at h
  have hbeta_mem_conj : ∀ i : Fin 3, d.betaF i ∈ conjIdeal d.a1 := by
    intro i
    fin_cases i
    · have h : d.beta2 ∈ Ideal.span {d.beta2} := Ideal.subset_span (Set.mem_singleton _)
      rw [d.hbeta2_span] at h
      exact Ideal.mul_le_left (Ideal.mul_le_left h)
    · have h : d.beta3 ∈ Ideal.span {d.beta3} := Ideal.subset_span (Set.mem_singleton _)
      rw [d.hbeta3_span] at h
      exact Ideal.mul_le_left (Ideal.mul_le_left h)
    · have h : d.beta4 ∈ Ideal.span {d.beta4} := Ideal.subset_span (Set.mem_singleton _)
      rw [d.hbeta4_span] at h
      exact Ideal.mul_le_left (Ideal.mul_le_left h)
  have hpart0_int : ∀ ξ ∈ d.a1, ∀ i : Fin 3,
      ∃ η : NumberField.RingOfIntegers (ImagQuadField p.D),
        (η : ImagQuadField p.D) =
          ((d.betaF i : ImagQuadField p.D) * (ξ : ImagQuadField p.D)) /
            (d.y1 : ImagQuadField p.D) := by
    intro ξ hξ i
    have hprod : ξ * d.betaF i ∈ d.a1 * conjIdeal d.a1 :=
      Ideal.mul_mem_mul hξ (hbeta_mem_conj i)
    rw [hmul_conj, Ideal.mem_span_singleton] at hprod
    obtain ⟨η, hη⟩ := hprod
    refine ⟨η, ?_⟩
    have hηK : (d.betaF i : ImagQuadField p.D) * (ξ : ImagQuadField p.D) =
        (d.y1 : ImagQuadField p.D) * (η : ImagQuadField p.D) := by
      have := congrArg (fun x : NumberField.RingOfIntegers (ImagQuadField p.D) =>
        (x : ImagQuadField p.D)) hη
      change (ξ : ImagQuadField p.D) * (d.betaF i : ImagQuadField p.D) =
        ((d.y1 : NumberField.RingOfIntegers (ImagQuadField p.D)) : ImagQuadField p.D) *
          (η : ImagQuadField p.D) at this
      rw [ringOfIntegers_coe_natCast, mul_comm] at this
      exact this
    rw [hηK, imagQuad_mul_div_cancel_left hy1_ne]
  have hpart0_range : ∀ ξ ∈ d.a1,
      fourthIdealMap d (ξ : ImagQuadField p.D) ∈ Set.range intCastVec3 := by
    intro ξ hξ
    have hcoord : ∀ i : Fin 3, ∃ b : ℤ, fourthIdealMap d (ξ : ImagQuadField p.D) i = (b : ℚ) := by
      intro i
      obtain ⟨η, hη⟩ := hpart0_int ξ hξ i
      have hmk : (η : ImagQuadField p.D) =
          ImagQuadField.mkHalf p.D (2 * (η : ImagQuadField p.D).re)
            (2 * (η : ImagQuadField p.D).im) := by
        ext <;> simp [ImagQuadField.mkHalf]
      have hinfo := (mem_ringOfIntegers_iff p.hD).2.1 (η : ImagQuadField p.D)
        (2 * (η : ImagQuadField p.D).re) (2 * (η : ImagQuadField p.D).im) hmk η.2
      rw [fourthIdealMap_apply, ← hη]
      exact hinfo.2.2.1
    refine ⟨fun i => Classical.choose (hcoord i), ?_⟩
    ext i
    exact (Classical.choose_spec (hcoord i)).symm
  let φZ : d.a1 →ₗ[ℤ] (Fin 3 → ℤ) :=
    { toFun := fun ξ => Classical.choose (hpart0_range ξ.1 ξ.2)
      map_add' := fun ξ₁ ξ₂ => by
        apply intCastVec3_injective
        rw [map_add, Classical.choose_spec (hpart0_range (ξ₁ + ξ₂).1 (ξ₁ + ξ₂).2),
          Classical.choose_spec (hpart0_range ξ₁.1 ξ₁.2),
          Classical.choose_spec (hpart0_range ξ₂.1 ξ₂.2)]
        change fourthIdealMap d ((ξ₁.1 : ImagQuadField p.D) + (ξ₂.1 : ImagQuadField p.D)) = _
        exact map_add (fourthIdealMap d) _ _
      map_smul' := fun r ξ => by
        apply intCastVec3_injective
        rw [RingHom.id_apply, map_zsmul,
          Classical.choose_spec (hpart0_range (r • ξ).1 (r • ξ).2),
          Classical.choose_spec (hpart0_range ξ.1 ξ.2)]
        have hcoe : (((r • ξ : d.a1) : NumberField.RingOfIntegers (ImagQuadField p.D)) :
            ImagQuadField p.D) = r • (ξ.1 : ImagQuadField p.D) := by
          change ((r • ξ.1 : NumberField.RingOfIntegers (ImagQuadField p.D)) :
            ImagQuadField p.D) = _
          exact map_zsmul (ringOfIntegersCoeAddHom p.D) r ξ.1
        rw [hcoe]
        exact map_zsmul (fourthIdealMap d).toAddMonoidHom r (ξ.1 : ImagQuadField p.D) }
  have hφZ_spec : ∀ ξ : d.a1,
      intCastVec3 (φZ ξ) =
        fourthIdealMap d
          ((ξ : NumberField.RingOfIntegers (ImagQuadField p.D)) : ImagQuadField p.D) :=
    fun ξ => Classical.choose_spec (hpart0_range ξ.1 ξ.2)
  have hφZ_range : Set.range φZ = (fourthIdealImage d : Set (Fin 3 → ℤ)) := by
    ext w
    simp only [Set.mem_range, SetLike.mem_coe, mem_fourthIdealImage_iff]
    constructor
    · rintro ⟨⟨ξ, hξ⟩, rfl⟩
      exact ⟨ξ, hξ, (hφZ_spec ⟨ξ, hξ⟩).symm⟩
    · rintro ⟨ξ, hξ, hw⟩
      refine ⟨⟨ξ, hξ⟩, intCastVec3_injective ?_⟩
      rw [hφZ_spec ⟨ξ, hξ⟩, hw]
      rfl
  exact ⟨hpart0_int, hpart0_range, φZ, hφZ_spec, hφZ_range⟩

private lemma mem_addSubgroup_closure_pair {G : Type*} [AddCommGroup G] (a b x : G) :
    x ∈ AddSubgroup.closure ({a, b} : Set G) ↔ ∃ k l : ℤ, x = k • a + l • b := by
  constructor
  · intro hx
    refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hx
    · rintro y (rfl | rfl)
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    · exact ⟨0, 0, by simp⟩
    · rintro _ _ _ _ ⟨k1, l1, rfl⟩ ⟨k2, l2, rfl⟩
      refine ⟨k1 + k2, l1 + l2, ?_⟩
      simp only [add_zsmul]
      abel
    · rintro _ _ ⟨k, l, rfl⟩
      refine ⟨-k, -l, ?_⟩
      simp only [neg_zsmul]
      abel
  · rintro ⟨k, l, rfl⟩
    exact add_mem
      (zsmul_mem (AddSubgroup.subset_closure (by simp)) k)
      (zsmul_mem (AddSubgroup.subset_closure (by simp)) l)

private lemma crossProduct_lincomb (a11 a12 a21 a22 : ℤ) (e1 e2 : Fin 3 → ℤ) :
    crossProduct (a11 • e1 + a12 • e2) (a21 • e1 + a22 • e2) =
      (a11 * a22 - a12 * a21) • crossProduct e1 e2 := by
  ext i
  fin_cases i <;> simp [crossProduct] <;> ring

private lemma exists_perp_basis {n0 : Fin 3 → ℤ}
    (hprim : Finset.gcd Finset.univ (fun i : Fin 3 => (n0 i).natAbs) = 1) :
    ∃ e1 e2 : Fin 3 → ℤ,
      e1 0 * n0 0 + e1 1 * n0 1 + e1 2 * n0 2 = 0 ∧
      e2 0 * n0 0 + e2 1 * n0 1 + e2 2 * n0 2 = 0 ∧
      crossProduct e1 e2 = n0 ∧
      (∀ w : Fin 3 → ℤ, w 0 * n0 0 + w 1 * n0 1 + w 2 * n0 2 = 0 →
        ∃ p q : ℤ, w = p • e1 + q • e2) ∧
      (∀ p1 q1 p2 q2 : ℤ, p1 • e1 + q1 • e2 = p2 • e1 + q2 • e2 → p1 = p2 ∧ q1 = q2) := by
  set a : ℤ := n0 0
  set b : ℤ := n0 1
  set c : ℤ := n0 2
  set d0 : ℕ := Nat.gcd a.natAbs b.natAbs
  by_cases hd0 : d0 = 0
  · have ha0 : a = 0 := by
      have h : d0 ∣ a.natAbs := Nat.gcd_dvd_left a.natAbs b.natAbs
      rw [hd0, zero_dvd_iff] at h
      exact Int.natAbs_eq_zero.mp h
    have hb0 : b = 0 := by
      have h : d0 ∣ b.natAbs := Nat.gcd_dvd_right a.natAbs b.natAbs
      rw [hd0, zero_dvd_iff] at h
      exact Int.natAbs_eq_zero.mp h
    have hc_abs : c.natAbs = 1 := by
      have h : c.natAbs ∣ Finset.gcd Finset.univ (fun i : Fin 3 => (n0 i).natAbs) := by
        apply Finset.dvd_gcd
        intro i _
        fin_cases i
        · change c.natAbs ∣ a.natAbs; rw [ha0]; simp
        · change c.natAbs ∣ b.natAbs; rw [hb0]; simp
        · exact dvd_refl c.natAbs
      rw [hprim] at h
      exact Nat.dvd_one.mp h
    have hc_sq : c ^ 2 = 1 := by
      rcases Int.natAbs_eq c with hc | hc
      · rw [hc, hc_abs]; norm_num
      · rw [hc, hc_abs]; norm_num
    have hc_ne : c ≠ 0 := by
      intro h; rw [h] at hc_sq; norm_num at hc_sq
    refine ⟨![c, 0, 0], ![0, 1, 0], ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      change c * a + 0 * b + 0 * c = 0
      rw [ha0]; ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      change 0 * a + 1 * b + 0 * c = 0
      rw [hb0]; ring
    · ext i
      fin_cases i
      · simpa [crossProduct, a, b, c] using ha0.symm
      · simpa [crossProduct, a, b, c] using hb0.symm
      · simp [crossProduct, c]
    · intro w hw
      have hw2 : w 2 = 0 := by
        have h : w 2 * c = 0 := by
          change w 0 * a + w 1 * b + w 2 * c = 0 at hw
          rw [ha0, hb0] at hw
          linarith
        exact (mul_eq_zero.mp h).resolve_right hc_ne
      refine ⟨c * w 0, w 1, ?_⟩
      ext i
      fin_cases i
      · simp; linear_combination w 0 * hc_sq.symm
      · simp
      · simp [hw2]
    · intro p1 q1 p2 q2 h
      have h0 : p1 * c = p2 * c := by
        have := congrFun h 0
        simpa using this
      have h1 : q1 = q2 := by
        have := congrFun h 1
        simpa using this
      exact ⟨mul_right_cancel₀ hc_ne h0, h1⟩
  · have hd0z : (d0 : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
    obtain ⟨a', ha'⟩ : (d0 : ℤ) ∣ a := Int.natCast_dvd.mpr (Nat.gcd_dvd_left a.natAbs b.natAbs)
    obtain ⟨b', hb'⟩ : (d0 : ℤ) ∣ b := Int.natCast_dvd.mpr (Nat.gcd_dvd_right a.natAbs b.natAbs)
    set r : ℤ := Int.gcdA a b
    set s : ℤ := Int.gcdB a b
    have hrs : r * a' + s * b' = 1 := by
      have hbez : (d0 : ℤ) = a * r + b * s := Int.gcd_eq_gcd_ab a b
      apply mul_left_cancel₀ hd0z
      linear_combination -hbez + r * ha'.symm + s * hb'.symm
    have hgdc : Nat.gcd d0 c.natAbs = 1 := by
      have h : Nat.gcd d0 c.natAbs ∣ Finset.gcd Finset.univ (fun i : Fin 3 => (n0 i).natAbs) := by
        apply Finset.dvd_gcd
        intro i _
        fin_cases i
        · exact dvd_trans (Nat.gcd_dvd_left d0 c.natAbs) (Nat.gcd_dvd_left a.natAbs b.natAbs)
        · exact dvd_trans (Nat.gcd_dvd_left d0 c.natAbs) (Nat.gcd_dvd_right a.natAbs b.natAbs)
        · exact Nat.gcd_dvd_right d0 c.natAbs
      rw [hprim] at h
      exact Nat.dvd_one.mp h
    set x : ℤ := Int.gcdA (d0 : ℤ) c
    set y : ℤ := Int.gcdB (d0 : ℤ) c
    have hxy : x * (d0 : ℤ) + y * c = 1 := by
      have hbez : (Int.gcd (d0 : ℤ) c : ℤ) = (d0 : ℤ) * x + c * y := Int.gcd_eq_gcd_ab (d0 : ℤ) c
      have hgcd_eq : Int.gcd (d0 : ℤ) c = 1 := by
        change Nat.gcd (d0 : ℤ).natAbs c.natAbs = 1
        simpa using hgdc
      rw [hgcd_eq, Nat.cast_one] at hbez
      linarith
    set e1 : Fin 3 → ℤ := ![-b', a', 0]
    set e2 : Fin 3 → ℤ := ![-c * r, -c * s, (d0 : ℤ)]
    refine ⟨e1, e2, ?_, ?_, ?_, ?_, ?_⟩
    · change (-b') * a + a' * b + 0 * c = 0
      rw [ha', hb']; ring
    · change (-c * r) * a + (-c * s) * b + (d0 : ℤ) * c = 0
      rw [ha', hb']
      linear_combination -(d0 : ℤ) * c * hrs
    · ext i
      fin_cases i
      · simp [crossProduct, e1, e2]; change a' * (d0 : ℤ) = a; rw [ha']; ring
      · simp [crossProduct, e1, e2]; change b' * (d0 : ℤ) = b; rw [hb']; ring
      · simp [crossProduct, e1, e2]; change b' * (c * s) + a' * (c * r) = c
        linear_combination c * hrs
    · intro w hw
      change w 0 * a + w 1 * b + w 2 * c = 0 at hw
      have hwd : (d0 : ℤ) * (w 0 * a' + w 1 * b') + w 2 * c = 0 := by
        rw [ha', hb'] at hw; linarith
      set q : ℤ := w 2 * x - y * (w 0 * a' + w 1 * b')
      have hw2 : w 2 = (d0 : ℤ) * q := by
        linear_combination w 2 * hxy.symm + y * hwd
      set w0' : ℤ := w 0 - q * (-c * r)
      set w1' : ℤ := w 1 - q * (-c * s)
      have hw' : w0' * a' + w1' * b' = 0 := by
        apply mul_left_cancel₀ hd0z
        linear_combination hwd - c * hw2 + (d0 : ℤ) * q * c * hrs
      set pv : ℤ := -s * w0' + r * w1'
      refine ⟨pv, q, ?_⟩
      ext i
      fin_cases i
      · simp [e1, e2]
        linear_combination -w0' * hrs + r * hw'
      · simp [e1, e2]
        linear_combination -w1' * hrs + s * hw'
      · simp [e1, e2]
        linear_combination hw2
    · intro p1 q1 p2 q2 h
      have h2 : q1 * (d0 : ℤ) = q2 * (d0 : ℤ) := by
        have := congrFun h 2
        simpa [e1, e2] using this
      have hq : q1 = q2 := mul_right_cancel₀ hd0z h2
      subst hq
      have h0 : (p1 - p2) * (-b') = 0 := by
        have := congrFun h 0
        simp [e1, e2] at this
        rcases this with rfl | hb' <;> simp [*]
      have h1 : (p1 - p2) * a' = 0 := by
        have := congrFun h 1
        simp [e1, e2] at this
        rcases this with rfl | ha' <;> simp [*]
      have hp : p1 - p2 = 0 := by
        linear_combination (p1 - p2) * hrs.symm + r * h1 - s * h0
      exact ⟨by linarith, rfl⟩

private lemma upper_tri_index (u m : ℕ) (hu : 0 < u) (hm : 0 < m) (r : ℤ) :
    Nat.card ((ℤ × ℤ) ⧸ AddSubgroup.closure ({((u : ℤ), r), (0, (m : ℤ))} : Set (ℤ × ℤ))) =
      u * m := by
  set H : AddSubgroup (ℤ × ℤ) := AddSubgroup.closure ({((u : ℤ), r), (0, (m : ℤ))} : Set (ℤ × ℤ))
  have huz : (0 : ℤ) < (u : ℤ) := Nat.cast_pos.mpr hu
  have hmz : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
  let f : Fin u × Fin m → (ℤ × ℤ) ⧸ H :=
    fun p => QuotientAddGroup.mk ((p.1.val : ℤ), (p.2.val : ℤ))
  have hf_inj : Function.Injective f := by
    rintro ⟨i1, j1⟩ ⟨i2, j2⟩ hij
    have hmem : -((i1.val : ℤ), (j1.val : ℤ)) + ((i2.val : ℤ), (j2.val : ℤ)) ∈ H :=
      QuotientAddGroup.eq.mp hij
    rw [mem_addSubgroup_closure_pair] at hmem
    rcases hmem with ⟨k, l, hkl⟩
    have h1 : (i2.val : ℤ) - (i1.val : ℤ) = k * (u : ℤ) := by
      have := congrArg Prod.fst hkl
      simp at this
      linarith
    have h2 : (j2.val : ℤ) - (j1.val : ℤ) = k * r + l * (m : ℤ) := by
      have := congrArg Prod.snd hkl
      simp at this
      linarith
    have hi1 : (i1.val : ℤ) < (u : ℤ) := Nat.cast_lt.mpr i1.isLt
    have hi2 : (i2.val : ℤ) < (u : ℤ) := Nat.cast_lt.mpr i2.isLt
    have hk0 : k = 0 := by
      by_contra hk
      rcases (by omega : k ≤ -1 ∨ 1 ≤ k) with h | h <;> nlinarith
    rw [hk0, zero_mul] at h1
    have hi_eq : i1 = i2 := Fin.ext (by omega)
    rw [hk0, zero_mul, zero_add] at h2
    have hj1 : (j1.val : ℤ) < (m : ℤ) := Nat.cast_lt.mpr j1.isLt
    have hj2 : (j2.val : ℤ) < (m : ℤ) := Nat.cast_lt.mpr j2.isLt
    have hl0 : l = 0 := by
      by_contra hl
      rcases (by omega : l ≤ -1 ∨ 1 ≤ l) with h | h <;> nlinarith
    rw [hl0, zero_mul] at h2
    have hj_eq : j1 = j2 := Fin.ext (by omega)
    exact Prod.ext hi_eq hj_eq
  have hf_surj : Function.Surjective f := by
    intro q
    refine Quotient.inductionOn' q ?_
    rintro ⟨x, y⟩
    set k : ℤ := x / (u : ℤ)
    set xi : ℤ := x % (u : ℤ)
    have hxi_nn : 0 ≤ xi := Int.emod_nonneg x huz.ne'
    have hxi_lt : xi < (u : ℤ) := Int.emod_lt_of_pos x huz
    have hx_eq : (u : ℤ) * k + xi = x := Int.mul_ediv_add_emod x (u : ℤ)
    set y' : ℤ := y - k * r
    set l : ℤ := y' / (m : ℤ)
    set yj : ℤ := y' % (m : ℤ)
    have hyj_nn : 0 ≤ yj := Int.emod_nonneg y' hmz.ne'
    have hyj_lt : yj < (m : ℤ) := Int.emod_lt_of_pos y' hmz
    have hy_eq : (m : ℤ) * l + yj = y' := Int.mul_ediv_add_emod y' (m : ℤ)
    refine ⟨(⟨xi.toNat, by omega⟩, ⟨yj.toNat, by omega⟩), ?_⟩
    show QuotientAddGroup.mk ((xi.toNat : ℤ), (yj.toNat : ℤ)) = QuotientAddGroup.mk (x, y)
    rw [QuotientAddGroup.eq, mem_addSubgroup_closure_pair]
    refine ⟨k, l, ?_⟩
    have hxi_cast : (xi.toNat : ℤ) = xi := Int.toNat_of_nonneg hxi_nn
    have hyj_cast : (yj.toNat : ℤ) = yj := Int.toNat_of_nonneg hyj_nn
    ext <;> simp [hxi_cast, hyj_cast] <;> linarith
  have hcard := Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)
  rw [Nat.card_prod, Nat.card_fin, Nat.card_fin] at hcard
  exact hcard.symm

private lemma addSubgroup_closure_pair_card (a b c d : ℤ) (hdet : a * d - b * c ≠ 0) :
    Nat.card ((ℤ × ℤ) ⧸ AddSubgroup.closure ({(a, b), (c, d)} : Set (ℤ × ℤ))) =
      (a * d - b * c).natAbs := by
  set u : ℕ := Nat.gcd a.natAbs c.natAbs
  have hu_pos : 0 < u := by
    by_contra h
    have hu0 : u = 0 := by omega
    have ha0 : a = 0 := by
      have hd : u ∣ a.natAbs := Nat.gcd_dvd_left a.natAbs c.natAbs
      rw [hu0, zero_dvd_iff] at hd
      exact Int.natAbs_eq_zero.mp hd
    have hc0 : c = 0 := by
      have hd : u ∣ c.natAbs := Nat.gcd_dvd_right a.natAbs c.natAbs
      rw [hu0, zero_dvd_iff] at hd
      exact Int.natAbs_eq_zero.mp hd
    apply hdet
    rw [ha0, hc0]; ring
  have huz : (u : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hu_pos.ne'
  obtain ⟨a', ha'⟩ : (u : ℤ) ∣ a := Int.natCast_dvd.mpr (Nat.gcd_dvd_left a.natAbs c.natAbs)
  obtain ⟨c', hc'⟩ : (u : ℤ) ∣ c := Int.natCast_dvd.mpr (Nat.gcd_dvd_right a.natAbs c.natAbs)
  set x : ℤ := Int.gcdA a c
  set y : ℤ := Int.gcdB a c
  have hxy : x * a' + y * c' = 1 := by
    have hbez : (u : ℤ) = a * x + c * y := Int.gcd_eq_gcd_ab a c
    apply mul_left_cancel₀ huz
    linear_combination -hbez + x * ha'.symm + y * hc'.symm
  set r : ℤ := x * b + y * d
  set s : ℤ := a' * d - c' * b
  have hus : (u : ℤ) * s = a * d - b * c := by
    rw [ha', hc']; ring
  have hs_ne : s ≠ 0 := by
    intro hs0
    apply hdet
    rw [← hus, hs0, mul_zero]
  have hm_pos : 0 < s.natAbs := Int.natAbs_pos.mpr hs_ne
  have heq : AddSubgroup.closure ({(a, b), (c, d)} : Set (ℤ × ℤ)) =
      AddSubgroup.closure ({((u : ℤ), r), (0, (s.natAbs : ℤ))} : Set (ℤ × ℤ)) := by
    apply le_antisymm
    · rw [AddSubgroup.closure_le]
      rintro w (rfl | rfl)
      · rw [SetLike.mem_coe, mem_addSubgroup_closure_pair]
        rcases Int.natAbs_eq s with hs | hs
        · refine ⟨a', -y, ?_⟩
          ext
          · simp [ha']; ring
          · simp [← hs, r, s]; linear_combination -b * hxy
        · refine ⟨a', y, ?_⟩
          have hs' : (s.natAbs : ℤ) = -s := by linarith
          ext
          · simp [ha']; ring
          · simp [hs', r, s]; linear_combination -b * hxy
      · rw [SetLike.mem_coe, mem_addSubgroup_closure_pair]
        rcases Int.natAbs_eq s with hs | hs
        · refine ⟨c', x, ?_⟩
          ext
          · simp [hc']; ring
          · simp [← hs, r, s]; linear_combination -d * hxy
        · refine ⟨c', -x, ?_⟩
          have hs' : (s.natAbs : ℤ) = -s := by linarith
          ext
          · simp [hc']; ring
          · simp [hs', r, s]; linear_combination -d * hxy
    · rw [AddSubgroup.closure_le]
      rintro w (rfl | rfl)
      · rw [SetLike.mem_coe, mem_addSubgroup_closure_pair]
        refine ⟨x, y, ?_⟩
        ext
        · simp [ha', hc']; linear_combination -(u : ℤ) * hxy
        · simp [r]
      · rw [SetLike.mem_coe, mem_addSubgroup_closure_pair]
        rcases Int.natAbs_eq s with hs | hs
        · refine ⟨-c', a', ?_⟩
          ext
          · simp [ha', hc']; ring
          · simp [← hs, s]; ring
        · refine ⟨c', -a', ?_⟩
          have hs' : (s.natAbs : ℤ) = -s := by linarith
          ext
          · simp [ha', hc']; ring
          · simp [hs', s]; ring
  rw [heq, upper_tri_index u s.natAbs hu_pos hm_pos r]
  have habs : (a * d - b * c).natAbs = u * s.natAbs := by
    rw [← hus, Int.natAbs_mul, Int.natAbs_natCast]
  exact habs.symm

private lemma relIndex_and_torsion {v' z' nF : Fin 3 → ℤ}
    {H K : AddSubgroup (Fin 3 → ℤ)}
    (hH : AddSubgroup.closure ({v', z'} : Set (Fin 3 → ℤ)) = H)
    (hK : ∀ w : Fin 3 → ℤ, w ∈ K ↔ w 0 * nF 0 + w 1 * nF 1 + w 2 * nF 2 = 0)
    (hle : H ≤ K)
    (hcross : crossProduct v' z' = -nF)
    (hnF_ne : nF ≠ 0) :
    let g : ℕ := Finset.gcd Finset.univ (fun i : Fin 3 => (nF i).natAbs)
    1 ≤ g ∧
    (∀ p1 q1 p2 q2 : ℤ, p1 • v' + q1 • z' = p2 • v' + q2 • z' → p1 = p2 ∧ q1 = q2) ∧
    H.relIndex K = g ∧
    (∀ w0 ∈ K, g • w0 ∈ H ∧ (w0 ≠ 0 → g • w0 ≠ 0)) := by
  dsimp only
  set g : ℕ := Finset.gcd Finset.univ (fun i : Fin 3 => (nF i).natAbs)
  have hg_pos : 0 < g := by
    by_contra h
    have hg0 : g = 0 := by omega
    apply hnF_ne
    ext i
    have hdvd : g ∣ (nF i).natAbs := Finset.gcd_dvd (Finset.mem_univ i)
    rw [hg0, zero_dvd_iff] at hdvd
    exact Int.natAbs_eq_zero.mp hdvd
  have hgz_ne : (g : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hne_coord : ∃ i : Fin 3, nF i ≠ 0 := by
    by_contra h
    exact hnF_ne (funext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
  have hlin_indep : ∀ p1 q1 p2 q2 : ℤ,
      p1 • v' + q1 • z' = p2 • v' + q2 • z' → p1 = p2 ∧ q1 = q2 := by
    intro p1 q1 p2 q2 hEq
    have hvec : (p1 - p2) • v' + (q1 - q2) • z' = 0 := by
      ext i
      have hi := congrFun hEq i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      linarith
    rcases hne_coord with ⟨i, hi⟩
    have hdp : p1 - p2 = 0 := by
      have hc := crossProduct_lincomb (p1 - p2) (q1 - q2) 0 1 v' z'
      simp only [hvec, zero_smul, one_smul, zero_add, hcross, map_zero,
        LinearMap.zero_apply] at hc
      have hci := congrFun hc i
      simp only [Pi.zero_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
        mul_one, mul_zero, sub_zero] at hci
      exact (mul_eq_zero.mp (by linarith : (p1 - p2) * nF i = 0)).resolve_right hi
    have hdq : q1 - q2 = 0 := by
      have hc := crossProduct_lincomb 1 0 (p1 - p2) (q1 - q2) v' z'
      simp only [hvec, one_smul, zero_smul, add_zero, hcross, map_zero] at hc
      have hci := congrFun hc i
      simp only [Pi.zero_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
        one_mul, zero_mul, sub_zero] at hci
      exact (mul_eq_zero.mp (by linarith : (q1 - q2) * nF i = 0)).resolve_right hi
    exact ⟨by linarith, by linarith⟩
  let n0 : Fin 3 → ℤ := fun i => nF i / (g : ℤ)
  have hnF_eq : ∀ i : Fin 3, nF i = (g : ℤ) * n0 i := by
    intro i
    have hdvd : (g : ℤ) ∣ nF i := Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))
    exact (Int.mul_ediv_cancel' hdvd).symm
  have hn0_prim : Finset.gcd Finset.univ (fun i : Fin 3 => (n0 i).natAbs) = 1 := by
    set h : ℕ := Finset.gcd Finset.univ (fun i : Fin 3 => (n0 i).natAbs)
    have hgh : g * h ∣ g := by
      apply Finset.dvd_gcd
      intro i _
      have hi : (nF i).natAbs = g * (n0 i).natAbs := by
        rw [hnF_eq i, Int.natAbs_mul, Int.natAbs_natCast]
      rw [hi]
      exact Nat.mul_dvd_mul_left g (Finset.gcd_dvd (Finset.mem_univ i))
    have hh1 : h ∣ 1 := Nat.dvd_of_mul_dvd_mul_left hg_pos (by simpa using hgh)
    exact Nat.dvd_one.mp hh1
  have hmem_perp_iff : ∀ w : Fin 3 → ℤ,
      w ∈ K ↔ w 0 * n0 0 + w 1 * n0 1 + w 2 * n0 2 = 0 := by
    intro w
    rw [hK w, hnF_eq 0, hnF_eq 1, hnF_eq 2]
    have hfac : w 0 * ((g : ℤ) * n0 0) + w 1 * ((g : ℤ) * n0 1) + w 2 * ((g : ℤ) * n0 2) =
        (g : ℤ) * (w 0 * n0 0 + w 1 * n0 1 + w 2 * n0 2) := by ring
    rw [hfac, mul_eq_zero]
    exact ⟨fun h => h.resolve_left hgz_ne, fun h => Or.inr h⟩
  obtain ⟨e1, e2, he1, he2, he_cross, he_span, he_uniq⟩ := exists_perp_basis hn0_prim
  have hv'_mem : v' ∈ K :=
    hle (by rw [← hH]; exact AddSubgroup.subset_closure (by simp))
  have hz'_mem : z' ∈ K :=
    hle (by rw [← hH]; exact AddSubgroup.subset_closure (by simp))
  obtain ⟨a11, a12, hv'_eq⟩ := he_span v' ((hmem_perp_iff v').mp hv'_mem)
  obtain ⟨a21, a22, hz'_eq⟩ := he_span z' ((hmem_perp_iff z').mp hz'_mem)
  have hdet_eq : a11 * a22 - a12 * a21 = -(g : ℤ) := by
    have hc : (a11 * a22 - a12 * a21) • n0 = -nF := by
      rw [← he_cross, ← crossProduct_lincomb, ← hv'_eq, ← hz'_eq, hcross]
    rcases hne_coord with ⟨i, hi⟩
    have hn0i : n0 i ≠ 0 := by
      intro h0
      apply hi
      rw [hnF_eq i, h0, mul_zero]
    have hci := congrFun hc i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at hci
    rw [hnF_eq i] at hci
    apply mul_right_cancel₀ hn0i
    linarith
  have hdet_ne : a11 * a22 - a12 * a21 ≠ 0 := by
    rw [hdet_eq]; omega
  let L : AddSubgroup (ℤ × ℤ) := AddSubgroup.closure ({(a11, a12), (a21, a22)} : Set (ℤ × ℤ))
  let H' : AddSubgroup K := H.addSubgroupOf K
  let eFun : (ℤ × ℤ) →+ K :=
    { toFun := fun pq => ⟨pq.1 • e1 + pq.2 • e2, (hmem_perp_iff _).mpr (by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination pq.1 * he1 + pq.2 * he2)⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun p1 p2 => Subtype.ext (by
        change (p1.1 + p2.1) • e1 + (p1.2 + p2.2) • e2 =
          (p1.1 • e1 + p1.2 • e2) + (p2.1 • e1 + p2.2 • e2)
        simp only [add_zsmul]
        abel) }
  have he_inj : Function.Injective eFun := by
    rintro ⟨p1, q1⟩ ⟨p2, q2⟩ h
    obtain ⟨hp, hq⟩ := he_uniq p1 q1 p2 q2 (congrArg Subtype.val h)
    exact Prod.ext hp hq
  have he_surj : Function.Surjective eFun := by
    rintro ⟨w, hw⟩
    obtain ⟨pv, qv, rfl⟩ := he_span w ((hmem_perp_iff w).mp hw)
    exact ⟨(pv, qv), rfl⟩
  let eEq : (ℤ × ℤ) ≃+ K := AddEquiv.ofBijective eFun ⟨he_inj, he_surj⟩
  have hL_iff : ∀ pq : ℤ × ℤ, pq ∈ L ↔ eEq pq ∈ H' := by
    rintro ⟨pv, qv⟩
    change (pv, qv) ∈ L ↔ pv • e1 + qv • e2 ∈ H
    rw [← hH, mem_addSubgroup_closure_pair, mem_addSubgroup_closure_pair]
    constructor
    · rintro ⟨k, l, hkl⟩
      have hp : pv = k * a11 + l * a21 := by simpa [zsmul_eq_mul] using congrArg Prod.fst hkl
      have hq : qv = k * a12 + l * a22 := by simpa [zsmul_eq_mul] using congrArg Prod.snd hkl
      refine ⟨k, l, ?_⟩
      rw [hv'_eq, hz'_eq, hp, hq]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · rintro ⟨k, l, hkl⟩
      have hkl' : pv • e1 + qv • e2 = (k * a11 + l * a21) • e1 + (k * a12 + l * a22) • e2 := by
        rw [hkl, hv'_eq, hz'_eq]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      obtain ⟨hp, hq⟩ := he_uniq _ _ _ _ hkl'
      exact ⟨k, l, Prod.ext (by simpa [zsmul_eq_mul] using hp) (by simpa [zsmul_eq_mul] using hq)⟩
  let qMap : (ℤ × ℤ) ⧸ L →+ K ⧸ H' :=
    QuotientAddGroup.lift L ((QuotientAddGroup.mk' H').comp eEq.toAddMonoidHom)
      (fun x hx => (QuotientAddGroup.eq_zero_iff (eEq x)).mpr ((hL_iff x).mp hx))
  let qInv : K ⧸ H' →+ (ℤ × ℤ) ⧸ L :=
    QuotientAddGroup.lift H' ((QuotientAddGroup.mk' L).comp eEq.symm.toAddMonoidHom)
      (fun y hy => (QuotientAddGroup.eq_zero_iff (eEq.symm y)).mpr
        ((hL_iff (eEq.symm y)).mpr (by simpa using hy)))
  let qEquiv : (ℤ × ℤ) ⧸ L ≃ K ⧸ H' :=
    { toFun := qMap
      invFun := qInv
      left_inv := fun x => Quotient.inductionOn' x (fun pq => by
        show QuotientAddGroup.mk (eEq.symm (eEq pq)) = QuotientAddGroup.mk pq
        rw [eEq.symm_apply_apply])
      right_inv := fun y => Quotient.inductionOn' y (fun w => by
        show QuotientAddGroup.mk (eEq (eEq.symm w)) = QuotientAddGroup.mk w
        rw [eEq.apply_symm_apply]) }
  have hrelIdx : H.relIndex K = g := by
    change Nat.card (K ⧸ H') = g
    rw [← Nat.card_congr qEquiv, addSubgroup_closure_pair_card a11 a12 a21 a22 hdet_ne,
      hdet_eq, Int.natAbs_neg, Int.natAbs_natCast]
  have hgw0 : ∀ w0 ∈ K, g • w0 ∈ H ∧ (w0 ≠ 0 → g • w0 ≠ 0) := by
    intro w0 hw0
    constructor
    · obtain ⟨p0, q0, rfl⟩ := he_span w0 ((hmem_perp_iff w0).mp hw0)
      rw [← hH, mem_addSubgroup_closure_pair]
      refine ⟨-(a22 * p0 - a21 * q0), a12 * p0 - a11 * q0, ?_⟩
      rw [hv'_eq, hz'_eq]
      ext i
      simp only [Pi.smul_apply, Pi.add_apply]
      simp only [nsmul_eq_mul, smul_eq_mul]
      linear_combination (p0 * e1 i + q0 * e2 i) * hdet_eq
    · intro hw0_ne hzero
      apply hw0_ne
      ext i
      have hi := congrFun hzero i
      simp only [Pi.smul_apply, Pi.zero_apply] at hi
      rw [nsmul_eq_mul] at hi
      exact (mul_eq_zero.mp hi).resolve_left hgz_ne
  exact ⟨hg_pos, hlin_indep, hrelIdx, hgw0⟩

private lemma norm_ineq_step {y1 D X Y nj yj yk yl uk vk ul vl wk wl : ℤ}
    (hy1 : 0 < y1) (hD : 0 ≤ D)
    (hXY : 4 * y1 ^ 2 ≤ X ^ 2 + D * Y ^ 2)
    (hwk : vk * X + uk * Y = 2 * y1 * wk)
    (hwl : vl * X + ul * Y = 2 * y1 * wl)
    (hdet : (vk * ul - uk * vl) ^ 2 = (2 * y1 * nj) ^ 2)
    (hnl : ul ^ 2 + D * vl ^ 2 = 4 * y1 * yj * yk)
    (hnk : uk ^ 2 + D * vk ^ 2 = 4 * y1 * yj * yl) :
    nj ^ 2 * y1 ≤ 2 * yj * (yk * wk ^ 2 + yl * wl ^ 2) := by
  have h1 : (vk * ul - uk * vl) * X = 2 * y1 * (ul * wk - uk * wl) := by
    linear_combination ul * hwk - uk * hwl
  have h2 : (vk * ul - uk * vl) * Y = 2 * y1 * (vk * wl - vl * wk) := by
    linear_combination vk * hwl - vl * hwk
  have h3 : (2 * y1) ^ 2 * (nj ^ 2 * (X ^ 2 + D * Y ^ 2)) =
      (2 * y1) ^ 2 * ((ul * wk - uk * wl) ^ 2 + D * (vk * wl - vl * wk) ^ 2) := by
    calc (2 * y1) ^ 2 * (nj ^ 2 * (X ^ 2 + D * Y ^ 2))
        = (2 * y1 * nj) ^ 2 * (X ^ 2 + D * Y ^ 2) := by ring
      _ = (vk * ul - uk * vl) ^ 2 * (X ^ 2 + D * Y ^ 2) := by rw [← hdet]
      _ = ((vk * ul - uk * vl) * X) ^ 2 + D * ((vk * ul - uk * vl) * Y) ^ 2 := by ring
      _ = (2 * y1 * (ul * wk - uk * wl)) ^ 2 + D * (2 * y1 * (vk * wl - vl * wk)) ^ 2 := by
          rw [h1, h2]
      _ = (2 * y1) ^ 2 * ((ul * wk - uk * wl) ^ 2 + D * (vk * wl - vl * wk) ^ 2) := by ring
  have h4 : nj ^ 2 * (X ^ 2 + D * Y ^ 2) =
      (ul * wk - uk * wl) ^ 2 + D * (vk * wl - vl * wk) ^ 2 :=
    mul_left_cancel₀ (by positivity) h3
  have h5 : (ul * wk - uk * wl) ^ 2 ≤ 2 * (ul ^ 2 * wk ^ 2 + uk ^ 2 * wl ^ 2) := by
    nlinarith [sq_nonneg (ul * wk + uk * wl)]
  have h6 : D * (vk * wl - vl * wk) ^ 2 ≤ D * (2 * (vk ^ 2 * wl ^ 2 + vl ^ 2 * wk ^ 2)) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (vk * wl + vl * wk)]) hD
  have h7 : 4 * y1 * (nj ^ 2 * y1) ≤ 4 * y1 * (2 * yj * (yk * wk ^ 2 + yl * wl ^ 2)) := by
    calc 4 * y1 * (nj ^ 2 * y1)
        = nj ^ 2 * (4 * y1 ^ 2) := by ring
      _ ≤ nj ^ 2 * (X ^ 2 + D * Y ^ 2) := mul_le_mul_of_nonneg_left hXY (sq_nonneg nj)
      _ = (ul * wk - uk * wl) ^ 2 + D * (vk * wl - vl * wk) ^ 2 := h4
      _ ≤ 2 * (ul ^ 2 * wk ^ 2 + uk ^ 2 * wl ^ 2) +
            D * (2 * (vk ^ 2 * wl ^ 2 + vl ^ 2 * wk ^ 2)) := add_le_add h5 h6
      _ = 2 * (ul ^ 2 + D * vl ^ 2) * wk ^ 2 + 2 * (uk ^ 2 + D * vk ^ 2) * wl ^ 2 := by ring
      _ = 2 * (4 * y1 * yj * yk) * wk ^ 2 + 2 * (4 * y1 * yj * yl) * wl ^ 2 := by rw [hnl, hnk]
      _ = 4 * y1 * (2 * yj * (yk * wk ^ 2 + yl * wl ^ 2)) := by ring
  exact le_of_mul_le_mul_left h7 (by omega)

private lemma norm_ineq_all_perms {y1 D X Y : ℤ} {nF yF w : Fin 3 → ℤ}
    {u2 v2 u3 v3 u4 v4 : ℤ}
    (hy1 : 0 < y1) (hD : 0 ≤ D)
    (hXY : 4 * y1 ^ 2 ≤ X ^ 2 + D * Y ^ 2)
    (hlin0 : v2 * X + u2 * Y = 2 * y1 * w 0)
    (hlin1 : v3 * X + u3 * Y = 2 * y1 * w 1)
    (hlin2 : v4 * X + u4 * Y = 2 * y1 * w 2)
    (hn0 : 2 * y1 * nF 0 = u3 * v4 - u4 * v3)
    (hn1 : 2 * y1 * nF 1 = u4 * v2 - u2 * v4)
    (hn2 : 2 * y1 * nF 2 = u2 * v3 - u3 * v2)
    (hnu0 : u2 ^ 2 + D * v2 ^ 2 = 4 * y1 * yF 1 * yF 2)
    (hnu1 : u3 ^ 2 + D * v3 ^ 2 = 4 * y1 * yF 0 * yF 2)
    (hnu2 : u4 ^ 2 + D * v4 ^ 2 = 4 * y1 * yF 0 * yF 1)
    (j k l : Fin 3) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    (nF j) ^ 2 * y1 ≤ 2 * yF j * (yF k * (w k) ^ 2 + yF l * (w l) ^ 2) := by
  fin_cases j <;> fin_cases k <;> fin_cases l
  all_goals first
    | exact absurd rfl hjk
    | exact absurd rfl hjl
    | exact absurd rfl hkl
    | skip
  · change (nF 0) ^ 2 * y1 ≤ 2 * yF 0 * (yF 1 * (w 1) ^ 2 + yF 2 * (w 2) ^ 2)
    exact norm_ineq_step hy1 hD hXY hlin1 hlin2 (by rw [hn0]; ring) hnu2 hnu1
  · change (nF 0) ^ 2 * y1 ≤ 2 * yF 0 * (yF 2 * (w 2) ^ 2 + yF 1 * (w 1) ^ 2)
    exact norm_ineq_step hy1 hD hXY hlin2 hlin1 (by rw [hn0]; ring) hnu1 hnu2
  · change (nF 1) ^ 2 * y1 ≤ 2 * yF 1 * (yF 0 * (w 0) ^ 2 + yF 2 * (w 2) ^ 2)
    exact norm_ineq_step hy1 hD hXY hlin0 hlin2 (by rw [hn1]; ring)
      (by rw [hnu2]; ring) hnu0
  · change (nF 1) ^ 2 * y1 ≤ 2 * yF 1 * (yF 2 * (w 2) ^ 2 + yF 0 * (w 0) ^ 2)
    exact norm_ineq_step hy1 hD hXY hlin2 hlin0 (by rw [hn1]; ring)
      hnu0 (by rw [hnu2]; ring)
  · change (nF 2) ^ 2 * y1 ≤ 2 * yF 2 * (yF 0 * (w 0) ^ 2 + yF 1 * (w 1) ^ 2)
    exact norm_ineq_step hy1 hD hXY hlin0 hlin1 (by rw [hn2]; ring)
      (by rw [hnu1]; ring) (by rw [hnu0]; ring)
  · change (nF 2) ^ 2 * y1 ≤ 2 * yF 2 * (yF 1 * (w 1) ^ 2 + yF 0 * (w 0) ^ 2)
    exact norm_ineq_step hy1 hD hXY hlin1 hlin0 (by rw [hn2]; ring)
      (by rw [hnu0]; ring) (by rw [hnu1]; ring)

private lemma reduced_form_ge_y1 {y1 b1 c1' p0 q0 : ℤ}
    (hy1 : 0 < y1) (hb1 : |b1| < y1) (hc1' : y1 < c1') (hpq : p0 ≠ 0 ∨ q0 ≠ 0) :
    y1 ≤ y1 * p0 ^ 2 + b1 * p0 * q0 + c1' * q0 ^ 2 := by
  have hb_lo : -y1 ≤ b1 := by linarith [(abs_lt.mp hb1).1]
  have hb_hi : b1 ≤ y1 := by linarith [(abs_lt.mp hb1).2]
  have hpq_sq : 1 ≤ p0 ^ 2 + q0 ^ 2 := by
    rcases hpq with hp0 | hq0
    · rcases (by omega : p0 ≤ -1 ∨ 1 ≤ p0) with h | h <;> nlinarith [sq_nonneg q0]
    · rcases (by omega : q0 ≤ -1 ∨ 1 ≤ q0) with h | h <;> nlinarith [sq_nonneg p0]
  have hc_term : y1 * q0 ^ 2 ≤ c1' * q0 ^ 2 :=
    mul_le_mul_of_nonneg_right hc1'.le (sq_nonneg q0)
  by_cases hsign : 0 ≤ p0 * q0
  · have hb_term : -y1 * (p0 * q0) ≤ b1 * (p0 * q0) :=
      mul_le_mul_of_nonneg_right hb_lo hsign
    have hform : 1 ≤ p0 ^ 2 - p0 * q0 + q0 ^ 2 := by
      nlinarith [sq_nonneg (p0 - q0)]
    nlinarith
  · have hsign' : p0 * q0 ≤ 0 := by linarith
    have hb_term : y1 * (p0 * q0) ≤ b1 * (p0 * q0) :=
      mul_le_mul_of_nonpos_right hb_hi hsign'
    have hform : 1 ≤ p0 ^ 2 + p0 * q0 + q0 ^ 2 := by
      nlinarith [sq_nonneg (p0 + q0)]
    nlinarith

set_option maxHeartbeats 400000 in
theorem fourth_ideal_embedding {p : Rank2Pair} (d : Rank2Datum p) :
    ∃ (b1 c1' : ℤ) (ω1 : NumberField.RingOfIntegers (ImagQuadField p.D)),
      b1 ^ 2 - 4 * (d.y1 : ℤ) * c1' = -(p.D : ℤ) ∧
      0 < |b1| ∧
      |b1| < (d.y1 : ℤ) ∧
      (d.y1 : ℤ) < c1' ∧
      (ω1 : ImagQuadField p.D) = ImagQuadField.mkHalf p.D (b1 : ℚ) 1 ∧
      (d.a1 : Set (NumberField.RingOfIntegers (ImagQuadField p.D))) =
        {ξ | ∃ p0 q0 : ℤ,
          ξ = (p0 : NumberField.RingOfIntegers (ImagQuadField p.D)) *
                (d.y1 : NumberField.RingOfIntegers (ImagQuadField p.D)) +
              (q0 : NumberField.RingOfIntegers (ImagQuadField p.D)) * ω1} ∧
      ((∀ ξ ∈ d.a1, ∀ i : Fin 3,
          ∃ η : NumberField.RingOfIntegers (ImagQuadField p.D),
            (η : ImagQuadField p.D) =
              ((d.betaF i : ImagQuadField p.D) * (ξ : ImagQuadField p.D)) /
                (d.y1 : ImagQuadField p.D)) ∧
        (∀ ξ ∈ d.a1, fourthIdealMap d (ξ : ImagQuadField p.D) ∈ Set.range intCastVec3) ∧
        ∃ φZ : d.a1 →ₗ[ℤ] (Fin 3 → ℤ),
          (∀ ξ : d.a1,
            intCastVec3 (φZ ξ) =
              fourthIdealMap d
                ((ξ : NumberField.RingOfIntegers (ImagQuadField p.D)) : ImagQuadField p.D)) ∧
          Set.range φZ = (fourthIdealImage d : Set (Fin 3 → ℤ))) ∧
      (fourthIdealImage d ≤ nPerpLattice d ∧
        (let v' : Fin 3 → ℤ := ![d.v2, d.v3, d.v4]
        ∃ z' : Fin 3 → ℤ,
          2 * (d.y1 : ℤ) * z' 0 = b1 * d.v2 + d.u2 ∧
          2 * (d.y1 : ℤ) * z' 1 = b1 * d.v3 + d.u3 ∧
          2 * (d.y1 : ℤ) * z' 2 = b1 * d.v4 + d.u4 ∧
          fourthIdealMap d (d.y1 : ImagQuadField p.D) = intCastVec3 v' ∧
          fourthIdealMap d (ω1 : ImagQuadField p.D) = intCastVec3 z' ∧
          AddSubgroup.closure ({v', z'} : Set (Fin 3 → ℤ)) = fourthIdealImage d ∧
          crossProduct v' z' = -d.nF)) ∧
      (d.nF ≠ 0 →
        (let g : ℕ := Finset.gcd Finset.univ (fun i : Fin 3 => (d.nF i).natAbs)
        1 ≤ g ∧
          Set.InjOn
            (fun ξ : NumberField.RingOfIntegers (ImagQuadField p.D) =>
              fourthIdealMap d (ξ : ImagQuadField p.D))
            (d.a1 : Set (NumberField.RingOfIntegers (ImagQuadField p.D))) ∧
          (fourthIdealImage d).relIndex (nPerpLattice d) = g ∧
          ∀ w0 ∈ nPerpLattice d,
            g • w0 ∈ fourthIdealImage d ∧ (w0 ≠ 0 → g • w0 ≠ 0))) ∧
      (∀ w ∈ fourthIdealImage d, w ≠ 0 →
        ∀ j k l : Fin 3, j ≠ k → j ≠ l → k ≠ l →
          (d.nF j) ^ 2 * (d.y1 : ℤ) ≤
            2 * (d.yF j : ℤ) * ((d.yF k : ℤ) * (w k) ^ 2 + (d.yF l : ℤ) * (w l) ^ 2)) := by
  have hy1_ne : d.y1 ≠ 0 := by have := d.hy1_gt; omega
  have hy1z_pos : (0 : ℤ) < (d.y1 : ℤ) := by have := d.hy1_gt; omega
  have h2y1q_ne : (2 * (d.y1 : ℚ)) ≠ 0 := by
    have : (0 : ℚ) < (d.y1 : ℚ) := Nat.cast_pos.mpr (by omega)
    positivity
  -- Step A: Minkowski-reduced basis parameters of d.a1
  obtain ⟨b1, c1', ω1, hdisc, hb1_pos, hb1_lt_y, hy_lt_c1', hω1, ha1_set⟩ :=
    datum_a1_minkowski_basis d
  have hy1_mem : (d.y1 : NumberField.RingOfIntegers (ImagQuadField p.D)) ∈ d.a1 := by
    change (d.y1 : NumberField.RingOfIntegers (ImagQuadField p.D)) ∈ (d.a1 : Set _)
    rw [ha1_set]
    exact ⟨1, 0, by simp⟩
  have hω1_mem : ω1 ∈ d.a1 := by
    change ω1 ∈ (d.a1 : Set _)
    rw [ha1_set]
    exact ⟨0, 1, by simp⟩
  -- Step B: Part (0) — integrality and ℤ-linear map φZ
  obtain ⟨hpart0_int, hpart0_range, φZ, hφZ_spec, hφZ_range⟩ := fourth_ideal_part0 d
  -- Step C: Part (1) — v', z', closure, cross product, and inclusion in n^⊥
  let v' : Fin 3 → ℤ := ![d.v2, d.v3, d.v4]
  let z' : Fin 3 → ℤ := φZ ⟨ω1, hω1_mem⟩
  have hv'_map : fourthIdealMap d (d.y1 : ImagQuadField p.D) = intCastVec3 v' := by
    ext i
    fin_cases i
    · change fourthIdealMap d (d.y1 : ImagQuadField p.D) 0 = (d.v2 : ℚ)
      rw [fourthIdealMap_apply_zero, mul_comm, imagQuad_mul_div_cancel_left hy1_ne, d.hbeta2_eq]
      simp only [ImagQuadField.normIm, ImagQuadField.mkHalf]
      ring
    · change fourthIdealMap d (d.y1 : ImagQuadField p.D) 1 = (d.v3 : ℚ)
      rw [fourthIdealMap_apply_one, mul_comm, imagQuad_mul_div_cancel_left hy1_ne, d.hbeta3_eq]
      simp only [ImagQuadField.normIm, ImagQuadField.mkHalf]
      ring
    · change fourthIdealMap d (d.y1 : ImagQuadField p.D) 2 = (d.v4 : ℚ)
      rw [fourthIdealMap_apply_two, mul_comm, imagQuad_mul_div_cancel_left hy1_ne, d.hbeta4_eq]
      simp only [ImagQuadField.normIm, ImagQuadField.mkHalf]
      ring
  have hz'_map : fourthIdealMap d (ω1 : ImagQuadField p.D) = intCastVec3 z' :=
    (hφZ_spec ⟨ω1, hω1_mem⟩).symm
  have hz0 : 2 * (d.y1 : ℤ) * z' 0 = b1 * d.v2 + d.u2 := by
    have hq : (z' 0 : ℚ) = ((d.v2 : ℚ) * (b1 : ℚ) + (d.u2 : ℚ) * 1) / (2 * (d.y1 : ℚ)) := by
      calc (z' 0 : ℚ) = intCastVec3 z' 0 := rfl
        _ = fourthIdealMap d (ω1 : ImagQuadField p.D) 0 := (congrFun hz'_map 0).symm
        _ = ((d.v2 : ℚ) * (b1 : ℚ) + (d.u2 : ℚ) * 1) / (2 * (d.y1 : ℚ)) := by
            rw [fourthIdealMap_apply_zero, d.hbeta2_eq, hω1,
              normIm_mkHalf_mul_div_nat _ _ _ _ hy1_ne]
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hq, mul_div_cancel₀ _ h2y1q_ne]
    ring
  have hz1 : 2 * (d.y1 : ℤ) * z' 1 = b1 * d.v3 + d.u3 := by
    have hq : (z' 1 : ℚ) = ((d.v3 : ℚ) * (b1 : ℚ) + (d.u3 : ℚ) * 1) / (2 * (d.y1 : ℚ)) := by
      calc (z' 1 : ℚ) = intCastVec3 z' 1 := rfl
        _ = fourthIdealMap d (ω1 : ImagQuadField p.D) 1 := (congrFun hz'_map 1).symm
        _ = ((d.v3 : ℚ) * (b1 : ℚ) + (d.u3 : ℚ) * 1) / (2 * (d.y1 : ℚ)) := by
            rw [fourthIdealMap_apply_one, d.hbeta3_eq, hω1,
              normIm_mkHalf_mul_div_nat _ _ _ _ hy1_ne]
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hq, mul_div_cancel₀ _ h2y1q_ne]
    ring
  have hz2 : 2 * (d.y1 : ℤ) * z' 2 = b1 * d.v4 + d.u4 := by
    have hq : (z' 2 : ℚ) = ((d.v4 : ℚ) * (b1 : ℚ) + (d.u4 : ℚ) * 1) / (2 * (d.y1 : ℚ)) := by
      calc (z' 2 : ℚ) = intCastVec3 z' 2 := rfl
        _ = fourthIdealMap d (ω1 : ImagQuadField p.D) 2 := (congrFun hz'_map 2).symm
        _ = ((d.v4 : ℚ) * (b1 : ℚ) + (d.u4 : ℚ) * 1) / (2 * (d.y1 : ℚ)) := by
            rw [fourthIdealMap_apply_two, d.hbeta4_eq, hω1,
              normIm_mkHalf_mul_div_nat _ _ _ _ hy1_ne]
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hq, mul_div_cancel₀ _ h2y1q_ne]
    ring
  have hmap_lincomb : ∀ p0 q0 : ℤ,
      fourthIdealMap d
        (((p0 : NumberField.RingOfIntegers (ImagQuadField p.D)) *
            (d.y1 : NumberField.RingOfIntegers (ImagQuadField p.D)) +
          (q0 : NumberField.RingOfIntegers (ImagQuadField p.D)) * ω1 :
            NumberField.RingOfIntegers (ImagQuadField p.D)) : ImagQuadField p.D) =
        intCastVec3 (p0 • v' + q0 • z') := by
    intro p0 q0
    have hcoe :
        (((p0 : NumberField.RingOfIntegers (ImagQuadField p.D)) *
            (d.y1 : NumberField.RingOfIntegers (ImagQuadField p.D)) +
          (q0 : NumberField.RingOfIntegers (ImagQuadField p.D)) * ω1 :
            NumberField.RingOfIntegers (ImagQuadField p.D)) : ImagQuadField p.D) =
          p0 • (d.y1 : ImagQuadField p.D) + q0 • (ω1 : ImagQuadField p.D) := by
      rw [ringOfIntegers_coe_lincomb, zsmul_eq_mul, zsmul_eq_mul]
    have hsmul : ∀ (r : ℤ) (z : ImagQuadField p.D),
        fourthIdealMap d (r • z) = r • fourthIdealMap d z :=
      fun r z => map_zsmul (fourthIdealMap d).toAddMonoidHom r z
    rw [hcoe, map_add, hsmul, hsmul, hv'_map, hz'_map, map_add, map_zsmul, map_zsmul]
  have hclosure : AddSubgroup.closure ({v', z'} : Set (Fin 3 → ℤ)) = fourthIdealImage d := by
    apply le_antisymm
    · rw [AddSubgroup.closure_le]
      rintro w (rfl | rfl)
      · rw [SetLike.mem_coe, mem_fourthIdealImage_iff]
        refine ⟨(d.y1 : NumberField.RingOfIntegers (ImagQuadField p.D)), hy1_mem, ?_⟩
        rw [ringOfIntegers_coe_natCast]
        exact hv'_map
      · rw [SetLike.mem_coe, mem_fourthIdealImage_iff]
        exact ⟨ω1, hω1_mem, hz'_map⟩
    · intro w hw
      rw [mem_fourthIdealImage_iff] at hw
      rcases hw with ⟨ξ, hξ, hwξ⟩
      have hξ' : ξ ∈ (d.a1 : Set _) := hξ
      rw [ha1_set] at hξ'
      rcases hξ' with ⟨p0, q0, rfl⟩
      rw [hmap_lincomb p0 q0] at hwξ
      have hw_eq : w = p0 • v' + q0 • z' := (intCastVec3_injective hwξ).symm
      rw [mem_addSubgroup_closure_pair]
      exact ⟨p0, q0, hw_eq⟩
  have hsyz := datum_syzygy_and_norms d
  obtain ⟨_, hnorm_u2, hnorm_u3, hnorm_u4⟩ := hsyz.2.1.1
  obtain ⟨hn2, hn3, hn4⟩ := hsyz.2.2.1.2.2
  have hcn0 : d.v3 * z' 2 - d.v4 * z' 1 = -d.n2 := by
    apply mul_left_cancel₀ (show (2 * (d.y1 : ℤ)) ≠ 0 by omega)
    linear_combination d.v3 * hz2 - d.v4 * hz1 + hn2
  have hcn1 : d.v4 * z' 0 - d.v2 * z' 2 = -d.n3 := by
    apply mul_left_cancel₀ (show (2 * (d.y1 : ℤ)) ≠ 0 by omega)
    linear_combination d.v4 * hz0 - d.v2 * hz2 + hn3
  have hcn2 : d.v2 * z' 1 - d.v3 * z' 0 = -d.n4 := by
    apply mul_left_cancel₀ (show (2 * (d.y1 : ℤ)) ≠ 0 by omega)
    linear_combination d.v2 * hz1 - d.v3 * hz0 + hn4
  have hcross : crossProduct v' z' = -d.nF := by
    ext i
    fin_cases i
    · have h0 : crossProduct v' z' 0 = d.v3 * z' 2 - d.v4 * z' 1 := by simp [crossProduct, v']
      change crossProduct v' z' 0 = -d.n2
      rw [h0]; exact hcn0
    · have h1 : crossProduct v' z' 1 = d.v4 * z' 0 - d.v2 * z' 2 := by simp [crossProduct, v']
      change crossProduct v' z' 1 = -d.n3
      rw [h1]; exact hcn1
    · have h2 : crossProduct v' z' 2 = d.v2 * z' 1 - d.v3 * z' 0 := by simp [crossProduct, v']
      change crossProduct v' z' 2 = -d.n4
      rw [h2]; exact hcn2
  have hle_perp : fourthIdealImage d ≤ nPerpLattice d := by
    rw [← hclosure, AddSubgroup.closure_le]
    rintro w (rfl | rfl)
    · change d.v2 * d.n2 + d.v3 * d.n3 + d.v4 * d.n4 = 0
      linear_combination d.v2 * hcn0 + d.v3 * hcn1 + d.v4 * hcn2
    · change z' 0 * d.n2 + z' 1 * d.n3 + z' 2 * d.n4 = 0
      linear_combination z' 0 * hcn0 + z' 1 * hcn1 + z' 2 * hcn2
  -- Step D: Part (2) — when d.nF ≠ 0
  have hpart2 :
      d.nF ≠ 0 →
        (let g : ℕ := Finset.gcd Finset.univ (fun i : Fin 3 => (d.nF i).natAbs)
        1 ≤ g ∧
          Set.InjOn
            (fun ξ : NumberField.RingOfIntegers (ImagQuadField p.D) =>
              fourthIdealMap d (ξ : ImagQuadField p.D))
            (d.a1 : Set (NumberField.RingOfIntegers (ImagQuadField p.D))) ∧
          (fourthIdealImage d).relIndex (nPerpLattice d) = g ∧
          ∀ w0 ∈ nPerpLattice d,
            g • w0 ∈ fourthIdealImage d ∧ (w0 ≠ 0 → g • w0 ≠ 0)) := by
    intro hnF_ne
    obtain ⟨hg_pos, hlin_indep, hrelIdx, hgw0⟩ :=
      relIndex_and_torsion hclosure (fun _ => mem_nPerpLattice_iff) hle_perp hcross hnF_ne
    refine ⟨hg_pos, ?_, hrelIdx, hgw0⟩
    intro ξ₁ hξ₁ ξ₂ hξ₂ hEq
    dsimp only at hEq
    rw [ha1_set] at hξ₁ hξ₂
    rcases hξ₁ with ⟨p1, q1, rfl⟩
    rcases hξ₂ with ⟨p2, q2, rfl⟩
    rw [hmap_lincomb p1 q1, hmap_lincomb p2 q2] at hEq
    obtain ⟨hp, hq⟩ := hlin_indep p1 q1 p2 q2 (intCastVec3_injective hEq)
    rw [hp, hq]
  -- Step E: Part (3) — norm inequality
  have hpart3 :
      ∀ w ∈ fourthIdealImage d, w ≠ 0 →
        ∀ j k l : Fin 3, j ≠ k → j ≠ l → k ≠ l →
          (d.nF j) ^ 2 * (d.y1 : ℤ) ≤
            2 * (d.yF j : ℤ) * ((d.yF k : ℤ) * (w k) ^ 2 + (d.yF l : ℤ) * (w l) ^ 2) := by
    intro w hw hw_ne j k l hjk hjl hkl
    rw [mem_fourthIdealImage_iff] at hw
    rcases hw with ⟨ξ, hξ, hwξ⟩
    have hξ_ne : ξ ≠ 0 := by
      intro h0
      subst h0
      apply hw_ne
      ext i
      have hi := congrFun hwξ i
      simp only [map_zero, Pi.zero_apply] at hi
      exact Int.cast_eq_zero.mp hi.symm
    have hξ' : ξ ∈ (d.a1 : Set _) := hξ
    rw [ha1_set] at hξ'
    rcases hξ' with ⟨p0, q0, rfl⟩
    have hpq_ne : p0 ≠ 0 ∨ q0 ≠ 0 := by
      by_cases hp0 : p0 = 0
      · right; intro hq0; apply hξ_ne; rw [hp0, hq0]; simp
      · exact Or.inl hp0
    set X : ℤ := 2 * (d.y1 : ℤ) * p0 + b1 * q0
    set Y : ℤ := q0
    have hξ_mk :
        (((p0 : NumberField.RingOfIntegers (ImagQuadField p.D)) *
            (d.y1 : NumberField.RingOfIntegers (ImagQuadField p.D)) +
          (q0 : NumberField.RingOfIntegers (ImagQuadField p.D)) * ω1 :
            NumberField.RingOfIntegers (ImagQuadField p.D)) : ImagQuadField p.D) =
          ImagQuadField.mkHalf p.D (X : ℚ) (Y : ℚ) := by
      rw [ringOfIntegers_coe_lincomb, hω1,
        imagQuad_intCast p0, imagQuad_intCast q0, imagQuad_natCast d.y1]
      ext <;> simp [X, Y, ImagQuadField.mkHalf] <;> ring
    have hXY_eq : X ^ 2 + (p.D : ℤ) * Y ^ 2 =
        4 * (d.y1 : ℤ) * ((d.y1 : ℤ) * p0 ^ 2 + b1 * p0 * q0 + c1' * q0 ^ 2) := by
      linear_combination q0 ^ 2 * hdisc
    have hy1_new_ge := reduced_form_ge_y1 hy1z_pos hb1_lt_y hy_lt_c1' hpq_ne
    have hXY : 4 * (d.y1 : ℤ) ^ 2 ≤ X ^ 2 + (p.D : ℤ) * Y ^ 2 := by
      rw [hXY_eq, show 4 * (d.y1 : ℤ) ^ 2 = 4 * (d.y1 : ℤ) * (d.y1 : ℤ) by ring]
      exact mul_le_mul_of_nonneg_left hy1_new_ge (by omega)
    have hlin0 : d.v2 * X + d.u2 * Y = 2 * (d.y1 : ℤ) * w 0 := by
      have hq := congrFun hwξ 0
      rw [hξ_mk, fourthIdealMap_apply_zero, d.hbeta2_eq,
        normIm_mkHalf_mul_div_nat _ _ _ _ hy1_ne] at hq
      apply Int.cast_injective (α := ℚ)
      push_cast; rw [← hq, mul_div_cancel₀ _ h2y1q_ne]
    have hlin1 : d.v3 * X + d.u3 * Y = 2 * (d.y1 : ℤ) * w 1 := by
      have hq := congrFun hwξ 1
      rw [hξ_mk, fourthIdealMap_apply_one, d.hbeta3_eq,
        normIm_mkHalf_mul_div_nat _ _ _ _ hy1_ne] at hq
      apply Int.cast_injective (α := ℚ)
      push_cast; rw [← hq, mul_div_cancel₀ _ h2y1q_ne]
    have hlin2 : d.v4 * X + d.u4 * Y = 2 * (d.y1 : ℤ) * w 2 := by
      have hq := congrFun hwξ 2
      rw [hξ_mk, fourthIdealMap_apply_two, d.hbeta4_eq,
        normIm_mkHalf_mul_div_nat _ _ _ _ hy1_ne] at hq
      apply Int.cast_injective (α := ℚ)
      push_cast; rw [← hq, mul_div_cancel₀ _ h2y1q_ne]
    exact norm_ineq_all_perms (yF := fun i : Fin 3 => (d.yF i : ℤ))
      hy1z_pos (Nat.cast_nonneg p.D) hXY hlin0 hlin1 hlin2 hn2 hn3 hn4
      hnorm_u2 hnorm_u3 hnorm_u4 j k l hjk hjl hkl
  exact ⟨b1, c1', ω1, hdisc, hb1_pos, hb1_lt_y, hy_lt_c1', hω1, ha1_set,
    ⟨hpart0_int, hpart0_range, φZ, hφZ_spec, hφZ_range⟩,
    ⟨hle_perp, z', hz0, hz1, hz2, hv'_map, hz'_map, hclosure, hcross⟩,
    hpart2, hpart3⟩

end Cl3SecondMoment
end
