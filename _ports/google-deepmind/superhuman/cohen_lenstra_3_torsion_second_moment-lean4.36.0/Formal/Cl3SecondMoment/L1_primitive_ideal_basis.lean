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
import Formal.Cl3SecondMoment.L1_ring_of_integers

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma natCast_imagQuad {D : ℕ} (n : ℕ) :
    (n : ImagQuadField D) = ⟨(n : ℚ), 0⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ, ih]
    ext <;> simp <;> rfl

private lemma intCast_imagQuad {D : ℕ} (n : ℤ) :
    (n : ImagQuadField D) = ⟨(n : ℚ), 0⟩ := by
  cases n with
  | ofNat k =>
    change ((k : ℕ) : ImagQuadField D) = ⟨((k : ℕ) : ℚ), 0⟩
    exact natCast_imagQuad k
  | negSucc k =>
    have h : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := by omega
    rw [h, Int.cast_neg, Int.cast_neg, Int.cast_natCast, Int.cast_natCast,
      natCast_imagQuad (k + 1)]
    ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

private lemma val_add_ringInt {D : ℕ} [Fact (IsNegFundDisc D)]
    (x y : NumberField.RingOfIntegers (ImagQuadField D)) :
    (x + y).1 = x.1 + y.1 := rfl

private lemma val_sub_ringInt {D : ℕ} [Fact (IsNegFundDisc D)]
    (x y : NumberField.RingOfIntegers (ImagQuadField D)) :
    (x - y).1 = x.1 - y.1 := rfl

private lemma val_mul_ringInt {D : ℕ} [Fact (IsNegFundDisc D)]
    (x y : NumberField.RingOfIntegers (ImagQuadField D)) :
    (x * y).1 = x.1 * y.1 := rfl

private lemma val_natCast_ringInt {D : ℕ} [Fact (IsNegFundDisc D)] (n : ℕ) :
    ((n : NumberField.RingOfIntegers (ImagQuadField D))).1 = (n : ImagQuadField D) :=
  map_natCast (integralClosure ℤ (ImagQuadField D)).val n

private lemma val_intCast_ringInt {D : ℕ} [Fact (IsNegFundDisc D)] (n : ℤ) :
    ((n : NumberField.RingOfIntegers (ImagQuadField D))).1 = (n : ImagQuadField D) :=
  map_intCast (integralClosure ℤ (ImagQuadField D)).val n

private lemma int_mul_ediv_add_emod (a b : ℤ) : b * (a / b) + a % b = a :=
  Int.mul_ediv_add_emod a b

private lemma four_dvd_sq_add_self {D : ℕ} (hD : IsNegFundDisc D) :
    (4 : ℤ) ∣ (D : ℤ) ^ 2 + (D : ℤ) := by
  rcases hD.2 with ⟨_, h3⟩ | ⟨⟨k, hk⟩, _⟩
  · have hD' : (D : ℤ) = 4 * ((D / 4 : ℕ) : ℤ) + 3 := by omega
    refine ⟨4 * ((D / 4 : ℕ) : ℤ) ^ 2 + 7 * ((D / 4 : ℕ) : ℤ) + 3, ?_⟩
    rw [hD']
    ring
  · refine ⟨4 * (k : ℤ) ^ 2 + (k : ℤ), ?_⟩
    have hD' : (D : ℤ) = 4 * (k : ℤ) := by exact_mod_cast hk
    rw [hD']
    ring

private def omega0 (D : ℕ) [Fact (IsNegFundDisc D)] :
    NumberField.RingOfIntegers (ImagQuadField D) :=
  ⟨ImagQuadField.mkHalf D (D : ℚ) 1,
    ((mem_ringOfIntegers_iff (Fact.out : IsNegFundDisc D)).1 (D : ℚ) 1).2
      ⟨(D : ℤ), 1, by simp, by simp, by simp⟩⟩

private def coordMap (D : ℕ) [Fact (IsNegFundDisc D)] :
    (ℤ × ℤ) →ₗ[ℤ] NumberField.RingOfIntegers (ImagQuadField D) where
  toFun p :=
    (p.1 : NumberField.RingOfIntegers (ImagQuadField D)) +
      (p.2 : NumberField.RingOfIntegers (ImagQuadField D)) * omega0 D
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
    ring
  map_smul' c p := by
    change ((c * p.1 : ℤ) : NumberField.RingOfIntegers (ImagQuadField D)) +
        ((c * p.2 : ℤ) : NumberField.RingOfIntegers (ImagQuadField D)) * omega0 D =
      c • ((p.1 : NumberField.RingOfIntegers (ImagQuadField D)) +
        (p.2 : NumberField.RingOfIntegers (ImagQuadField D)) * omega0 D)
    rw [zsmul_eq_mul]
    push_cast
    ring

private lemma coordMap_val (D : ℕ) [Fact (IsNegFundDisc D)] (p : ℤ × ℤ) :
    (coordMap D p).1 =
      ImagQuadField.mkHalf D (2 * (p.1 : ℚ) + (D : ℚ) * (p.2 : ℚ)) (p.2 : ℚ) := by
  change ((p.1 : NumberField.RingOfIntegers (ImagQuadField D)) +
      (p.2 : NumberField.RingOfIntegers (ImagQuadField D)) * omega0 D).1 = _
  rw [val_add_ringInt, val_mul_ringInt, val_intCast_ringInt, val_intCast_ringInt,
    intCast_imagQuad, intCast_imagQuad]
  ext <;> simp [omega0, ImagQuadField.mkHalf] <;> ring

private lemma coordMap_injective (D : ℕ) [Fact (IsNegFundDisc D)] :
    Function.Injective (coordMap D) := by
  intro p q h
  have hv := congrArg Subtype.val h
  rw [coordMap_val, coordMap_val] at hv
  have him : (p.2 : ℚ) / 2 = (q.2 : ℚ) / 2 := congrArg QuadraticAlgebra.im hv
  have hp2 : p.2 = q.2 := by
    have : (p.2 : ℚ) = (q.2 : ℚ) := by linarith
    exact Int.cast_injective this
  have hre : (2 * (p.1 : ℚ) + (D : ℚ) * (p.2 : ℚ)) / 2 =
      (2 * (q.1 : ℚ) + (D : ℚ) * (q.2 : ℚ)) / 2 := congrArg QuadraticAlgebra.re hv
  have hp1 : p.1 = q.1 := by
    rw [hp2] at hre
    have : (p.1 : ℚ) = (q.1 : ℚ) := by linarith
    exact Int.cast_injective this
  exact Prod.ext hp1 hp2

private lemma coordMap_surjective (D : ℕ) [Fact (IsNegFundDisc D)] :
    Function.Surjective (coordMap D) := by
  intro z
  have hz_eq : z.1 = ImagQuadField.mkHalf D (2 * z.1.re) (2 * z.1.im) := by
    ext <;> simp [ImagQuadField.mkHalf]
  have hz_mem : ImagQuadField.mkHalf D (2 * z.1.re) (2 * z.1.im) ∈
      integralClosure ℤ (ImagQuadField D) := by
    rw [← hz_eq]
    exact z.2
  obtain ⟨u, v, hu, hv, hmod⟩ :=
    ((mem_ringOfIntegers_iff (Fact.out : IsNegFundDisc D)).1 _ _).1 hz_mem
  have hdvd : (2 : ℤ) ∣ u - (D : ℤ) * v := Int.modEq_iff_dvd.mp hmod.symm
  obtain ⟨m, hm⟩ := hdvd
  refine ⟨(m, v), Subtype.ext ?_⟩
  rw [coordMap_val]
  have hmQ : (u : ℚ) - (D : ℚ) * (v : ℚ) = 2 * (m : ℚ) := by exact_mod_cast hm
  ext
  · simp only [ImagQuadField.mkHalf]
    linarith
  · simp only [ImagQuadField.mkHalf]
    linarith

private def coordEquiv (D : ℕ) [Fact (IsNegFundDisc D)] :
    (ℤ × ℤ) ≃ₗ[ℤ] NumberField.RingOfIntegers (ImagQuadField D) :=
  LinearEquiv.ofBijective (coordMap D) ⟨coordMap_injective D, coordMap_surjective D⟩

private lemma coordEquiv_val (D : ℕ) [Fact (IsNegFundDisc D)] (p : ℤ × ℤ) :
    (coordEquiv D p).1 =
      ImagQuadField.mkHalf D (2 * (p.1 : ℚ) + (D : ℚ) * (p.2 : ℚ)) (p.2 : ℚ) :=
  coordMap_val D p

private lemma coordEquiv_nat_zero (D : ℕ) [Fact (IsNegFundDisc D)] (n : ℕ) :
    coordEquiv D ((n : ℤ), 0) = (n : NumberField.RingOfIntegers (ImagQuadField D)) := by
  change ((n : ℤ) : NumberField.RingOfIntegers (ImagQuadField D)) +
    ((0 : ℤ) : NumberField.RingOfIntegers (ImagQuadField D)) * omega0 D = _
  simp

private lemma coordEquiv_int_zero (D : ℕ) [Fact (IsNegFundDisc D)] (n : ℤ) :
    coordEquiv D (n, 0) = (n : NumberField.RingOfIntegers (ImagQuadField D)) := by
  change (n : NumberField.RingOfIntegers (ImagQuadField D)) +
    ((0 : ℤ) : NumberField.RingOfIntegers (ImagQuadField D)) * omega0 D = _
  simp

private lemma conjAut_omega0_mul_coordEquiv (D : ℕ) [Fact (IsNegFundDisc D)] (a₀ d : ℤ) :
    conjAut D (omega0 D) * coordEquiv D (a₀, d) =
      coordEquiv D (a₀ * (D : ℤ) + d * (((D : ℤ) ^ 2 + (D : ℤ)) / 4), -a₀) := by
  have h4 := four_dvd_sq_add_self (Fact.out : IsNegFundDisc D)
  set c₀ : ℤ := ((D : ℤ) ^ 2 + (D : ℤ)) / 4
  have hc₀ : 4 * c₀ = (D : ℤ) ^ 2 + (D : ℤ) := Int.mul_ediv_cancel' h4
  have hc₀Q : (4 : ℚ) * (c₀ : ℚ) = (D : ℚ) ^ 2 + (D : ℚ) := by exact_mod_cast hc₀
  apply Subtype.ext
  change ImagQuadField.conj (omega0 D).1 * (coordEquiv D (a₀, d)).1 =
    (coordEquiv D (a₀ * (D : ℤ) + d * c₀, -a₀)).1
  rw [coordEquiv_val, coordEquiv_val]
  ext
  · simp [omega0, ImagQuadField.conj, ImagQuadField.mkHalf]
    linear_combination -(d : ℚ) * hc₀Q / 4
  · simp [omega0, ImagQuadField.conj, ImagQuadField.mkHalf]
    ring

private lemma exists_pos_generator_int_submodule (H : Submodule ℤ ℤ)
    (hH : ∃ n : ℕ, 0 < n ∧ (n : ℤ) ∈ H) :
    ∃ d : ℕ, 0 < d ∧ ∀ x : ℤ, x ∈ H ↔ (d : ℤ) ∣ x := by
  classical
  let d : ℕ := Nat.find hH
  have hd : 0 < d ∧ (d : ℤ) ∈ H := Nat.find_spec hH
  refine ⟨d, hd.1, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    have hd_pos : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr hd.1
    set q : ℤ := x / (d : ℤ)
    set r : ℤ := x % (d : ℤ)
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg x hd_pos.ne'
    have hr_lt : r < (d : ℤ) := Int.emod_lt_of_pos x hd_pos
    have hqr : (d : ℤ) * q + r = x := int_mul_ediv_add_emod x (d : ℤ)
    have hr_mem : r ∈ H := by
      have : r = x - q • (d : ℤ) := by
        simp only [smul_eq_mul]
        linarith [mul_comm (d : ℤ) q]
      rw [this]
      exact H.sub_mem hx (H.smul_mem q hd.2)
    have hr0 : r.toNat = 0 := by
      by_contra hne
      have hpos : 0 < r.toNat := Nat.pos_of_ne_zero hne
      have hlt : r.toNat < d := by omega
      have hr_cast : (r.toNat : ℤ) = r := by omega
      exact Nat.find_min hH hlt ⟨hpos, hr_cast.symm ▸ hr_mem⟩
    have hr_zero : r = 0 := by omega
    exact ⟨q, by linarith⟩
  · rintro ⟨k, rfl⟩
    have : (d : ℤ) * k = k • (d : ℤ) := by simp [mul_comm]
    rw [this]
    exact H.smul_mem k hd.2

private lemma comap_coordEquiv_span_pair (D : ℕ) [Fact (IsNegFundDisc D)] (p₁ p₂ : ℤ × ℤ) :
    (Submodule.span ℤ {coordEquiv D p₁, coordEquiv D p₂}).comap (coordEquiv D).toLinearMap =
      Submodule.span ℤ {p₁, p₂} := by
  ext v
  simp only [Submodule.mem_comap, LinearEquiv.coe_coe, Submodule.mem_span_pair]
  constructor
  · rintro ⟨m, k, hmk⟩
    refine ⟨m, k, (coordEquiv D).injective ?_⟩
    simpa only [map_add, map_smul] using hmk
  · rintro ⟨m, k, rfl⟩
    exact ⟨m, k, by simp only [map_add, map_smul]⟩

private lemma idealNorm_eq_mul_of_comap_span (D : ℕ) [Fact (IsNegFundDisc D)]
    (I : Ideal (NumberField.RingOfIntegers (ImagQuadField D)))
    (c d : ℕ) (hc : 0 < c) (hd : 0 < d) (a₀ : ℤ)
    (hS : (Submodule.restrictScalars ℤ I).comap (coordEquiv D).toLinearMap =
      Submodule.span ℤ {((c : ℤ), (0 : ℤ)), (a₀, (d : ℤ))}) :
    idealNorm I = c * d := by
  have hcZ : (0 : ℤ) < (c : ℤ) := Nat.cast_pos.mpr hc
  have hdZ : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr hd
  let f : NumberField.RingOfIntegers (ImagQuadField D) → Fin c × Fin d := fun z =>
    let p := (coordEquiv D).symm z
    let q₂ := p.2 / (d : ℤ)
    let r₂ := p.2 % (d : ℤ)
    let r₁ := (p.1 - q₂ * a₀) % (c : ℤ)
    (⟨r₁.toNat, by
        have h1 : 0 ≤ r₁ := Int.emod_nonneg _ hcZ.ne'
        have h2 : r₁ < (c : ℤ) := Int.emod_lt_of_pos _ hcZ
        omega⟩,
     ⟨r₂.toNat, by
        have h1 : 0 ≤ r₂ := Int.emod_nonneg _ hdZ.ne'
        have h2 : r₂ < (d : ℤ) := Int.emod_lt_of_pos _ hdZ
        omega⟩)
  have hf : ∀ z₁ z₂ : NumberField.RingOfIntegers (ImagQuadField D),
      (QuotientAddGroup.leftRel I.toAddSubgroup) z₁ z₂ → f z₁ = f z₂ := by
    intro z₁ z₂ hrel
    rw [QuotientAddGroup.leftRel_apply] at hrel
    have hdiff_mem : z₂ - z₁ ∈ I := by
      have : -z₁ + z₂ = z₂ - z₁ := by abel
      rw [← this]
      exact hrel
    have hp_mem : (coordEquiv D).symm (z₂ - z₁) ∈
        Submodule.span ℤ {((c : ℤ), (0 : ℤ)), (a₀, (d : ℤ))} := by
      rw [← hS]
      change coordEquiv D ((coordEquiv D).symm (z₂ - z₁)) ∈ I
      simpa using hdiff_mem
    obtain ⟨m, k, hmk⟩ := Submodule.mem_span_pair.mp hp_mem
    have hfst : m * (c : ℤ) + k * a₀ =
        ((coordEquiv D).symm z₂).1 - ((coordEquiv D).symm z₁).1 := by
      have := congrArg Prod.fst hmk
      simpa [map_sub] using this
    have hsnd : k * (d : ℤ) =
        ((coordEquiv D).symm z₂).2 - ((coordEquiv D).symm z₁).2 := by
      have := congrArg Prod.snd hmk
      simpa [map_sub] using this
    have hx₂ : ((coordEquiv D).symm z₂).1 =
        ((coordEquiv D).symm z₁).1 + m * (c : ℤ) + k * a₀ := by linarith
    have hy₂ : ((coordEquiv D).symm z₂).2 =
        ((coordEquiv D).symm z₁).2 + k * (d : ℤ) := by linarith
    have hr₂_eq : ((coordEquiv D).symm z₂).2 % (d : ℤ) =
        ((coordEquiv D).symm z₁).2 % (d : ℤ) := by
      rw [hy₂, Int.add_mul_emod_self_right]
    have hq₂_eq : ((coordEquiv D).symm z₂).2 / (d : ℤ) =
        ((coordEquiv D).symm z₁).2 / (d : ℤ) + k := by
      rw [hy₂, Int.add_mul_ediv_right _ _ hdZ.ne']
    have hr₁_eq :
        (((coordEquiv D).symm z₂).1 - (((coordEquiv D).symm z₂).2 / (d : ℤ)) * a₀) % (c : ℤ) =
        (((coordEquiv D).symm z₁).1 - (((coordEquiv D).symm z₁).2 / (d : ℤ)) * a₀) % (c : ℤ) := by
      rw [hx₂, hq₂_eq]
      have hlin :
          ((coordEquiv D).symm z₁).1 + m * (c : ℤ) + k * a₀ -
            (((coordEquiv D).symm z₁).2 / (d : ℤ) + k) * a₀ =
          (((coordEquiv D).symm z₁).1 - (((coordEquiv D).symm z₁).2 / (d : ℤ)) * a₀) +
            m * (c : ℤ) := by ring
      rw [hlin, Int.add_mul_emod_self_right]
    dsimp only [f]
    ext
    · simp only [hr₁_eq]
    · simp only [hr₂_eq]
  let e : (NumberField.RingOfIntegers (ImagQuadField D) ⧸ I.toAddSubgroup) ≃ Fin c × Fin d := {
    toFun := Quotient.lift f hf
    invFun := fun p => Quotient.mk _ (coordEquiv D ((p.1.1 : ℤ), (p.2.1 : ℤ)))
    left_inv := by
      intro q
      refine Quotient.inductionOn q fun z => ?_
      change Quotient.mk _ (coordEquiv D (((f z).1.1 : ℤ), ((f z).2.1 : ℤ))) = Quotient.mk _ z
      apply Quotient.sound
      change QuotientAddGroup.leftRel I.toAddSubgroup _ _
      rw [QuotientAddGroup.leftRel_apply]
      set p := (coordEquiv D).symm z
      set q₂ := p.2 / (d : ℤ)
      set r₂ := p.2 % (d : ℤ)
      set q₁ := (p.1 - q₂ * a₀) / (c : ℤ)
      set r₁ := (p.1 - q₂ * a₀) % (c : ℤ)
      have hr₁_nonneg : 0 ≤ r₁ := Int.emod_nonneg _ hcZ.ne'
      have hr₂_nonneg : 0 ≤ r₂ := Int.emod_nonneg _ hdZ.ne'
      have hf1 : ((f z).1.1 : ℤ) = r₁ := by
        change (r₁.toNat : ℤ) = r₁
        omega
      have hf2 : ((f z).2.1 : ℤ) = r₂ := by
        change (r₂.toNat : ℤ) = r₂
        omega
      rw [hf1, hf2]
      have hqr₂ : (d : ℤ) * q₂ + r₂ = p.2 := int_mul_ediv_add_emod p.2 (d : ℤ)
      have hqr₁ : (c : ℤ) * q₁ + r₁ = p.1 - q₂ * a₀ :=
        int_mul_ediv_add_emod (p.1 - q₂ * a₀) (c : ℤ)
      have hvec : (p.1 - r₁, p.2 - r₂) ∈
          Submodule.span ℤ {((c : ℤ), (0 : ℤ)), (a₀, (d : ℤ))} := by
        rw [Submodule.mem_span_pair]
        refine ⟨q₁, q₂, Prod.ext ?_ ?_⟩
        · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
          linarith [mul_comm (c : ℤ) q₁]
        · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
          linarith [mul_comm (d : ℤ) q₂]
      rw [← hS] at hvec
      have hmem : coordEquiv D (p.1 - r₁, p.2 - r₂) ∈ I := hvec
      have heq : -(coordEquiv D (r₁, r₂)) + z = coordEquiv D (p.1 - r₁, p.2 - r₂) := by
        have hz_eq : z = coordEquiv D p := ((coordEquiv D).apply_symm_apply z).symm
        conv_lhs => rw [hz_eq]
        rw [← map_neg, ← map_add]
        congr 1
        ext <;> simp [sub_eq_add_neg, add_comm]
      rw [heq]
      exact hmem
    right_inv := by
      rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      change f (coordEquiv D ((i : ℤ), (j : ℤ))) = (⟨i, hi⟩, ⟨j, hj⟩)
      apply Prod.ext <;> apply Fin.ext <;> dsimp only [f]
      · rw [LinearEquiv.symm_apply_apply]
        have hj_div : (j : ℤ) / (d : ℤ) = 0 :=
          Int.ediv_eq_zero_of_lt (Nat.cast_nonneg j) (Nat.cast_lt.mpr hj)
        have hi_mod : (i : ℤ) % (c : ℤ) = (i : ℤ) :=
          Int.emod_eq_of_lt (Nat.cast_nonneg i) (Nat.cast_lt.mpr hi)
        simp [hj_div, hi_mod]
      · rw [LinearEquiv.symm_apply_apply]
        have hj_mod : (j : ℤ) % (d : ℤ) = (j : ℤ) :=
          Int.emod_eq_of_lt (Nat.cast_nonneg j) (Nat.cast_lt.mpr hj)
        simp [hj_mod]
  }
  have hnorm : idealNorm I =
      Nat.card (NumberField.RingOfIntegers (ImagQuadField D) ⧸ I.toAddSubgroup) := by
    rw [idealNorm, Ideal.absNorm_apply, Submodule.cardQuot, AddSubgroup.index_eq_card]
  rw [hnorm, Nat.card_congr e]
  simp

theorem primitive_ideal_zbasis (D : ℕ) [Fact (IsNegFundDisc D)] :
    (∀ a : Ideal (NumberField.RingOfIntegers (ImagQuadField D)),
      IsPrimitiveIdeal a →
      1 ≤ idealNorm a ∧
      ∃! b : ℤ,
        -(idealNorm a : ℤ) < b ∧
        b ≤ (idealNorm a : ℤ) ∧
        b ≡ (D : ℤ) [ZMOD 2] ∧
        4 * (idealNorm a : ℤ) ∣ (b ^ 2 + (D : ℤ)) ∧
        ∃ ω : NumberField.RingOfIntegers (ImagQuadField D),
          ω.1 = ImagQuadField.mkHalf D (b : ℚ) 1 ∧
          Submodule.restrictScalars ℤ a =
            Submodule.span ℤ
              {(idealNorm a : NumberField.RingOfIntegers (ImagQuadField D)), ω}) ∧
    (∀ (y : ℕ) (b : ℤ),
      1 ≤ y →
      b ≡ (D : ℤ) [ZMOD 2] →
      4 * (y : ℤ) ∣ (b ^ 2 + (D : ℤ)) →
      ∃ a : Ideal (NumberField.RingOfIntegers (ImagQuadField D)),
        IsPrimitiveIdeal a ∧
        idealNorm a = y ∧
        ∃ ω : NumberField.RingOfIntegers (ImagQuadField D),
          ω.1 = ImagQuadField.mkHalf D (b : ℚ) 1 ∧
          Submodule.restrictScalars ℤ a =
            Submodule.span ℤ
              {(y : NumberField.RingOfIntegers (ImagQuadField D)), ω}) := by
  constructor
  · intro a ha
    have hD : IsNegFundDisc D := Fact.out
    -- Step 1: Pick a nonzero element z ∈ a, and form its positive integer norm n = z * z̄ ∈ a.
    have ⟨z, hz_mem, hz_ne⟩ : ∃ z ∈ a, z ≠ 0 := by
      by_contra h
      apply ha.1
      ext x
      simp only [Submodule.mem_bot]
      exact ⟨fun hx => by_contra fun hne => h ⟨x, hx, hne⟩, fun hx => hx ▸ a.zero_mem⟩
    have hz_eq : z.1 = ImagQuadField.mkHalf D (2 * z.1.re) (2 * z.1.im) := by
      ext <;> simp [ImagQuadField.mkHalf]
    have hz_props := (mem_ringOfIntegers_iff hD).2.1 z.1 (2 * z.1.re) (2 * z.1.im) hz_eq z.2
    obtain ⟨n0, hn0_eq⟩ := hz_props.2.2.2.2.1
    have hn0_pos : 0 < n0 := by
      by_contra h0
      have hn0_zero : n0 = 0 := by omega
      have hqn0 : ImagQuadField.quadNorm z.1 = 0 := by
        rw [hn0_eq, hn0_zero]
        simp
      have hz1_zero : z.1 = 0 := hz_props.2.2.2.2.2.1 hqn0
      exact hz_ne (Subtype.ext hz1_zero)
    have hn0_mem : (n0 : NumberField.RingOfIntegers (ImagQuadField D)) ∈ a := by
      have hmul : z * conjAut D z = (n0 : NumberField.RingOfIntegers (ImagQuadField D)) := by
        apply Subtype.ext
        rw [val_mul_ringInt, val_natCast_ringInt, natCast_imagQuad]
        change z.1 * ImagQuadField.conj z.1 = ⟨(n0 : ℚ), 0⟩
        rw [← hn0_eq]
        ext
        · simp [ImagQuadField.conj, ImagQuadField.quadNorm]
          ring
        · simp [ImagQuadField.conj]
          ring
      rw [← hmul]
      exact a.mul_mem_right (conjAut D z) hz_mem
    -- Step 2: Pull back `a` along `coordEquiv D` to a submodule `S` of `ℤ × ℤ`.
    set S : Submodule ℤ (ℤ × ℤ) :=
      (Submodule.restrictScalars ℤ a).comap (coordEquiv D).toLinearMap
    have hn0_re_mem : ((n0 : ℤ), (0 : ℤ)) ∈ S := by
      change coordEquiv D ((n0 : ℤ), 0) ∈ a
      rw [coordEquiv_nat_zero]
      exact hn0_mem
    have hn0_im_mem : ((0 : ℤ), (n0 : ℤ)) ∈ S := by
      change coordEquiv D (0, (n0 : ℤ)) ∈ a
      have heq : coordEquiv D (0, (n0 : ℤ)) =
          (n0 : NumberField.RingOfIntegers (ImagQuadField D)) * omega0 D := by
        change ((0 : ℤ) : NumberField.RingOfIntegers (ImagQuadField D)) +
          ((n0 : ℤ) : NumberField.RingOfIntegers (ImagQuadField D)) * omega0 D = _
        simp
      rw [heq]
      exact a.mul_mem_right (omega0 D) hn0_mem
    -- Step 3: Find positive generators `d` of `S.map snd` and `c` of `S.comap inl`.
    set H_im : Submodule ℤ ℤ := S.map (LinearMap.snd ℤ ℤ ℤ)
    set H_re : Submodule ℤ ℤ := S.comap (LinearMap.inl ℤ ℤ ℤ)
    obtain ⟨d, hd_pos, hd_iff⟩ := exists_pos_generator_int_submodule H_im
      ⟨n0, hn0_pos, ⟨((0 : ℤ), (n0 : ℤ)), hn0_im_mem, rfl⟩⟩
    obtain ⟨c, hc_pos, hc_iff⟩ := exists_pos_generator_int_submodule H_re
      ⟨n0, hn0_pos, hn0_re_mem⟩
    have hd_mem_im : (d : ℤ) ∈ H_im := (hd_iff (d : ℤ)).2 dvd_rfl
    obtain ⟨⟨a₀, d'⟩, ha₀_mem, hd'_eq⟩ := hd_mem_im
    dsimp only [LinearMap.snd_apply] at hd'_eq
    subst hd'_eq
    have hc_mem_re : ((c : ℤ), (0 : ℤ)) ∈ S := (hc_iff (c : ℤ)).2 dvd_rfl
    -- Step 4: Show S = span {(c, 0), (a₀, d)}.
    have hS_span : S = Submodule.span ℤ {((c : ℤ), (0 : ℤ)), (a₀, (d : ℤ))} := by
      apply le_antisymm
      · rintro ⟨x, y⟩ hxy
        have hy_dvd : (d : ℤ) ∣ y := (hd_iff y).1 ⟨(x, y), hxy, rfl⟩
        obtain ⟨k, rfl⟩ := hy_dvd
        have hsub : (x - k * a₀, (0 : ℤ)) ∈ S := by
          have : (x - k * a₀, (0 : ℤ)) = (x, (d : ℤ) * k) - k • (a₀, (d : ℤ)) :=
            Prod.ext (by simp) (by simp; ring)
          rw [this]
          exact S.sub_mem hxy (S.smul_mem k ha₀_mem)
        have hx_dvd : (c : ℤ) ∣ (x - k * a₀) := (hc_iff (x - k * a₀)).1 hsub
        obtain ⟨m, hm⟩ := hx_dvd
        rw [Submodule.mem_span_pair]
        refine ⟨m, k, Prod.ext ?_ ?_⟩
        · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
          linarith [mul_comm (c : ℤ) m]
        · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
          ring
      · rw [Submodule.span_le]
        rintro p (rfl | rfl)
        · exact hc_mem_re
        · exact ha₀_mem
    -- Step 5: Ideal closure gives `d ∣ c` and `d ∣ a₀`.
    have hd_dvd_c : (d : ℤ) ∣ (c : ℤ) := by
      have h0c : ((0 : ℤ), (c : ℤ)) ∈ S := by
        change coordEquiv D (0, (c : ℤ)) ∈ a
        have hc_in_a : (c : NumberField.RingOfIntegers (ImagQuadField D)) ∈ a := by
          rw [← coordEquiv_nat_zero]
          exact hc_mem_re
        have heq : coordEquiv D (0, (c : ℤ)) =
            (c : NumberField.RingOfIntegers (ImagQuadField D)) * omega0 D := by
          change ((0 : ℤ) : NumberField.RingOfIntegers (ImagQuadField D)) +
            ((c : ℤ) : NumberField.RingOfIntegers (ImagQuadField D)) * omega0 D = _
          simp
        rw [heq]
        exact a.mul_mem_right (omega0 D) hc_in_a
      exact (hd_iff (c : ℤ)).1 ⟨((0 : ℤ), (c : ℤ)), h0c, rfl⟩
    have hd_dvd_a₀ : (d : ℤ) ∣ a₀ := by
      have hconj_mem : conjAut D (omega0 D) * coordEquiv D (a₀, (d : ℤ)) ∈ a :=
        a.mul_mem_left (conjAut D (omega0 D)) ha₀_mem
      rw [conjAut_omega0_mul_coordEquiv] at hconj_mem
      have hneg_dvd : (d : ℤ) ∣ -a₀ :=
        (hd_iff (-a₀)).1 ⟨(a₀ * (D : ℤ) + (d : ℤ) * (((D : ℤ) ^ 2 + (D : ℤ)) / 4), -a₀),
          hconj_mem, rfl⟩
      exact dvd_neg.mp hneg_dvd
    -- Step 6: Primitivity forces `d = 1`.
    have hd_eq_one : d = 1 := by
      by_contra hne
      have hd_gt_one : 1 < d := by omega
      apply ha.2 d hd_gt_one
      intro x hx
      have hxS : (coordEquiv D).symm x ∈ S := by
        change coordEquiv D ((coordEquiv D).symm x) ∈ a
        simpa using hx
      rw [hS_span, Submodule.mem_span_pair] at hxS
      obtain ⟨m, k, hmk⟩ := hxS
      obtain ⟨c', hc'⟩ := hd_dvd_c
      obtain ⟨a₀', ha₀'⟩ := hd_dvd_a₀
      rw [Ideal.mem_span_singleton]
      refine ⟨coordEquiv D (m * c' + k * a₀', k), ?_⟩
      have hx_eq : x = coordEquiv D ((coordEquiv D).symm x) :=
        ((coordEquiv D).apply_symm_apply x).symm
      rw [hx_eq, ← hmk]
      have hpair : m • ((c : ℤ), (0 : ℤ)) + k • (a₀, (d : ℤ)) =
          (d : ℤ) • (m * c' + k * a₀', k) := by
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hc', ha₀']
          ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          ring
      rw [hpair, map_smul, zsmul_eq_mul, Int.cast_natCast]
    -- Step 7: Compute `idealNorm a = c`, so `1 ≤ idealNorm a`.
    have hnorm_a : idealNorm a = c := by
      have h := idealNorm_eq_mul_of_comap_span D a c d hc_pos hd_pos a₀ hS_span
      rw [hd_eq_one, mul_one] at h
      exact h
    refine ⟨by omega, ?_⟩
    -- Step 8: Normalize `b` into `(-c, c]` and prove existence & uniqueness.
    set b₀ : ℤ := 2 * a₀ + (D : ℤ)
    set q : ℤ := (b₀ + (c : ℤ) - 1) / (2 * (c : ℤ))
    set r : ℤ := (b₀ + (c : ℤ) - 1) % (2 * (c : ℤ))
    set b : ℤ := b₀ - (2 * (c : ℤ)) * q
    have h2c_pos : (0 : ℤ) < 2 * (c : ℤ) := by omega
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg _ h2c_pos.ne'
    have hr_lt : r < 2 * (c : ℤ) := Int.emod_lt_of_pos _ h2c_pos
    have hqr : (2 * (c : ℤ)) * q + r = b₀ + (c : ℤ) - 1 :=
      int_mul_ediv_add_emod (b₀ + (c : ℤ) - 1) (2 * (c : ℤ))
    have hb_gt : -(idealNorm a : ℤ) < b := by
      rw [hnorm_a]
      linarith
    have hb_le : b ≤ (idealNorm a : ℤ) := by
      rw [hnorm_a]
      linarith
    set a₁ : ℤ := a₀ - q * (c : ℤ)
    have hb_eq : b = 2 * a₁ + (D : ℤ) := by
      dsimp only [b, b₀, a₁]
      ring
    have hb_mod : b ≡ (D : ℤ) [ZMOD 2] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-a₁, ?_⟩
      linarith
    have hS_span1 : S = Submodule.span ℤ {((c : ℤ), (0 : ℤ)), (a₁, (1 : ℤ))} := by
      rw [hS_span, hd_eq_one]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro p (rfl | rfl)
        · exact Submodule.subset_span (by simp)
        · rw [SetLike.mem_coe, Submodule.mem_span_pair]
          refine ⟨q, 1, Prod.ext ?_ ?_⟩
          · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, one_mul, a₁]
            ring
          · simp
      · rw [Submodule.span_le]
        rintro p (rfl | rfl)
        · exact Submodule.subset_span (by simp)
        · rw [SetLike.mem_coe, Submodule.mem_span_pair]
          refine ⟨-q, 1, Prod.ext ?_ ?_⟩
          · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, one_mul, a₁]
            ring
          · simp
    let ω : NumberField.RingOfIntegers (ImagQuadField D) := coordEquiv D (a₁, 1)
    have hω_val : ω.1 = ImagQuadField.mkHalf D (b : ℚ) 1 := by
      change (coordEquiv D (a₁, 1)).1 = _
      rw [coordEquiv_val]
      have hbQ : (b : ℚ) = 2 * (a₁ : ℚ) + (D : ℚ) := by exact_mod_cast hb_eq
      ext <;> simp [ImagQuadField.mkHalf, hbQ]
    have ha_span : Submodule.restrictScalars ℤ a =
        Submodule.span ℤ {(idealNorm a : NumberField.RingOfIntegers (ImagQuadField D)), ω} := by
      rw [hnorm_a]
      ext x
      have h1 : x ∈ Submodule.restrictScalars ℤ a ↔ (coordEquiv D).symm x ∈ S := by
        change x ∈ a ↔ coordEquiv D ((coordEquiv D).symm x) ∈ a
        simp
      have h2 : x ∈ Submodule.span ℤ
          {(c : NumberField.RingOfIntegers (ImagQuadField D)), ω} ↔
          (coordEquiv D).symm x ∈ Submodule.span ℤ {((c : ℤ), (0 : ℤ)), (a₁, (1 : ℤ))} := by
        rw [← coordEquiv_nat_zero D c, ← comap_coordEquiv_span_pair D ((c : ℤ), 0) (a₁, 1),
          Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      rw [h1, h2, hS_span1]
    have h4y_dvd : 4 * (idealNorm a : ℤ) ∣ (b ^ 2 + (D : ℤ)) := by
      have h4_dvd_num : (4 : ℤ) ∣ b ^ 2 + (D : ℤ) := by
        obtain ⟨t, ht⟩ := four_dvd_sq_add_self hD
        refine ⟨a₁ ^ 2 + a₁ * (D : ℤ) + t, ?_⟩
        rw [hb_eq]
        linear_combination ht
      obtain ⟨N, hN⟩ := h4_dvd_num
      have hω_in_a : ω ∈ a := by
        have : ω ∈ Submodule.restrictScalars ℤ a := by
          rw [ha_span]
          exact Submodule.subset_span (by simp)
        exact this
      have hN_in_a : (N : NumberField.RingOfIntegers (ImagQuadField D)) ∈ a := by
        have heq : ω * conjAut D ω = (N : NumberField.RingOfIntegers (ImagQuadField D)) := by
          apply Subtype.ext
          rw [val_mul_ringInt, val_intCast_ringInt, intCast_imagQuad]
          change ω.1 * ImagQuadField.conj ω.1 = ⟨(N : ℚ), 0⟩
          rw [hω_val]
          have hNQ : (b : ℚ) ^ 2 + (D : ℚ) = 4 * (N : ℚ) := by exact_mod_cast hN
          ext
          · simp [ImagQuadField.conj, ImagQuadField.mkHalf]
            linear_combination hNQ / 4
          · simp [ImagQuadField.conj, ImagQuadField.mkHalf]
            ring
        rw [← heq]
        exact a.mul_mem_right (conjAut D ω) hω_in_a
      have hN_in_Hre : N ∈ H_re := by
        change coordEquiv D (N, 0) ∈ a
        rw [coordEquiv_int_zero]
        exact hN_in_a
      have hc_dvd_N : (c : ℤ) ∣ N := (hc_iff N).1 hN_in_Hre
      obtain ⟨k, hk⟩ := hc_dvd_N
      rw [hnorm_a]
      refine ⟨k, ?_⟩
      rw [hN, hk]
      ring
    refine ⟨b, ⟨hb_gt, hb_le, hb_mod, h4y_dvd, ω, hω_val, ha_span⟩, ?_⟩
    -- Uniqueness of b:
    rintro b' ⟨hb'_gt, hb'_le, _, _, ω', hω'_val, ha_span'⟩
    have hω'_mem : ω' ∈
        Submodule.span ℤ {(idealNorm a : NumberField.RingOfIntegers (ImagQuadField D)), ω} := by
      rw [← ha_span, ha_span']
      exact Submodule.subset_span (by simp)
    obtain ⟨m, k, hmk⟩ := Submodule.mem_span_pair.mp hω'_mem
    have hmk_val := congrArg Subtype.val hmk
    have hmk_eq :
        ((m : ℤ) • (idealNorm a : NumberField.RingOfIntegers (ImagQuadField D)) + k • ω).1 =
          (m : ImagQuadField D) * (idealNorm a : ImagQuadField D) +
            (k : ImagQuadField D) * ω.1 := by
      rw [zsmul_eq_mul, zsmul_eq_mul, val_add_ringInt, val_mul_ringInt, val_mul_ringInt,
        val_intCast_ringInt, val_intCast_ringInt, val_natCast_ringInt]
    rw [hmk_eq, intCast_imagQuad, natCast_imagQuad, intCast_imagQuad, hω_val, hω'_val] at hmk_val
    have him : (k : ℚ) * (1 / 2) = 1 / 2 := by
      have := congrArg QuadraticAlgebra.im hmk_val
      simpa [ImagQuadField.mkHalf] using this
    have hk1 : k = 1 := by
      have : (k : ℚ) = ((1 : ℤ) : ℚ) := by
        push_cast
        linarith
      exact Int.cast_injective this
    have hre : (m : ℚ) * (idealNorm a : ℚ) + (k : ℚ) * ((b : ℚ) / 2) = (b' : ℚ) / 2 := by
      have := congrArg QuadraticAlgebra.re hmk_val
      simpa [ImagQuadField.mkHalf] using this
    rw [hk1, Int.cast_one, one_mul] at hre
    have hb'_eq : b' = b + 2 * m * (idealNorm a : ℤ) := by
      have : (b' : ℚ) = ((b + 2 * m * (idealNorm a : ℤ) : ℤ) : ℚ) := by
        push_cast
        linear_combination -2 * hre
      exact Int.cast_injective this
    have hm0 : m = 0 := by
      have hpos : (0 : ℤ) < (idealNorm a : ℤ) := by omega
      have h1 : -2 * (idealNorm a : ℤ) < 2 * m * (idealNorm a : ℤ) := by linarith
      have h2 : 2 * m * (idealNorm a : ℤ) < 2 * (idealNorm a : ℤ) := by linarith
      have h1' : -1 < m := by nlinarith
      have h2' : m < 1 := by nlinarith
      omega
    rw [hb'_eq, hm0]
    ring
  · -- Converse direction:
    intro y b hy hb hdiv
    have h2 : (2 : ℤ) ∣ b - (D : ℤ) := Int.modEq_iff_dvd.mp hb.symm
    obtain ⟨a₁, ha₁⟩ := h2
    have hb_eq : b = 2 * a₁ + (D : ℤ) := by linarith
    obtain ⟨c', hc'⟩ := hdiv
    let ω : NumberField.RingOfIntegers (ImagQuadField D) := coordEquiv D (a₁, 1)
    have hω_val : ω.1 = ImagQuadField.mkHalf D (b : ℚ) 1 := by
      change (coordEquiv D (a₁, 1)).1 = _
      rw [coordEquiv_val]
      have hbQ : (b : ℚ) = 2 * (a₁ : ℚ) + (D : ℚ) := by exact_mod_cast hb_eq
      ext <;> simp [ImagQuadField.mkHalf, hbQ]
    have hω0_eq : omega0 D = ω - (a₁ : NumberField.RingOfIntegers (ImagQuadField D)) := by
      change omega0 D = ((a₁ : NumberField.RingOfIntegers (ImagQuadField D)) +
        ((1 : ℤ) : NumberField.RingOfIntegers (ImagQuadField D)) * omega0 D) -
        (a₁ : NumberField.RingOfIntegers (ImagQuadField D))
      simp
    have hω_sq : ω * ω =
        b • ω - c' • (y : NumberField.RingOfIntegers (ImagQuadField D)) := by
      apply Subtype.ext
      have h1 : (b • ω - c' • (y : NumberField.RingOfIntegers (ImagQuadField D))).1 =
          (b : ImagQuadField D) * ω.1 - (c' : ImagQuadField D) * (y : ImagQuadField D) := by
        rw [zsmul_eq_mul, zsmul_eq_mul, val_sub_ringInt, val_mul_ringInt, val_mul_ringInt,
          val_intCast_ringInt, val_intCast_ringInt, val_natCast_ringInt]
      rw [val_mul_ringInt, h1, intCast_imagQuad, intCast_imagQuad, natCast_imagQuad, hω_val]
      have hc'Q : (b : ℚ) ^ 2 + (D : ℚ) = 4 * (y : ℚ) * (c' : ℚ) := by exact_mod_cast hc'
      ext
      · simp [ImagQuadField.mkHalf]
        linear_combination -hc'Q / 4
      · simp [ImagQuadField.mkHalf]
        ring
    set M : Submodule ℤ (NumberField.RingOfIntegers (ImagQuadField D)) :=
      Submodule.span ℤ {(y : NumberField.RingOfIntegers (ImagQuadField D)), ω}
    have hy_mem : (y : NumberField.RingOfIntegers (ImagQuadField D)) ∈ M :=
      Submodule.subset_span (by simp)
    have hω_mem : ω ∈ M := Submodule.subset_span (by simp)
    have hω0_mul_y : omega0 D * (y : NumberField.RingOfIntegers (ImagQuadField D)) ∈ M := by
      have heq : omega0 D * (y : NumberField.RingOfIntegers (ImagQuadField D)) =
          (y : ℤ) • ω + (-a₁) • (y : NumberField.RingOfIntegers (ImagQuadField D)) := by
        rw [hω0_eq]
        simp only [sub_mul, zsmul_eq_mul, Int.cast_natCast, Int.cast_neg]
        ring
      rw [heq]
      exact M.add_mem (M.smul_mem (y : ℤ) hω_mem) (M.smul_mem (-a₁) hy_mem)
    have hω0_mul_ω : omega0 D * ω ∈ M := by
      have heq : omega0 D * ω =
          (b - a₁) • ω + (-c') • (y : NumberField.RingOfIntegers (ImagQuadField D)) := by
        calc omega0 D * ω
            = (ω - (a₁ : NumberField.RingOfIntegers (ImagQuadField D))) * ω := by rw [hω0_eq]
          _ = ω * ω - a₁ • ω := by simp only [sub_mul, zsmul_eq_mul]
          _ = (b • ω - c' • (y : NumberField.RingOfIntegers (ImagQuadField D))) - a₁ • ω := by
                rw [hω_sq]
          _ = (b - a₁) • ω + (-c') • (y : NumberField.RingOfIntegers (ImagQuadField D)) := by
                simp only [sub_smul, neg_smul]
                abel
      rw [heq]
      exact M.add_mem (M.smul_mem (b - a₁) hω_mem) (M.smul_mem (-c') hy_mem)
    have hsmul_mem : ∀ (r x : NumberField.RingOfIntegers (ImagQuadField D)),
        x ∈ M → r * x ∈ M := by
      intro r x hx
      obtain ⟨m, k, rfl⟩ := Submodule.mem_span_pair.mp hx
      have hω0_x :
          omega0 D * (m • (y : NumberField.RingOfIntegers (ImagQuadField D)) + k • ω) ∈ M := by
        have heq :
            omega0 D * (m • (y : NumberField.RingOfIntegers (ImagQuadField D)) + k • ω) =
              m • (omega0 D * (y : NumberField.RingOfIntegers (ImagQuadField D))) +
                k • (omega0 D * ω) := by
          simp only [mul_add, zsmul_eq_mul]
          ring
        rw [heq]
        exact M.add_mem (M.smul_mem m hω0_mul_y) (M.smul_mem k hω0_mul_ω)
      set p := (coordEquiv D).symm r
      have hr : r = (p.1 : NumberField.RingOfIntegers (ImagQuadField D)) +
          (p.2 : NumberField.RingOfIntegers (ImagQuadField D)) * omega0 D :=
        ((coordEquiv D).apply_symm_apply r).symm
      rw [hr]
      have heq :
          ((p.1 : NumberField.RingOfIntegers (ImagQuadField D)) +
            (p.2 : NumberField.RingOfIntegers (ImagQuadField D)) * omega0 D) *
            (m • (y : NumberField.RingOfIntegers (ImagQuadField D)) + k • ω) =
          p.1 • (m • (y : NumberField.RingOfIntegers (ImagQuadField D)) + k • ω) +
            p.2 • (omega0 D *
              (m • (y : NumberField.RingOfIntegers (ImagQuadField D)) + k • ω)) := by
        simp only [add_mul, zsmul_eq_mul, mul_assoc]
      rw [heq]
      exact M.add_mem (M.smul_mem p.1 hx) (M.smul_mem p.2 hω0_x)
    let a : Ideal (NumberField.RingOfIntegers (ImagQuadField D)) := {
      carrier := (M : Set (NumberField.RingOfIntegers (ImagQuadField D)))
      add_mem' := M.add_mem'
      zero_mem' := M.zero_mem'
      smul_mem' := fun r x hx => hsmul_mem r x hx
    }
    have ha_restrict : Submodule.restrictScalars ℤ a = M := by
      ext x
      rfl
    have hnorm_a : idealNorm a = y := by
      have hS : (Submodule.restrictScalars ℤ a).comap (coordEquiv D).toLinearMap =
          Submodule.span ℤ {((y : ℤ), (0 : ℤ)), (a₁, (1 : ℤ))} := by
        rw [ha_restrict]
        change (Submodule.span ℤ
          {(y : NumberField.RingOfIntegers (ImagQuadField D)), coordEquiv D (a₁, 1)}).comap
            (coordEquiv D).toLinearMap = _
        rw [← coordEquiv_nat_zero D y]
        exact comap_coordEquiv_span_pair D ((y : ℤ), 0) (a₁, 1)
      have h := idealNorm_eq_mul_of_comap_span D a y 1 (by omega) (by omega) a₁ hS
      simpa using h
    have hprim : IsPrimitiveIdeal a := by
      constructor
      · intro hbot
        have hy_zero : (y : NumberField.RingOfIntegers (ImagQuadField D)) = 0 := by
          have : (y : NumberField.RingOfIntegers (ImagQuadField D)) ∈ a := hy_mem
          rw [hbot, Submodule.mem_bot] at this
          exact this
        have hy_val : ((y : NumberField.RingOfIntegers (ImagQuadField D))).1 = 0 :=
          congrArg Subtype.val hy_zero
        rw [val_natCast_ringInt, natCast_imagQuad] at hy_val
        have hre : (y : ℚ) = 0 := congrArg QuadraticAlgebra.re hy_val
        have : y = 0 := Nat.cast_eq_zero.mp hre
        omega
      · intro m hm hle
        have hω_in_span : ω ∈
            Ideal.span {(m : NumberField.RingOfIntegers (ImagQuadField D))} := hle hω_mem
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hω_in_span
        set p := (coordEquiv D).symm r
        have hr_eq : r = coordEquiv D p := ((coordEquiv D).apply_symm_apply r).symm
        have hval : ω.1 = ((m : NumberField.RingOfIntegers (ImagQuadField D))).1 * r.1 := by
          rw [← val_mul_ringInt, ← hr]
        rw [hω_val, hr_eq, val_natCast_ringInt, natCast_imagQuad, coordEquiv_val] at hval
        have him : (1 : ℚ) / 2 = (m : ℚ) * ((p.2 : ℚ) / 2) := by
          have := congrArg QuadraticAlgebra.im hval
          simpa [ImagQuadField.mkHalf] using this
        have h1 : (1 : ℤ) = (m : ℤ) * p.2 := by
          have : ((1 : ℤ) : ℚ) = (((m : ℤ) * p.2 : ℤ) : ℚ) := by
            push_cast
            linear_combination 2 * him
          exact Int.cast_injective this
        have hm_dvd : (m : ℤ) ∣ 1 := ⟨p.2, h1⟩
        have hm_nat_dvd : m ∣ 1 := Int.natCast_dvd_natCast.mp hm_dvd
        have hm_le : m ≤ 1 := Nat.le_of_dvd (by omega) hm_nat_dvd
        omega
    exact ⟨a, hprim, hnorm_a, ω, hω_val, ha_restrict⟩

end Cl3SecondMoment
end
