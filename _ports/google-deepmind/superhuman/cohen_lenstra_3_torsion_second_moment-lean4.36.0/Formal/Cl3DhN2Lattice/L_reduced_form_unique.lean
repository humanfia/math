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
import Formal.Cl3DhN2Lattice.D_eisenstein
import Formal.Cl3DhN2Lattice.D_reduced_form
import Formal.Cl3DhN2Lattice.L_quad_field_basis
import Formal.Cl3DhN2Lattice.L_cox_ext_contr
import Formal.Cl3DhN2Lattice.L_strict_fd
import Formal.Cl3DhN2Lattice.L_reduced_form_ideal
import Formal.Cl3DhN2Lattice.L_reduced_form_exists
import Formal.Cl3DhN2Lattice.D_Dp
import Formal.Cl3DhN2Lattice.D_psi

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma formRoot_coe_re_im (D : ℕ) (a b : ℤ) (hD : 0 < D) (ha : 0 < a) :
    (formRoot D a b : ℂ) = (-(b : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / (2 * (a : ℂ)) ∧
    (formRoot D a b).re = -(b : ℝ) / (2 * (a : ℝ)) ∧
    (formRoot D a b).im = Real.sqrt D / (2 * (a : ℝ)) := by
  have hcoe : (formRoot D a b : ℂ) =
      (-(b : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / (2 * (a : ℂ)) := by
    simp [formRoot, hD, ha]
  have h2a : (2 * (a : ℂ)) = ((2 * (a : ℝ) : ℝ) : ℂ) := by simp
  refine ⟨hcoe, ?_, ?_⟩
  · change (formRoot D a b : ℂ).re = -(b : ℝ) / (2 * (a : ℝ))
    rw [hcoe, h2a, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.neg_re,
      Complex.intCast_re, Complex.mul_re, Complex.I_re, Complex.I_im]
    ring
  · change (formRoot D a b : ℂ).im = Real.sqrt D / (2 * (a : ℝ))
    rw [hcoe, h2a, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.neg_im,
      Complex.intCast_im, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring

private lemma formRoot_mem_strictFundDom (D : ℕ) (a b c : ℤ)
    (hD : IsNegDisc D) (hred : IsReducedForm D a b c) :
    formRoot D a b ∈ strictFundDom := by
  rcases hred with ⟨ha, hdisc, _, hba, hac, hb_nonneg⟩
  obtain ⟨_, hre, him⟩ := formRoot_coe_re_im D a b hD.1 ha
  have ha_pos : (0 : ℝ) < (a : ℝ) := Int.cast_pos.mpr ha
  have h2a_pos : (0 : ℝ) < 2 * (a : ℝ) := by positivity
  have hdiscR : (b : ℝ) ^ 2 + (D : ℝ) = 4 * (a : ℝ) * (c : ℝ) := by
    have h : ((b ^ 2 - 4 * a * c : ℤ) : ℝ) = ((-(D : ℤ) : ℤ) : ℝ) :=
      congrArg (Int.cast : ℤ → ℝ) hdisc
    push_cast at h
    linarith
  have hnorm : (formRoot D a b).re ^ 2 + (formRoot D a b).im ^ 2 = (c : ℝ) / (a : ℝ) := by
    rw [hre, him]
    have hsqD : Real.sqrt D ^ 2 = (D : ℝ) := Real.sq_sqrt (Nat.cast_nonneg D)
    field_simp
    nlinarith [hdiscR, hsqD]
  have habs_re : |(formRoot D a b).re| = |(b : ℝ)| / (2 * (a : ℝ)) := by
    rw [hre, abs_div, abs_neg, abs_of_pos h2a_pos]
  have hbaR : |(b : ℝ)| ≤ (a : ℝ) := by
    exact_mod_cast hba
  have hacR : (a : ℝ) ≤ (c : ℝ) := by
    exact_mod_cast hac
  have hfund : formRoot D a b ∈ fundDom := by
    refine ⟨?_, ?_⟩
    · rw [habs_re, div_le_iff₀ h2a_pos]
      linarith
    · rw [hnorm, le_div_iff₀ ha_pos]
      linarith
  refine ⟨hfund, ?_⟩
  intro hbd
  have hcond : |b| = a ∨ a = c := by
    rcases hbd with hbd1 | hbd2
    · left
      rw [habs_re, div_eq_iff (ne_of_gt h2a_pos)] at hbd1
      have hR : |(b : ℝ)| = (a : ℝ) := by linarith
      exact_mod_cast hR
    · right
      rw [hnorm, div_eq_iff (ne_of_gt ha_pos)] at hbd2
      have hR : (a : ℝ) = (c : ℝ) := by linarith
      exact_mod_cast hR
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_nonneg hcond
  rw [hre]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb0) (le_of_lt h2a_pos)

private lemma sl2z_smul_coe (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : UpperHalfPlane) :
    ((γ • z : UpperHalfPlane) : ℂ) =
      ((γ 0 0 : ℂ) * (z : ℂ) + (γ 0 1 : ℂ)) /
        ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)) := by
  rw [UpperHalfPlane.specialLinearGroup_apply]
  simp

private lemma mk_toPrincipalIdeal_eq_one {R : Type*} [CommRing R] [IsDomain R]
    (x : (FractionRing R)ˣ) :
    ClassGroup.mk (FractionRing R) (toPrincipalIdeal R (FractionRing R) x) = 1 := by
  rw [ClassGroup.mk_eq_one_iff]
  exact ⟨(x : FractionRing R), by rw [coe_toPrincipalIdeal, FractionalIdeal.coe_spanSingleton]⟩

private lemma representsPicClass_eq_imp_exists_scale (D : ℕ)
    (I₀ I₁ : Ideal (quadOrder D)) (c : picOrder D)
    (h₀ : RepresentsPicClass D I₀ c) (h₁ : RepresentsPicClass D I₁ c) :
    ∃ lam : ℂ, lam ≠ 0 ∧
      (∀ r₀ ∈ I₀, ∃ r₁ ∈ I₁, (r₁ : ℂ) = lam * (r₀ : ℂ)) ∧
      (∀ r₁ ∈ I₁, ∃ r₀ ∈ I₀, (r₁ : ℂ) = lam * (r₀ : ℂ)) := by
  let R := quadOrder D
  let K := FractionRing R
  rcases h₀ with ⟨u₀, hu₀_val, hu₀_mk⟩
  rcases h₁ with ⟨u₁, hu₁_val, hu₁_mk⟩
  have hmk : ClassGroup.mk K (u₁ * u₀⁻¹) = 1 := by
    rw [map_mul, map_inv, hu₁_mk, hu₀_mk, mul_inv_cancel]
  rw [ClassGroup.mk_eq_one_iff] at hmk
  rcases hmk with ⟨x, hx⟩
  have hx_span : ((u₁ * u₀⁻¹ : (FractionalIdeal (nonZeroDivisors R) K)ˣ) :
      FractionalIdeal (nonZeroDivisors R) K) =
      FractionalIdeal.spanSingleton (nonZeroDivisors R) x := by
    apply FractionalIdeal.coeToSubmodule_injective
    dsimp only
    rw [FractionalIdeal.coe_spanSingleton]
    exact hx
  have hx_ne : x ≠ 0 := by
    intro hx0
    have h0 : ((u₁ * u₀⁻¹ : (FractionalIdeal (nonZeroDivisors R) K)ˣ) :
        FractionalIdeal (nonZeroDivisors R) K) = 0 := by
      rw [hx_span, hx0, FractionalIdeal.spanSingleton_zero]
    have h1 : (1 : FractionalIdeal (nonZeroDivisors R) K) = 0 := by
      have := Units.mul_inv (u₁ * u₀⁻¹)
      rw [h0, zero_mul] at this
      exact this.symm
    have hmem : (1 : K) ∈ (0 : FractionalIdeal (nonZeroDivisors R) K) := by
      rw [← h1]
      exact FractionalIdeal.one_mem_one (nonZeroDivisors R)
    rw [FractionalIdeal.mem_zero_iff] at hmem
    exact one_ne_zero hmem
  have hx_eq : (u₁ : FractionalIdeal (nonZeroDivisors R) K) =
      FractionalIdeal.spanSingleton (nonZeroDivisors R) x *
        (u₀ : FractionalIdeal (nonZeroDivisors R) K) := by
    calc (u₁ : FractionalIdeal (nonZeroDivisors R) K)
        = (((u₁ * u₀⁻¹) * u₀ : (FractionalIdeal (nonZeroDivisors R) K)ˣ) :
            FractionalIdeal (nonZeroDivisors R) K) := by rw [inv_mul_cancel_right]
      _ = ((u₁ * u₀⁻¹ : (FractionalIdeal (nonZeroDivisors R) K)ˣ) :
            FractionalIdeal (nonZeroDivisors R) K) *
            (u₀ : FractionalIdeal (nonZeroDivisors R) K) := Units.val_mul _ _
      _ = FractionalIdeal.spanSingleton (nonZeroDivisors R) x *
            (u₀ : FractionalIdeal (nonZeroDivisors R) K) := by rw [hx_span]
  rw [hu₁_val, hu₀_val] at hx_eq
  have hx_inv_eq : (I₀ : FractionalIdeal (nonZeroDivisors R) K) =
      FractionalIdeal.spanSingleton (nonZeroDivisors R) x⁻¹ *
        (I₁ : FractionalIdeal (nonZeroDivisors R) K) := by
    have h := congrArg (fun J => FractionalIdeal.spanSingleton (nonZeroDivisors R) x⁻¹ * J) hx_eq
    simp only [← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton,
      inv_mul_cancel₀ hx_ne, FractionalIdeal.spanSingleton_one, one_mul] at h
    exact h.symm
  let emb : K →+* ℂ := IsFractionRing.lift (g := R.subtype) Subtype.val_injective
  have hemb_alg : ∀ r : R, emb (algebraMap R K r) = (r : ℂ) := fun r =>
    IsFractionRing.lift_algebraMap (g := R.subtype) Subtype.val_injective r
  have hemb_ne : emb x ≠ 0 := (map_ne_zero emb).mpr hx_ne
  refine ⟨emb x, hemb_ne, ?_, ?_⟩
  · intro r₀ hr₀
    have hmem₀ : algebraMap R K r₀ ∈
        (I₀ : FractionalIdeal (nonZeroDivisors R) K) :=
      ⟨r₀, hr₀, rfl⟩
    have hmem₁ : x * algebraMap R K r₀ ∈
        (I₁ : FractionalIdeal (nonZeroDivisors R) K) := by
      rw [hx_eq]
      exact FractionalIdeal.mul_mem_mul
        (FractionalIdeal.mem_spanSingleton_self (nonZeroDivisors R) x) hmem₀
    rcases hmem₁ with ⟨r₁, hr₁, hr₁_eq⟩
    refine ⟨r₁, hr₁, ?_⟩
    change algebraMap R K r₁ = x * algebraMap R K r₀ at hr₁_eq
    have h := congrArg emb hr₁_eq
    rw [hemb_alg, map_mul, hemb_alg] at h
    exact h
  · intro r₁ hr₁
    have hmem₁ : algebraMap R K r₁ ∈
        (I₁ : FractionalIdeal (nonZeroDivisors R) K) :=
      ⟨r₁, hr₁, rfl⟩
    have hmem₀ : x⁻¹ * algebraMap R K r₁ ∈
        (I₀ : FractionalIdeal (nonZeroDivisors R) K) := by
      rw [hx_inv_eq]
      exact FractionalIdeal.mul_mem_mul
        (FractionalIdeal.mem_spanSingleton_self (nonZeroDivisors R) x⁻¹) hmem₁
    rcases hmem₀ with ⟨r₀, hr₀, hr₀_eq⟩
    refine ⟨r₀, hr₀, ?_⟩
    change algebraMap R K r₀ = x⁻¹ * algebraMap R K r₁ at hr₀_eq
    have h := congrArg emb hr₀_eq
    rw [hemb_alg, map_mul, map_inv₀, hemb_alg] at h
    calc (r₁ : ℂ) = emb x * ((emb x)⁻¹ * (r₁ : ℂ)) := by field_simp
      _ = emb x * (r₀ : ℂ) := by rw [← h]

private lemma representsPicClass_of_span_mul_eq (D : ℕ)
    (I₀ I₁ : Ideal (quadOrder D)) (c : picOrder D)
    (s t : quadOrder D) (hs : s ≠ 0) (ht : t ≠ 0)
    (h₀ : RepresentsPicClass D I₀ c)
    (heq : Ideal.span {s} * I₁ = Ideal.span {t} * I₀) :
    RepresentsPicClass D I₁ c := by
  let R := quadOrder D
  let K := FractionRing R
  rcases h₀ with ⟨u₀, hu₀_val, hu₀_mk⟩
  have hsK : algebraMap R K s ≠ 0 := by
    intro h
    exact hs (IsFractionRing.injective R K (by simpa using h))
  have htK : algebraMap R K t ≠ 0 := by
    intro h
    exact ht (IsFractionRing.injective R K (by simpa using h))
  let x : Kˣ := Units.mk0 (algebraMap R K t * (algebraMap R K s)⁻¹) (mul_ne_zero htK (inv_ne_zero hsK))
  refine ⟨toPrincipalIdeal R K x * u₀, ?_, ?_⟩
  · have hcoe :
        FractionalIdeal.spanSingleton (nonZeroDivisors R) (algebraMap R K s) *
          (I₁ : FractionalIdeal (nonZeroDivisors R) K) =
        FractionalIdeal.spanSingleton (nonZeroDivisors R) (algebraMap R K t) *
          (I₀ : FractionalIdeal (nonZeroDivisors R) K) := by
      have h := congrArg
        (fun J : Ideal R => (J : FractionalIdeal (nonZeroDivisors R) K)) heq
      simpa [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton] using h
    have hmul := congrArg
      (fun J => FractionalIdeal.spanSingleton (nonZeroDivisors R) ((algebraMap R K s)⁻¹) * J) hcoe
    simp only [← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton,
      inv_mul_cancel₀ hsK, FractionalIdeal.spanSingleton_one, one_mul] at hmul
    rw [Units.val_mul, coe_toPrincipalIdeal, hu₀_val]
    simpa [x, mul_comm] using hmul.symm
  · rw [map_mul, mk_toPrincipalIdeal_eq_one, one_mul, hu₀_mk]

private lemma reducedForm_unique_aux (D : ℕ) (hD : IsNegDisc D)
    (a₀ b₀ c₀ a₁ b₁ c₁ : ℤ) (c : picOrder D)
    (hred₀ : IsReducedForm D a₀ b₀ c₀)
    (hred₁ : IsReducedForm D a₁ b₁ c₁)
    (hrep₀ : RepresentsPicClass D (formIdeal D a₀ b₀) c)
    (hrep₁ : RepresentsPicClass D (formIdeal D a₁ b₁) c) :
    a₀ = a₁ ∧ b₀ = b₁ ∧ c₀ = c₁ := by
  obtain ⟨lam, hlam, hfwd, hbwd⟩ :=
    representsPicClass_eq_imp_exists_scale D (formIdeal D a₀ b₀) (formIdeal D a₁ b₁) c hrep₀ hrep₁
  have hm₀ := formIdeal_mul_conj D a₀ b₀ c₀ hD hred₀.1 hred₀.2.1 hred₀.2.2.1
  have hm₁ := formIdeal_mul_conj D a₁ b₁ c₁ hD hred₁.1 hred₁.2.1 hred₁.2.2.1
  let β₀ : ℂ := (-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2
  let β₁ : ℂ := (-(b₁ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2
  rcases hm₀.1.2.2.2.1 with ⟨B₀, hB₀0, hB₀1⟩
  rcases hm₁.1.2.2.2.1 with ⟨B₁, hB₁0, hB₁1⟩
  obtain ⟨x₁, hx₁, hx₁_eq⟩ := hbwd (B₁ 1 : quadOrder D) (B₁ 1).2
  obtain ⟨q, p, hqp⟩ := (hm₀.1.2.2.1 x₁).mp hx₁
  have hβ₁_eq : β₁ = lam * ((p : ℂ) * β₀ + (q : ℂ) * (a₀ : ℂ)) := by
    dsimp only [β₀, β₁]
    rw [← hB₁1, hx₁_eq, hqp]; ring
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := hbwd (B₁ 0 : quadOrder D) (B₁ 0).2
  obtain ⟨s, r, hrs⟩ := (hm₀.1.2.2.1 x₀).mp hx₀
  have ha₁_eq : (a₁ : ℂ) = lam * ((r : ℂ) * β₀ + (s : ℂ) * (a₀ : ℂ)) := by
    dsimp only [β₀]
    rw [← hB₁0, hx₀_eq, hrs]; ring
  obtain ⟨y₁, hy₁, hy₁_eq⟩ := hfwd (B₀ 1 : quadOrder D) (B₀ 1).2
  obtain ⟨q', p', hqp'⟩ := (hm₁.1.2.2.1 y₁).mp hy₁
  have hβ₀_eq : lam * β₀ = (p' : ℂ) * β₁ + (q' : ℂ) * (a₁ : ℂ) := by
    dsimp only [β₀, β₁]
    rw [← hB₀1, ← hy₁_eq, hqp']; ring
  obtain ⟨y₀, hy₀, hy₀_eq⟩ := hfwd (B₀ 0 : quadOrder D) (B₀ 0).2
  obtain ⟨s', r', hrs'⟩ := (hm₁.1.2.2.1 y₀).mp hy₀
  have ha₀_eq : lam * (a₀ : ℂ) = (r' : ℂ) * β₁ + (s' : ℂ) * (a₁ : ℂ) := by
    dsimp only [β₁]
    rw [← hB₀0, ← hy₀_eq, hrs']; ring
  have hsqrt_pos : (0 : ℝ) < Real.sqrt D := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hD.1)
  have ha₀_pos : (0 : ℝ) < (a₀ : ℝ) := Int.cast_pos.mpr hred₀.1
  have ha₁_pos : (0 : ℝ) < (a₁ : ℝ) := Int.cast_pos.mpr hred₁.1
  have hlin : ∀ u v : ℤ, (u : ℂ) * β₀ + (v : ℂ) * (a₀ : ℂ) = 0 → u = 0 ∧ v = 0 := by
    intro u v huv
    have him : ((u : ℂ) * β₀ + (v : ℂ) * (a₀ : ℂ)).im = 0 := by rw [huv]; simp
    have hβ₀_im : β₀.im = Real.sqrt D / 2 := by
      simp [β₀, div_eq_mul_inv]
    have him' : (u : ℝ) * (Real.sqrt D / 2) = 0 := by
      simpa [hβ₀_im] using him
    have huR : (u : ℝ) = 0 := (mul_eq_zero.mp him').resolve_right (by positivity)
    have hu : u = 0 := by exact_mod_cast huR
    subst hu
    simp only [Int.cast_zero, zero_mul, zero_add] at huv
    have hvC : (v : ℂ) = 0 :=
      (mul_eq_zero.mp huv).resolve_right (by exact_mod_cast ne_of_gt ha₀_pos)
    exact ⟨rfl, by exact_mod_cast hvC⟩
  have hrel1 : ((p' * p + q' * r - 1 : ℤ) : ℂ) * β₀ + ((p' * q + q' * s : ℤ) : ℂ) * (a₀ : ℂ) = 0 := by
    apply mul_left_cancel₀ hlam
    rw [mul_zero]
    have h := hβ₀_eq
    rw [hβ₁_eq, ha₁_eq] at h
    push_cast
    linear_combination -h
  have hrel2 : ((r' * p + s' * r : ℤ) : ℂ) * β₀ + ((r' * q + s' * s - 1 : ℤ) : ℂ) * (a₀ : ℂ) = 0 := by
    apply mul_left_cancel₀ hlam
    rw [mul_zero]
    have h := ha₀_eq
    rw [hβ₁_eq, ha₁_eq] at h
    push_cast
    linear_combination -h
  obtain ⟨h11, h12⟩ := hlin _ _ hrel1
  obtain ⟨h21, h22⟩ := hlin _ _ hrel2
  have hdet_mul : (p' * s' - q' * r') * (p * s - q * r) = 1 := by
    nlinarith [h11, h12, h21, h22]
  have hdet_pm : p * s - q * r = 1 ∨ p * s - q * r = -1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet_mul with ⟨_, h⟩ | ⟨_, h⟩
    · left; exact h
    · right; exact h
  let τ₀ := formRoot D a₀ b₀
  let τ₁ := formRoot D a₁ b₁
  obtain ⟨hτ₀_coe, hτ₀_re, hτ₀_im⟩ := formRoot_coe_re_im D a₀ b₀ hD.1 hred₀.1
  obtain ⟨hτ₁_coe, hτ₁_re, hτ₁_im⟩ := formRoot_coe_re_im D a₁ b₁ hD.1 hred₁.1
  have ha₀_ne : (a₀ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ha₀_pos
  have ha₁_ne : (a₁ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ha₁_pos
  have hβ₀_τ : β₀ = (a₀ : ℂ) * (τ₀ : ℂ) := by
    change β₀ = (a₀ : ℂ) * (formRoot D a₀ b₀ : ℂ)
    rw [hτ₀_coe]
    dsimp only [β₀]
    field_simp
  have hβ₁_τ : β₁ = (a₁ : ℂ) * (τ₁ : ℂ) := by
    change β₁ = (a₁ : ℂ) * (formRoot D a₁ b₁ : ℂ)
    rw [hτ₁_coe]
    dsimp only [β₁]
    field_simp
  have hnum_eq : (a₁ : ℂ) * (τ₁ : ℂ) = lam * (a₀ : ℂ) * ((p : ℂ) * (τ₀ : ℂ) + (q : ℂ)) := by
    rw [← hβ₁_τ, hβ₁_eq, hβ₀_τ]; ring
  have hden_eq : (a₁ : ℂ) = lam * (a₀ : ℂ) * ((r : ℂ) * (τ₀ : ℂ) + (s : ℂ)) := by
    rw [ha₁_eq, hβ₀_τ]; ring
  have hden_ne : (r : ℂ) * (τ₀ : ℂ) + (s : ℂ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hden_eq
    exact ha₁_ne hden_eq
  have hτ_div : (τ₁ : ℂ) = ((p : ℂ) * (τ₀ : ℂ) + (q : ℂ)) / ((r : ℂ) * (τ₀ : ℂ) + (s : ℂ)) := by
    rw [eq_div_iff hden_ne]
    apply mul_left_cancel₀ (mul_ne_zero hlam ha₀_ne)
    calc lam * (a₀ : ℂ) * ((τ₁ : ℂ) * ((r : ℂ) * (τ₀ : ℂ) + (s : ℂ)))
        = (lam * (a₀ : ℂ) * ((r : ℂ) * (τ₀ : ℂ) + (s : ℂ))) * (τ₁ : ℂ) := by ring
      _ = (a₁ : ℂ) * (τ₁ : ℂ) := by rw [← hden_eq]
      _ = lam * (a₀ : ℂ) * ((p : ℂ) * (τ₀ : ℂ) + (q : ℂ)) := hnum_eq
  have hdet_pos : 0 < (p * s - q * r : ℝ) := by
    have him_eq : (τ₁ : ℂ).im =
        ((p * s - q * r : ℝ) * (τ₀ : ℂ).im) / Complex.normSq ((r : ℂ) * (τ₀ : ℂ) + (s : ℂ)) := by
      rw [hτ_div, div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_im]
      simp only [Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add, div_eq_mul_inv]
      congr 1
      simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.conj_re, Complex.conj_im, Complex.intCast_re, Complex.intCast_im]
      ring
    have hnsq_pos : 0 < Complex.normSq ((r : ℂ) * (τ₀ : ℂ) + (s : ℂ)) :=
      Complex.normSq_pos.mpr hden_ne
    have hτ₁_pos : 0 < (τ₁ : ℂ).im := τ₁.im_pos
    have hτ₀_pos : 0 < (τ₀ : ℂ).im := τ₀.im_pos
    rw [him_eq, div_pos_iff_of_pos_right hnsq_pos] at hτ₁_pos
    exact pos_of_mul_pos_left hτ₁_pos (le_of_lt hτ₀_pos)
  have hdet : p * s - q * r = 1 := by
    rcases hdet_pm with h | h
    · exact h
    · exfalso
      have : (p * s - q * r : ℝ) = -1 := by exact_mod_cast h
      linarith
  let γ : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨!![p, q; r, s], by simp [Matrix.det_fin_two, hdet]⟩
  have hγ : γ • τ₀ = τ₁ := by
    apply UpperHalfPlane.ext
    rw [sl2z_smul_coe]
    simpa [γ] using hτ_div.symm
  have hτ_eq : τ₀ = τ₁ :=
    strictFundDom_exists_unique.2 τ₀ τ₁
      (formRoot_mem_strictFundDom D a₀ b₀ c₀ hD hred₀)
      (formRoot_mem_strictFundDom D a₁ b₁ c₁ hD hred₁)
      γ hγ
  have him_eq' : Real.sqrt D / (2 * (a₀ : ℝ)) = Real.sqrt D / (2 * (a₁ : ℝ)) := by
    rw [← hτ₀_im, ← hτ₁_im]
    exact congrArg UpperHalfPlane.im hτ_eq
  have haR : (a₀ : ℝ) = (a₁ : ℝ) := by
    have h1 := div_eq_div_iff (by positivity) (by positivity) |>.mp him_eq'
    nlinarith [hsqrt_pos]
  have ha_eq : a₀ = a₁ := by exact_mod_cast haR
  have hre_eq' : -(b₀ : ℝ) / (2 * (a₀ : ℝ)) = -(b₁ : ℝ) / (2 * (a₁ : ℝ)) := by
    rw [← hτ₀_re, ← hτ₁_re]
    exact congrArg UpperHalfPlane.re hτ_eq
  have hbR : (b₀ : ℝ) = (b₁ : ℝ) := by
    rw [haR] at hre_eq'
    have h1 := (div_left_inj' (show (2 * (a₁ : ℝ)) ≠ 0 by positivity)).mp hre_eq'
    linarith
  have hb_eq : b₀ = b₁ := by exact_mod_cast hbR
  have hc_eq : c₀ = c₁ := by
    have h0 := hred₀.2.1
    have h1 := hred₁.2.1
    subst ha_eq hb_eq
    nlinarith [hred₀.1]
  exact ⟨ha_eq, hb_eq, hc_eq⟩

private lemma formIdeal_conj_eq (D : ℕ) (a₀ b₀ c₀ : ℤ)
    (hD : IsNegDisc D) (ha₀ : 0 < a₀)
    (hdisc : b₀ ^ 2 - 4 * a₀ * c₀ = -(D : ℤ))
    (hprim : Nat.gcd (Nat.gcd a₀.natAbs b₀.natAbs) c₀.natAbs = 1) :
    Ideal.map (orderConj D).toRingHom (formIdeal D a₀ b₀) = formIdeal D a₀ (-b₀) := by
  have hm := formIdeal_mul_conj D a₀ b₀ c₀ hD ha₀ hdisc hprim
  have hmem₁ : (-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2 ∈ quadOrder D :=
    (hm.1.2.1 _).mpr ⟨0, 1, by ring⟩
  have hdisc' : (-b₀) ^ 2 - 4 * a₀ * c₀ = -(D : ℤ) := by linarith
  have hprim' : Nat.gcd (Nat.gcd a₀.natAbs (-b₀).natAbs) c₀.natAbs = 1 := by
    simpa [Int.natAbs_neg] using hprim
  have hm' := formIdeal_mul_conj D a₀ (-b₀) c₀ hD ha₀ hdisc' hprim'
  have hmem₂ : (-((-b₀ : ℤ) : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2 ∈ quadOrder D :=
    (hm'.1.2.1 _).mpr ⟨0, 1, by ring⟩
  let β₁ : quadOrder D := ⟨(-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2, hmem₁⟩
  let β₂ : quadOrder D := ⟨(-((-b₀ : ℤ) : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2, hmem₂⟩
  have hconj : orderConj D β₁ = -β₂ := by
    apply Subtype.ext
    change starRingEnd ℂ ((-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2) =
      -((-((-b₀ : ℤ) : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2)
    have hI : starRingEnd ℂ Complex.I = -Complex.I := by simp
    have hR : starRingEnd ℂ (Real.sqrt D : ℂ) = (Real.sqrt D : ℂ) := by simp
    rw [map_div₀, map_add, map_neg, map_intCast, map_mul, map_ofNat, hI, hR]
    push_cast
    ring
  rw [formIdeal, dif_pos hmem₁, formIdeal, dif_pos hmem₂]
  change Ideal.map (orderConj D).toRingHom (Ideal.span {(a₀ : quadOrder D), β₁}) =
    Ideal.span {(a₀ : quadOrder D), β₂}
  rw [Ideal.map_span]
  have himg : (orderConj D).toRingHom '' {(a₀ : quadOrder D), β₁} =
      {(a₀ : quadOrder D), -β₂} := by
    ext x
    simp [hconj, eq_comm]
  rw [himg]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · exact neg_mem (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · have h := neg_mem (Ideal.subset_span
        (show -β₂ ∈ ({(a₀ : quadOrder D), -β₂} : Set (quadOrder D)) from
          Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      rwa [neg_neg] at h

private lemma representsPicClass_neg_b (D : ℕ) (a₀ b₀ c₀ : ℤ) (c : picOrder D)
    (hD : IsNegDisc D) (ha₀ : 0 < a₀)
    (hdisc : b₀ ^ 2 - 4 * a₀ * c₀ = -(D : ℤ))
    (hprim : Nat.gcd (Nat.gcd a₀.natAbs b₀.natAbs) c₀.natAbs = 1)
    (hrep : RepresentsPicClass D (formIdeal D a₀ b₀) c⁻¹) :
    RepresentsPicClass D (formIdeal D a₀ (-b₀)) c := by
  let R := quadOrder D
  let K := FractionRing R
  rcases hrep with ⟨u₀, hu₀_val, hu₀_mk⟩
  have hmul := (formIdeal_mul_conj D a₀ b₀ c₀ hD ha₀ hdisc hprim).2.1.2.2
  rw [formIdeal_conj_eq D a₀ b₀ c₀ hD ha₀ hdisc hprim] at hmul
  have ha₀K : (a₀ : K) ≠ 0 := by
    have ha₀R : (a₀ : R) ≠ 0 := by
      intro h
      have hC : (a₀ : ℂ) = 0 := congrArg Subtype.val h
      have : a₀ = 0 := by exact_mod_cast hC
      omega
    intro h
    exact ha₀R (IsFractionRing.injective R K (by simpa using h))
  have hinv_val : (u₀⁻¹ : (FractionalIdeal (nonZeroDivisors R) K)ˣ).val =
      FractionalIdeal.spanSingleton (nonZeroDivisors R) ((a₀ : K)⁻¹) *
        (formIdeal D a₀ (-b₀) : FractionalIdeal (nonZeroDivisors R) K) := by
    have h2 : u₀.val * (FractionalIdeal.spanSingleton (nonZeroDivisors R) ((a₀ : K)⁻¹) *
        (formIdeal D a₀ (-b₀) : FractionalIdeal (nonZeroDivisors R) K)) = 1 := by
      rw [hu₀_val]
      exact hmul
    calc (u₀⁻¹ : (FractionalIdeal (nonZeroDivisors R) K)ˣ).val
        = (u₀⁻¹ : (FractionalIdeal (nonZeroDivisors R) K)ˣ).val * 1 := (mul_one _).symm
      _ = (u₀⁻¹ : (FractionalIdeal (nonZeroDivisors R) K)ˣ).val *
            (u₀.val * (FractionalIdeal.spanSingleton (nonZeroDivisors R) ((a₀ : K)⁻¹) *
              (formIdeal D a₀ (-b₀) : FractionalIdeal (nonZeroDivisors R) K))) := by rw [h2]
      _ = ((u₀⁻¹ : (FractionalIdeal (nonZeroDivisors R) K)ˣ).val * u₀.val) *
            (FractionalIdeal.spanSingleton (nonZeroDivisors R) ((a₀ : K)⁻¹) *
              (formIdeal D a₀ (-b₀) : FractionalIdeal (nonZeroDivisors R) K)) := by rw [mul_assoc]
      _ = 1 * (FractionalIdeal.spanSingleton (nonZeroDivisors R) ((a₀ : K)⁻¹) *
            (formIdeal D a₀ (-b₀) : FractionalIdeal (nonZeroDivisors R) K)) := by
              rw [Units.inv_mul]
      _ = _ := one_mul _
  let x : Kˣ := Units.mk0 (a₀ : K) ha₀K
  refine ⟨toPrincipalIdeal R K x * u₀⁻¹, ?_, ?_⟩
  · rw [Units.val_mul, coe_toPrincipalIdeal, hinv_val, ← mul_assoc,
      FractionalIdeal.spanSingleton_mul_spanSingleton]
    simp [x, mul_inv_cancel₀ ha₀K]
  · rw [map_mul, map_inv, mk_toPrincipalIdeal_eq_one, hu₀_mk, one_mul, inv_inv]

private lemma cmPoint_eq_formRoot (D : ℕ) (hD : IsNegDisc D) (c : picOrder D)
    (a₀ b₀ c₀ : ℤ) (hred : IsReducedForm D a₀ b₀ c₀)
    (hrep : RepresentsPicClass D (formIdeal D a₀ b₀) c⁻¹) :
    cmPoint D c = formRoot D a₀ b₀ := by
  have hex : ∃ f : ℤ × ℤ × ℤ,
      IsReducedForm D f.1 f.2.1 f.2.2 ∧
      RepresentsPicClass D (formIdeal D f.1 f.2.1) c⁻¹ :=
    ⟨(a₀, b₀, c₀), hred, hrep⟩
  rw [cmPoint, dif_pos hex]
  obtain ⟨ha, hb, _⟩ :=
    reducedForm_unique_aux D hD hex.choose.1 hex.choose.2.1 hex.choose.2.2 a₀ b₀ c₀ c⁻¹
      hex.choose_spec.1 hred hex.choose_spec.2 hrep
  rw [ha, hb]

private lemma representsMaxClass_unique (D : ℕ) (I : Ideal (quadInt D))
    (c₁ c₂ : ClassGroup (quadInt D))
    (h₁ : RepresentsMaxClass D I c₁) (h₂ : RepresentsMaxClass D I c₂) :
    c₁ = c₂ := by
  rcases h₁ with ⟨u₁, hu₁, rfl⟩
  rcases h₂ with ⟨u₂, hu₂, rfl⟩
  congr 1
  exact Units.ext (hu₁.trans hu₂.symm)

private lemma map_formIdeal_eq_formMaxIdeal (D : ℕ)
    (e : quadOrder D ≃+* quadInt D)
    (he : ∀ x : quadOrder D,
      ((algebraMap (quadInt D) (quadField D) (e x) : quadField D) : ℂ) = (x : ℂ))
    (a₀ b₀ : ℤ) :
    Ideal.map e.toRingHom (formIdeal D a₀ b₀) = formMaxIdeal D a₀ b₀ := by
  let z : ℂ := (-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2
  have hinj : Function.Injective
      (fun β : quadInt D => ((algebraMap (quadInt D) (quadField D) β : quadField D) : ℂ)) :=
    Subtype.val_injective.comp (IsFractionRing.injective (quadInt D) (quadField D))
  have hiff : z ∈ quadOrder D ↔
      ∃ β : quadInt D, ((algebraMap (quadInt D) (quadField D) β : quadField D) : ℂ) = z := by
    constructor
    · intro hz
      exact ⟨e ⟨z, hz⟩, he ⟨z, hz⟩⟩
    · rintro ⟨β, hβ⟩
      have hval : ((e.symm β : quadOrder D) : ℂ) = z := by
        have := he (e.symm β)
        rw [RingEquiv.apply_symm_apply] at this
        exact this.symm.trans hβ
      rw [← hval]
      exact (e.symm β).2
  by_cases hz : z ∈ quadOrder D
  · have hz' : ∃ β : quadInt D,
        ((algebraMap (quadInt D) (quadField D) β : quadField D) : ℂ) = z :=
      hiff.mp hz
    rw [formIdeal, dif_pos hz, formMaxIdeal, dif_pos hz', Ideal.map_span]
    have hβ_eq : e ⟨z, hz⟩ = hz'.choose := by
      apply hinj
      exact (he ⟨z, hz⟩).trans hz'.choose_spec.symm
    have himg : e.toRingHom '' {(a₀ : quadOrder D), ⟨z, hz⟩} =
        {(a₀ : quadInt D), hz'.choose} := by
      ext x
      simp [hβ_eq, eq_comm]
    rw [himg]
  · have hz' : ¬ ∃ β : quadInt D,
        ((algebraMap (quadInt D) (quadField D) β : quadField D) : ℂ) = z :=
      mt hiff.mpr hz
    rw [formIdeal, dif_neg hz, formMaxIdeal, dif_neg hz', Ideal.map_bot]

theorem reducedForm_unique (D : ℕ) (hD : IsNegDisc D) :
    ((∀ (a₀ b₀ c₀ a₁ b₁ c₁ : ℤ) (c : picOrder D),
        IsReducedForm D a₀ b₀ c₀ →
        IsReducedForm D a₁ b₁ c₁ →
        RepresentsPicClass D (formIdeal D a₀ b₀) c →
        RepresentsPicClass D (formIdeal D a₁ b₁) c →
        a₀ = a₁ ∧ b₀ = b₁ ∧ c₀ = c₁) ∧
      (4 < D →
        (4 ∣ D →
          IsReducedForm D 1 0 ((D : ℤ) / 4) ∧
          RepresentsPicClass D (formIdeal D 1 0) 1 ∧
          ∀ a₀ b₀ c₀ : ℤ,
            IsReducedForm D a₀ b₀ c₀ →
            RepresentsPicClass D (formIdeal D a₀ b₀) 1 →
            a₀ = 1 ∧ b₀ = 0 ∧ c₀ = (D : ℤ) / 4) ∧
        (D % 4 = 3 →
          IsReducedForm D 1 1 (((D : ℤ) + 1) / 4) ∧
          RepresentsPicClass D (formIdeal D 1 1) 1 ∧
          ∀ a₀ b₀ c₀ : ℤ,
            IsReducedForm D a₀ b₀ c₀ →
            RepresentsPicClass D (formIdeal D a₀ b₀) 1 →
            a₀ = 1 ∧ b₀ = 1 ∧ c₀ = ((D : ℤ) + 1) / 4) ∧
        (∀ a₀ b₀ c₀ : ℤ,
          IsReducedForm D a₀ b₀ c₀ →
          RepresentsPicClass D (formIdeal D a₀ b₀) 1 →
          a₀ = 1) ∧
        (cmPoint D 1).im = Real.sqrt D / 2)) ∧
    (∀ c : picOrder D,
      let τ' : UpperHalfPlane :=
        ⟨-(starRingEnd ℂ (cmPoint D c : ℂ)), by simpa using (cmPoint D c).im_pos⟩
      cmPoint D c ∈ strictFundDom ∧
      cmPoint D c ∈ fundDom ∧
      (∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, γ • τ' = cmPoint D c⁻¹) ∧
      (∃ a₀ b₀ c₀ : ℤ,
        IsReducedForm D a₀ b₀ c₀ ∧
        RepresentsPicClass D (formIdeal D a₀ b₀) c⁻¹) ∧
      (∀ a₀ b₀ c₀ : ℤ,
        IsReducedForm D a₀ b₀ c₀ →
        RepresentsPicClass D (formIdeal D a₀ b₀) c⁻¹ →
        cmPoint D c = formRoot D a₀ b₀ ∧
        (cmPoint D c : ℂ) =
          (-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / (2 * (a₀ : ℂ)) ∧
        (cmPoint D c).im = Real.sqrt D / (2 * (a₀ : ℝ)) ∧
        (((|b₀| < a₀ ∧ a₀ < c₀) ∨ b₀ = 0) → cmPoint D c⁻¹ = τ') ∧
        (b₀ = a₀ → (cmPoint D c⁻¹ : ℂ) = (τ' : ℂ) - 1) ∧
        ((a₀ = c₀ ∧ 0 < b₀ ∧ b₀ < a₀) → (cmPoint D c⁻¹ : ℂ) = -1 / (τ' : ℂ)))) ∧
    (IsNegFundDisc D →
      (∃ (e : quadOrder D ≃+* quadInt D) (φ : picOrder D ≃* ClassGroup (quadInt D)),
        (∀ x : quadOrder D,
          ((algebraMap (quadInt D) (quadField D) (e x) : quadField D) : ℂ) = (x : ℂ)) ∧
        (∀ (I : Ideal (quadOrder D)) (c : picOrder D),
          RepresentsPicClass D I c ↔
            RepresentsMaxClass D (Ideal.map e.toRingHom I) (φ c))) ∧
      (∀ (e : quadOrder D ≃+* quadInt D) (φ : picOrder D ≃* ClassGroup (quadInt D)),
        (∀ x : quadOrder D,
          ((algebraMap (quadInt D) (quadField D) (e x) : quadField D) : ℂ) = (x : ℂ)) →
        (∀ (I : Ideal (quadOrder D)) (c : picOrder D),
          RepresentsPicClass D I c →
            RepresentsMaxClass D (Ideal.map e.toRingHom I) (φ c)) →
        (∀ a₀ b₀ : ℤ, Ideal.map e.toRingHom (formIdeal D a₀ b₀) = formMaxIdeal D a₀ b₀) ∧
        (∀ c : picOrder D,
          cmPointMax D (φ c) = cmPoint D c ∧
          (∃ a₀ b₀ c₀ : ℤ,
            IsReducedForm D a₀ b₀ c₀ ∧
            RepresentsMaxClass D (Ideal.map e.toRingHom (formIdeal D a₀ b₀)) (φ c)⁻¹) ∧
          (∀ a₀ b₀ c₀ : ℤ,
            IsReducedForm D a₀ b₀ c₀ →
            RepresentsMaxClass D (Ideal.map e.toRingHom (formIdeal D a₀ b₀)) (φ c)⁻¹ →
            cmPointMax D (φ c) = formRoot D a₀ b₀ ∧
            (cmPointMax D (φ c) : ℂ) =
              (-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / (2 * (a₀ : ℂ))))) ∧
      (∀ (a₀ b₀ c₀ a₁ b₁ c₁ : ℤ) (c : ClassGroup (quadInt D)),
        IsReducedForm D a₀ b₀ c₀ →
        IsReducedForm D a₁ b₁ c₁ →
        RepresentsMaxClass D (formMaxIdeal D a₀ b₀) c →
        RepresentsMaxClass D (formMaxIdeal D a₁ b₁) c →
        a₀ = a₁ ∧ b₀ = b₁ ∧ c₀ = c₁) ∧
      (∀ c : ClassGroup (quadInt D),
        let τ' : UpperHalfPlane :=
          ⟨-(starRingEnd ℂ (cmPointMax D c : ℂ)), by simpa using (cmPointMax D c).im_pos⟩
        cmPointMax D c ∈ strictFundDom ∧
        cmPointMax D c ∈ fundDom ∧
        (∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, γ • τ' = cmPointMax D c⁻¹) ∧
        (∃ a₀ b₀ c₀ : ℤ,
          IsReducedForm D a₀ b₀ c₀ ∧
          RepresentsMaxClass D (formMaxIdeal D a₀ b₀) c⁻¹) ∧
        (∀ a₀ b₀ c₀ : ℤ,
          IsReducedForm D a₀ b₀ c₀ →
          RepresentsMaxClass D (formMaxIdeal D a₀ b₀) c⁻¹ →
          cmPointMax D c = formRoot D a₀ b₀ ∧
          (cmPointMax D c : ℂ) =
            (-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / (2 * (a₀ : ℂ)) ∧
          (cmPointMax D c).im = Real.sqrt D / (2 * (a₀ : ℝ)))) ∧
      (4 < D → (cmPointMax D 1).im = Real.sqrt D / 2)) := by
  have hpart1_uniq : ∀ (a₀ b₀ c₀ a₁ b₁ c₁ : ℤ) (c : picOrder D),
      IsReducedForm D a₀ b₀ c₀ →
      IsReducedForm D a₁ b₁ c₁ →
      RepresentsPicClass D (formIdeal D a₀ b₀) c →
      RepresentsPicClass D (formIdeal D a₁ b₁) c →
      a₀ = a₁ ∧ b₀ = b₁ ∧ c₀ = c₁ :=
    reducedForm_unique_aux D hD
  have hpart1_gt4 : 4 < D →
      (4 ∣ D →
        IsReducedForm D 1 0 ((D : ℤ) / 4) ∧
        RepresentsPicClass D (formIdeal D 1 0) 1 ∧
        ∀ a₀ b₀ c₀ : ℤ,
          IsReducedForm D a₀ b₀ c₀ →
          RepresentsPicClass D (formIdeal D a₀ b₀) 1 →
          a₀ = 1 ∧ b₀ = 0 ∧ c₀ = (D : ℤ) / 4) ∧
      (D % 4 = 3 →
        IsReducedForm D 1 1 (((D : ℤ) + 1) / 4) ∧
        RepresentsPicClass D (formIdeal D 1 1) 1 ∧
        ∀ a₀ b₀ c₀ : ℤ,
          IsReducedForm D a₀ b₀ c₀ →
          RepresentsPicClass D (formIdeal D a₀ b₀) 1 →
          a₀ = 1 ∧ b₀ = 1 ∧ c₀ = ((D : ℤ) + 1) / 4) ∧
      (∀ a₀ b₀ c₀ : ℤ,
        IsReducedForm D a₀ b₀ c₀ →
        RepresentsPicClass D (formIdeal D a₀ b₀) 1 →
        a₀ = 1) ∧
      (cmPoint D 1).im = Real.sqrt D / 2 := by
    intro hD4
    obtain ⟨a, b, c, hred, _⟩ := exists_reducedForm_of_pic D hD 1
    have htriv := (formIdeal_mul_conj D a b c hD hred.1 hred.2.1 hred.2.2.1).2.2.2.2 hD4
    have h4 : 4 ∣ D →
        IsReducedForm D 1 0 ((D : ℤ) / 4) ∧
        RepresentsPicClass D (formIdeal D 1 0) 1 ∧
        ∀ a₀ b₀ c₀ : ℤ,
          IsReducedForm D a₀ b₀ c₀ →
          RepresentsPicClass D (formIdeal D a₀ b₀) 1 →
          a₀ = 1 ∧ b₀ = 0 ∧ c₀ = (D : ℤ) / 4 := by
      intro hdvd
      obtain ⟨hr, _, hrep, _⟩ := htriv.1 hdvd
      exact ⟨hr, hrep, fun a₀ b₀ c₀ hred₀ hrep₀ =>
        hpart1_uniq a₀ b₀ c₀ 1 0 ((D : ℤ) / 4) 1 hred₀ hr hrep₀ hrep⟩
    have h3 : D % 4 = 3 →
        IsReducedForm D 1 1 (((D : ℤ) + 1) / 4) ∧
        RepresentsPicClass D (formIdeal D 1 1) 1 ∧
        ∀ a₀ b₀ c₀ : ℤ,
          IsReducedForm D a₀ b₀ c₀ →
          RepresentsPicClass D (formIdeal D a₀ b₀) 1 →
          a₀ = 1 ∧ b₀ = 1 ∧ c₀ = ((D : ℤ) + 1) / 4 := by
      intro hmod
      obtain ⟨hr, _, hrep, _⟩ := htriv.2 hmod
      exact ⟨hr, hrep, fun a₀ b₀ c₀ hred₀ hrep₀ =>
        hpart1_uniq a₀ b₀ c₀ 1 1 (((D : ℤ) + 1) / 4) 1 hred₀ hr hrep₀ hrep⟩
    refine ⟨h4, h3, ?_, ?_⟩
    · intro a₀ b₀ c₀ hred₀ hrep₀
      rcases hD.2 with hmod0 | hmod3
      · exact ((h4 (Nat.dvd_of_mod_eq_zero hmod0)).2.2 a₀ b₀ c₀ hred₀ hrep₀).1
      · exact ((h3 hmod3).2.2 a₀ b₀ c₀ hred₀ hrep₀).1
    · rcases hD.2 with hmod0 | hmod3
      · obtain ⟨hr, _, hrep, him⟩ := htriv.1 (Nat.dvd_of_mod_eq_zero hmod0)
        rw [cmPoint_eq_formRoot D hD 1 1 0 ((D : ℤ) / 4) hr (by simpa using hrep)]
        exact him
      · obtain ⟨hr, _, hrep, him⟩ := htriv.2 hmod3
        rw [cmPoint_eq_formRoot D hD 1 1 1 (((D : ℤ) + 1) / 4) hr (by simpa using hrep)]
        exact him
  have hpart2 : ∀ c : picOrder D,
      let τ' : UpperHalfPlane :=
        ⟨-(starRingEnd ℂ (cmPoint D c : ℂ)), by simpa using (cmPoint D c).im_pos⟩
      cmPoint D c ∈ strictFundDom ∧
      cmPoint D c ∈ fundDom ∧
      (∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, γ • τ' = cmPoint D c⁻¹) ∧
      (∃ a₀ b₀ c₀ : ℤ,
        IsReducedForm D a₀ b₀ c₀ ∧
        RepresentsPicClass D (formIdeal D a₀ b₀) c⁻¹) ∧
      (∀ a₀ b₀ c₀ : ℤ,
        IsReducedForm D a₀ b₀ c₀ →
        RepresentsPicClass D (formIdeal D a₀ b₀) c⁻¹ →
        cmPoint D c = formRoot D a₀ b₀ ∧
        (cmPoint D c : ℂ) =
          (-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / (2 * (a₀ : ℂ)) ∧
        (cmPoint D c).im = Real.sqrt D / (2 * (a₀ : ℝ)) ∧
        (((|b₀| < a₀ ∧ a₀ < c₀) ∨ b₀ = 0) → cmPoint D c⁻¹ = τ') ∧
        (b₀ = a₀ → (cmPoint D c⁻¹ : ℂ) = (τ' : ℂ) - 1) ∧
        ((a₀ = c₀ ∧ 0 < b₀ ∧ b₀ < a₀) → (cmPoint D c⁻¹ : ℂ) = -1 / (τ' : ℂ))) := by
    intro c τ'
    have hforall : ∀ a₀ b₀ c₀ : ℤ,
        IsReducedForm D a₀ b₀ c₀ →
        RepresentsPicClass D (formIdeal D a₀ b₀) c⁻¹ →
        cmPoint D c = formRoot D a₀ b₀ ∧
        (cmPoint D c : ℂ) =
          (-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / (2 * (a₀ : ℂ)) ∧
        (cmPoint D c).im = Real.sqrt D / (2 * (a₀ : ℝ)) ∧
        (((|b₀| < a₀ ∧ a₀ < c₀) ∨ b₀ = 0) → cmPoint D c⁻¹ = τ') ∧
        (b₀ = a₀ → (cmPoint D c⁻¹ : ℂ) = (τ' : ℂ) - 1) ∧
        ((a₀ = c₀ ∧ 0 < b₀ ∧ b₀ < a₀) → (cmPoint D c⁻¹ : ℂ) = -1 / (τ' : ℂ)) := by
      intro a₀ b₀ c₀ hred hrep
      rcases hred with ⟨ha₀, hdisc, hprim, hba, hac, hb_nonneg⟩
      have hred' : IsReducedForm D a₀ b₀ c₀ := ⟨ha₀, hdisc, hprim, hba, hac, hb_nonneg⟩
      have hcm : cmPoint D c = formRoot D a₀ b₀ :=
        cmPoint_eq_formRoot D hD c a₀ b₀ c₀ hred' hrep
      obtain ⟨hcoe, _, him⟩ := formRoot_coe_re_im D a₀ b₀ hD.1 ha₀
      obtain ⟨hcoe_neg, _, _⟩ := formRoot_coe_re_im D a₀ (-b₀) hD.1 ha₀
      have hτ'_eq : τ' = formRoot D a₀ (-b₀) := by
        apply UpperHalfPlane.ext
        change -(starRingEnd ℂ (cmPoint D c : ℂ)) = (formRoot D a₀ (-b₀) : ℂ)
        rw [hcm, hcoe, hcoe_neg]
        have hI : starRingEnd ℂ Complex.I = -Complex.I := by simp
        have hR : starRingEnd ℂ (Real.sqrt D : ℂ) = (Real.sqrt D : ℂ) := by simp
        rw [map_div₀, map_add, map_neg, map_intCast, map_mul, map_mul, map_ofNat,
          map_intCast, hI, hR]
        push_cast
        ring
      have hrep_neg : RepresentsPicClass D (formIdeal D a₀ (-b₀)) c :=
        representsPicClass_neg_b D a₀ b₀ c₀ c hD ha₀ hdisc hprim hrep
      have hdisc_neg : (-b₀) ^ 2 - 4 * a₀ * c₀ = -(D : ℤ) := by linarith
      have hprim_neg : Nat.gcd (Nat.gcd a₀.natAbs (-b₀).natAbs) c₀.natAbs = 1 := by
        simpa [Int.natAbs_neg] using hprim
      have ha₀_ne : (a₀ : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ha₀)
      refine ⟨hcm, by rw [hcm, hcoe], by rw [hcm, him], ?_, ?_, ?_⟩
      · intro hcase
        have hred_neg : IsReducedForm D a₀ (-b₀) c₀ := by
          refine ⟨ha₀, hdisc_neg, hprim_neg, by simpa [abs_neg] using hba, hac, ?_⟩
          intro hbd
          rw [abs_neg] at hbd
          omega
        rw [cmPoint_eq_formRoot D hD c⁻¹ a₀ (-b₀) c₀ hred_neg (by simpa using hrep_neg), hτ'_eq]
      · intro hba_eq
        subst hba_eq
        have hm₁ := formIdeal_mul_conj D b₀ b₀ c₀ hD ha₀ hdisc hprim
        have hm₂ := formIdeal_mul_conj D b₀ (-b₀) c₀ hD ha₀ hdisc_neg hprim_neg
        have hmem₁ : (-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2 ∈ quadOrder D :=
          (hm₁.1.2.1 _).mpr ⟨0, 1, by ring⟩
        have hmem₂ : (-((-b₀ : ℤ) : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2 ∈ quadOrder D :=
          (hm₂.1.2.1 _).mpr ⟨0, 1, by ring⟩
        let β₁ : quadOrder D := ⟨(-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2, hmem₁⟩
        let β₂ : quadOrder D := ⟨(-((-b₀ : ℤ) : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2, hmem₂⟩
        have hβ₁₂ : β₁ = -(b₀ : quadOrder D) + β₂ := by
          apply Subtype.ext; dsimp [β₁, β₂]; push_cast; ring
        have hβ₂₁ : β₂ = (b₀ : quadOrder D) + β₁ := by
          apply Subtype.ext; dsimp [β₁, β₂]; push_cast; ring
        have hideal_eq : formIdeal D b₀ b₀ = formIdeal D b₀ (-b₀) := by
          rw [formIdeal, dif_pos hmem₁, formIdeal, dif_pos hmem₂]
          change Ideal.span {(b₀ : quadOrder D), β₁} = Ideal.span {(b₀ : quadOrder D), β₂}
          apply le_antisymm
          · rw [Ideal.span_le]
            rintro x (rfl | rfl)
            · exact Ideal.subset_span (Set.mem_insert _ _)
            · rw [hβ₁₂]
              exact add_mem (neg_mem (Ideal.subset_span (Set.mem_insert _ _)))
                (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          · rw [Ideal.span_le]
            rintro x (rfl | rfl)
            · exact Ideal.subset_span (Set.mem_insert _ _)
            · rw [hβ₂₁]
              exact add_mem (Ideal.subset_span (Set.mem_insert _ _))
                (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        have hrep_self : RepresentsPicClass D (formIdeal D b₀ b₀) c := by
          rw [hideal_eq]; exact hrep_neg
        rw [cmPoint_eq_formRoot D hD c⁻¹ b₀ b₀ c₀ hred' (by simpa using hrep_self),
          hcoe, hτ'_eq, hcoe_neg]
        push_cast
        field_simp
        ring
      · rintro ⟨hac_eq, _, _⟩
        have hm₁ := formIdeal_mul_conj D a₀ b₀ c₀ hD ha₀ hdisc hprim
        have hm₂ := formIdeal_mul_conj D a₀ (-b₀) c₀ hD ha₀ hdisc_neg hprim_neg
        have hmem₁ : (-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2 ∈ quadOrder D :=
          (hm₁.1.2.1 _).mpr ⟨0, 1, by ring⟩
        have hmem₂ : (-((-b₀ : ℤ) : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2 ∈ quadOrder D :=
          (hm₂.1.2.1 _).mpr ⟨0, 1, by ring⟩
        let β₁ : quadOrder D := ⟨(-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2, hmem₁⟩
        let β₂ : quadOrder D := ⟨(-((-b₀ : ℤ) : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2, hmem₂⟩
        have hdiscC : (b₀ : ℂ) ^ 2 + (D : ℂ) = 4 * (a₀ : ℂ) ^ 2 := by
          have h : ((b₀ ^ 2 - 4 * a₀ * c₀ : ℤ) : ℂ) = ((-(D : ℤ) : ℤ) : ℂ) :=
            congrArg (Int.cast : ℤ → ℂ) hdisc
          rw [← hac_eq] at h
          push_cast at h
          linear_combination h
        have hsqD : (Real.sqrt D : ℂ) ^ 2 = (D : ℂ) := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg D), Complex.ofReal_natCast]
        have hβmul : β₁ * β₂ = -((a₀ : quadOrder D) * (a₀ : quadOrder D)) := by
          apply Subtype.ext
          change ((-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2) *
              ((-((-b₀ : ℤ) : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2) =
            -((a₀ : ℂ) * (a₀ : ℂ))
          simp only [Int.cast_neg, neg_neg]
          have h1 : ((-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2) *
              (((b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2) =
              -((b₀ : ℂ) ^ 2 + (D : ℂ)) / 4 := by
            calc _ = (-((b₀ : ℂ) ^ 2) + Complex.I ^ 2 * (Real.sqrt D : ℂ) ^ 2) / 4 := by ring
              _ = -((b₀ : ℂ) ^ 2 + (D : ℂ)) / 4 := by rw [Complex.I_sq, hsqD]; ring
          rw [h1, hdiscC]
          ring
        have hspan_eq : Ideal.span {(a₀ : quadOrder D)} * formIdeal D a₀ b₀ =
            Ideal.span {β₁} * formIdeal D a₀ (-b₀) := by
          rw [formIdeal, dif_pos hmem₁, formIdeal, dif_pos hmem₂]
          change Ideal.span {(a₀ : quadOrder D)} * Ideal.span {(a₀ : quadOrder D), β₁} =
            Ideal.span {β₁} * Ideal.span {(a₀ : quadOrder D), β₂}
          rw [Ideal.span_mul_span, Ideal.span_mul_span]
          apply le_antisymm
          · rw [Ideal.span_le]
            rintro x ⟨u, hu, v, hv, rfl⟩
            rcases Set.mem_singleton_iff.mp hu with rfl
            rcases hv with rfl | rfl
            · have hmem : β₁ * β₂ ∈
                  Ideal.span (Set.image2 (· * ·) ({β₁} : Set (quadOrder D))
                    {(a₀ : quadOrder D), β₂}) :=
                Ideal.subset_span ⟨β₁, Set.mem_singleton _, β₂,
                  Set.mem_insert_of_mem _ (Set.mem_singleton _), rfl⟩
              rw [hβmul] at hmem
              have hneg := neg_mem hmem
              rwa [neg_neg] at hneg
            · exact Ideal.subset_span ⟨β₁, Set.mem_singleton _, (a₀ : quadOrder D),
                Set.mem_insert _ _, mul_comm _ _⟩
          · rw [Ideal.span_le]
            rintro x ⟨u, hu, v, hv, rfl⟩
            rcases Set.mem_singleton_iff.mp hu with rfl
            rcases hv with rfl | rfl
            · exact Ideal.subset_span ⟨(a₀ : quadOrder D), Set.mem_singleton _, β₁,
                Set.mem_insert_of_mem _ (Set.mem_singleton _), mul_comm _ _⟩
            · dsimp only
              rw [hβmul]
              exact neg_mem (Ideal.subset_span
                ⟨(a₀ : quadOrder D), Set.mem_singleton _, (a₀ : quadOrder D),
                  Set.mem_insert _ _, rfl⟩)
        have ha₀R_ne : (a₀ : quadOrder D) ≠ 0 := by
          intro h
          exact ha₀_ne (congrArg Subtype.val h)
        have hβ₁_ne : β₁ ≠ 0 := by
          intro h
          have him0 : (β₁ : ℂ).im = 0 := by rw [h]; simp
          have him1 : (β₁ : ℂ).im = Real.sqrt D / 2 := by
            change ((-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2).im = Real.sqrt D / 2
            simp [div_eq_mul_inv]
          have hpos : 0 < Real.sqrt D / 2 :=
            half_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hD.1))
          linarith
        have hrep_self : RepresentsPicClass D (formIdeal D a₀ b₀) c :=
          representsPicClass_of_span_mul_eq D (formIdeal D a₀ (-b₀)) (formIdeal D a₀ b₀) c
            (a₀ : quadOrder D) β₁ ha₀R_ne hβ₁_ne hrep_neg hspan_eq
        rw [cmPoint_eq_formRoot D hD c⁻¹ a₀ b₀ c₀ hred' (by simpa using hrep_self)]
        have hτ'_ne : (τ' : ℂ) ≠ 0 := by
          intro h0
          have := τ'.im_pos
          rw [show τ'.im = (τ' : ℂ).im from rfl, h0] at this
          simp at this
        rw [eq_div_iff hτ'_ne, hcoe, hτ'_eq, hcoe_neg]
        simp only [Int.cast_neg, neg_neg]
        have hprod : ((-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / (2 * (a₀ : ℂ))) *
            (((b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / (2 * (a₀ : ℂ))) =
            -((b₀ : ℂ) ^ 2 + (D : ℂ)) / (4 * (a₀ : ℂ) ^ 2) := by
          calc _ = (-((b₀ : ℂ) ^ 2) + Complex.I ^ 2 * (Real.sqrt D : ℂ) ^ 2) /
                (4 * (a₀ : ℂ) ^ 2) := by ring
            _ = -((b₀ : ℂ) ^ 2 + (D : ℂ)) / (4 * (a₀ : ℂ) ^ 2) := by
                rw [Complex.I_sq, hsqD]; ring
        rw [hprod, hdiscC]
        field_simp
    obtain ⟨a₀, b₀, c₀, hred, hrep⟩ := exists_reducedForm_of_pic D hD c⁻¹
    have hsp := hforall a₀ b₀ c₀ hred hrep
    have hsfd : cmPoint D c ∈ strictFundDom := by
      rw [hsp.1]
      exact formRoot_mem_strictFundDom D a₀ b₀ c₀ hD hred
    refine ⟨hsfd, hsfd.1, ?_, ⟨a₀, b₀, c₀, hred, hrep⟩, hforall⟩
    rcases hred with ⟨ha₀, _, _, hba, hac, hb_nonneg⟩
    by_cases hcase1 : (|b₀| < a₀ ∧ a₀ < c₀) ∨ b₀ = 0
    · exact ⟨1, by rw [one_smul]; exact (hsp.2.2.2.1 hcase1).symm⟩
    · by_cases hcase2 : b₀ = a₀
      · let γT : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
          ⟨!![1, -1; 0, 1], by simp [Matrix.det_fin_two]⟩
        refine ⟨γT, ?_⟩
        apply UpperHalfPlane.ext
        rw [sl2z_smul_coe, hsp.2.2.2.2.1 hcase2]
        simp [γT, sub_eq_add_neg]
      · have hcase3 : a₀ = c₀ ∧ 0 < b₀ ∧ b₀ < a₀ := by
          have hb_lt : |b₀| < a₀ := by
            by_contra h
            have hbe : |b₀| = a₀ := by omega
            have hb0 : 0 ≤ b₀ := hb_nonneg (Or.inl hbe)
            rw [abs_of_nonneg hb0] at hbe
            exact hcase2 hbe
          have hac_eq : a₀ = c₀ := by omega
          have hb0 : 0 ≤ b₀ := hb_nonneg (Or.inr hac_eq)
          rw [abs_of_nonneg hb0] at hb_lt
          omega
        let γS : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
          ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
        refine ⟨γS, ?_⟩
        apply UpperHalfPlane.ext
        rw [sl2z_smul_coe, hsp.2.2.2.2.2 hcase3]
        simp [γS]
  refine ⟨⟨hpart1_uniq, hpart1_gt4⟩, hpart2, ?_⟩
  intro hfund
  obtain ⟨_, _, _, _, _, hcox⟩ := cox_ideal_ext_contr_bijection D D 1 hD hfund le_rfl (by simp)
  rcases hcox rfl with ⟨e₀, he₀, φ₀, hφ₀, _⟩
  have hcompat : ∀ (e : quadOrder D ≃+* quadInt D) (φ : picOrder D ≃* ClassGroup (quadInt D)),
      (∀ x : quadOrder D,
        ((algebraMap (quadInt D) (quadField D) (e x) : quadField D) : ℂ) = (x : ℂ)) →
      (∀ (I : Ideal (quadOrder D)) (c : picOrder D),
        RepresentsPicClass D I c →
          RepresentsMaxClass D (Ideal.map e.toRingHom I) (φ c)) →
      (∀ a₀ b₀ : ℤ, Ideal.map e.toRingHom (formIdeal D a₀ b₀) = formMaxIdeal D a₀ b₀) ∧
      (∀ c : picOrder D,
        cmPointMax D (φ c) = cmPoint D c ∧
        (∃ a₀ b₀ c₀ : ℤ,
          IsReducedForm D a₀ b₀ c₀ ∧
          RepresentsMaxClass D (Ideal.map e.toRingHom (formIdeal D a₀ b₀)) (φ c)⁻¹) ∧
        (∀ a₀ b₀ c₀ : ℤ,
          IsReducedForm D a₀ b₀ c₀ →
          RepresentsMaxClass D (Ideal.map e.toRingHom (formIdeal D a₀ b₀)) (φ c)⁻¹ →
          cmPointMax D (φ c) = formRoot D a₀ b₀ ∧
          (cmPointMax D (φ c) : ℂ) =
            (-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / (2 * (a₀ : ℂ)))) := by
    intro e φ he hφ_imp
    have hmap : ∀ a₀ b₀ : ℤ, Ideal.map e.toRingHom (formIdeal D a₀ b₀) = formMaxIdeal D a₀ b₀ :=
      map_formIdeal_eq_formMaxIdeal D e he
    have hback : ∀ (a₀ b₀ c₀ : ℤ) (c : picOrder D),
        IsReducedForm D a₀ b₀ c₀ →
        RepresentsMaxClass D (Ideal.map e.toRingHom (formIdeal D a₀ b₀)) (φ c) →
        RepresentsPicClass D (formIdeal D a₀ b₀) c := by
      intro a₀ b₀ c₀ c hred hrm
      have hinv : IsInvertibleIdeal D (formIdeal D a₀ b₀) :=
        (formIdeal_mul_conj D a₀ b₀ c₀ hD hred.1 hred.2.1 hred.2.2.1).2.1.2.1
      rcases hinv with ⟨c', hc'⟩
      have hrm' := hφ_imp (formIdeal D a₀ b₀) c' hc'
      have hceq : φ c' = φ c := representsMaxClass_unique D _ _ _ hrm' hrm
      rw [← φ.injective hceq]
      exact hc'
    refine ⟨hmap, ?_⟩
    intro c
    obtain ⟨a₀, b₀, c₀, hred₀, hrep₀⟩ := exists_reducedForm_of_pic D hD c⁻¹
    have hrm₀ : RepresentsMaxClass D (Ideal.map e.toRingHom (formIdeal D a₀ b₀)) (φ c)⁻¹ := by
      rw [← map_inv]
      exact hφ_imp _ _ hrep₀
    have hex : IsNegFundDisc D ∧ ∃ f : ℤ × ℤ × ℤ,
        IsReducedForm D f.1 f.2.1 f.2.2 ∧
        RepresentsMaxClass D (formMaxIdeal D f.1 f.2.1) (φ c)⁻¹ :=
      ⟨hfund, (a₀, b₀, c₀), hred₀, by rw [← hmap a₀ b₀]; exact hrm₀⟩
    have hcm_eq : cmPointMax D (φ c) = cmPoint D c := by
      rw [cmPointMax, dif_pos hex]
      have hrm_ch : RepresentsMaxClass D
          (Ideal.map e.toRingHom (formIdeal D hex.2.choose.1 hex.2.choose.2.1)) (φ c⁻¹) := by
        rw [hmap, map_inv]
        exact hex.2.choose_spec.2
      have hrep_ch : RepresentsPicClass D (formIdeal D hex.2.choose.1 hex.2.choose.2.1) c⁻¹ :=
        hback _ _ _ c⁻¹ hex.2.choose_spec.1 hrm_ch
      exact (cmPoint_eq_formRoot D hD c _ _ _ hex.2.choose_spec.1 hrep_ch).symm
    refine ⟨hcm_eq, ⟨a₀, b₀, c₀, hred₀, hrm₀⟩, ?_⟩
    intro a₁ b₁ c₁ hred₁ hrm₁
    rw [← map_inv] at hrm₁
    have hrep₁ : RepresentsPicClass D (formIdeal D a₁ b₁) c⁻¹ := hback a₁ b₁ c₁ c⁻¹ hred₁ hrm₁
    have hp2 := (hpart2 c).2.2.2.2 a₁ b₁ c₁ hred₁ hrep₁
    rw [hcm_eq]
    exact ⟨hp2.1, hp2.2.1⟩
  have hcomp₀ := hcompat e₀ φ₀ he₀ (fun I c h => (hφ₀ I c).mp h)
  refine ⟨⟨e₀, φ₀, he₀, hφ₀⟩, hcompat, ?_, ?_, ?_⟩
  · intro a₀ b₀ c₀ a₁ b₁ c₁ c hred₀ hred₁ hrm₀ hrm₁
    rw [← hcomp₀.1 a₀ b₀, ← φ₀.apply_symm_apply c, ← hφ₀] at hrm₀
    rw [← hcomp₀.1 a₁ b₁, ← φ₀.apply_symm_apply c, ← hφ₀] at hrm₁
    exact hpart1_uniq a₀ b₀ c₀ a₁ b₁ c₁ (φ₀.symm c) hred₀ hred₁ hrm₀ hrm₁
  · intro c τ'
    let c₀ : picOrder D := φ₀.symm c
    have hc_eq : φ₀ c₀ = c := φ₀.apply_symm_apply c
    have hcm_eq : cmPointMax D c = cmPoint D c₀ := by
      rw [← hc_eq]; exact (hcomp₀.2 c₀).1
    have hcm_inv_eq : cmPointMax D c⁻¹ = cmPoint D c₀⁻¹ := by
      rw [← hc_eq, ← map_inv]; exact (hcomp₀.2 c₀⁻¹).1
    have hp2 := hpart2 c₀
    have hτ'_eq : τ' =
        ⟨-(starRingEnd ℂ (cmPoint D c₀ : ℂ)), by simpa using (cmPoint D c₀).im_pos⟩ := by
      apply UpperHalfPlane.ext
      change -(starRingEnd ℂ (cmPointMax D c : ℂ)) = -(starRingEnd ℂ (cmPoint D c₀ : ℂ))
      rw [hcm_eq]
    refine ⟨by rw [hcm_eq]; exact hp2.1, by rw [hcm_eq]; exact hp2.2.1, ?_, ?_, ?_⟩
    · rcases hp2.2.2.1 with ⟨γ, hγ⟩
      exact ⟨γ, by rw [hτ'_eq, hcm_inv_eq]; exact hγ⟩
    · rcases hp2.2.2.2.1 with ⟨a₀, b₀, c₁, hred, hrep⟩
      refine ⟨a₀, b₀, c₁, hred, ?_⟩
      rw [← hcomp₀.1 a₀ b₀, ← hc_eq, ← map_inv]
      exact (hφ₀ _ _).mp hrep
    · intro a₀ b₀ c₁ hred hrm
      rw [← hcomp₀.1 a₀ b₀, ← hc_eq, ← map_inv, ← hφ₀] at hrm
      have hsp := hp2.2.2.2.2 a₀ b₀ c₁ hred hrm
      rw [hcm_eq]
      exact ⟨hsp.1, hsp.2.1, hsp.2.2.1⟩
  · intro hD4
    have h1 : cmPointMax D 1 = cmPoint D 1 := by
      simpa using (hcomp₀.2 1).1
    rw [h1]
    exact (hpart1_gt4 hD4).2.2.2

end Cl3DhN2Lattice
end
