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
import Formal.Cl3DhN2Lattice.D_valid
import Formal.Cl3DhN2Lattice.L_disc_factor
import Formal.Cl3DhN2Lattice.L_quad_order_basis
import Formal.Cl3DhN2Lattice.L_cox_ext_contr
import Formal.Cl3DhN2Lattice.L_syzygy_a
import Formal.Cl3DhN2Lattice.L_bijection_construct
import Formal.Cl3DhN2Lattice.D_Dp

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma fin4_eq_of_coords {α : Type*} {f g : Fin 4 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) : f = g := by
  funext ⟨i, hi⟩
  rcases i with _ | _ | _ | _ | i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · omega

private lemma syzygy_neg_x {F : Type*} [Field F] (x : Fin 4 → F) (s : F) :
    syzygyY (-x) s = syzygyY x s ∧
    syzygyZ (-x) s = syzygyZ x s ∧
    syzygyR (-x) s = syzygyR x s ∧
    syzygyD (-x) s = syzygyD x s ∧
    syzygyU1 (-x) s = -syzygyU1 x s ∧
    syzygyU2 (-x) s = -syzygyU2 x s ∧
    syzygyW1 (-x) s = -syzygyW1 x s ∧
    syzygyW2 (-x) s = -syzygyW2 x s := by
  have hY : syzygyY (-x) s = syzygyY x s := by
    simp only [syzygyY, Pi.neg_apply]; ring
  have hZ : syzygyZ (-x) s = syzygyZ x s := by
    simp only [syzygyZ, Pi.neg_apply]; ring
  have hR : syzygyR (-x) s = syzygyR x s := by
    simp only [syzygyR, Pi.neg_apply]; ring
  have hD : syzygyD (-x) s = syzygyD x s := by
    simp only [syzygyD, hY, hZ, hR]
  have hU1 : syzygyU1 (-x) s = -syzygyU1 x s := by
    simp only [syzygyU1, hY, hZ, Pi.neg_apply]; ring
  have hU2 : syzygyU2 (-x) s = -syzygyU2 x s := by
    simp only [syzygyU2, hY, hZ, Pi.neg_apply]; ring
  have hW1 : syzygyW1 (-x) s = -syzygyW1 x s := by
    simp only [syzygyW1, Pi.neg_apply]; ring
  have hW2 : syzygyW2 (-x) s = -syzygyW2 x s := by
    simp only [syzygyW2, Pi.neg_apply]; ring
  exact ⟨hY, hZ, hR, hD, hU1, hU2, hW1, hW2⟩

private lemma cast_neg_vec (x : Fin 4 → ℤ) :
    (fun i : Fin 4 => (((-x) i : ℤ) : ℚ)) = -(fun i : Fin 4 => (x i : ℚ)) := by
  ext i
  simp

private lemma isOrderValid_neg {x : Fin 4 → ℤ} {s : ℤ} (hvalid : IsOrderValid x s) :
    IsOrderValid (-x) s := by
  obtain ⟨hs, hv, y₀, z₀, r, D₀z, u₁, u₂, w₁, w₂,
    hy₀, hz₀, hr, hD₀z, hu₁, hu₂, hw₁, hw₂,
    hy_pos, hz_pos, hD_gt, hD_mod,
    hcu1, hcu2, hcr, hcw1, hcw2, hprimes⟩ := hvalid
  have hneg := syzygy_neg_x (fun i => (x i : ℚ)) (s : ℚ)
  refine ⟨hs, ?_, y₀, z₀, r, D₀z, -u₁, -u₂, -w₁, -w₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hy_pos, hz_pos, hD_gt, hD_mod, ?_, ?_, hcr, ?_, ?_, ?_⟩
  · simp only [Pi.neg_apply, neg_mul_neg]; exact hv
  · rw [cast_neg_vec, hneg.1]; exact hy₀
  · rw [cast_neg_vec, hneg.2.1]; exact hz₀
  · rw [cast_neg_vec, hneg.2.2.1]; exact hr
  · rw [cast_neg_vec, hneg.2.2.2.1]; exact hD₀z
  · rw [cast_neg_vec, hneg.2.2.2.2.1, Int.cast_neg, hu₁]
  · rw [cast_neg_vec, hneg.2.2.2.2.2.1, Int.cast_neg, hu₂]
  · rw [cast_neg_vec, hneg.2.2.2.2.2.2.1, Int.cast_neg, hw₁]
  · rw [cast_neg_vec, hneg.2.2.2.2.2.2.2, Int.cast_neg, hw₂]
  · have : -u₁ - (-x) 0 * D₀z = -(u₁ - x 0 * D₀z) := by simp; ring
    rw [this]; exact dvd_neg.mpr hcu1
  · have : -u₂ - (-x) 1 * D₀z = -(u₂ - x 1 * D₀z) := by simp; ring
    rw [this]; exact dvd_neg.mpr hcu2
  · have : -w₁ - (-x) 2 * D₀z = -(w₁ - x 2 * D₀z) := by simp; ring
    rw [this]; exact dvd_neg.mpr hcw1
  · have : -w₂ - (-x) 3 * D₀z = -(w₂ - x 3 * D₀z) := by simp; ring
    rw [this]; exact dvd_neg.mpr hcw2
  · intro p hp hps
    obtain ⟨hdiv, hndiv⟩ := hprimes p hp hps
    refine ⟨hdiv, fun hpd => ?_⟩
    obtain ⟨hw1_not, hw2_not⟩ := hndiv hpd
    have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have helper : ∀ (w t : ℤ),
        ¬ ((p : ℤ) ∣ w ∧ (p : ℤ) ∣ t ∧ (2 : ℤ) ∣ w / (p : ℤ) - (t / (p : ℤ)) * D₀z) →
        ¬ ((p : ℤ) ∣ -w ∧ (p : ℤ) ∣ -t ∧ (2 : ℤ) ∣ (-w) / (p : ℤ) - ((-t) / (p : ℤ)) * D₀z) := by
      intro w t hnot ⟨hpw, hpt, h2⟩
      have hpw' : (p : ℤ) ∣ w := dvd_neg.mp hpw
      have hpt' : (p : ℤ) ∣ t := dvd_neg.mp hpt
      obtain ⟨kw, hkw⟩ := hpw'
      obtain ⟨kt, hkt⟩ := hpt'
      have hnw : (-w) / (p : ℤ) = -kw := by
        rw [hkw, ← mul_neg, Int.mul_ediv_cancel_left _ hp_ne]
      have hnt : (-t) / (p : ℤ) = -kt := by
        rw [hkt, ← mul_neg, Int.mul_ediv_cancel_left _ hp_ne]
      have hpw_div : w / (p : ℤ) = kw := by
        rw [hkw, Int.mul_ediv_cancel_left _ hp_ne]
      have hpt_div : t / (p : ℤ) = kt := by
        rw [hkt, Int.mul_ediv_cancel_left _ hp_ne]
      rw [hnw, hnt] at h2
      have h2' : (2 : ℤ) ∣ kw - kt * D₀z := by
        have heq : -kw - -kt * D₀z = -(kw - kt * D₀z) := by ring
        rw [heq] at h2
        exact dvd_neg.mp h2
      exact hnot ⟨⟨kw, hkw⟩, ⟨kt, hkt⟩, by rwa [hpw_div, hpt_div]⟩
    exact ⟨helper w₁ (x 2) hw1_not, helper w₂ (x 3) hw2_not⟩

private lemma orderValid_basic {x : Fin 4 → ℤ} {s y z : ℤ} {D : ℕ}
    (hvalid : IsOrderValid x s)
    (hy : (y : ℚ) = syzygyY (fun i => (x i : ℚ)) (s : ℚ))
    (hz : (z : ℚ) = syzygyZ (fun i => (x i : ℚ)) (s : ℚ))
    (hD : (D : ℚ) = syzygyD (fun i => (x i : ℚ)) (s : ℚ)) :
    1 ≤ s ∧ x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ 0 < y ∧ 0 < z ∧ 4 < D ∧ IsNegDisc D := by
  obtain ⟨hs, hv, y₀, z₀, _, D₀z, _, _, _, _, hy₀, hz₀, _, hD₀z, _, _, _, _,
    hy_pos, hz_pos, hD_gt, hD_mod, _⟩ := hvalid
  have hy_eq : y = y₀ := by
    have : (y : ℚ) = (y₀ : ℚ) := hy.trans hy₀.symm
    exact_mod_cast this
  have hz_eq : z = z₀ := by
    have : (z : ℚ) = (z₀ : ℚ) := hz.trans hz₀.symm
    exact_mod_cast this
  have hD_eq : (D : ℤ) = D₀z := by
    have : ((D : ℤ) : ℚ) = (D₀z : ℚ) := by
      push_cast
      exact hD.trans hD₀z.symm
    exact_mod_cast this
  refine ⟨hs, left_ne_zero_of_mul hv, right_ne_zero_of_mul hv,
    hy_eq ▸ hy_pos, hz_eq ▸ hz_pos, by omega, ⟨by omega, by omega⟩⟩

private lemma syzygy_complex_identities (x : Fin 4 → ℤ) (s : ℤ) (D : ℕ) (y z : ℤ)
    (hs : s ≠ 0)
    (hy : (y : ℚ) = syzygyY (fun i => (x i : ℚ)) (s : ℚ))
    (hz : (z : ℚ) = syzygyZ (fun i => (x i : ℚ)) (s : ℚ))
    (hD : (D : ℚ) = syzygyD (fun i => (x i : ℚ)) (s : ℚ))
    (α₁ α₂ γ β₁ β₂ : ℂ)
    (hα₁ : α₁ = (((syzygyU1 (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℂ) +
      (x 0 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2)
    (hα₂ : α₂ = (((syzygyU2 (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℂ) +
      (x 1 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2)
    (hγ : γ = (((syzygyR (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℂ) +
      (s : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2)
    (hβ₁ : β₁ = (((syzygyW1 (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℂ) +
      (x 2 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2)
    (hβ₂ : β₂ = (((syzygyW2 (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℂ) +
      (x 3 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2) :
    α₁ * α₂ = (y : ℂ) * (z : ℂ) * γ ∧
    α₁ * γ = (z : ℂ) * β₁ ∧
    α₂ * γ = (y : ℂ) * β₂ := by
  let xq : Fin 4 → ℚ := fun i => (x i : ℚ)
  let sq : ℚ := (s : ℚ)
  have hsq : sq ≠ 0 := Int.cast_ne_zero.mpr hs
  let ω : ℂ := Complex.I * (Real.sqrt D : ℂ)
  have hω2 : ω ^ 2 = -(D : ℂ) := by
    simp only [ω]
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg D),
      Complex.ofReal_natCast, neg_one_mul]
  have hDC : ((syzygyD xq sq : ℚ) : ℂ) = (D : ℂ) := by
    have := congr_arg (fun q : ℚ => (q : ℂ)) hD.symm
    simpa [xq, sq] using this
  have hyC : ((syzygyY xq sq : ℚ) : ℂ) = (y : ℂ) := by
    have := congr_arg (fun q : ℚ => (q : ℂ)) hy.symm
    simpa [xq, sq] using this
  have hzC : ((syzygyZ xq sq : ℚ) : ℂ) = (z : ℂ) := by
    have := congr_arg (fun q : ℚ => (q : ℂ)) hz.symm
    simpa [xq, sq] using this
  let φ : SyzygyAlgebra (syzygyD xq sq) → ℂ := fun ξ => (ξ.re : ℂ) + (ξ.im : ℂ) * ω
  have hφ_mul : ∀ ξ η, φ (ξ * η) = φ ξ * φ η := by
    intro ξ η
    simp only [φ, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero]
    push_cast
    rw [hDC]
    linear_combination -(ξ.im : ℂ) * (η.im : ℂ) * hω2
  have hφ_smul : ∀ (c : ℚ) ξ, φ (c • ξ) = (c : ℂ) * φ ξ := by
    intro c ξ
    simp only [φ, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul]
    push_cast
    ring
  have hφα₁ : φ (syzygyAlpha1 xq sq) = α₁ := by
    simp only [φ, syzygyAlpha1, xq, sq, ω, hα₁]; push_cast; ring
  have hφα₂ : φ (syzygyAlpha2 xq sq) = α₂ := by
    simp only [φ, syzygyAlpha2, xq, sq, ω, hα₂]; push_cast; ring
  have hφγ : φ (syzygyGamma xq sq) = γ := by
    simp only [φ, syzygyGamma, xq, sq, ω, hγ]; push_cast; ring
  have hφβ₁ : φ (syzygyBeta1 xq sq) = β₁ := by
    simp only [φ, syzygyBeta1, xq, sq, ω, hβ₁]; push_cast; ring
  have hφβ₂ : φ (syzygyBeta2 xq sq) = β₂ := by
    simp only [φ, syzygyBeta2, xq, sq, ω, hβ₂]; push_cast; ring
  obtain ⟨_, _, _, h12, _, _, h1g, h2g, _⟩ := syzygy_forward xq sq hsq
  refine ⟨?_, ?_, ?_⟩
  · have h := congr_arg φ h12
    rw [hφ_mul, hφ_smul, hφα₁, hφα₂, hφγ, Rat.cast_mul, hyC, hzC] at h
    exact h
  · have h := congr_arg φ h1g
    rw [hφ_mul, hφ_smul, hφα₁, hφγ, hφβ₁, hzC] at h
    exact h
  · have h := congr_arg φ h2g
    rw [hφ_mul, hφ_smul, hφα₂, hφγ, hφβ₂, hyC] at h
    exact h

private lemma im_syzygy_elem (a : ℚ) (b : ℤ) (D : ℕ) :
    ((((a : ℚ) : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2).im =
      (b : ℝ) * (Real.sqrt D / 2) := by
  have h1 : ((a : ℚ) : ℂ).im = 0 := by
    rw [← Complex.ofReal_ratCast]
    exact Complex.ofReal_im _
  have h2 : ((b : ℂ) * (Complex.I * (Real.sqrt D : ℂ))).im = (b : ℝ) * Real.sqrt D := by
    rw [← Complex.ofReal_intCast, mul_left_comm, ← Complex.ofReal_mul, Complex.mul_im]
    simp
  rw [Complex.div_ofNat_im, Complex.add_im, h1, h2, zero_add]
  ring

private lemma eq_mul_of_syzygy_eq_mul {a a' : ℚ} {b b' ε : ℤ} {D : ℕ} (hD : 0 < D)
    (h : (((a' : ℚ) : ℂ) + (b' : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 =
      (ε : ℂ) * ((((a : ℚ) : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2)) :
    b' = ε * b := by
  have him := congr_arg Complex.im h
  have hε : ((ε : ℂ) * ((((a : ℚ) : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2)).im =
      (ε : ℝ) * ((((a : ℚ) : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2).im := by
    rw [← Complex.ofReal_intCast, Complex.mul_im]
    simp
  rw [hε, im_syzygy_elem, im_syzygy_elem] at him
  have hpos : Real.sqrt D / 2 ≠ 0 :=
    div_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hD))) two_ne_zero
  have hR : (b' : ℝ) = (ε : ℝ) * (b : ℝ) := by
    apply mul_right_cancel₀ hpos
    calc (b' : ℝ) * (Real.sqrt D / 2)
        = (ε : ℝ) * ((b : ℝ) * (Real.sqrt D / 2)) := him
      _ = (ε : ℝ) * (b : ℝ) * (Real.sqrt D / 2) := by ring
  exact_mod_cast hR

private lemma classGroup_mk_eq_one_of_span {D : ℕ}
    (u : (FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D)))ˣ)
    (a : quadOrder D)
    (hu : (u : FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D))) =
      ((Ideal.span {a} : Ideal (quadOrder D)) :
        FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D)))) :
    ClassGroup.mk (FractionRing (quadOrder D)) u = 1 := by
  rw [ClassGroup.mk_eq_one_iff]
  refine ⟨⟨algebraMap (quadOrder D) (FractionRing (quadOrder D)) a, ?_⟩⟩
  change ((u : FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D))) :
    Submodule (quadOrder D) (FractionRing (quadOrder D))) = _
  rw [hu, FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coe_spanSingleton]

private lemma eq_sign_mul_of_span_eq {D : ℕ}
    (hunits : ∀ u : (quadOrder D)ˣ, u = 1 ∨ u = -1)
    {a a' : quadOrder D} (h : Ideal.span {a'} = Ideal.span {a}) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (a' : ℂ) = (ε : ℂ) * (a : ℂ) := by
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp h.symm
  rcases hunits u with rfl | rfl
  · refine ⟨1, Or.inl rfl, ?_⟩
    simp [← hu]
  · refine ⟨-1, Or.inr rfl, ?_⟩
    have ha' : a' = -a := by simpa using hu.symm
    simp [ha']

theorem orderValid_two_to_one
    (x : Fin 4 → ℤ) (s : ℤ) (D f D₀ : ℕ) (y z : ℤ)
    (hvalid : IsOrderValid x s)
    (hy : (y : ℚ) = syzygyY (fun i => (x i : ℚ)) (s : ℚ))
    (hz : (z : ℚ) = syzygyZ (fun i => (x i : ℚ)) (s : ℚ))
    (hD : (D : ℚ) = syzygyD (fun i => (x i : ℚ)) (s : ℚ))
    (hfD : D = f ^ 2 * D₀)
    (hD₀ : IsNegFundDisc D₀)
    (hf_pos : 1 ≤ f)
    (hf_odd : Odd f)
    (hgcd : Int.gcd (f : ℤ) (s * y * z) = 1) :
    (∃ α₁ α₂ γ β₁ β₂ : quadOrder D,
      (α₁ : ℂ) = (((syzygyU1 (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℂ) +
        (x 0 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 ∧
      (α₂ : ℂ) = (((syzygyU2 (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℂ) +
        (x 1 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 ∧
      (γ : ℂ) = (((syzygyR (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℂ) +
        (s : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 ∧
      (β₁ : ℂ) = (((syzygyW1 (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℂ) +
        (x 2 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 ∧
      (β₂ : ℂ) = (((syzygyW2 (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℂ) +
        (x 3 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 ∧
      (∃! I : Ideal (quadOrder D) × Ideal (quadOrder D),
        IsPrimitiveIdeal D I.1 ∧ IsPrimitiveIdeal D I.2 ∧
        IsInvertibleIdeal D I.1 ∧ IsInvertibleIdeal D I.2 ∧
        IsCoprimeIdeal D I.1 f ∧ IsCoprimeIdeal D I.2 f ∧
        (idealNorm D I.1 : ℤ) = y ∧ (idealNorm D I.2 : ℤ) = z ∧
        I.1 ^ 2 * Ideal.map (orderConj D).toRingHom I.2 = Ideal.span {α₁} ∧
        Ideal.map (orderConj D).toRingHom I.1 * I.2 ^ 2 = Ideal.span {α₂} ∧
        I.1 * I.2 = Ideal.span {γ} ∧
        I.1 ^ 3 = Ideal.span {β₁} ∧
        I.2 ^ 3 = Ideal.span {β₂}) ∧
      ∀ I : Ideal (quadOrder D) × Ideal (quadOrder D),
        (IsPrimitiveIdeal D I.1 ∧ IsPrimitiveIdeal D I.2 ∧
          IsInvertibleIdeal D I.1 ∧ IsInvertibleIdeal D I.2 ∧
          IsCoprimeIdeal D I.1 f ∧ IsCoprimeIdeal D I.2 f ∧
          (idealNorm D I.1 : ℤ) = y ∧ (idealNorm D I.2 : ℤ) = z ∧
          I.1 ^ 2 * Ideal.map (orderConj D).toRingHom I.2 = Ideal.span {α₁} ∧
          Ideal.map (orderConj D).toRingHom I.1 * I.2 ^ 2 = Ideal.span {α₂} ∧
          I.1 * I.2 = Ideal.span {γ} ∧
          I.1 ^ 3 = Ideal.span {β₁} ∧
          I.2 ^ 3 = Ideal.span {β₂}) →
        (∃ c ∈ pic3Subgroup D, RepresentsPicClass D I.1 c ∧ RepresentsPicClass D I.2 c⁻¹) ∧
        ∀ (x' : Fin 4 → ℤ) (s' : ℤ) (D' f' D₀' : ℕ) (y' z' : ℤ),
          IsOrderValid x' s' →
          (y' : ℚ) = syzygyY (fun i => (x' i : ℚ)) (s' : ℚ) →
          (z' : ℚ) = syzygyZ (fun i => (x' i : ℚ)) (s' : ℚ) →
          (D' : ℚ) = syzygyD (fun i => (x' i : ℚ)) (s' : ℚ) →
          D' = f' ^ 2 * D₀' →
          IsNegFundDisc D₀' →
          1 ≤ f' →
          Odd f' →
          Int.gcd (f' : ℤ) (s' * y' * z') = 1 →
          ∀ (α₁' α₂' γ' β₁' β₂' : quadOrder D'),
            (α₁' : ℂ) = (((syzygyU1 (fun i => (x' i : ℚ)) (s' : ℚ) : ℚ) : ℂ) +
              (x' 0 : ℂ) * (Complex.I * (Real.sqrt D' : ℂ))) / 2 →
            (α₂' : ℂ) = (((syzygyU2 (fun i => (x' i : ℚ)) (s' : ℚ) : ℚ) : ℂ) +
              (x' 1 : ℂ) * (Complex.I * (Real.sqrt D' : ℂ))) / 2 →
            (γ' : ℂ) = (((syzygyR (fun i => (x' i : ℚ)) (s' : ℚ) : ℚ) : ℂ) +
              (s' : ℂ) * (Complex.I * (Real.sqrt D' : ℂ))) / 2 →
            (β₁' : ℂ) = (((syzygyW1 (fun i => (x' i : ℚ)) (s' : ℚ) : ℚ) : ℂ) +
              (x' 2 : ℂ) * (Complex.I * (Real.sqrt D' : ℂ))) / 2 →
            (β₂' : ℂ) = (((syzygyW2 (fun i => (x' i : ℚ)) (s' : ℚ) : ℚ) : ℂ) +
              (x' 3 : ℂ) * (Complex.I * (Real.sqrt D' : ℂ))) / 2 →
            ∀ I' : Ideal (quadOrder D') × Ideal (quadOrder D'),
              (IsPrimitiveIdeal D' I'.1 ∧ IsPrimitiveIdeal D' I'.2 ∧
                IsInvertibleIdeal D' I'.1 ∧ IsInvertibleIdeal D' I'.2 ∧
                IsCoprimeIdeal D' I'.1 f' ∧ IsCoprimeIdeal D' I'.2 f' ∧
                (idealNorm D' I'.1 : ℤ) = y' ∧ (idealNorm D' I'.2 : ℤ) = z' ∧
                I'.1 ^ 2 * Ideal.map (orderConj D').toRingHom I'.2 = Ideal.span {α₁'} ∧
                Ideal.map (orderConj D').toRingHom I'.1 * I'.2 ^ 2 = Ideal.span {α₂'} ∧
                I'.1 * I'.2 = Ideal.span {γ'} ∧
                I'.1 ^ 3 = Ideal.span {β₁'} ∧
                I'.2 ^ 3 = Ideal.span {β₂'}) →
              ((-(D : ℤ) = -(D' : ℤ) ∧ HEq I I') ↔
                ((x', s') = (x, s) ∨ (x', s') = (-x, s)))) ∧
    ((-x, s) ≠ (x, s) ∧
      IsOrderValid (-x) s ∧
      (y : ℚ) = syzygyY (fun i => ((-x) i : ℚ)) (s : ℚ) ∧
      (z : ℚ) = syzygyZ (fun i => ((-x) i : ℚ)) (s : ℚ) ∧
      (D : ℚ) = syzygyD (fun i => ((-x) i : ℚ)) (s : ℚ)) := by
  obtain ⟨hs, hv0, _, hy_pos, hz_pos, hD_gt, hD_neg⟩ := orderValid_basic hvalid hy hz hD
  have hD_pos : 0 < D := by omega
  have hneg := syzygy_neg_x (fun i => (x i : ℚ)) (s : ℚ)
  constructor
  · let yN : ℕ := y.toNat
    let zN : ℕ := z.toNat
    have hyN_int : (yN : ℤ) = y := Int.toNat_of_nonneg (le_of_lt hy_pos)
    have hzN_int : (zN : ℤ) = z := Int.toNat_of_nonneg (le_of_lt hz_pos)
    have hyN_q : (yN : ℚ) = syzygyY (fun i => (x i : ℚ)) (s : ℚ) := by
      rw [← Int.cast_natCast, hyN_int, hy]
    have hzN_q : (zN : ℚ) = syzygyZ (fun i => (x i : ℚ)) (s : ℚ) := by
      rw [← Int.cast_natCast, hzN_int, hz]
    have hgcdN : Int.gcd (f : ℤ) (s * (yN : ℤ) * (zN : ℤ)) = 1 := by
      rwa [hyN_int, hzN_int]
    obtain ⟨α₁, α₂, γ, β₁, β₂, hα₁₀, hα₂₀, hγ₀, hβ₁₀, hβ₂₀, ⟨I₀, hI₀, hI₀_uniq⟩, hinv⟩ :=
      orderValid_existsUnique_ideals x s hvalid D D₀ f yN zN hD hyN_q hzN_q
        hfD hD₀ hf_pos hf_odd hgcdN
    have hα₁ : (α₁ : ℂ) = (((syzygyU1 (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℂ) +
        (x 0 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 := by
      rw [hα₁₀]; congr 2; simp only [syzygyU1, syzygyY, syzygyZ]; push_cast; rfl
    have hα₂ : (α₂ : ℂ) = (((syzygyU2 (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℂ) +
        (x 1 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 := by
      rw [hα₂₀]; congr 2; simp only [syzygyU2, syzygyY, syzygyZ]; push_cast; rfl
    have hγ : (γ : ℂ) = (((syzygyR (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℂ) +
        (s : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 := by
      rw [hγ₀]; congr 2; simp only [syzygyR]; push_cast; rfl
    have hβ₁ : (β₁ : ℂ) = (((syzygyW1 (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℂ) +
        (x 2 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 := by
      rw [hβ₁₀]; congr 2; simp only [syzygyW1]; push_cast; rfl
    have hβ₂ : (β₂ : ℂ) = (((syzygyW2 (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℂ) +
        (x 3 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 := by
      rw [hβ₂₀]; congr 2; simp only [syzygyW2]; push_cast; rfl
    have hunits : ∀ u : (quadOrder D)ˣ, u = 1 ∨ u = -1 :=
      (quadOrder_mem_iff D f D₀ hD_neg hD₀ hf_pos hfD).2.2.2.1 hD_gt
    have hsyz := syzygy_complex_identities x s D y z (by omega) hy hz hD
      (α₁ : ℂ) (α₂ : ℂ) (γ : ℂ) (β₁ : ℂ) (β₂ : ℂ) hα₁ hα₂ hγ hβ₁ hβ₂
    refine ⟨α₁, α₂, γ, β₁, β₂, hα₁, hα₂, hγ, hβ₁, hβ₂, ?_, ?_⟩
    · refine ⟨I₀, ?_, ?_⟩
      · obtain ⟨hi1, hi2⟩ := hinv I₀ hI₀
        obtain ⟨hp1, hp2, hc1, hc2, hn1, hn2, h1, h2, h3, h4, h5⟩ := hI₀
        exact ⟨hp1, hp2, hi1, hi2, hc1, hc2,
          by rw [hn1, hyN_int], by rw [hn2, hzN_int], h1, h2, h3, h4, h5⟩
      · rintro I ⟨hp1, hp2, _, _, hc1, hc2, hn1, hn2, h1, h2, h3, h4, h5⟩
        exact hI₀_uniq I ⟨hp1, hp2, hc1, hc2, by omega, by omega, h1, h2, h3, h4, h5⟩
    · rintro I ⟨hp1, hp2, hi1, hi2, hc1, hc2, hn1, hn2, hI1, hI2, hIg, hIb1, hIb2⟩
      constructor
      · obtain ⟨c₁, u₁, hu₁, hmk₁⟩ := hi1
        obtain ⟨c₂, u₂, hu₂, hmk₂⟩ := hi2
        have hc1_3 : c₁ ^ 3 = 1 := by
          rw [← hmk₁, ← map_pow]
          exact classGroup_mk_eq_one_of_span (u₁ ^ 3) β₁ (by
            rw [Units.val_pow_eq_pow_val, hu₁, ← FractionalIdeal.coeIdeal_pow, hIb1])
        have hc12 : c₁ * c₂ = 1 := by
          rw [← hmk₁, ← hmk₂, ← map_mul]
          exact classGroup_mk_eq_one_of_span (u₁ * u₂) γ (by
            rw [Units.val_mul, hu₁, hu₂, ← FractionalIdeal.coeIdeal_mul, hIg])
        have hc2_eq : c₂ = c₁⁻¹ := eq_inv_of_mul_eq_one_right hc12
        exact ⟨c₁, hc1_3, ⟨u₁, hu₁, hmk₁⟩, ⟨u₂, hu₂, hmk₂.trans hc2_eq⟩⟩
      · intro x' s' D' f' D₀' y' z' hvalid' hy' hz' hD' hfD' hD₀' hf'_pos _ _
          α₁' α₂' γ' β₁' β₂' hα₁' hα₂' hγ' hβ₁' hβ₂' I' hI'
        obtain ⟨hs', _, _, _, _, _, _⟩ := orderValid_basic hvalid' hy' hz' hD'
        constructor
        · rintro ⟨hDeq, hIeq⟩
          have hD_eq : D = D' := by omega
          cases hD_eq
          have hI_eq : I = I' := eq_of_heq hIeq
          obtain ⟨_, _, _, _, _, _, hn1', hn2', hI1', hI2', _, _, _⟩ := hI'
          have hy_eq : y' = y := by rw [← hn1', ← hI_eq, hn1]
          have hz_eq : z' = z := by rw [← hn2', ← hI_eq, hn2]
          have hspan1 : Ideal.span {α₁'} = Ideal.span {α₁} := by
            rw [← hI1', ← hI_eq, hI1]
          have hspan2 : Ideal.span {α₂'} = Ideal.span {α₂} := by
            rw [← hI2', ← hI_eq, hI2]
          obtain ⟨ε₁, hε₁, hα₁_eq⟩ := eq_sign_mul_of_span_eq hunits hspan1
          obtain ⟨ε₂, hε₂, hα₂_eq⟩ := eq_sign_mul_of_span_eq hunits hspan2
          have hsyz' := syzygy_complex_identities x' s' D y' z' (by omega) hy' hz' hD'
            (α₁' : ℂ) (α₂' : ℂ) (γ' : ℂ) (β₁' : ℂ) (β₂' : ℂ) hα₁' hα₂' hγ' hβ₁' hβ₂'
          have hyC_ne : (y : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
          have hzC_ne : (z : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
          have hγ_eq : (γ' : ℂ) = ((ε₁ * ε₂ : ℤ) : ℂ) * (γ : ℂ) := by
            apply mul_left_cancel₀ (mul_ne_zero hyC_ne hzC_ne)
            calc (y : ℂ) * (z : ℂ) * (γ' : ℂ)
                = (y' : ℂ) * (z' : ℂ) * (γ' : ℂ) := by rw [hy_eq, hz_eq]
              _ = (α₁' : ℂ) * (α₂' : ℂ) := hsyz'.1.symm
              _ = ((ε₁ : ℂ) * (α₁ : ℂ)) * ((ε₂ : ℂ) * (α₂ : ℂ)) := by rw [hα₁_eq, hα₂_eq]
              _ = ((ε₁ * ε₂ : ℤ) : ℂ) * ((α₁ : ℂ) * (α₂ : ℂ)) := by push_cast; ring
              _ = ((ε₁ * ε₂ : ℤ) : ℂ) * ((y : ℂ) * (z : ℂ) * (γ : ℂ)) := by rw [hsyz.1]
              _ = (y : ℂ) * (z : ℂ) * (((ε₁ * ε₂ : ℤ) : ℂ) * (γ : ℂ)) := by ring
          have hs_eq_mul : s' = (ε₁ * ε₂) * s :=
            eq_mul_of_syzygy_eq_mul hD_pos (by rw [← hγ', ← hγ, hγ_eq])
          have hε_eq : ε₂ = ε₁ ∧ ε₁ * ε₂ = 1 := by
            rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> omega
          have hs_eq : s' = s := by rw [hs_eq_mul, hε_eq.2, one_mul]
          have hγ_eq' : (γ' : ℂ) = (γ : ℂ) := by
            rw [hγ_eq, hε_eq.2, Int.cast_one, one_mul]
          have hα₂_eq' : (α₂' : ℂ) = (ε₁ : ℂ) * (α₂ : ℂ) := by
            rwa [hε_eq.1] at hα₂_eq
          have hβ₁_eq : (β₁' : ℂ) = (ε₁ : ℂ) * (β₁ : ℂ) := by
            apply mul_left_cancel₀ hzC_ne
            calc (z : ℂ) * (β₁' : ℂ)
                = (z' : ℂ) * (β₁' : ℂ) := by rw [hz_eq]
              _ = (α₁' : ℂ) * (γ' : ℂ) := hsyz'.2.1.symm
              _ = (ε₁ : ℂ) * ((α₁ : ℂ) * (γ : ℂ)) := by rw [hα₁_eq, hγ_eq']; ring
              _ = (ε₁ : ℂ) * ((z : ℂ) * (β₁ : ℂ)) := by rw [hsyz.2.1]
              _ = (z : ℂ) * ((ε₁ : ℂ) * (β₁ : ℂ)) := by ring
          have hβ₂_eq : (β₂' : ℂ) = (ε₁ : ℂ) * (β₂ : ℂ) := by
            apply mul_left_cancel₀ hyC_ne
            calc (y : ℂ) * (β₂' : ℂ)
                = (y' : ℂ) * (β₂' : ℂ) := by rw [hy_eq]
              _ = (α₂' : ℂ) * (γ' : ℂ) := hsyz'.2.2.symm
              _ = (ε₁ : ℂ) * ((α₂ : ℂ) * (γ : ℂ)) := by rw [hα₂_eq', hγ_eq']; ring
              _ = (ε₁ : ℂ) * ((y : ℂ) * (β₂ : ℂ)) := by rw [hsyz.2.2]
              _ = (y : ℂ) * ((ε₁ : ℂ) * (β₂ : ℂ)) := by ring
          have hx0 : x' 0 = ε₁ * x 0 :=
            eq_mul_of_syzygy_eq_mul hD_pos (by rw [← hα₁', ← hα₁, hα₁_eq])
          have hx1 : x' 1 = ε₁ * x 1 :=
            eq_mul_of_syzygy_eq_mul hD_pos (by rw [← hα₂', ← hα₂, hα₂_eq'])
          have hx2 : x' 2 = ε₁ * x 2 :=
            eq_mul_of_syzygy_eq_mul hD_pos (by rw [← hβ₁', ← hβ₁, hβ₁_eq])
          have hx3 : x' 3 = ε₁ * x 3 :=
            eq_mul_of_syzygy_eq_mul hD_pos (by rw [← hβ₂', ← hβ₂, hβ₂_eq])
          rcases hε₁ with rfl | rfl
          · left
            exact Prod.ext (fin4_eq_of_coords
              (hx0.trans (one_mul _)) (hx1.trans (one_mul _))
              (hx2.trans (one_mul _)) (hx3.trans (one_mul _))) hs_eq
          · right
            exact Prod.ext (fin4_eq_of_coords
              (hx0.trans (neg_one_mul _)) (hx1.trans (neg_one_mul _))
              (hx2.trans (neg_one_mul _)) (hx3.trans (neg_one_mul _))) hs_eq
        · intro hxs
          have hD_eq : D = D' := by
            have hDq : (D : ℚ) = (D' : ℚ) := by
              rcases hxs with h | h <;>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
              · exact hD.trans hD'.symm
              · rw [hD', cast_neg_vec, hneg.2.2.2.1, ← hD]
            exact_mod_cast hDq
          refine ⟨by omega, ?_⟩
          cases hD_eq
          rw [heq_eq_eq]
          have hf_eq : f' = f := by
            obtain ⟨_, hfd_uniq, _⟩ := disc_unique_factorization D hD_pos
            obtain ⟨fd, _, hfd_eq⟩ := hfd_uniq hD_neg
            have h1 : (f, D₀) = fd := hfd_eq (f, D₀) ⟨hf_pos, hD₀, hfD⟩
            have h2 : (f', D₀') = fd := hfd_eq (f', D₀') ⟨hf'_pos, hD₀', hfD'⟩
            exact congr_arg Prod.fst (h2.trans h1.symm)
          obtain ⟨hp1', hp2', _, _, hc1', hc2', hn1', hn2', hI1', hI2', hIg', hIb1', hIb2'⟩ := hI'
          rw [hf_eq] at hc1' hc2'
          have hI_eq_I0 : I = I₀ :=
            hI₀_uniq I ⟨hp1, hp2, hc1, hc2, by omega, by omega, hI1, hI2, hIg, hIb1, hIb2⟩
          have hI'_eq_I0 : I' = I₀ := by
            rcases hxs with h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
            · have hy_eq : y' = y := by exact_mod_cast hy'.trans hy.symm
              have hz_eq : z' = z := by exact_mod_cast hz'.trans hz.symm
              have e1 : α₁' = α₁ := Subtype.ext (hα₁'.trans hα₁.symm)
              have e2 : α₂' = α₂ := Subtype.ext (hα₂'.trans hα₂.symm)
              have eg : γ' = γ := Subtype.ext (hγ'.trans hγ.symm)
              have eb1 : β₁' = β₁ := Subtype.ext (hβ₁'.trans hβ₁.symm)
              have eb2 : β₂' = β₂ := Subtype.ext (hβ₂'.trans hβ₂.symm)
              rw [e1] at hI1'; rw [e2] at hI2'; rw [eg] at hIg'
              rw [eb1] at hIb1'; rw [eb2] at hIb2'
              exact hI₀_uniq I' ⟨hp1', hp2', hc1', hc2', by omega, by omega,
                hI1', hI2', hIg', hIb1', hIb2'⟩
            · have hy_eq : y' = y := by
                have : (y' : ℚ) = (y : ℚ) := by rw [hy', cast_neg_vec, hneg.1, ← hy]
                exact_mod_cast this
              have hz_eq : z' = z := by
                have : (z' : ℚ) = (z : ℚ) := by rw [hz', cast_neg_vec, hneg.2.1, ← hz]
                exact_mod_cast this
              have e1 : α₁' = -α₁ := Subtype.ext (by
                rw [hα₁', cast_neg_vec, hneg.2.2.2.2.1, Subring.coe_neg, hα₁]
                push_cast; simp only [Pi.neg_apply, Int.cast_neg]; ring)
              have e2 : α₂' = -α₂ := Subtype.ext (by
                rw [hα₂', cast_neg_vec, hneg.2.2.2.2.2.1, Subring.coe_neg, hα₂]
                push_cast; simp only [Pi.neg_apply, Int.cast_neg]; ring)
              have eg : γ' = γ := Subtype.ext (by
                rw [hγ', cast_neg_vec, hneg.2.2.1, ← hγ])
              have eb1 : β₁' = -β₁ := Subtype.ext (by
                rw [hβ₁', cast_neg_vec, hneg.2.2.2.2.2.2.1, Subring.coe_neg, hβ₁]
                push_cast; simp only [Pi.neg_apply, Int.cast_neg]; ring)
              have eb2 : β₂' = -β₂ := Subtype.ext (by
                rw [hβ₂', cast_neg_vec, hneg.2.2.2.2.2.2.2, Subring.coe_neg, hβ₂]
                push_cast; simp only [Pi.neg_apply, Int.cast_neg]; ring)
              rw [e1, Ideal.span_singleton_neg] at hI1'
              rw [e2, Ideal.span_singleton_neg] at hI2'
              rw [eg] at hIg'
              rw [eb1, Ideal.span_singleton_neg] at hIb1'
              rw [eb2, Ideal.span_singleton_neg] at hIb2'
              exact hI₀_uniq I' ⟨hp1', hp2', hc1', hc2', by omega, by omega,
                hI1', hI2', hIg', hIb1', hIb2'⟩
          exact hI_eq_I0.trans hI'_eq_I0.symm
  · refine ⟨?_, isOrderValid_neg hvalid, ?_, ?_, ?_⟩
    · intro h
      have hx_eq : -x = x := (Prod.mk.inj h).1
      have h0 : -(x 0) = x 0 := congr_fun hx_eq 0
      omega
    · rw [cast_neg_vec, hneg.1]; exact hy
    · rw [cast_neg_vec, hneg.2.1]; exact hz
    · rw [cast_neg_vec, hneg.2.2.2.1]; exact hD

end Cl3DhN2Lattice
end
