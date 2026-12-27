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
import Formal.Cl3DhN2Lattice.L_disc_factor
import Formal.Cl3DhN2Lattice.D_Dp

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma quadAlpha_sq (D : ℕ) :
    (Complex.I * (Real.sqrt D : ℂ)) ^ 2 = -(D : ℂ) := by
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg D),
    Complex.ofReal_natCast, neg_one_mul]

private lemma quadField_basis_unique (D : ℕ) (hD : 1 ≤ D) (p₁ q₁ p₂ q₂ : ℚ)
    (h : (p₁ : ℂ) + (q₁ : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) =
      (p₂ : ℂ) + (q₂ : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  have hre : (p₁ : ℝ) = (p₂ : ℝ) := by
    have := congr_arg Complex.re h
    rw [← Complex.ofReal_ratCast p₁, ← Complex.ofReal_ratCast q₁,
      ← Complex.ofReal_ratCast p₂, ← Complex.ofReal_ratCast q₂] at this
    simpa using this
  have him : (q₁ : ℝ) * Real.sqrt D = (q₂ : ℝ) * Real.sqrt D := by
    have := congr_arg Complex.im h
    rw [← Complex.ofReal_ratCast p₁, ← Complex.ofReal_ratCast q₁,
      ← Complex.ofReal_ratCast p₂, ← Complex.ofReal_ratCast q₂] at this
    simpa using this
  have hsqrt_ne : Real.sqrt (D : ℝ) ≠ 0 := by
    apply ne_of_gt
    apply Real.sqrt_pos.mpr
    exact_mod_cast (show 0 < D by omega)
  exact ⟨Rat.cast_injective hre, Rat.cast_injective (mul_right_cancel₀ hsqrt_ne him)⟩

private lemma mem_quadField_iff (D : ℕ) (hD : 1 ≤ D) (z : ℂ) :
    z ∈ quadField D ↔ ∃ p q : ℚ, z = (p : ℂ) + (q : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) := by
  constructor
  · intro hz
    let F : IntermediateField ℚ ℂ :=
      { carrier := {w : ℂ | ∃ p q : ℚ, w = (p : ℂ) + (q : ℂ) * (Complex.I * (Real.sqrt D : ℂ))}
        zero_mem' := ⟨0, 0, by simp⟩
        one_mem' := ⟨1, 0, by simp⟩
        add_mem' := by
          rintro _ _ ⟨p₁, q₁, rfl⟩ ⟨p₂, q₂, rfl⟩
          exact ⟨p₁ + p₂, q₁ + q₂, by push_cast; ring⟩
        mul_mem' := by
          rintro _ _ ⟨p₁, q₁, rfl⟩ ⟨p₂, q₂, rfl⟩
          refine ⟨p₁ * p₂ - (D : ℚ) * q₁ * q₂, p₁ * q₂ + p₂ * q₁, ?_⟩
          push_cast
          linear_combination (q₁ : ℂ) * (q₂ : ℂ) * quadAlpha_sq D
        inv_mem' := by
          rintro _ ⟨p, q, rfl⟩
          by_cases hpq : p = 0 ∧ q = 0
          · rcases hpq with ⟨rfl, rfl⟩
            exact ⟨0, 0, by simp⟩
          · have hd_pos : (0 : ℚ) < p ^ 2 + (D : ℚ) * q ^ 2 := by
              have hD_ge : (1 : ℚ) ≤ (D : ℚ) := by exact_mod_cast hD
              by_cases hp : p = 0
              · have hq : q ≠ 0 := fun hq => hpq ⟨hp, hq⟩
                have hq2 : (0 : ℚ) < q ^ 2 := sq_pos_of_ne_zero hq
                nlinarith
              · have hp2 : (0 : ℚ) < p ^ 2 := sq_pos_of_ne_zero hp
                have hq2 : (0 : ℚ) ≤ q ^ 2 := sq_nonneg q
                nlinarith
            have hd_ne : ((p ^ 2 + (D : ℚ) * q ^ 2 : ℚ) : ℂ) ≠ 0 :=
              Rat.cast_ne_zero.mpr hd_pos.ne'
            refine ⟨p / (p ^ 2 + (D : ℚ) * q ^ 2), -q / (p ^ 2 + (D : ℚ) * q ^ 2), ?_⟩
            apply inv_eq_of_mul_eq_one_right
            push_cast at hd_ne ⊢
            calc ((p : ℂ) + (q : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) *
                  ((p : ℂ) / ((p : ℂ) ^ 2 + (D : ℂ) * (q : ℂ) ^ 2) +
                    -(q : ℂ) / ((p : ℂ) ^ 2 + (D : ℂ) * (q : ℂ) ^ 2) *
                      (Complex.I * (Real.sqrt D : ℂ)))
                = ((p : ℂ) ^ 2 - (q : ℂ) ^ 2 * (Complex.I * (Real.sqrt D : ℂ)) ^ 2) /
                    ((p : ℂ) ^ 2 + (D : ℂ) * (q : ℂ) ^ 2) := by ring
              _ = ((p : ℂ) ^ 2 + (D : ℂ) * (q : ℂ) ^ 2) /
                    ((p : ℂ) ^ 2 + (D : ℂ) * (q : ℂ) ^ 2) := by rw [quadAlpha_sq D]; ring
              _ = 1 := div_self hd_ne
        algebraMap_mem' := fun q => ⟨q, 0, by simp⟩ }
    have hle : quadField D ≤ F := by
      rw [quadField, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact ⟨0, 1, by simp⟩
    exact hle hz
  · rintro ⟨p, q, rfl⟩
    have hp : (p : ℂ) ∈ quadField D := by simp
    have hq : (q : ℂ) ∈ quadField D := by simp
    have hα : Complex.I * (Real.sqrt D : ℂ) ∈ quadField D :=
      IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
    exact add_mem hp (mul_mem hq hα)

private def quadFieldLinearEquiv (D : ℕ) (hD : 1 ≤ D) : (Fin 2 → ℚ) ≃ₗ[ℚ] quadField D :=
  LinearEquiv.ofBijective
    { toFun := fun v =>
        ⟨(v 0 : ℂ) + (v 1 : ℂ) * (Complex.I * (Real.sqrt D : ℂ)),
          (mem_quadField_iff D hD _).mpr ⟨v 0, v 1, rfl⟩⟩
      map_add' := fun v w => Subtype.ext (by
        change ((v 0 + w 0 : ℚ) : ℂ) + ((v 1 + w 1 : ℚ) : ℂ) * _ = _
        push_cast; ring)
      map_smul' := fun c v => Subtype.ext (by
        simp [Algebra.smul_def]
        ring) }
    ⟨fun v w h => by
      have hc : (v 0 : ℂ) + (v 1 : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) =
          (w 0 : ℂ) + (w 1 : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) :=
        congr_arg Subtype.val h
      obtain ⟨h0, h1⟩ := quadField_basis_unique D hD (v 0) (v 1) (w 0) (w 1) hc
      funext i
      fin_cases i
      · exact h0
      · exact h1,
     fun z => by
      obtain ⟨p, q, hz⟩ := (mem_quadField_iff D hD z.1).mp z.2
      exact ⟨![p, q], Subtype.ext hz.symm⟩⟩

private lemma quadField_finrank (D : ℕ) (hD : 1 ≤ D) :
    Module.finrank ℚ (quadField D) = 2 := by
  rw [← (quadFieldLinearEquiv D hD).finrank_eq, Module.finrank_fin_fun]

private lemma quadField_conj_and_norm (D : ℕ) (hD : 1 ≤ D) (a b : ℚ) (z : quadField D)
    (hz : (z : ℂ) = ((a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2) :
    ((quadFieldConj D z : quadField D) : ℂ) =
      ((a : ℂ) - (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 ∧
    Algebra.norm ℚ z = (a ^ 2 + (D : ℚ) * b ^ 2) / 4 := by
  constructor
  · change starRingEnd ℂ (z : ℂ) = _
    rw [hz]
    simp only [map_div₀, map_add, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    have ha : starRingEnd ℂ (a : ℂ) = (a : ℂ) := by
      rw [← Complex.ofReal_ratCast, Complex.conj_ofReal]
    have hb : starRingEnd ℂ (b : ℂ) = (b : ℂ) := by
      rw [← Complex.ofReal_ratCast, Complex.conj_ofReal]
    rw [ha, hb]
    ring
  · let e := quadFieldLinearEquiv D hD
    let bas : Module.Basis (Fin 2) ℚ (quadField D) := Module.Basis.ofEquivFun e.symm
    have hrepr : ∀ (x : quadField D) (i : Fin 2), bas.repr x i = e.symm x i := by
      intro x i
      simp [bas]
    have hb_eq : ∀ j : Fin 2, bas j = e (Pi.single j 1) := by
      intro j
      apply e.symm.injective
      ext i
      rw [← hrepr, Module.Basis.repr_self, e.symm_apply_apply]
      simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
    let p : ℚ := a / 2
    let q : ℚ := b / 2
    have hzp : (z : ℂ) = (p : ℂ) + (q : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) := by
      rw [hz]; simp only [p, q]; push_cast; ring
    have hmul0 : z * bas 0 = e ![p, q] := by
      rw [hb_eq 0]
      apply Subtype.ext
      change (z : ℂ) * ((1 : ℚ) + (0 : ℚ) * _) = (p : ℂ) + (q : ℂ) * _
      rw [hzp]
      simp
    have hmul1 : z * bas 1 = e ![-(D : ℚ) * q, p] := by
      rw [hb_eq 1]
      apply Subtype.ext
      change (z : ℂ) * ((0 : ℚ) + (1 : ℚ) * (Complex.I * (Real.sqrt D : ℂ))) =
        ((-(D : ℚ) * q : ℚ) : ℂ) + (p : ℂ) * (Complex.I * (Real.sqrt D : ℂ))
      rw [hzp]
      push_cast
      linear_combination (q : ℂ) * quadAlpha_sq D
    have hmat : Algebra.leftMulMatrix bas z = !![p, -(D : ℚ) * q; q, p] := by
      ext i j
      rw [Algebra.leftMulMatrix_eq_repr_mul]
      fin_cases j <;> fin_cases i <;> simp [hmul0, hmul1, hrepr]
    rw [Algebra.norm_eq_matrix_det bas z, hmat, Matrix.det_fin_two_of]
    simp only [p, q]
    ring

private lemma quadField_mul_sq (D : ℕ) (f : ℕ) (hf : 1 ≤ f) :
    quadField (f ^ 2 * D) = quadField D := by
  have hsqrt : Real.sqrt ((f ^ 2 * D : ℕ) : ℝ) = (f : ℝ) * Real.sqrt (D : ℝ) := by
    push_cast
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  have hα : Complex.I * (Real.sqrt ((f ^ 2 * D : ℕ) : ℝ) : ℂ) =
      (f : ℂ) * (Complex.I * (Real.sqrt (D : ℝ) : ℂ)) := by
    rw [hsqrt, Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  apply le_antisymm
  · rw [quadField, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff, hα]
    exact mul_mem (natCast_mem (quadField D) f)
      (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
  · rw [quadField, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    have hf_ne : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hα' : Complex.I * (Real.sqrt (D : ℝ) : ℂ) =
        ((f : ℂ)⁻¹) * (Complex.I * (Real.sqrt ((f ^ 2 * D : ℕ) : ℝ) : ℂ)) := by
      rw [hα, inv_mul_cancel_left₀ hf_ne]
    rw [hα']
    exact mul_mem (inv_mem (natCast_mem (quadField (f ^ 2 * D)) f))
      (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))

private lemma isNegFundDisc_three_le {D₀ : ℕ} (hD₀ : IsNegFundDisc D₀) : 3 ≤ D₀ := by
  rcases hD₀ with ⟨hmod, _⟩ | ⟨m, rfl, hm, _⟩ <;> omega

private lemma isNegFundDisc_four_dvd {D₀ : ℕ} (hD₀ : IsNegFundDisc D₀) :
    4 * (D₀ * (D₀ + 1) / 4) = D₀ * (D₀ + 1) := by
  apply Nat.mul_div_cancel'
  rcases hD₀ with ⟨hmod, _⟩ | ⟨m, rfl, _, _⟩
  · exact dvd_mul_of_dvd_right (by omega) D₀
  · exact dvd_mul_of_dvd_left ⟨m, rfl⟩ _

private lemma quadOmega_sq {D₀ : ℕ} (hD₀ : IsNegFundDisc D₀) :
    (((D₀ : ℂ) + Complex.I * (Real.sqrt D₀ : ℂ)) / 2) ^ 2 =
      (D₀ : ℂ) * (((D₀ : ℂ) + Complex.I * (Real.sqrt D₀ : ℂ)) / 2) -
        ((D₀ * (D₀ + 1) / 4 : ℕ) : ℂ) := by
  have hk : (4 : ℂ) * ((D₀ * (D₀ + 1) / 4 : ℕ) : ℂ) = (D₀ : ℂ) * ((D₀ : ℂ) + 1) := by
    exact_mod_cast isNegFundDisc_four_dvd hD₀
  linear_combination (1 / 4 : ℂ) * quadAlpha_sq D₀ + (1 / 4 : ℂ) * hk

private lemma mem_quadOrder_iff {D₀ : ℕ} (hD₀ : IsNegFundDisc D₀) (z : ℂ) :
    z ∈ quadOrder D₀ ↔
      ∃ m n : ℤ, z = (m : ℂ) + (n : ℂ) * (((D₀ : ℂ) + Complex.I * (Real.sqrt D₀ : ℂ)) / 2) := by
  let ω : ℂ := ((D₀ : ℂ) + Complex.I * (Real.sqrt D₀ : ℂ)) / 2
  let k : ℕ := D₀ * (D₀ + 1) / 4
  have hωsq : ω ^ 2 = (D₀ : ℂ) * ω - (k : ℂ) := quadOmega_sq hD₀
  constructor
  · intro hz
    let S : Subring ℂ :=
      { carrier := {w : ℂ | ∃ m n : ℤ, w = (m : ℂ) + (n : ℂ) * ω}
        zero_mem' := ⟨0, 0, by simp⟩
        one_mem' := ⟨1, 0, by simp⟩
        add_mem' := by
          rintro _ _ ⟨m₁, n₁, rfl⟩ ⟨m₂, n₂, rfl⟩
          exact ⟨m₁ + m₂, n₁ + n₂, by push_cast; ring⟩
        neg_mem' := by
          rintro _ ⟨m, n, rfl⟩
          exact ⟨-m, -n, by push_cast; ring⟩
        mul_mem' := by
          rintro _ _ ⟨m₁, n₁, rfl⟩ ⟨m₂, n₂, rfl⟩
          refine ⟨m₁ * m₂ - (k : ℤ) * n₁ * n₂,
            m₁ * n₂ + m₂ * n₁ + (D₀ : ℤ) * n₁ * n₂, ?_⟩
          push_cast
          linear_combination (n₁ : ℂ) * (n₂ : ℂ) * hωsq }
    have hle : quadOrder D₀ ≤ S := by
      rw [quadOrder, Subring.closure_le, Set.singleton_subset_iff]
      exact ⟨0, 1, by simp [ω]⟩
    exact hle hz
  · rintro ⟨m, n, rfl⟩
    exact add_mem (intCast_mem (quadOrder D₀) m)
      (mul_mem (intCast_mem (quadOrder D₀) n)
        (Subring.subset_closure (Set.mem_singleton _)))

private lemma exists_int_of_squarefree_mul_sq {m : ℕ} (hm : Squarefree m) {r : ℚ}
    (h : ∃ u : ℤ, (m : ℚ) * r ^ 2 = (u : ℚ)) :
    ∃ b : ℤ, (b : ℚ) = r := by
  obtain ⟨u, hu⟩ := h
  have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
  have hrmul : r * (r.den : ℚ) = (r.num : ℚ) := by
    calc r * (r.den : ℚ)
        = (r.num : ℚ) / (r.den : ℚ) * (r.den : ℚ) := by rw [Rat.num_div_den r]
      _ = (r.num : ℚ) := div_mul_cancel₀ _ hden_ne
  have hmul_q : (((m : ℤ) * r.num ^ 2 : ℤ) : ℚ) = ((u * (r.den : ℤ) ^ 2 : ℤ) : ℚ) := by
    push_cast
    rw [← hrmul]
    linear_combination (r.den : ℚ) ^ 2 * hu
  have hmul_z : (m : ℤ) * r.num ^ 2 = u * (r.den : ℤ) ^ 2 := Int.cast_injective hmul_q
  have hdvd_z : (r.den : ℤ) ^ 2 ∣ (m : ℤ) * r.num ^ 2 := ⟨u, by linarith⟩
  have hdvd_n : r.den ^ 2 ∣ m * r.num.natAbs ^ 2 := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd_z
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  have hcop : Nat.Coprime (r.den ^ 2) (r.num.natAbs ^ 2) :=
    r.reduced.symm.pow 2 2
  have hdvd_m : r.den * r.den ∣ m := by
    rw [← sq]
    exact hcop.dvd_of_dvd_mul_right hdvd_n
  have hden1 : r.den = 1 := Nat.isUnit_iff.mp (hm r.den hdvd_m)
  refine ⟨r.num, ?_⟩
  rw [← Rat.num_div_den r, hden1]
  simp

private lemma exists_int_of_isIntegral_rat_in_quadField (D : ℕ) (r : ℚ)
    (hr : IsIntegral ℤ (algebraMap ℚ (quadField D) r)) :
    ∃ n : ℤ, (n : ℚ) = r := by
  obtain ⟨P, hPmonic, hPeval⟩ := hr
  have hcomp : (algebraMap ℚ (quadField D)).comp (algebraMap ℤ ℚ) = algebraMap ℤ (quadField D) :=
    IsScalarTower.algebraMap_eq ℤ ℚ (quadField D)
  have heval_q : Polynomial.eval₂ (algebraMap ℤ ℚ) r P = 0 := by
    apply (algebraMap ℚ (quadField D)).injective
    rw [map_zero, Polynomial.hom_eval₂, hcomp]
    exact hPeval
  have hr_int : IsIntegral ℤ r := ⟨P, hPmonic, heval_q⟩
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr_int
  exact ⟨n, by simpa using hn⟩

private lemma quadOrder_subset_quadField {D₀ : ℕ} (hD₀ : IsNegFundDisc D₀)
    {x : ℂ} (hx : x ∈ quadOrder D₀) : x ∈ quadField D₀ := by
  have hD₁ : 1 ≤ D₀ := by have := isNegFundDisc_three_le hD₀; omega
  obtain ⟨m, n, rfl⟩ := (mem_quadOrder_iff hD₀ x).mp hx
  rw [mem_quadField_iff D₀ hD₁]
  refine ⟨(m : ℚ) + (n : ℚ) * (D₀ : ℚ) / 2, (n : ℚ) / 2, ?_⟩
  push_cast
  ring

private lemma isIntegral_quadField_iff_mem_quadOrder {D₀ : ℕ} (hD₀ : IsNegFundDisc D₀)
    (z : quadField D₀) :
    IsIntegral ℤ z ↔ (z : ℂ) ∈ quadOrder D₀ := by
  have hD₁ : 1 ≤ D₀ := by have := isNegFundDisc_three_le hD₀; omega
  let ω : ℂ := ((D₀ : ℂ) + Complex.I * (Real.sqrt D₀ : ℂ)) / 2
  let k : ℕ := D₀ * (D₀ + 1) / 4
  constructor
  · intro hz
    obtain ⟨p, q, hzq⟩ := (mem_quadField_iff D₀ hD₁ z.1).mp z.2
    have hconj_int : IsIntegral ℤ (quadFieldConj D₀ z) :=
      IsIntegral.map (quadFieldConj D₀).toRingHom.toIntAlgHom hz
    have hconj_val : ((quadFieldConj D₀ z : quadField D₀) : ℂ) =
        (p : ℂ) - (q : ℂ) * (Complex.I * (Real.sqrt D₀ : ℂ)) := by
      have h2 := (quadField_conj_and_norm D₀ hD₁ (2 * p) (2 * q) z (by
        rw [hzq]; push_cast; ring)).1
      rw [h2]; push_cast; ring
    have hsum_eq : z + quadFieldConj D₀ z = algebraMap ℚ (quadField D₀) (2 * p) := by
      apply Subtype.ext
      change (z : ℂ) + ((quadFieldConj D₀ z : quadField D₀) : ℂ) = ((2 * p : ℚ) : ℂ)
      rw [hzq, hconj_val]
      push_cast; ring
    have hprod_eq : z * quadFieldConj D₀ z =
        algebraMap ℚ (quadField D₀) (p ^ 2 + (D₀ : ℚ) * q ^ 2) := by
      apply Subtype.ext
      change (z : ℂ) * ((quadFieldConj D₀ z : quadField D₀) : ℂ) =
        ((p ^ 2 + (D₀ : ℚ) * q ^ 2 : ℚ) : ℂ)
      rw [hzq, hconj_val]
      push_cast
      linear_combination -((q : ℂ) ^ 2) * quadAlpha_sq D₀
    have ha_ex : ∃ a : ℤ, (a : ℚ) = 2 * p :=
      exists_int_of_isIntegral_rat_in_quadField D₀ (2 * p) (hsum_eq ▸ hz.add hconj_int)
    have ht_ex : ∃ t : ℤ, (t : ℚ) = p ^ 2 + (D₀ : ℚ) * q ^ 2 :=
      exists_int_of_isIntegral_rat_in_quadField D₀ (p ^ 2 + (D₀ : ℚ) * q ^ 2)
        (hprod_eq ▸ hz.mul hconj_int)
    obtain ⟨a, ha⟩ := ha_ex
    obtain ⟨t, ht⟩ := ht_ex
    rw [mem_quadOrder_iff hD₀]
    rcases hD₀ with ⟨hmod, hsq⟩ | ⟨m₀, hD₀_eq, hm_mod, hsq⟩
    · have hb_ex : ∃ b : ℤ, (b : ℚ) = 2 * q := by
        apply exists_int_of_squarefree_mul_sq hsq
        refine ⟨4 * t - a ^ 2, ?_⟩
        push_cast
        rw [ha, ht]
        ring
      obtain ⟨b, hb⟩ := hb_ex
      have h4t_q : ((4 * t : ℤ) : ℚ) = ((a ^ 2 + (D₀ : ℤ) * b ^ 2 : ℤ) : ℚ) := by
        push_cast
        rw [ha, hb, ht]
        ring
      have h4t : 4 * t = a ^ 2 + (D₀ : ℤ) * b ^ 2 := Int.cast_injective h4t_q
      have hD₀_z : (D₀ : ℤ) = 4 * ((D₀ / 4 : ℕ) : ℤ) + 3 := by omega
      have hpar : ∃ m : ℤ, a - (D₀ : ℤ) * b = 2 * m := by
        rcases Int.even_or_odd' a with ⟨a₁, rfl | rfl⟩ <;>
          rcases Int.even_or_odd' b with ⟨b₁, rfl | rfl⟩
        · exact ⟨a₁ - (D₀ : ℤ) * b₁, by ring⟩
        · exfalso
          have : 4 * t = 4 * (a₁ ^ 2 + (D₀ : ℤ) * (b₁ ^ 2 + b₁) + ((D₀ / 4 : ℕ) : ℤ)) + 3 := by
            rw [h4t, hD₀_z]; ring
          omega
        · exfalso
          have : 4 * t = 4 * (a₁ ^ 2 + a₁ + (D₀ : ℤ) * b₁ ^ 2) + 1 := by
            rw [h4t]; ring
          omega
        · exact ⟨a₁ - (D₀ : ℤ) * b₁ - 2 * ((D₀ / 4 : ℕ) : ℤ) - 1, by rw [hD₀_z]; ring⟩
      obtain ⟨m, hm⟩ := hpar
      refine ⟨m, b, ?_⟩
      have ha_c : (a : ℂ) = 2 * (p : ℂ) := by exact_mod_cast ha
      have hb_c : (b : ℂ) = 2 * (q : ℂ) := by exact_mod_cast hb
      have hm_c : (a : ℂ) - (D₀ : ℂ) * (b : ℂ) = 2 * (m : ℂ) := by exact_mod_cast hm
      rw [hzq]
      linear_combination -(1 / 2 : ℂ) * ha_c -
        (1 / 2 : ℂ) * (Complex.I * (Real.sqrt D₀ : ℂ)) * hb_c + (1 / 2 : ℂ) * hm_c
    · have hb₀_ex : ∃ b₀ : ℤ, (b₀ : ℚ) = 4 * q := by
        apply exists_int_of_squarefree_mul_sq hsq
        refine ⟨4 * t - a ^ 2, ?_⟩
        push_cast
        rw [ha, ht, hD₀_eq]
        push_cast
        ring
      obtain ⟨b₀, hb₀⟩ := hb₀_ex
      have h4t_q : ((4 * t : ℤ) : ℚ) = ((a ^ 2 + (m₀ : ℤ) * b₀ ^ 2 : ℤ) : ℚ) := by
        push_cast
        rw [ha, hb₀, ht, hD₀_eq]
        push_cast
        ring
      have h4t : 4 * t = a ^ 2 + (m₀ : ℤ) * b₀ ^ 2 := Int.cast_injective h4t_q
      rcases Int.even_or_odd' b₀ with ⟨b, rfl | rfl⟩
      · rcases Int.even_or_odd' a with ⟨a₁, rfl | rfl⟩
        · refine ⟨a₁ - 2 * (m₀ : ℤ) * b, b, ?_⟩
          have hp_c : (p : ℂ) = (a₁ : ℂ) := by
            have : p = (a₁ : ℚ) := by push_cast at ha; linarith
            exact_mod_cast this
          have hq_c : (b : ℂ) = 2 * (q : ℂ) := by
            have : (b : ℚ) = 2 * q := by push_cast at hb₀; linarith
            exact_mod_cast this
          have hD₀_c : (D₀ : ℂ) = 4 * (m₀ : ℂ) := by exact_mod_cast hD₀_eq
          rw [hzq, hp_c]
          push_cast
          linear_combination -(1 / 2 : ℂ) * (Complex.I * (Real.sqrt D₀ : ℂ)) * hq_c -
            (1 / 2 : ℂ) * (b : ℂ) * hD₀_c
        · exfalso
          have : 4 * t = 4 * (a₁ ^ 2 + a₁ + (m₀ : ℤ) * b ^ 2) + 1 := by
            rw [h4t]; ring
          omega
      · exfalso
        rcases Int.even_or_odd' a with ⟨a₁, rfl | rfl⟩
        · have : 4 * t = 4 * (a₁ ^ 2 + (m₀ : ℤ) * (b ^ 2 + b)) + (m₀ : ℤ) := by
            rw [h4t]; ring
          omega
        · have : 4 * t = 4 * (a₁ ^ 2 + a₁ + (m₀ : ℤ) * (b ^ 2 + b)) + (m₀ : ℤ) + 1 := by
            rw [h4t]; ring
          omega
  · intro hz
    obtain ⟨m, n, hmn⟩ := (mem_quadOrder_iff hD₀ z.1).mp hz
    have hω_mem : ω ∈ quadField D₀ :=
      quadOrder_subset_quadField hD₀ (Subring.subset_closure (Set.mem_singleton _))
    let ωK : quadField D₀ := ⟨ω, hω_mem⟩
    have hω_int : IsIntegral ℤ ωK := by
      let P : Polynomial ℤ :=
        Polynomial.X ^ 2 + (Polynomial.C (-(D₀ : ℤ)) * Polynomial.X + Polynomial.C (k : ℤ))
      refine ⟨P, ?_, ?_⟩
      · refine (Polynomial.monic_X_pow 2).add_of_left ?_
        rw [Polynomial.degree_X_pow]
        refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
        · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
          have h1 : (Polynomial.C (-(D₀ : ℤ))).degree ≤ 0 := Polynomial.degree_C_le
          have h2 : (Polynomial.X : Polynomial ℤ).degree = 1 := Polynomial.degree_X
          rw [h2]
          exact lt_of_le_of_lt (add_le_add h1 le_rfl)
            (show (0 : WithBot ℕ) + 1 < (2 : WithBot ℕ) by decide)
        · exact lt_of_le_of_lt Polynomial.degree_C_le
            (show (0 : WithBot ℕ) < (2 : WithBot ℕ) by decide)
      · apply Subtype.ext
        have hcomp : (quadField D₀).val.toRingHom.comp (algebraMap ℤ (quadField D₀)) =
            algebraMap ℤ ℂ :=
          RingHom.ext_int _ _
        change (quadField D₀).val.toRingHom
          (Polynomial.eval₂ (algebraMap ℤ (quadField D₀)) ωK P) = 0
        rw [Polynomial.hom_eval₂, hcomp]
        have hval : (quadField D₀).val.toRingHom ωK = ω := rfl
        rw [hval]
        simp only [P, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
          Polynomial.eval₂_X, Polynomial.eval₂_C]
        simp only [eq_intCast]
        push_cast
        linear_combination quadOmega_sq hD₀
    have hz_eq : z = (m : quadField D₀) + (n : quadField D₀) * ωK := by
      apply Subtype.ext
      simpa [ωK, ω] using hmn
    rw [hz_eq]
    exact IsIntegral.add (isIntegral_intCast m) (IsIntegral.mul (isIntegral_intCast n) hω_int)

private def quadOrderEquivQuadInt {D₀ : ℕ} (hD₀ : IsNegFundDisc D₀) :
    quadOrder D₀ ≃+* quadInt D₀ where
  toFun x :=
    ⟨⟨(x : ℂ), quadOrder_subset_quadField hD₀ x.2⟩,
      (isIntegral_quadField_iff_mem_quadOrder hD₀ _).mpr x.2⟩
  invFun y :=
    ⟨((y : quadField D₀) : ℂ),
      (isIntegral_quadField_iff_mem_quadOrder hD₀ (y : quadField D₀)).mp y.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_mul' _ _ := Subtype.ext (Subtype.ext rfl)
  map_add' _ _ := Subtype.ext (Subtype.ext rfl)

private lemma card_units_quadOrder_eq {D₀ : ℕ} (hD₀ : IsNegFundDisc D₀)
    (S : Finset (ℤ × ℤ))
    (hS : ∀ p : ℤ × ℤ, p ∈ S ↔
      p.1 ^ 2 + (D₀ : ℤ) * p.2 ^ 2 = 4 ∧ (p.1 - (D₀ : ℤ) * p.2) % 2 = 0) :
    Nat.card ((quadOrder D₀)ˣ) = S.card := by
  have hD₁ : 1 ≤ D₀ := by have := isNegFundDisc_three_le hD₀; omega
  let ω : ℂ := ((D₀ : ℂ) + Complex.I * (Real.sqrt D₀ : ℂ)) / 2
  let k : ℕ := D₀ * (D₀ + 1) / 4
  have hk_z : 4 * (k : ℤ) = (D₀ : ℤ) * ((D₀ : ℤ) + 1) := by
    exact_mod_cast isNegFundDisc_four_dvd hD₀
  have hmem : ∀ p : S,
      (((p.1.1 : ℂ) + (p.1.2 : ℂ) * (Complex.I * (Real.sqrt D₀ : ℂ))) / 2) ∈ quadOrder D₀ := by
    intro p
    have hpar : (p.1.1 - (D₀ : ℤ) * p.1.2) % 2 = 0 := ((hS p.1).mp p.2).2
    rw [mem_quadOrder_iff hD₀]
    refine ⟨(p.1.1 - (D₀ : ℤ) * p.1.2) / 2, p.1.2, ?_⟩
    have hm : 2 * ((p.1.1 - (D₀ : ℤ) * p.1.2) / 2) = p.1.1 - (D₀ : ℤ) * p.1.2 := by omega
    have hm_c : 2 * (((p.1.1 - (D₀ : ℤ) * p.1.2) / 2 : ℤ) : ℂ) =
        (p.1.1 : ℂ) - (D₀ : ℂ) * (p.1.2 : ℂ) := by exact_mod_cast hm
    linear_combination -(1 / 2 : ℂ) * hm_c
  let f : S → (quadOrder D₀)ˣ := fun p =>
    let val : quadOrder D₀ :=
      ⟨((p.1.1 : ℂ) + (p.1.2 : ℂ) * (Complex.I * (Real.sqrt D₀ : ℂ))) / 2, hmem p⟩
    have hmul : val * orderConj D₀ val = 1 := by
      apply Subtype.ext
      change (((p.1.1 : ℂ) + (p.1.2 : ℂ) * (Complex.I * (Real.sqrt D₀ : ℂ))) / 2) *
        starRingEnd ℂ (((p.1.1 : ℂ) + (p.1.2 : ℂ) * (Complex.I * (Real.sqrt D₀ : ℂ))) / 2) = 1
      have hconj :
          starRingEnd ℂ (((p.1.1 : ℂ) + (p.1.2 : ℂ) * (Complex.I * (Real.sqrt D₀ : ℂ))) / 2) =
            ((p.1.1 : ℂ) - (p.1.2 : ℂ) * (Complex.I * (Real.sqrt D₀ : ℂ))) / 2 := by
        simp only [map_div₀, map_add, map_mul, map_intCast, map_ofNat, Complex.conj_I,
          Complex.conj_ofReal]
        ring
      rw [hconj]
      have hnorm : (p.1.1 : ℂ) ^ 2 + (D₀ : ℂ) * (p.1.2 : ℂ) ^ 2 = 4 := by
        exact_mod_cast ((hS p.1).mp p.2).1
      linear_combination -(1 / 4 : ℂ) * (p.1.2 : ℂ) ^ 2 * quadAlpha_sq D₀ + (1 / 4 : ℂ) * hnorm
    ⟨val, orderConj D₀ val, hmul, by rw [mul_comm]; exact hmul⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro p₁ p₂ hp
      have hval : (((p₁.1.1 : ℂ) + (p₁.1.2 : ℂ) * (Complex.I * (Real.sqrt D₀ : ℂ))) / 2) =
          (((p₂.1.1 : ℂ) + (p₂.1.2 : ℂ) * (Complex.I * (Real.sqrt D₀ : ℂ))) / 2) :=
        congr_arg (fun u : (quadOrder D₀)ˣ => (u.val : ℂ)) hp
      have h2 : (((p₁.1.1 : ℚ) : ℂ) + ((p₁.1.2 : ℚ) : ℂ) * (Complex.I * (Real.sqrt D₀ : ℂ))) =
          (((p₂.1.1 : ℚ) : ℂ) + ((p₂.1.2 : ℚ) : ℂ) * (Complex.I * (Real.sqrt D₀ : ℂ))) := by
        push_cast
        linear_combination 2 * hval
      obtain ⟨h1, h2'⟩ := quadField_basis_unique D₀ hD₁ p₁.1.1 p₁.1.2 p₂.1.1 p₂.1.2 h2
      apply Subtype.ext
      exact Prod.ext (Int.cast_injective h1) (Int.cast_injective h2')
    · intro u
      obtain ⟨m₁, n₁, hu1⟩ := (mem_quadOrder_iff hD₀ (u.val : ℂ)).mp u.val.2
      obtain ⟨m₂, n₂, hu2⟩ := (mem_quadOrder_iff hD₀ (u.inv : ℂ)).mp u.inv.2
      have hmul_star : ∀ (m n : ℤ),
          ((m : ℂ) + (n : ℂ) * ω) * starRingEnd ℂ ((m : ℂ) + (n : ℂ) * ω) =
            ((m ^ 2 + (D₀ : ℤ) * m * n + (k : ℤ) * n ^ 2 : ℤ) : ℂ) := by
        intro m n
        have hω_conj : starRingEnd ℂ ω = (D₀ : ℂ) - ω := by
          simp only [ω, map_div₀, map_add, map_natCast, map_mul, map_ofNat, Complex.conj_I,
            Complex.conj_ofReal]
          ring
        have hstar : starRingEnd ℂ ((m : ℂ) + (n : ℂ) * ω) =
            (m : ℂ) + (n : ℂ) * ((D₀ : ℂ) - ω) := by
          simp only [map_add, map_mul, map_intCast, hω_conj]
        rw [hstar]
        push_cast
        linear_combination -(n : ℂ) ^ 2 * quadOmega_sq hD₀
      let N₁ : ℤ := m₁ ^ 2 + (D₀ : ℤ) * m₁ * n₁ + (k : ℤ) * n₁ ^ 2
      let N₂ : ℤ := m₂ ^ 2 + (D₀ : ℤ) * m₂ * n₂ + (k : ℤ) * n₂ ^ 2
      have hN1_4 : 4 * N₁ = (2 * m₁ + (D₀ : ℤ) * n₁) ^ 2 + (D₀ : ℤ) * n₁ ^ 2 := by
        dsimp only [N₁]
        linear_combination n₁ ^ 2 * hk_z
      have hN2_4 : 4 * N₂ = (2 * m₂ + (D₀ : ℤ) * n₂) ^ 2 + (D₀ : ℤ) * n₂ ^ 2 := by
        dsimp only [N₂]
        linear_combination n₂ ^ 2 * hk_z
      have hN1_nn : 0 ≤ N₁ := by
        have : 0 ≤ (D₀ : ℤ) := Nat.cast_nonneg D₀
        nlinarith [sq_nonneg (2 * m₁ + (D₀ : ℤ) * n₁), sq_nonneg n₁]
      have hN2_nn : 0 ≤ N₂ := by
        have : 0 ≤ (D₀ : ℤ) := Nat.cast_nonneg D₀
        nlinarith [sq_nonneg (2 * m₂ + (D₀ : ℤ) * n₂), sq_nonneg n₂]
      have hprod_c : ((N₁ * N₂ : ℤ) : ℂ) = (1 : ℂ) := by
        have huv : (u.val : ℂ) * (u.inv : ℂ) = 1 :=
          congr_arg Subtype.val u.val_inv
        calc ((N₁ * N₂ : ℤ) : ℂ)
            = (N₁ : ℂ) * (N₂ : ℂ) := by push_cast; rfl
          _ = ((u.val : ℂ) * starRingEnd ℂ (u.val : ℂ)) *
                ((u.inv : ℂ) * starRingEnd ℂ (u.inv : ℂ)) := by
              rw [hu1, hu2, hmul_star m₁ n₁, hmul_star m₂ n₂]
          _ = ((u.val : ℂ) * (u.inv : ℂ)) *
                starRingEnd ℂ ((u.val : ℂ) * (u.inv : ℂ)) := by
              rw [map_mul]; ring
          _ = 1 := by rw [huv, map_one, mul_one]
      have hprod : N₁ * N₂ = 1 := by exact_mod_cast hprod_c
      have hN1_eq : N₁ = 1 := by
        have h1 : 1 ≤ N₁ := by
          by_contra h
          have : N₁ = 0 := by omega
          rw [this, zero_mul] at hprod
          norm_num at hprod
        have h2 : 1 ≤ N₂ := by
          by_contra h
          have : N₂ = 0 := by omega
          rw [this, mul_zero] at hprod
          norm_num at hprod
        nlinarith
      let a₁ : ℤ := 2 * m₁ + (D₀ : ℤ) * n₁
      have hp_mem : (a₁, n₁) ∈ S := by
        rw [hS]
        refine ⟨by dsimp only [a₁]; linarith, ?_⟩
        have : a₁ - (D₀ : ℤ) * n₁ = 2 * m₁ := by dsimp only [a₁]; ring
        rw [this]
        omega
      refine ⟨⟨(a₁, n₁), hp_mem⟩, ?_⟩
      apply Units.ext
      apply Subtype.ext
      change (((a₁ : ℂ) + (n₁ : ℂ) * (Complex.I * (Real.sqrt D₀ : ℂ))) / 2) = (u.val : ℂ)
      rw [hu1]
      simp only [a₁]
      push_cast
      ring
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card, Fintype.card_coe]

theorem quadField_ringOfIntegers_eq :
    (∀ D : ℕ, 1 ≤ D →
      NumberField (quadField D) ∧
      Module.finrank ℚ (quadField D) = 2 ∧
      (∀ z : ℂ, z ∈ quadField D ↔
        ∃ p q : ℚ, z = (p : ℂ) + (q : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) ∧
      (∀ p₁ q₁ p₂ q₂ : ℚ,
        (p₁ : ℂ) + (q₁ : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) =
          (p₂ : ℂ) + (q₂ : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) →
        p₁ = p₂ ∧ q₁ = q₂) ∧
      (∀ (a b : ℚ) (z : quadField D),
        (z : ℂ) = ((a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 →
        ((quadFieldConj D z : quadField D) : ℂ) =
          ((a : ℂ) - (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 ∧
        Algebra.norm ℚ z = (a ^ 2 + (D : ℚ) * b ^ 2) / 4) ∧
      (∀ f : ℕ, 1 ≤ f → quadField (f ^ 2 * D) = quadField D)) ∧
    (∀ D₀ : ℕ, IsNegFundDisc D₀ →
      (∃ e : quadOrder D₀ ≃+* quadInt D₀,
        ∀ x : quadOrder D₀,
          ((algebraMap (quadInt D₀) (quadField D₀) (e x) : quadField D₀) : ℂ) = (x : ℂ)) ∧
      (∀ z : ℂ, z ∈ quadOrder D₀ ↔
        ∃ m n : ℤ, z = (m : ℂ) + (n : ℂ) * (((D₀ : ℂ) + Complex.I * (Real.sqrt D₀ : ℂ)) / 2))) ∧
    (∀ D₀ : ℕ, IsNegFundDisc D₀ →
      Nat.card ((quadInt D₀)ˣ) ∈ ({2, 4, 6} : Set ℕ) ∧
      (D₀ = 3 → Nat.card ((quadInt D₀)ˣ) = 6) ∧
      (D₀ = 4 → Nat.card ((quadInt D₀)ˣ) = 4) ∧
      (4 < D₀ → Nat.card ((quadInt D₀)ˣ) = 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro D hD
    refine ⟨inferInstance, quadField_finrank D hD, mem_quadField_iff D hD,
      quadField_basis_unique D hD, quadField_conj_and_norm D hD,
      fun f hf => quadField_mul_sq D f hf⟩
  · intro D₀ hD₀
    exact ⟨⟨quadOrderEquivQuadInt hD₀, fun _ => rfl⟩, mem_quadOrder_iff hD₀⟩
  · intro D₀ hD₀
    have hcard_eq : Nat.card ((quadInt D₀)ˣ) = Nat.card ((quadOrder D₀)ˣ) :=
      (Nat.card_congr (Units.mapEquiv (quadOrderEquivQuadInt hD₀).toMulEquiv).toEquiv).symm
    have h3 : D₀ = 3 → Nat.card ((quadInt D₀)ˣ) = 6 := by
      rintro rfl
      rw [hcard_eq]
      let S : Finset (ℤ × ℤ) := {(2, 0), (-2, 0), (1, 1), (1, -1), (-1, 1), (-1, -1)}
      have hS : ∀ p : ℤ × ℤ, p ∈ S ↔
          p.1 ^ 2 + (3 : ℤ) * p.2 ^ 2 = 4 ∧ (p.1 - (3 : ℤ) * p.2) % 2 = 0 := by
        rintro ⟨a, b⟩
        simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
            norm_num
        · rintro ⟨hnorm, _⟩
          have hb_lo : -1 ≤ b := by nlinarith
          have hb_hi : b ≤ 1 := by nlinarith
          have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
          rcases hb with rfl | rfl | rfl
          · have hfac : (a - 1) * (a + 1) = 0 := by linarith
            rcases mul_eq_zero.mp hfac with ha | ha
            · have : a = 1 := by omega
              subst this; simp
            · have : a = -1 := by omega
              subst this; simp
          · have hfac : (a - 2) * (a + 2) = 0 := by linarith
            rcases mul_eq_zero.mp hfac with ha | ha
            · have : a = 2 := by omega
              subst this; simp
            · have : a = -2 := by omega
              subst this; simp
          · have hfac : (a - 1) * (a + 1) = 0 := by linarith
            rcases mul_eq_zero.mp hfac with ha | ha
            · have : a = 1 := by omega
              subst this; simp
            · have : a = -1 := by omega
              subst this; simp
      rw [card_units_quadOrder_eq hD₀ S hS]
      decide
    have h4 : D₀ = 4 → Nat.card ((quadInt D₀)ˣ) = 4 := by
      rintro rfl
      rw [hcard_eq]
      let S : Finset (ℤ × ℤ) := {(2, 0), (-2, 0), (0, 1), (0, -1)}
      have hS : ∀ p : ℤ × ℤ, p ∈ S ↔
          p.1 ^ 2 + (4 : ℤ) * p.2 ^ 2 = 4 ∧ (p.1 - (4 : ℤ) * p.2) % 2 = 0 := by
        rintro ⟨a, b⟩
        simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
        · rintro ⟨hnorm, _⟩
          have hb_lo : -1 ≤ b := by nlinarith
          have hb_hi : b ≤ 1 := by nlinarith
          have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
          rcases hb with rfl | rfl | rfl
          · have ha : a = 0 := by nlinarith
            subst ha; simp
          · have hfac : (a - 2) * (a + 2) = 0 := by linarith
            rcases mul_eq_zero.mp hfac with ha | ha
            · have : a = 2 := by omega
              subst this; simp
            · have : a = -2 := by omega
              subst this; simp
          · have ha : a = 0 := by nlinarith
            subst ha; simp
      rw [card_units_quadOrder_eq hD₀ S hS]
      decide
    have hgt : 4 < D₀ → Nat.card ((quadInt D₀)ˣ) = 2 := by
      intro hlt
      rw [hcard_eq]
      let S : Finset (ℤ × ℤ) := {(2, 0), (-2, 0)}
      have hS : ∀ p : ℤ × ℤ, p ∈ S ↔
          p.1 ^ 2 + (D₀ : ℤ) * p.2 ^ 2 = 4 ∧ (p.1 - (D₀ : ℤ) * p.2) % 2 = 0 := by
        rintro ⟨a, b⟩
        simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
        · rintro ⟨hnorm, _⟩
          have hD5 : (5 : ℤ) ≤ (D₀ : ℤ) := by omega
          have hb : b = 0 := by
            by_contra hbne
            have hb2 : 1 ≤ b ^ 2 := by
              have : b ≤ -1 ∨ 1 ≤ b := by omega
              rcases this with h | h <;> nlinarith
            nlinarith [sq_nonneg a]
          subst hb
          have hfac : (a - 2) * (a + 2) = 0 := by linarith
          rcases mul_eq_zero.mp hfac with ha | ha
          · have : a = 2 := by omega
            subst this; simp
          · have : a = -2 := by omega
            subst this; simp
      rw [card_units_quadOrder_eq hD₀ S hS]
      decide
    refine ⟨?_, h3, h4, hgt⟩
    have hge3 : 3 ≤ D₀ := isNegFundDisc_three_le hD₀
    rcases (show D₀ = 3 ∨ D₀ = 4 ∨ 4 < D₀ by omega) with h | h | h
    · simp [h3 h]
    · simp [h4 h]
    · simp [hgt h]

end Cl3DhN2Lattice
end
