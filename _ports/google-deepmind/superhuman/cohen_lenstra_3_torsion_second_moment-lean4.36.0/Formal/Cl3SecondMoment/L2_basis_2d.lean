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
import Formal.Cl3SecondMoment.D_lattice_geom
import Formal.Cl3SecondMoment.L2_succ_minima_attained

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private def unimodularBasis {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (e : Module.Basis (Fin 2) R M) (a b c d : R) (hdet : a * d - b * c = 1) :
    Module.Basis (Fin 2) R M :=
  Module.Basis.ofEquivFun
    { toFun := fun x =>
        ![d * e.repr x 0 - b * e.repr x 1, -c * e.repr x 0 + a * e.repr x 1]
      invFun := fun y =>
        (y 0 * a + y 1 * b) • e 0 + (y 0 * c + y 1 * d) • e 1
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [map_add] <;> ring
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp [map_smul] <;> ring
      left_inv := fun x => by
        have hx := e.sum_repr x
        rw [Fin.sum_univ_two] at hx
        have h0 : (d * e.repr x 0 - b * e.repr x 1) * a +
            (-c * e.repr x 0 + a * e.repr x 1) * b = e.repr x 0 := by
          linear_combination e.repr x 0 * hdet
        have h1 : (d * e.repr x 0 - b * e.repr x 1) * c +
            (-c * e.repr x 0 + a * e.repr x 1) * d = e.repr x 1 := by
          linear_combination e.repr x 1 * hdet
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1]
        exact hx
      right_inv := fun y => by
        ext i
        have hr0 : e.repr ((y 0 * a + y 1 * b) • e 0 + (y 0 * c + y 1 * d) • e 1) 0 =
            y 0 * a + y 1 * b := by
          simp
        have hr1 : e.repr ((y 0 * a + y 1 * b) • e 0 + (y 0 * c + y 1 * d) • e 1) 1 =
            y 0 * c + y 1 * d := by
          simp
        fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, hr0, hr1]
          linear_combination y 0 * hdet
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, hr0, hr1]
          linear_combination y 1 * hdet }

private lemma unimodularBasis_zero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (e : Module.Basis (Fin 2) R M) (a b c d : R) (hdet : a * d - b * c = 1) :
    unimodularBasis e a b c d hdet 0 = a • e 0 + c • e 1 := by
  simp [unimodularBasis]

private lemma unimodularBasis_one {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (e : Module.Basis (Fin 2) R M) (a b c d : R) (hdet : a * d - b * c = 1) :
    unimodularBasis e a b c d hdet 1 = b • e 0 + d • e 1 := by
  simp [unimodularBasis]

private lemma coe_zsmul_eq_rsmul {L : Submodule ℤ (Fin 2 → ℝ)} (k : ℤ) (x : L) :
    ((k • x : L) : Fin 2 → ℝ) = (k : ℝ) • (x : Fin 2 → ℝ) := by
  ext i
  simp [zsmul_eq_mul]

theorem exists_zbasis_attaining_succMinima_2d
    (L : Submodule ℤ (Fin 2 → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (K : Set (Fin 2 → ℝ)) (hK : IsSymmConvexBody K) :
    ∃ b : Module.Basis (Fin 2) ℤ L,
      gaugeNorm K (b 0 : Fin 2 → ℝ) = succMinima L K 1 ∧
      gaugeNorm K (b 1 : Fin 2 → ℝ) = succMinima L K 2 := by
  obtain ⟨⟨_, ⟨hnonneg, heq0, hsmul, htri⟩, _, hK_eq, _, _, _, _⟩,
          ⟨hpos1, hmono, v, hv_li, hv_mem, hv_norm⟩, _⟩ :=
    exists_basis_attaining_succMinima L K (by decide : 1 ≤ 2) hK
  set f1 : Fin 2 → ℝ := v 0
  set v2 : Fin 2 → ℝ := v 1
  have hf1_mem : f1 ∈ L := hv_mem 0
  have hv2_mem : v2 ∈ L := hv_mem 1
  have hf1_norm : gaugeNorm K f1 = succMinima L K 1 := by simpa using hv_norm 0
  have hv2_norm : gaugeNorm K v2 = succMinima L K 2 := by simpa using hv_norm 1
  have hmono12 : succMinima L K 1 ≤ succMinima L K 2 := hmono 1 2 le_rfl (by omega) le_rfl
  have hf1_ne : f1 ≠ 0 := by
    intro h0
    have := (heq0 f1).mpr h0
    linarith
  have hmem_scale : ∀ x ∈ L, ∀ r : ℝ, 0 < r → gaugeNorm K x ≤ r →
      x ∈ (L : Set (Fin 2 → ℝ)) ∩ ((fun y : Fin 2 → ℝ => r • y) '' K) := by
    intro x hxL r hr hle
    refine ⟨hxL, r⁻¹ • x, ?_, smul_inv_smul₀ hr.ne' x⟩
    rw [hK_eq]
    show gaugeNorm K (r⁻¹ • x) ≤ 1
    rw [hsmul, abs_of_pos (inv_pos.mpr hr)]
    exact (inv_mul_le_iff₀ hr).mpr (by simpa using hle)
  have hmin1 : ∀ x ∈ L, x ≠ 0 → succMinima L K 1 ≤ gaugeNorm K x := by
    intro x hxL hxne
    have hr : 0 < gaugeNorm K x :=
      lt_of_le_of_ne (hnonneg x) (Ne.symm (mt (heq0 x).mp hxne))
    have hxS := hmem_scale x hxL (gaugeNorm K x) hr le_rfl
    try unfold succMinima
    refine csInf_le ?_ ?_
    · exact ⟨0, fun r hr' => le_of_lt hr'.1⟩
    · refine ⟨hr, ?_⟩
      have hsub : Submodule.span ℝ ({x} : Set (Fin 2 → ℝ)) ≤
          Submodule.span ℝ ((L : Set (Fin 2 → ℝ)) ∩
            ((fun y : Fin 2 → ℝ => gaugeNorm K x • y) '' K)) :=
        Submodule.span_mono (Set.singleton_subset_iff.mpr hxS)
      calc 1 = Module.finrank ℝ (Submodule.span ℝ ({x} : Set (Fin 2 → ℝ))) :=
            (finrank_span_singleton hxne).symm
        _ ≤ Module.finrank ℝ (Submodule.span ℝ ((L : Set (Fin 2 → ℝ)) ∩
            ((fun y : Fin 2 → ℝ => gaugeNorm K x • y) '' K))) :=
            Submodule.finrank_mono hsub
  have hmin2 : ∀ x ∈ L, LinearIndependent ℝ ![f1, x] → succMinima L K 2 ≤ gaugeNorm K x := by
    intro x hxL hli
    have hxne : x ≠ 0 := by
      have := hli.ne_zero (1 : Fin 2)
      simpa using this
    have hge1 : succMinima L K 1 ≤ gaugeNorm K x := hmin1 x hxL hxne
    have hr : 0 < gaugeNorm K x := lt_of_lt_of_le hpos1 hge1
    try unfold succMinima
    refine csInf_le ?_ ?_
    · exact ⟨0, fun r hr' => le_of_lt hr'.1⟩
    · refine ⟨hr, ?_⟩
      have hrange : Set.range ![f1, x] ⊆ (L : Set (Fin 2 → ℝ)) ∩
          ((fun y : Fin 2 → ℝ => gaugeNorm K x • y) '' K) := by
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact hmem_scale f1 hf1_mem (gaugeNorm K x) hr (hf1_norm.le.trans hge1)
        · exact hmem_scale x hxL (gaugeNorm K x) hr le_rfl
      have hsub := Submodule.span_mono (R := ℝ) hrange
      calc 2 = Fintype.card (Fin 2) := by simp
        _ = Module.finrank ℝ (Submodule.span ℝ (Set.range ![f1, x])) :=
            (finrank_span_eq_card hli).symm
        _ ≤ Module.finrank ℝ (Submodule.span ℝ ((L : Set (Fin 2 → ℝ)) ∩
            ((fun y : Fin 2 → ℝ => gaugeNorm K x • y) '' K))) :=
            Submodule.finrank_mono hsub
  -- Construct an initial ℤ-basis of L
  have : Module.Free ℤ L := ZLattice.module_free ℝ L
  have : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  have hrank : Module.finrank ℤ L = 2 := by
    rw [ZLattice.rank ℝ L, Module.finrank_fin_fun]
  let e : Module.Basis (Fin 2) ℤ L := Module.finBasisOfFinrankEq ℤ L hrank
  -- Show f1 is primitive in L
  let f1L : L := ⟨f1, hf1_mem⟩
  set c₀ : ℤ := e.repr f1L 0
  set c₁ : ℤ := e.repr f1L 1
  have hf1L_eq : c₀ • e 0 + c₁ • e 1 = f1L := by
    have h := e.sum_repr f1L
    rw [Fin.sum_univ_two] at h
    exact h
  set d : ℕ := Int.gcd c₀ c₁
  have hd_eq_one : d = 1 := by
    by_contra hd1
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · have hcz : c₀ = 0 ∧ c₁ = 0 := Int.gcd_eq_zero_iff.mp hd0
      have hf1z : f1L = 0 := by rw [← hf1L_eq, hcz.1, hcz.2]; simp
      exact hf1_ne (congr_arg Subtype.val hf1z)
    · have hd2 : 2 ≤ d := by omega
      have hc₀_dvd : (d : ℤ) ∣ c₀ := Int.gcd_dvd_left c₀ c₁
      have hc₁_dvd : (d : ℤ) ∣ c₁ := Int.gcd_dvd_right c₀ c₁
      obtain ⟨c₀', hc₀'⟩ := hc₀_dvd
      obtain ⟨c₁', hc₁'⟩ := hc₁_dvd
      let f1' : L := c₀' • e 0 + c₁' • e 1
      have hf1L_smul : f1L = (d : ℤ) • f1' := by
        rw [← hf1L_eq, hc₀', hc₁']
        simp only [f1', smul_add, mul_smul]
      have hf1_smul : f1 = (d : ℝ) • (f1' : Fin 2 → ℝ) := by
        have hval := congr_arg Subtype.val hf1L_smul
        rw [coe_zsmul_eq_rsmul, Int.cast_natCast] at hval
        exact hval
      have hf1'_ne : (f1' : Fin 2 → ℝ) ≠ 0 := by
        intro h0
        apply hf1_ne
        rw [hf1_smul, h0, smul_zero]
      have hge1 : succMinima L K 1 ≤ gaugeNorm K (f1' : Fin 2 → ℝ) :=
        hmin1 (f1' : Fin 2 → ℝ) f1'.2 hf1'_ne
      have hnorm_d : succMinima L K 1 = (d : ℝ) * gaugeNorm K (f1' : Fin 2 → ℝ) := by
        rw [← hf1_norm, hf1_smul, hsmul, abs_of_pos (Nat.cast_pos.mpr hdpos)]
      have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      nlinarith
  -- Extend f1L to a ℤ-basis b0 = (f1L, g2L) of L using Bezout's identity
  have hdet0 : c₀ * Int.gcdA c₀ c₁ - (-Int.gcdB c₀ c₁) * c₁ = 1 := by
    have hbez := Int.gcd_eq_gcd_ab c₀ c₁
    change (d : ℤ) = c₀ * Int.gcdA c₀ c₁ + c₁ * Int.gcdB c₀ c₁ at hbez
    rw [hd_eq_one, Nat.cast_one] at hbez
    linear_combination -hbez
  let b0 : Module.Basis (Fin 2) ℤ L :=
    unimodularBasis e c₀ (-Int.gcdB c₀ c₁) c₁ (Int.gcdA c₀ c₁) hdet0
  have hb0_zero : b0 0 = f1L := by
    rw [unimodularBasis_zero, hf1L_eq]
  let g2L : L := b0 1
  -- Express v2 in the basis b0
  let v2L : L := ⟨v2, hv2_mem⟩
  set a₀ : ℤ := b0.repr v2L 0
  set b₀ : ℤ := b0.repr v2L 1
  have hv2L_eq : a₀ • f1L + b₀ • g2L = v2L := by
    have h := b0.sum_repr v2L
    rw [Fin.sum_univ_two, hb0_zero] at h
    exact h
  have hv2_eq : (a₀ : ℝ) • f1 + (b₀ : ℝ) • (g2L : Fin 2 → ℝ) = v2 := by
    have hval := congr_arg Subtype.val hv2L_eq
    simpa only [Submodule.coe_add, coe_zsmul_eq_rsmul] using hval
  have hb₀_ne : b₀ ≠ 0 := by
    intro hb0
    have hdep : (a₀ : ℝ) • v 0 + (-1 : ℝ) • v 1 = 0 := by
      have : (a₀ : ℝ) • f1 = v2 := by simpa [hb0] using hv2_eq
      change (a₀ : ℝ) • f1 + (-1 : ℝ) • v2 = 0
      rw [this, neg_one_smul, add_neg_cancel]
    have hzero := Fintype.linearIndependent_iff.mp hv_li ![(a₀ : ℝ), -1] (by
      simpa [Fin.sum_univ_two] using hdep) 1
    simp at hzero
  -- Adjust sign of v2 so the coefficient of g2 is positive
  set s : ℤ := if 0 < b₀ then 1 else -1
  set a : ℤ := s * a₀
  set b : ℤ := s * b₀
  have hs_abs : |(s : ℝ)| = 1 := by
    simp only [s]
    split_ifs <;> norm_num
  have hs_ne : (s : ℝ) ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hs_abs
    norm_num at hs_abs
  have hb_pos : 1 ≤ b := by
    simp only [b, s]
    split_ifs <;> omega
  have hb_posR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  set v2' : Fin 2 → ℝ := (s : ℝ) • v2
  have hv2'_norm : gaugeNorm K v2' = succMinima L K 2 := by
    rw [hsmul, hs_abs, one_mul, hv2_norm]
  have hv2'_eq : (a : ℝ) • f1 + (b : ℝ) • (g2L : Fin 2 → ℝ) = v2' := by
    dsimp only [v2']
    rw [← hv2_eq, smul_add, smul_smul, smul_smul]
    push_cast [a, b]
    rfl
  -- Choose q ∈ ℤ with |a - b * q| ≤ b / 2
  set q : ℤ := (a + b / 2) / b
  have hrem_bounds : -b ≤ 2 * (a - b * q) ∧ 2 * (a - b * q) ≤ b := by
    have hdiv := Int.mul_ediv_add_emod (a + b / 2) b
    change b * q + (a + b / 2) % b = a + b / 2 at hdiv
    have hmod_nonneg : 0 ≤ (a + b / 2) % b := Int.emod_nonneg _ (by omega)
    have hmod_lt : (a + b / 2) % b < b := Int.emod_lt_of_pos _ (by omega)
    omega
  -- Construct final ℤ-basis b_final = (f1L, g2L + q • f1L)
  let b_final : Module.Basis (Fin 2) ℤ L := unimodularBasis b0 1 q 0 1 (by ring)
  have hbf0 : b_final 0 = f1L := by
    rw [unimodularBasis_zero, one_smul, zero_smul, add_zero, hb0_zero]
  have hbf1 : b_final 1 = q • f1L + g2L := by
    rw [unimodularBasis_one, one_smul, hb0_zero]
  set f2 : Fin 2 → ℝ := (b_final 1 : Fin 2 → ℝ)
  have hf2_eq : f2 = (q : ℝ) • f1 + (g2L : Fin 2 → ℝ) := by
    have hval := congr_arg Subtype.val hbf1
    simpa only [f2, Submodule.coe_add, coe_zsmul_eq_rsmul] using hval
  have hbf2_eq : (b : ℝ) • f2 = v2' - ((a - b * q : ℤ) : ℝ) • f1 := by
    rw [hf2_eq, smul_add, smul_smul, ← hv2'_eq]
    push_cast
    module
  have hf2_repr : f2 = (b : ℝ)⁻¹ • v2' + (-(((a - b * q : ℤ) : ℝ) / (b : ℝ))) • f1 := by
    have h1 := congr_arg ((b : ℝ)⁻¹ • ·) hbf2_eq
    rw [inv_smul_smul₀ hb_posR.ne', smul_sub] at h1
    rw [h1, sub_eq_add_neg]
    congr 1
    rw [smul_smul, ← neg_smul, div_eq_inv_mul]
  -- Upper bound: gaugeNorm K f2 ≤ succMinima L K 2
  have hf2_le : gaugeNorm K f2 ≤ succMinima L K 2 := by
    rcases (by omega : b = 1 ∨ 2 ≤ b) with hb1 | hb2
    · have har : a - b * q = 0 := by omega
      have hf2_v2' : f2 = v2' := by
        rw [hf2_repr, har, hb1]
        simp
      rw [hf2_v2', hv2'_norm]
    · have habs_rem : |((a - b * q : ℤ) : ℝ)| ≤ (b : ℝ) / 2 := by
        rw [abs_le]
        have h1 : (-(b : ℝ)) ≤ 2 * ((a - b * q : ℤ) : ℝ) := by exact_mod_cast hrem_bounds.1
        have h2 : 2 * ((a - b * q : ℤ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hrem_bounds.2
        constructor <;> linarith
      have htri_f2 := htri ((b : ℝ)⁻¹ • v2') ((-(((a - b * q : ℤ) : ℝ) / (b : ℝ))) • f1)
      rw [← hf2_repr, hsmul (b : ℝ)⁻¹ v2', hsmul (-(((a - b * q : ℤ) : ℝ) / (b : ℝ))) f1,
          hv2'_norm, hf1_norm] at htri_f2
      have hterm1 : |(b : ℝ)⁻¹| * succMinima L K 2 ≤ (1 / 2 : ℝ) * succMinima L K 2 := by
        rw [abs_of_pos (inv_pos.mpr hb_posR)]
        have hb2R : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb2
        have hinv : (b : ℝ)⁻¹ ≤ 1 / 2 := by
          rw [one_div]
          exact inv_anti₀ (by norm_num) hb2R
        have hpos2 : 0 ≤ succMinima L K 2 := le_of_lt (lt_of_lt_of_le hpos1 hmono12)
        exact mul_le_mul_of_nonneg_right hinv hpos2
      have hterm2 : |-(((a - b * q : ℤ) : ℝ) / (b : ℝ))| * succMinima L K 1 ≤
          (1 / 2 : ℝ) * succMinima L K 2 := by
        rw [abs_neg, abs_div, abs_of_pos hb_posR]
        have hfrac : |((a - b * q : ℤ) : ℝ)| / (b : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ hb_posR]
          linarith
        calc |((a - b * q : ℤ) : ℝ)| / (b : ℝ) * succMinima L K 1
            ≤ (1 / 2 : ℝ) * succMinima L K 1 :=
              mul_le_mul_of_nonneg_right hfrac (le_of_lt hpos1)
          _ ≤ (1 / 2 : ℝ) * succMinima L K 2 :=
              mul_le_mul_of_nonneg_left hmono12 (by norm_num)
      linarith
  -- Lower bound: succMinima L K 2 ≤ gaugeNorm K f2
  have hf1_f2_li : LinearIndependent ℝ ![f1, f2] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : g 0 • f1 + g 1 • f2 = 0 := by simpa [Fin.sum_univ_two] using hg
    have hmul : ((b : ℝ) * g 0 - g 1 * ((a - b * q : ℤ) : ℝ)) • v 0 +
        (g 1 * (s : ℝ)) • v 1 = 0 := by
      have h1 := congr_arg ((b : ℝ) • ·) hg'
      rw [smul_add, smul_zero, smul_smul, smul_comm (b : ℝ) (g 1) f2, hbf2_eq] at h1
      change ((b : ℝ) * g 0 - g 1 * ((a - b * q : ℤ) : ℝ)) • f1 +
        (g 1 * (s : ℝ)) • v2 = 0
      have h2 : ((b : ℝ) * g 0) • f1 + g 1 • ((s : ℝ) • v2 - ((a - b * q : ℤ) : ℝ) • f1) = 0 := h1
      rw [smul_sub, smul_smul, smul_smul] at h2
      rw [sub_smul, add_comm, ← add_sub_assoc]
      calc (g 1 * (s : ℝ)) • v2 + ((b : ℝ) * g 0) • f1 - (g 1 * ((a - b * q : ℤ) : ℝ)) • f1
          = ((b : ℝ) * g 0) • f1 + ((g 1 * (s : ℝ)) • v2 - (g 1 * ((a - b * q : ℤ) : ℝ)) • f1) := by
            module
        _ = 0 := h2
    have hlin := Fintype.linearIndependent_iff.mp hv_li
      ![(b : ℝ) * g 0 - g 1 * ((a - b * q : ℤ) : ℝ), g 1 * (s : ℝ)]
      (by simpa [Fin.sum_univ_two] using hmul)
    have hg1s : g 1 * (s : ℝ) = 0 := by simpa using hlin 1
    have hg1 : g 1 = 0 := (mul_eq_zero.mp hg1s).resolve_right hs_ne
    have hg0b : (b : ℝ) * g 0 - g 1 * ((a - b * q : ℤ) : ℝ) = 0 := by simpa using hlin 0
    rw [hg1, zero_mul, sub_zero] at hg0b
    have hg0 : g 0 = 0 := (mul_eq_zero.mp hg0b).resolve_left hb_posR.ne'
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
  have hf2_ge : succMinima L K 2 ≤ gaugeNorm K f2 := hmin2 f2 (b_final 1).2 hf1_f2_li
  refine ⟨b_final, ?_, le_antisymm hf2_le hf2_ge⟩
  rw [hbf0]
  exact hf1_norm

end Cl3SecondMoment
end
