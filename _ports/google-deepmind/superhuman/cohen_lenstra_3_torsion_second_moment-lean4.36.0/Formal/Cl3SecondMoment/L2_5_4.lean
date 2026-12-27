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

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma complex_poly_factor (n : ℕ) :
    ∀ g : Polynomial ℂ, g.natDegree = n → g ≠ 0 →
      ∃ α : Fin n → ℂ, ∀ z : ℂ, g.eval z = g.leadingCoeff * ∏ i, (z - α i) := by
  induction n with
  | zero =>
    intro g hdeg _
    refine ⟨Fin.elim0, fun z => ?_⟩
    have hC : g = Polynomial.C g.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hdeg]
      exact Polynomial.eq_C_of_natDegree_eq_zero hdeg
    conv_lhs => rw [hC]
    simp
  | succ n ih =>
    intro g hdeg hg
    have hdeg_pos : 0 < g.degree :=
      Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root g (ne_of_gt hdeg_pos)
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
    have hXr_monic : (Polynomial.X - Polynomial.C r).Monic := Polynomial.monic_X_sub_C r
    have hq_ne : q ≠ 0 := by
      intro h
      rw [h, mul_zero] at hq
      exact hg hq
    have hq_deg : q.natDegree = n := by
      have hmul := Polynomial.natDegree_mul hXr_monic.ne_zero hq_ne
      rw [← hq, hdeg, Polynomial.natDegree_X_sub_C] at hmul
      omega
    have hlc : g.leadingCoeff = q.leadingCoeff := by
      rw [hq, Polynomial.leadingCoeff_mul, hXr_monic.leadingCoeff, one_mul]
    obtain ⟨β, hβ⟩ := ih q hq_deg hq_ne
    refine ⟨Fin.cons r β, fun z => ?_⟩
    rw [hlc]
    conv_lhs => rw [hq]
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      hβ z, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring

private lemma card_Icc_ceil_floor_le (a R : ℝ) (hR : 0 ≤ R) :
    ((Finset.Icc (Int.ceil (a - R)) (Int.floor (a + R))).card : ℝ) ≤ 2 * R + 1 := by
  by_cases h : Int.ceil (a - R) ≤ Int.floor (a + R)
  · have hcard_int :
        ((Finset.Icc (Int.ceil (a - R)) (Int.floor (a + R))).card : ℤ) =
          Int.floor (a + R) + 1 - Int.ceil (a - R) := by
      rw [Int.card_Icc]
      exact Int.toNat_of_nonneg (by omega)
    have hcard_real :
        ((Finset.Icc (Int.ceil (a - R)) (Int.floor (a + R))).card : ℝ) =
          (Int.floor (a + R) : ℝ) + 1 - (Int.ceil (a - R) : ℝ) := by
      have h1 := congr_arg (Int.cast (R := ℝ)) hcard_int
      push_cast at h1
      exact h1
    rw [hcard_real]
    have hfl : (Int.floor (a + R) : ℝ) ≤ a + R := Int.floor_le (a + R)
    have hcl : a - R ≤ (Int.ceil (a - R) : ℝ) := Int.le_ceil (a - R)
    linarith
  · have hemp : Finset.Icc (Int.ceil (a - R)) (Int.floor (a + R)) = ∅ := Finset.Icc_eq_empty h
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    linarith

theorem quartic_sublevel_count (f : Polynomial ℝ) (hf : f.natDegree = 4) (T : ℝ) (hT : 0 < T) :
    Set.Finite {s : ℤ | |f.eval (s : ℝ)| ≤ T} ∧
      (Set.ncard {s : ℤ | |f.eval (s : ℝ)| ≤ T} : ℝ) ≤
        4 * (2 * (T / |f.leadingCoeff|) ^ (1 / 4 : ℝ) + 1) := by
  have hf_ne : f ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hf
    omega
  have hc_pos : 0 < |f.leadingCoeff| := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf_ne)
  let R : ℝ := (T / |f.leadingCoeff|) ^ (1 / 4 : ℝ)
  have hratio_pos : 0 < T / |f.leadingCoeff| := div_pos hT hc_pos
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hratio_pos _
  have hR_pow4 : R ^ 4 = T / |f.leadingCoeff| := by
    dsimp [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hratio_pos.le]
    have h1 : (1 / 4 : ℝ) * (4 : ℕ) = 1 := by norm_num
    rw [h1, Real.rpow_one]
  let g : Polynomial ℂ := f.map Complex.ofRealHom
  have hinj : Function.Injective Complex.ofRealHom := Complex.ofReal_injective
  have hg_deg : g.natDegree = 4 := by
    rw [Polynomial.natDegree_map_eq_of_injective hinj, hf]
  have hg_ne : g ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hg_deg
    omega
  have hg_lc : g.leadingCoeff = (f.leadingCoeff : ℂ) := by
    rw [show g = f.map Complex.ofRealHom from rfl, Polynomial.leadingCoeff_map_of_injective hinj]
    rfl
  have hg_eval : ∀ x : ℝ, g.eval (x : ℂ) = ((f.eval x : ℝ) : ℂ) := by
    intro x
    change (f.map Complex.ofRealHom).eval (Complex.ofRealHom x) = Complex.ofRealHom (f.eval x)
    refine Polynomial.induction_on f ?_ ?_ ?_
    · intro a; simp
    · intro p q hp hq
      rw [Polynomial.map_add, Polynomial.eval_add, Polynomial.eval_add, map_add, hp, hq]
    · intro n a _; simp
  obtain ⟨α, hα⟩ := complex_poly_factor 4 g hg_deg hg_ne
  let B : Finset ℤ :=
    Finset.univ.biUnion
      (fun i : Fin 4 => Finset.Icc (Int.ceil ((α i).re - R)) (Int.floor ((α i).re + R)))
  have hsub : {s : ℤ | |f.eval (s : ℝ)| ≤ T} ⊆ (B : Set ℤ) := by
    intro s hs
    change |f.eval (s : ℝ)| ≤ T at hs
    have hprod_eq : |f.eval (s : ℝ)| = |f.leadingCoeff| * ∏ i : Fin 4, ‖((s : ℝ) : ℂ) - α i‖ := by
      have h1 := congr_arg norm (hα ((s : ℝ) : ℂ))
      rw [hg_eval (s : ℝ), hg_lc, norm_mul, norm_prod, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs] at h1
      exact h1
    have hprod_le : ∏ i : Fin 4, ‖((s : ℝ) : ℂ) - α i‖ ≤ R ^ 4 := by
      rw [hR_pow4, le_div_iff₀' hc_pos, ← hprod_eq]
      exact hs
    have hex : ∃ i : Fin 4, ‖((s : ℝ) : ℂ) - α i‖ ≤ R := by
      by_contra hall
      push Not at hall
      have h0 := hall 0
      have h1 := hall 1
      have h2 := hall 2
      have h3 := hall 3
      have hlt : R ^ 4 < ∏ i : Fin 4, ‖((s : ℝ) : ℂ) - α i‖ := by
        rw [Fin.prod_univ_four]
        have h01 : R * R < ‖((s : ℝ) : ℂ) - α 0‖ * ‖((s : ℝ) : ℂ) - α 1‖ := by nlinarith
        have h23 : R * R < ‖((s : ℝ) : ℂ) - α 2‖ * ‖((s : ℝ) : ℂ) - α 3‖ := by nlinarith
        have hRR : 0 < R * R := by positivity
        nlinarith
      linarith
    obtain ⟨i, hi⟩ := hex
    have hre : |(s : ℝ) - (α i).re| ≤ R := by
      have hsub_re : (((s : ℝ) : ℂ) - α i).re = (s : ℝ) - (α i).re := by simp
      calc |(s : ℝ) - (α i).re| = |(((s : ℝ) : ℂ) - α i).re| := by rw [hsub_re]
        _ ≤ ‖((s : ℝ) : ℂ) - α i‖ := Complex.abs_re_le_norm _
        _ ≤ R := hi
    have hbounds : (α i).re - R ≤ (s : ℝ) ∧ (s : ℝ) ≤ (α i).re + R := by
      have := abs_sub_le_iff.mp hre
      constructor <;> linarith
    simp only [Finset.mem_coe, B, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Icc]
    exact ⟨i, Int.ceil_le.mpr hbounds.1, Int.le_floor.mpr hbounds.2⟩
  refine ⟨B.finite_toSet.subset hsub, ?_⟩
  have hncard : Set.ncard {s : ℤ | |f.eval (s : ℝ)| ≤ T} ≤ B.card := by
    rw [← Set.ncard_coe_finset B]
    exact Set.ncard_le_ncard hsub B.finite_toSet
  calc (Set.ncard {s : ℤ | |f.eval (s : ℝ)| ≤ T} : ℝ)
      ≤ (B.card : ℝ) := by exact_mod_cast hncard
    _ ≤ ((∑ i : Fin 4,
            (Finset.Icc (Int.ceil ((α i).re - R)) (Int.floor ((α i).re + R))).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ = ∑ i : Fin 4,
          ((Finset.Icc (Int.ceil ((α i).re - R)) (Int.floor ((α i).re + R))).card : ℝ) := by
        push_cast
        rfl
    _ ≤ ∑ _i : Fin 4, (2 * R + 1) :=
        Finset.sum_le_sum fun i _ => card_Icc_ceil_floor_le (α i).re R hR_pos.le
    _ = 4 * (2 * R + 1) := by
        simp [Finset.sum_const]
        ring

end Cl3SecondMoment
end
