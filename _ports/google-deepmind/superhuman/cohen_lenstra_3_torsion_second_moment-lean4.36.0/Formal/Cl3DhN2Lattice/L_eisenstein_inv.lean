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
import Formal.Cl3DhN2Lattice.D_psi
import Formal.Cl3DhN2Lattice.D_eisenstein
import Formal.Cl3DhN2Lattice.L_psi_props

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private abbrev SL2Z := Matrix.SpecialLinearGroup (Fin 2) ℤ

private abbrev gammaInftySubgroup : Subgroup SL2Z :=
  Subgroup.zpowers (ModularGroup.T : SL2Z) ⊔ Subgroup.center SL2Z

private abbrev PosCoprime : Type :=
  {p : ℤ × ℤ // Int.gcd p.1 p.2 = 1 ∧ (0 < p.1 ∨ p.1 = 0 ∧ p.2 = 1)}

private def eisTerm (T : ℝ) (z : UpperHalfPlane) (p : ℤ × ℤ) : ℝ :=
  psiT T (z.im / ‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ ^ 2)

private def eisCoprimeTerm (T : ℝ) (z : UpperHalfPlane) (p : ℤ × ℤ) : ℝ :=
  if Int.gcd p.1 p.2 = 1 then eisTerm T z p else 0

private lemma eisTerm_neg (T : ℝ) (z : UpperHalfPlane) (p : ℤ × ℤ) :
    eisTerm T z (-p.1, -p.2) = eisTerm T z p := by
  simp only [eisTerm, Int.cast_neg]
  have h : -((p.1 : ℂ)) * (z : ℂ) + -((p.2 : ℂ)) = -((p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)) := by
    ring
  rw [h, norm_neg]

private lemma eisCoprimeTerm_neg (T : ℝ) (z : UpperHalfPlane) (p : ℤ × ℤ) :
    eisCoprimeTerm T z (-p.1, -p.2) = eisCoprimeTerm T z p := by
  simp only [eisCoprimeTerm, Int.gcd_neg, Int.neg_gcd, eisTerm_neg]

private lemma norm_sq_lin (z : UpperHalfPlane) (p : ℤ × ℤ) :
    ‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ ^ 2 =
      ((p.1 : ℝ) * z.re + (p.2 : ℝ)) ^ 2 + ((p.1 : ℝ) * z.im) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : ((p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)).re = (p.1 : ℝ) * z.re + (p.2 : ℝ) := by
    simp [Complex.add_re, Complex.mul_re]
  have him : ((p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)).im = (p.1 : ℝ) * z.im := by
    simp [Complex.add_im, Complex.mul_im]
  rw [hre, him]
  ring

private lemma eisTerm_support_box (T : ℝ) (hT : 0 < T) (z : UpperHalfPlane) :
    ∃ M N : ℕ, ∀ p : ℤ × ℤ, eisTerm T z p ≠ 0 →
      -(M : ℤ) ≤ p.1 ∧ p.1 ≤ (M : ℤ) ∧ -(N : ℤ) ≤ p.2 ∧ p.2 ≤ (N : ℤ) := by
  have hsupp := (psi_integral_eq.2.2.2.2.2 T hT).2
  have hy : 0 < z.im := z.im_pos
  let Bm : ℝ := 2 * T / z.im + 1
  let Bn : ℝ := (2 * T * z.im + 1) + Bm * |z.re|
  refine ⟨Nat.ceil Bm, Nat.ceil Bn, ?_⟩
  intro p hp
  have hmem : z.im / ‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ ^ 2 ∈ Set.Ioo (1 / (2 * T)) (2 / T) := by
    by_contra hnot
    exact hp (hsupp _ hnot)
  have hlt : 1 / (2 * T) < z.im / ‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ ^ 2 := hmem.1
  have hpos_rhs : 0 < z.im / ‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ ^ 2 :=
    lt_trans (by positivity) hlt
  have hnorm_pos : 0 < ‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : ‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
    rw [h0, div_zero] at hpos_rhs
    exact lt_irrefl 0 hpos_rhs
  have h2T : 0 < 2 * T := by positivity
  have hnorm_lt : ‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ ^ 2 < 2 * T * z.im := by
    rw [div_lt_div_iff₀ h2T hnorm_pos] at hlt
    linarith
  rw [norm_sq_lin] at hnorm_lt
  have hm_sq : ((p.1 : ℝ) * z.im) ^ 2 < 2 * T * z.im := by
    nlinarith [sq_nonneg ((p.1 : ℝ) * z.re + (p.2 : ℝ))]
  have hm_sq2 : (p.1 : ℝ) ^ 2 < 2 * T / z.im := by
    rw [lt_div_iff₀ hy]
    nlinarith
  have hm_abs : |(p.1 : ℝ)| ≤ Bm := by
    have h1 : |(p.1 : ℝ)| ≤ (p.1 : ℝ) ^ 2 + 1 := by
      have : (|(p.1 : ℝ)| - 1 / 2) ^ 2 ≥ 0 := sq_nonneg _
      nlinarith [sq_abs (p.1 : ℝ)]
    linarith
  have hlin_sq : ((p.1 : ℝ) * z.re + (p.2 : ℝ)) ^ 2 < 2 * T * z.im := by
    nlinarith [sq_nonneg ((p.1 : ℝ) * z.im)]
  have hlin_abs : |(p.1 : ℝ) * z.re + (p.2 : ℝ)| ≤ 2 * T * z.im + 1 := by
    have : (|(p.1 : ℝ) * z.re + (p.2 : ℝ)| - 1 / 2) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith [sq_abs ((p.1 : ℝ) * z.re + (p.2 : ℝ))]
  have hn_abs : |(p.2 : ℝ)| ≤ Bn := by
    have htri : |(p.2 : ℝ)| ≤ |(p.1 : ℝ) * z.re + (p.2 : ℝ)| + |(p.1 : ℝ) * z.re| := by
      have := abs_sub ((p.1 : ℝ) * z.re + (p.2 : ℝ)) ((p.1 : ℝ) * z.re)
      simpa [add_sub_cancel_left] using this
    rw [abs_mul] at htri
    have hmul : |(p.1 : ℝ)| * |z.re| ≤ Bm * |z.re| :=
      mul_le_mul_of_nonneg_right hm_abs (abs_nonneg _)
    linarith
  have hM : |(p.1 : ℝ)| ≤ (Nat.ceil Bm : ℝ) := hm_abs.trans (Nat.le_ceil Bm)
  have hN : |(p.2 : ℝ)| ≤ (Nat.ceil Bn : ℝ) := hn_abs.trans (Nat.le_ceil Bn)
  rw [abs_le] at hM hN
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact_mod_cast hM.1
  · exact_mod_cast hM.2
  · exact_mod_cast hN.1
  · exact_mod_cast hN.2

private lemma sum_Icc_neg_eq (f : ℤ → ℝ) (M : ℕ) :
    ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f m =
      f 0 + (∑ k ∈ Finset.range M, f ((k + 1 : ℕ) : ℤ)) +
        (∑ k ∈ Finset.range M, f (-((k + 1 : ℕ) : ℤ))) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h1 : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
        insert (-((M + 1 : ℕ) : ℤ))
          (insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) (M : ℤ))) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [h1, Finset.sum_insert, Finset.sum_insert, ih, Finset.sum_range_succ,
      Finset.sum_range_succ]
    · ring
    · simp only [Finset.mem_Icc]; omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]; omega

private lemma eisenstein_eq_half_tsum (T : ℝ) (hT : 0 < T) (z : UpperHalfPlane) :
    eisenstein T z = (1 / 2 : ℝ) * ∑' p : ℤ × ℤ, eisCoprimeTerm T z p := by
  obtain ⟨M, N, hbox⟩ := eisTerm_support_box T hT z
  have hzero : ∀ p : ℤ × ℤ,
      p ∉ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ) →
      eisCoprimeTerm T z p = 0 := by
    intro p hp
    simp only [eisCoprimeTerm]
    split_ifs
    · by_contra hne
      obtain ⟨h1, h2, h3, h4⟩ := hbox p hne
      exact hp (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, Finset.mem_Icc.mpr ⟨h3, h4⟩⟩)
    · rfl
  let h : ℤ → ℝ := fun m => ∑' n : ℤ, eisCoprimeTerm T z (m, n)
  have h_eq_sum : ∀ m : ℤ, h m = ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), eisCoprimeTerm T z (m, n) := by
    intro m
    refine tsum_eq_sum fun n hn => ?_
    simp only [eisCoprimeTerm]
    split_ifs
    · by_contra hne
      obtain ⟨_, _, h3, h4⟩ := hbox (m, n) hne
      exact hn (Finset.mem_Icc.mpr ⟨h3, h4⟩)
    · rfl
  have h_even : ∀ m : ℤ, h (-m) = h m := by
    intro m
    dsimp only [h]
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n => ?_
    simpa using eisCoprimeTerm_neg T z (m, n)
  have h0 : h 0 = 2 * psiT T z.im := by
    dsimp only [h]
    have hsupp0 : ∀ n : ℤ, n ∉ ({(1 : ℤ), -1} : Finset ℤ) → eisCoprimeTerm T z (0, n) = 0 := by
      intro n hn
      simp only [eisCoprimeTerm, Int.gcd_zero_left]
      split_ifs with h1
      · exfalso
        rcases Int.natAbs_eq_iff.mp h1 with rfl | rfl <;> simp at hn
      · rfl
    rw [tsum_eq_sum hsupp0, Finset.sum_pair (by decide : (1 : ℤ) ≠ -1)]
    have hp1 : eisCoprimeTerm T z (0, 1) = psiT T z.im := by
      simp [eisCoprimeTerm, eisTerm]
    have hm1 : eisCoprimeTerm T z (0, -1) = psiT T z.im := by
      simp [eisCoprimeTerm, eisTerm]
    rw [hp1, hm1]
    ring
  have htsum_prod : ∑' p : ℤ × ℤ, eisCoprimeTerm T z p =
      2 * psiT T z.im + 2 * ∑ k ∈ Finset.range M, h ((k + 1 : ℕ) : ℤ) := by
    rw [tsum_eq_sum hzero, Finset.sum_product]
    have : ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), eisCoprimeTerm T z (m, n) =
        ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), h m :=
      Finset.sum_congr rfl fun m _ => (h_eq_sum m).symm
    rw [this, sum_Icc_neg_eq, h0]
    have hneg_sum : ∑ k ∈ Finset.range M, h (-((k + 1 : ℕ) : ℤ)) =
        ∑ k ∈ Finset.range M, h ((k + 1 : ℕ) : ℤ) :=
      Finset.sum_congr rfl fun k _ => h_even ((k + 1 : ℕ) : ℤ)
    rw [hneg_sum]
    ring
  have hnat_sum :
      (∑' m : ℕ, if 1 ≤ m then
        (∑' n : ℤ, if Nat.Coprime m n.natAbs then
          psiT T (z.im / ‖(m : ℂ) * (z : ℂ) + (n : ℂ)‖ ^ 2)
        else 0)
      else 0) = ∑ k ∈ Finset.range M, h ((k + 1 : ℕ) : ℤ) := by
    have hcongr : ∀ m : ℕ,
        (∑' n : ℤ, if Nat.Coprime m n.natAbs then
          psiT T (z.im / ‖(m : ℂ) * (z : ℂ) + (n : ℂ)‖ ^ 2)
        else 0) = h (m : ℤ) := by
      intro m
      refine tsum_congr fun n => ?_
      simp [eisCoprimeTerm, eisTerm, Int.gcd, Nat.Coprime]
    have hzero_nat : ∀ m : ℕ, m ∉ Finset.range (M + 1) →
        (if 1 ≤ m then h (m : ℤ) else 0) = 0 := by
      intro m hm
      rw [Finset.mem_range] at hm
      split_ifs
      · rw [h_eq_sum]
        refine Finset.sum_eq_zero fun n _ => ?_
        apply hzero
        intro hmem
        have := (Finset.mem_Icc.mp (Finset.mem_product.mp hmem).1).2
        omega
      · rfl
    trans (∑' m : ℕ, if 1 ≤ m then h (m : ℤ) else 0)
    · exact tsum_congr fun m => by split_ifs <;> [exact hcongr m; rfl]
    · rw [tsum_eq_sum hzero_nat, Finset.sum_range_succ']
      simp
  rw [htsum_prod, eisenstein, hnat_sum]
  ring

private lemma sl2_det_eq (γ : SL2Z) :
    γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by
  have h : γ.1.det = 1 := γ.2
  rwa [Matrix.det_fin_two] at h

private lemma sl2_inv_coe (γ : SL2Z) :
    (γ⁻¹).1 = Matrix.of ![![γ.1 1 1, -γ.1 0 1], ![-γ.1 1 0, γ.1 0 0]] := by
  have hdet := sl2_det_eq γ
  let M : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of ![![γ.1 1 1, -γ.1 0 1], ![-γ.1 1 0, γ.1 0 0]]
  have hMdet : M.det = 1 := by
    rw [Matrix.det_fin_two]
    dsimp [M]
    linear_combination hdet
  let g : SL2Z := ⟨M, hMdet⟩
  have hmul : γ * g = 1 := by
    apply Subtype.ext
    change γ.1 * M = 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hdet
    · ring
    · ring
    · linear_combination hdet
  have heq : γ⁻¹ = g := (eq_inv_of_mul_eq_one_right hmul).symm
  rw [heq]

private lemma sl2_T_coe :
    (ModularGroup.T : SL2Z).1 = Matrix.of ![![1, 1], ![0, 1]] := by
  rfl

private lemma sl2_T_zpow_coe (k : ℤ) :
    ((ModularGroup.T : SL2Z) ^ k).1 = Matrix.of ![![1, k], ![0, 1]] := by
  induction k using Int.induction_on with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [zpow_add_one]
    have hmul : (((ModularGroup.T : SL2Z) ^ (n : ℤ) * ModularGroup.T : SL2Z)).1 =
        ((ModularGroup.T : SL2Z) ^ (n : ℤ)).1 * (ModularGroup.T : SL2Z).1 := rfl
    rw [hmul, ih, sl2_T_coe]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  | pred n ih =>
    rw [zpow_sub_one]
    have hTinv : ((ModularGroup.T : SL2Z)⁻¹).1 = Matrix.of ![![1, -1], ![0, 1]] := by
      rw [sl2_inv_coe, sl2_T_coe]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have hmul : (((ModularGroup.T : SL2Z) ^ (-(n : ℤ)) * (ModularGroup.T : SL2Z)⁻¹ : SL2Z)).1 =
        ((ModularGroup.T : SL2Z) ^ (-(n : ℤ))).1 * ((ModularGroup.T : SL2Z)⁻¹).1 := rfl
    rw [hmul, ih, hTinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring

private def negOneSL2 : SL2Z :=
  ⟨Matrix.of ![![-1, 0], ![0, -1]], by
    rw [Matrix.det_fin_two]
    simp⟩

private lemma negOneSL2_mem_center : negOneSL2 ∈ Subgroup.center SL2Z := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Subtype.ext
  change g.1 * negOneSL2.1 = negOneSL2.1 * g.1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [negOneSL2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma mem_gammaInfty_iff (γ : SL2Z) :
    γ ∈ gammaInftySubgroup ↔ γ.1 1 0 = 0 := by
  constructor
  · intro hγ
    let P : Subgroup SL2Z :=
      { carrier := {g : SL2Z | g.1 1 0 = 0}
        one_mem' := by simp
        mul_mem' := by
          intro a b ha hb
          simp only [Set.mem_ofPred_eq] at ha hb ⊢
          change (a.1 * b.1) 1 0 = 0
          simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
        inv_mem' := by
          intro a ha
          simp only [Set.mem_ofPred_eq] at ha ⊢
          rw [sl2_inv_coe]
          simp [ha] }
    have hle : gammaInftySubgroup ≤ P := by
      refine sup_le ?_ ?_
      · rw [Subgroup.zpowers_le]
        change (ModularGroup.T : SL2Z).1 1 0 = 0
        simp
      · intro g hg
        rw [Subgroup.mem_center_iff] at hg
        have hcomm := congrArg (fun x : SL2Z => x.1 0 0) (hg ModularGroup.T)
        change ((ModularGroup.T : SL2Z).1 * g.1) 0 0 = (g.1 * (ModularGroup.T : SL2Z).1) 0 0
          at hcomm
        simp [Matrix.mul_apply, Fin.sum_univ_two] at hcomm
        exact hcomm
    exact hle hγ
  · intro h10
    have hdet := sl2_det_eq γ
    rw [h10, mul_zero, sub_zero] at hdet
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨h00, h11⟩ | ⟨h00, h11⟩
    · have heq : γ = (ModularGroup.T : SL2Z) ^ (γ.1 0 1) := by
        apply Subtype.ext
        rw [sl2_T_zpow_coe]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h00, h10, h11]
      rw [heq]
      exact Subgroup.mem_sup_left (Subgroup.zpow_mem_zpowers _ _)
    · have heq : γ = negOneSL2 * (ModularGroup.T : SL2Z) ^ (-(γ.1 0 1)) := by
        apply Subtype.ext
        change γ.1 = negOneSL2.1 * ((ModularGroup.T : SL2Z) ^ (-(γ.1 0 1))).1
        rw [sl2_T_zpow_coe]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [negOneSL2, Matrix.mul_apply, Fin.sum_univ_two, h00, h10, h11]
      rw [heq]
      exact Subgroup.mul_mem _
        (Subgroup.mem_sup_right negOneSL2_mem_center)
        (Subgroup.mem_sup_left (Subgroup.zpow_mem_zpowers _ _))

private lemma sl2_bottom_gcd (γ : SL2Z) :
    Int.gcd (γ.1 1 0) (γ.1 1 1) = 1 := by
  have hdet := sl2_det_eq γ
  have hd0 : (Int.gcd (γ.1 1 0) (γ.1 1 1) : ℤ) ∣ γ.1 1 0 := Int.gcd_dvd_left _ _
  have hd1 : (Int.gcd (γ.1 1 0) (γ.1 1 1) : ℤ) ∣ γ.1 1 1 := Int.gcd_dvd_right _ _
  have hd : (Int.gcd (γ.1 1 0) (γ.1 1 1) : ℤ) ∣ 1 := by
    have h := dvd_sub (dvd_mul_of_dvd_right hd1 (γ.1 0 0)) (dvd_mul_of_dvd_right hd0 (γ.1 0 1))
    rwa [hdet] at h
  exact Nat.dvd_one.mp (by simpa using Int.natAbs_dvd_natAbs.mpr hd)

private lemma rightRel_gammaInfty_iff (γ₁ γ₂ : SL2Z) :
    QuotientGroup.rightRel gammaInftySubgroup γ₁ γ₂ ↔
      (γ₂.1 1 0 = γ₁.1 1 0 ∧ γ₂.1 1 1 = γ₁.1 1 1) ∨
        (γ₂.1 1 0 = -γ₁.1 1 0 ∧ γ₂.1 1 1 = -γ₁.1 1 1) := by
  rw [QuotientGroup.rightRel_apply, mem_gammaInfty_iff]
  constructor
  · intro hmem
    let h : SL2Z := γ₂ * γ₁⁻¹
    have h10 : h.1 1 0 = 0 := hmem
    have hdet := sl2_det_eq h
    rw [h10, mul_zero, sub_zero] at hdet
    have hγ₂ : γ₂ = h * γ₁ := by simp [h]
    have h20 : γ₂.1 1 0 = h.1 1 1 * γ₁.1 1 0 := by
      rw [hγ₂]
      change (h.1 * γ₁.1) 1 0 = _
      simp [Matrix.mul_apply, Fin.sum_univ_two, h10]
    have h21 : γ₂.1 1 1 = h.1 1 1 * γ₁.1 1 1 := by
      rw [hγ₂]
      change (h.1 * γ₁.1) 1 1 = _
      simp [Matrix.mul_apply, Fin.sum_univ_two, h10]
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨_, h11⟩ | ⟨_, h11⟩
    · left; rw [h20, h21, h11]; simp
    · right; rw [h20, h21, h11]; simp
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · change (γ₂.1 * (γ₁⁻¹).1) 1 0 = 0
      rw [sl2_inv_coe, Matrix.mul_apply, Fin.sum_univ_two]
      simp [h0, h1]
      ring
    · change (γ₂.1 * (γ₁⁻¹).1) 1 0 = 0
      rw [sl2_inv_coe, Matrix.mul_apply, Fin.sum_univ_two]
      simp [h0, h1]
      ring

private def normPair (p : ℤ × ℤ) : ℤ × ℤ :=
  if 0 < p.1 ∨ (p.1 = 0 ∧ p.2 = 1) then p else (-p.1, -p.2)

private lemma normPair_mem (p : ℤ × ℤ) (hp : Int.gcd p.1 p.2 = 1) :
    Int.gcd (normPair p).1 (normPair p).2 = 1 ∧
      (0 < (normPair p).1 ∨ (normPair p).1 = 0 ∧ (normPair p).2 = 1) := by
  dsimp only [normPair]
  split_ifs with h
  · exact ⟨hp, h⟩
  · refine ⟨by simpa [Int.gcd_neg, Int.neg_gcd] using hp, ?_⟩
    rcases lt_trichotomy p.1 0 with hlt | heq | hgt
    · left; omega
    · right
      rw [heq, Int.gcd_zero_left] at hp
      rcases Int.natAbs_eq_iff.mp hp with hp2 | hp2
      · exfalso; exact h (Or.inr ⟨heq, hp2⟩)
      · exact ⟨by omega, by omega⟩
    · exfalso; exact h (Or.inl hgt)

private lemma normPair_neg (p : ℤ × ℤ) (hp : Int.gcd p.1 p.2 = 1) :
    normPair (-p.1, -p.2) = normPair p := by
  rcases p with ⟨a, b⟩
  dsimp only [normPair]
  rcases lt_trichotomy a 0 with hlt | heq | hgt
  · have h1 : 0 < -a ∨ (-a = 0 ∧ -b = 1) := Or.inl (by omega)
    have h2 : ¬(0 < a ∨ (a = 0 ∧ b = 1)) := by omega
    rw [if_pos h1, if_neg h2]
  · subst heq
    simp only [Int.gcd_zero_left] at hp
    rcases Int.natAbs_eq_iff.mp hp with hb | hb
    · have hb' : b = 1 := hb
      subst hb'
      simp
    · have hb' : b = -1 := hb
      subst hb'
      simp
  · have h1 : ¬(0 < -a ∨ (-a = 0 ∧ -b = 1)) := by omega
    have h2 : 0 < a ∨ (a = 0 ∧ b = 1) := Or.inl hgt
    rw [if_neg h1, if_pos h2]
    simp

private def mkSL2OfCoprime (p : PosCoprime) : SL2Z :=
  ⟨Matrix.of ![![Int.gcdB p.1.1 p.1.2, -Int.gcdA p.1.1 p.1.2], ![p.1.1, p.1.2]], by
    have hbez := Int.gcd_eq_gcd_ab p.1.1 p.1.2
    rw [p.2.1] at hbez
    rw [Matrix.det_fin_two]
    change Int.gcdB p.1.1 p.1.2 * p.1.2 - (-Int.gcdA p.1.1 p.1.2) * p.1.1 = 1
    calc
      Int.gcdB p.1.1 p.1.2 * p.1.2 - (-Int.gcdA p.1.1 p.1.2) * p.1.1
          = p.1.1 * Int.gcdA p.1.1 p.1.2 + p.1.2 * Int.gcdB p.1.1 p.1.2 := by ring
      _ = 1 := by simpa using hbez.symm⟩

private def cosetEquivPosCoprime :
    Quotient (QuotientGroup.rightRel gammaInftySubgroup) ≃ PosCoprime where
  toFun := Quotient.lift
    (fun γ : SL2Z =>
      ⟨normPair (γ.1 1 0, γ.1 1 1), normPair_mem _ (sl2_bottom_gcd γ)⟩)
    (by
      intro γ₁ γ₂ hrel
      ext : 1
      rcases (rightRel_gammaInfty_iff γ₁ γ₂).mp hrel with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · simp [h0, h1]
      · simp [h0, h1, normPair_neg (γ₁.1 1 0, γ₁.1 1 1) (sl2_bottom_gcd γ₁)])
  invFun := fun p => Quotient.mk _ (mkSL2OfCoprime p)
  left_inv := by
    intro c
    refine Quotient.inductionOn c fun γ => ?_
    apply Quotient.sound
    refine (rightRel_gammaInfty_iff _ _).mpr ?_
    change (γ.1 1 0 = (normPair (γ.1 1 0, γ.1 1 1)).1 ∧
        γ.1 1 1 = (normPair (γ.1 1 0, γ.1 1 1)).2) ∨
      (γ.1 1 0 = -(normPair (γ.1 1 0, γ.1 1 1)).1 ∧
        γ.1 1 1 = -(normPair (γ.1 1 0, γ.1 1 1)).2)
    dsimp only [normPair]
    split_ifs
    · left; exact ⟨rfl, rfl⟩
    · right; simp
  right_inv := by
    intro p
    ext : 1
    change normPair p.1 = p.1
    dsimp only [normPair]
    exact if_pos p.2.2

private lemma sl2_denom_ne_zero (γ : SL2Z) (z : UpperHalfPlane) :
    ((γ.1 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ.1 1 1 : ℤ) : ℂ) ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  simp [Complex.add_im, Complex.mul_im] at him
  have hc : γ.1 1 0 = 0 := by
    rcases him with hc' | hz
    · exact hc'
    · exact absurd hz (ne_of_gt z.im_pos)
  rw [hc] at h0
  simp at h0
  have hd : γ.1 1 1 = 0 := h0
  have hdet := sl2_det_eq γ
  rw [hc, hd] at hdet
  omega

private lemma sl2_coe_smul (γ : SL2Z) (z : UpperHalfPlane) :
    ((γ • z : UpperHalfPlane) : ℂ) =
      ((γ.1 0 0 : ℂ) * (z : ℂ) + (γ.1 0 1 : ℂ)) /
        ((γ.1 1 0 : ℂ) * (z : ℂ) + (γ.1 1 1 : ℂ)) := by
  rw [UpperHalfPlane.specialLinearGroup_apply]
  simp

private lemma sl2_im_smul (γ : SL2Z) (z : UpperHalfPlane) :
    (γ • z).im = z.im / ‖(γ.1 1 0 : ℂ) * (z : ℂ) + (γ.1 1 1 : ℂ)‖ ^ 2 := by
  have hcoe := sl2_coe_smul γ z
  have him : (γ • z).im = (((γ • z : UpperHalfPlane) : ℂ)).im := rfl
  rw [him, hcoe, Complex.div_im, ← Complex.normSq_eq_norm_sq]
  have hdet : (γ.1 0 0 : ℝ) * (γ.1 1 1 : ℝ) - (γ.1 0 1 : ℝ) * (γ.1 1 0 : ℝ) = 1 := by
    exact_mod_cast sl2_det_eq γ
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im]
  change _ = (z : ℂ).im / Complex.normSq ((γ.1 1 0 : ℂ) * (z : ℂ) + (γ.1 1 1 : ℂ))
  linear_combination
    ((z : ℂ).im / Complex.normSq ((γ.1 1 0 : ℂ) * (z : ℂ) + (γ.1 1 1 : ℂ))) * hdet

private def sl2PairEquiv (γ : SL2Z) : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1 * γ.1 0 0 + p.2 * γ.1 1 0, p.1 * γ.1 0 1 + p.2 * γ.1 1 1)
  invFun p := (p.1 * (γ⁻¹).1 0 0 + p.2 * (γ⁻¹).1 1 0, p.1 * (γ⁻¹).1 0 1 + p.2 * (γ⁻¹).1 1 1)
  left_inv p := by
    rw [sl2_inv_coe]
    have hdet := sl2_det_eq γ
    ext
    · simp; linear_combination p.1 * hdet
    · simp; linear_combination p.2 * hdet
  right_inv p := by
    rw [sl2_inv_coe]
    have hdet := sl2_det_eq γ
    ext
    · simp; linear_combination p.1 * hdet
    · simp; linear_combination p.2 * hdet

private lemma sl2PairEquiv_gcd (γ : SL2Z) (p : ℤ × ℤ) :
    Int.gcd (sl2PairEquiv γ p).1 (sl2PairEquiv γ p).2 = Int.gcd p.1 p.2 := by
  have hdvd : ∀ (g : SL2Z) (q : ℤ × ℤ),
      Int.gcd q.1 q.2 ∣ Int.gcd (sl2PairEquiv g q).1 (sl2PairEquiv g q).2 := by
    intro g q
    have h1 : (Int.gcd q.1 q.2 : ℤ) ∣ (sl2PairEquiv g q).1 :=
      dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left q.1 q.2) _)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right q.1 q.2) _)
    have h2 : (Int.gcd q.1 q.2 : ℤ) ∣ (sl2PairEquiv g q).2 :=
      dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left q.1 q.2) _)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right q.1 q.2) _)
    exact Int.dvd_gcd h1 h2
  refine Nat.dvd_antisymm ?_ (hdvd γ p)
  have h := hdvd γ⁻¹ (sl2PairEquiv γ p)
  have heq : sl2PairEquiv γ⁻¹ (sl2PairEquiv γ p) = p := (sl2PairEquiv γ).left_inv p
  rwa [heq] at h

private def boolPosCoprimeEquiv :
    Bool × PosCoprime ≃ {p : ℤ × ℤ // Int.gcd p.1 p.2 = 1} where
  toFun x :=
    if x.1 then ⟨x.2.1, x.2.2.1⟩
    else ⟨(-x.2.1.1, -x.2.1.2), by simpa [Int.gcd_neg, Int.neg_gcd] using x.2.2.1⟩
  invFun p :=
    if h : 0 < p.1.1 ∨ (p.1.1 = 0 ∧ p.1.2 = 1) then
      (true, ⟨p.1, p.2, h⟩)
    else
      (false, ⟨(-p.1.1, -p.1.2), by
        have hm := normPair_mem p.1 p.2
        simp only [normPair, if_neg h] at hm
        exact hm⟩)
  left_inv x := by
    rcases x with ⟨b, ⟨⟨a, c⟩, hgcd, hpos⟩⟩
    cases b
    · have hnot : ¬(a < 0 ∨ a = 0 ∧ -c = 1) := by
        rcases hpos with h | ⟨h1, h2⟩ <;> omega
      simp [hnot]
    · simp [hpos]
  right_inv p := by
    by_cases h : 0 < p.1.1 ∨ (p.1.1 = 0 ∧ p.1.2 = 1)
    · simp [h]
    · simp [h]

theorem eisenstein_sl2_invariant (T : ℝ) (hT : 0 < T) (z : UpperHalfPlane) :
    (Set.Finite {p : ℤ × ℤ |
        psiT T (z.im / ‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ ^ 2) ≠ 0} ∧
      eisenstein T z =
        (1 / 2 : ℝ) *
          (∑' p : ℤ × ℤ,
            if Int.gcd p.1 p.2 = 1 then
              psiT T (z.im / ‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ ^ 2)
            else 0) ∧
      eisenstein T z =
        (∑' c : Quotient
            (QuotientGroup.rightRel
              (Subgroup.zpowers (ModularGroup.T : Matrix.SpecialLinearGroup (Fin 2) ℤ) ⊔
                Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ))),
          psiT T ((Quotient.out c) • z).im)) ∧
    0 ≤ eisenstein T z ∧
    (∀ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, eisenstein T (γ • z) = eisenstein T z) ∧
    eisenstein T
      ⟨-(starRingEnd ℂ (z : ℂ)),
        lt_of_lt_of_eq z.im_pos
          (((Complex.neg_im _).trans
            ((congrArg Neg.neg (Complex.conj_im (z : ℂ))).trans (neg_neg z.im))).symm)⟩ =
      eisenstein T z ∧
    (z ∈ fundDom → Real.sqrt 3 / 2 ≤ z.im) := by
  have hfin : Set.Finite {p : ℤ × ℤ | eisTerm T z p ≠ 0} := by
    obtain ⟨M, N, hbox⟩ := eisTerm_support_box T hT z
    refine ((Set.finite_Icc (-(M : ℤ)) (M : ℤ)).prod
      (Set.finite_Icc (-(N : ℤ)) (N : ℤ))).subset fun p hp => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hbox p hp
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have hhalf : eisenstein T z = (1 / 2 : ℝ) * ∑' p : ℤ × ℤ, eisCoprimeTerm T z p :=
    eisenstein_eq_half_tsum T hT z
  have hcoset :
      eisenstein T z =
        ∑' c : Quotient (QuotientGroup.rightRel gammaInftySubgroup),
          psiT T ((Quotient.out c) • z).im := by
    have hsub : ∑' p : ℤ × ℤ, eisCoprimeTerm T z p =
        ∑' p : {p : ℤ × ℤ // Int.gcd p.1 p.2 = 1}, eisTerm T z p.1 := by
      let s : Set (ℤ × ℤ) := {p : ℤ × ℤ | Int.gcd p.1 p.2 = 1}
      have hs : (∑' p : s, eisTerm T z p.1) = ∑' p : ℤ × ℤ, eisCoprimeTerm T z p := by
        rw [tsum_subtype s (eisTerm T z)]
        refine tsum_congr fun p => ?_
        simp [s, eisCoprimeTerm, Set.indicator_apply]
      have he : (∑' p : {p : ℤ × ℤ // Int.gcd p.1 p.2 = 1}, eisTerm T z p.1) =
          ∑' p : s, eisTerm T z p.1 := by
        let e : {p : ℤ × ℤ // Int.gcd p.1 p.2 = 1} ≃ s :=
          Equiv.subtypeEquivRight (fun p => by simp [s])
        rw [← e.tsum_eq]
        rfl
      exact (he.trans hs).symm
    have h2 : ∑' p : {p : ℤ × ℤ // Int.gcd p.1 p.2 = 1}, eisTerm T z p.1 =
        2 * ∑' p : PosCoprime, eisTerm T z p.1 := by
      rw [← boolPosCoprimeEquiv.tsum_eq]
      have hcongr : ∀ x : Bool × PosCoprime,
          eisTerm T z (boolPosCoprimeEquiv x).1 = eisTerm T z x.2.1 := by
        intro x
        cases hb : x.1
        · simpa [boolPosCoprimeEquiv, hb] using eisTerm_neg T z x.2.1
        · simp [boolPosCoprimeEquiv, hb]
      rw [tsum_congr hcongr]
      have hfin_pos : Set.Finite (Function.support fun p : PosCoprime => eisTerm T z p.1) :=
        hfin.preimage Subtype.val_injective.injOn
      let S : Finset PosCoprime := hfin_pos.toFinset
      have hS : ∀ p : PosCoprime, p ∉ S → eisTerm T z p.1 = 0 := by
        intro p hp
        by_contra hne
        exact hp (hfin_pos.mem_toFinset.mpr hne)
      have hS2 : ∀ x : Bool × PosCoprime, x ∉ (Finset.univ ×ˢ S) → eisTerm T z x.2.1 = 0 := by
        intro x hx
        exact hS x.2 fun h => hx (Finset.mem_product.mpr ⟨Finset.mem_univ _, h⟩)
      rw [tsum_eq_sum hS2, tsum_eq_sum hS, Finset.sum_product]
      simp [two_mul]
    have hq : ∑' c : Quotient (QuotientGroup.rightRel gammaInftySubgroup),
          psiT T ((Quotient.out c) • z).im =
        ∑' p : PosCoprime, eisTerm T z p.1 := by
      rw [← cosetEquivPosCoprime.tsum_eq]
      refine tsum_congr fun c => ?_
      rw [sl2_im_smul]
      set γ := Quotient.out c
      have hmk : Quotient.mk (QuotientGroup.rightRel gammaInftySubgroup) γ = c :=
        Quotient.out_eq c
      have hec : (cosetEquivPosCoprime c).1 = normPair (γ.1 1 0, γ.1 1 1) := by
        rw [← hmk]
        rfl
      rw [hec]
      dsimp only [normPair]
      split_ifs
      · rfl
      · exact (eisTerm_neg T z (γ.1 1 0, γ.1 1 1)).symm
    rw [hhalf, hsub, h2, hq]
    ring
  refine ⟨⟨hfin, hhalf, hcoset⟩, ?_, ?_, ?_, ?_⟩
  · -- (2) nonnegativity
    rw [hhalf]
    have hnn := (psi_integral_eq.2.2.2.2.2 T hT).1
    refine mul_nonneg (by norm_num) (tsum_nonneg fun p => ?_)
    dsimp only [eisCoprimeTerm, eisTerm]
    split_ifs
    · exact (hnn _).1
    · exact le_rfl
  · -- (3) SL_2(Z) invariance
    intro γ
    rw [eisenstein_eq_half_tsum T hT (γ • z), hhalf]
    congr 1
    rw [← (sl2PairEquiv γ).tsum_eq (eisCoprimeTerm T z)]
    refine tsum_congr fun p => ?_
    dsimp only [eisCoprimeTerm]
    rw [sl2PairEquiv_gcd]
    split_ifs
    · dsimp only [eisTerm]
      congr 1
      rw [sl2_im_smul, sl2_coe_smul]
      have hden : (γ.1 1 0 : ℂ) * (z : ℂ) + (γ.1 1 1 : ℂ) ≠ 0 := sl2_denom_ne_zero γ z
      have hlin : (p.1 : ℂ) * (((γ.1 0 0 : ℂ) * (z : ℂ) + (γ.1 0 1 : ℂ)) /
          ((γ.1 1 0 : ℂ) * (z : ℂ) + (γ.1 1 1 : ℂ))) + (p.2 : ℂ) =
          (((sl2PairEquiv γ p).1 : ℂ) * (z : ℂ) + ((sl2PairEquiv γ p).2 : ℂ)) /
            ((γ.1 1 0 : ℂ) * (z : ℂ) + (γ.1 1 1 : ℂ)) := by
        change (p.1 : ℂ) * (((γ.1 0 0 : ℂ) * (z : ℂ) + (γ.1 0 1 : ℂ)) /
            ((γ.1 1 0 : ℂ) * (z : ℂ) + (γ.1 1 1 : ℂ))) + (p.2 : ℂ) =
            (((p.1 * γ.1 0 0 + p.2 * γ.1 1 0 : ℤ) : ℂ) * (z : ℂ) +
              ((p.1 * γ.1 0 1 + p.2 * γ.1 1 1 : ℤ) : ℂ)) /
              ((γ.1 1 0 : ℂ) * (z : ℂ) + (γ.1 1 1 : ℂ))
        rw [eq_div_iff hden, add_mul, mul_assoc, div_mul_cancel₀ _ hden]
        push_cast
        ring
      rw [hlin, norm_div, div_pow]
      have hden_sq : ‖(γ.1 1 0 : ℂ) * (z : ℂ) + (γ.1 1 1 : ℂ)‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.mpr hden)
      exact div_div_div_cancel_right₀ hden_sq _ _
    · rfl
  · -- (4) reflection symmetry
    let z' : UpperHalfPlane :=
      ⟨-(starRingEnd ℂ (z : ℂ)),
        lt_of_lt_of_eq z.im_pos
          (((Complex.neg_im _).trans
            ((congrArg Neg.neg (Complex.conj_im (z : ℂ))).trans (neg_neg z.im))).symm)⟩
    change eisenstein T z' = eisenstein T z
    rw [eisenstein_eq_half_tsum T hT z', hhalf]
    congr 1
    let τ : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)
    rw [← τ.tsum_eq (eisCoprimeTerm T z)]
    refine tsum_congr fun p => ?_
    have hτ : τ p = (p.1, -p.2) := by cases p; rfl
    rw [hτ]
    dsimp only [eisCoprimeTerm]
    rw [Int.gcd_neg]
    split_ifs
    · dsimp only [eisTerm]
      have hz'im : z'.im = z.im := by
        change (-(starRingEnd ℂ (z : ℂ))).im = z.im
        simp
      have hnorm : ‖(p.1 : ℂ) * (z' : ℂ) + (p.2 : ℂ)‖ =
          ‖(p.1 : ℂ) * (z : ℂ) + ((-p.2 : ℤ) : ℂ)‖ := by
        have h : (p.1 : ℂ) * (z' : ℂ) + (p.2 : ℂ) =
            -(starRingEnd ℂ ((p.1 : ℂ) * (z : ℂ) + ((-p.2 : ℤ) : ℂ))) := by
          change (p.1 : ℂ) * (-(starRingEnd ℂ (z : ℂ))) + (p.2 : ℂ) = _
          simp only [map_add, map_mul, map_neg, map_intCast, Int.cast_neg]
          ring
        rw [h, norm_neg, Complex.norm_conj]
      rw [hz'im, hnorm]
    · rfl
  · -- (5) lower bound on Im z for z ∈ fundDom
    rintro ⟨hre, hnorm⟩
    have hre2 : z.re ^ 2 ≤ 1 / 4 := by
      rw [abs_le] at hre
      nlinarith
    have him2 : 3 / 4 ≤ z.im ^ 2 := by linarith
    have hsq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    nlinarith [z.im_pos, Real.sqrt_nonneg 3]

end Cl3DhN2Lattice
end
