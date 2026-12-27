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
import Formal.Cl3DhN2Lattice.D_psi
import Formal.Cl3DhN2Lattice.D_eisenstein
import Formal.Cl3DhN2Lattice.D_reduced_form
import Formal.Cl3DhN2Lattice.D_W_Sfund
import Formal.Cl3DhN2Lattice.D_sieve
import Formal.Cl3DhN2Lattice.L_disc_factor
import Formal.Cl3DhN2Lattice.P_bijection_2
import Formal.Cl3DhN2Lattice.L_zeta_moebius
import Formal.Cl3DhN2Lattice.L_eisenstein_c
import Formal.Cl3DhN2Lattice.L_unfolding_single
import Formal.Cl3DhN2Lattice.L_local_struct_2
import Formal.Cl3DhN2Lattice.P_apriori
import Formal.Cl3DhN2Lattice.L_cox_exact_seq
import Formal.Cl3DhN2Lattice.L_nonmaximal_3torsion
import Formal.Cl3DhN2Lattice.L_sieve_params
import Formal.Cl3DhN2Lattice.D_Dp
import Formal.Cl3DhN2Lattice.D_eta_up
import Formal.Cl3DhN2Lattice.D_local_Ip
import Formal.Cl3DhN2Lattice.D_local_U
import Formal.Cl3DhN2Lattice.D_local_quad
import Formal.Cl3DhN2Lattice.D_mobius_R
import Formal.Cl3DhN2Lattice.D_padic_meas
import Formal.Cl3DhN2Lattice.D_rescaled

set_option autoImplicit false
set_option maxRecDepth 8192
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma one_lt_X1 : (1 : ℝ) < X1 := by
  unfold X1
  exact one_lt_pow₀ (by norm_num : (1 : ℝ) < 8) (by norm_num : (400 : ℕ) ≠ 0)

private lemma mem_FMinus_iff {Y : ℝ} {d : ℤ} :
    d ∈ FMinus Y ↔ ∃ D₀ : ℕ, 1 ≤ D₀ ∧ D₀ ≤ ⌊Y⌋₊ ∧ IsNegFundDisc D₀ ∧ -(D₀ : ℤ) = d := by
  simp [FMinus, Bind.bind, Pure.pure, and_assoc]

private lemma psi_nonneg (u : ℝ) : 0 ≤ psi u := by
  unfold psi psiNormConst
  have hnorm : 0 ≤ ∫ v in Set.Ioi (0 : ℝ), psiBump v / v ^ 2 :=
    MeasureTheory.integral_nonneg (fun v => div_nonneg psiBump.nonneg (sq_nonneg v))
  exact mul_nonneg (div_nonneg Real.pi_nonneg (mul_nonneg (by norm_num) hnorm)) psiBump.nonneg

private lemma psiT_nonneg {T : ℝ} (hT : 0 < T) (u : ℝ) : 0 ≤ psiT T u := by
  unfold psiT
  exact mul_nonneg (inv_nonneg.mpr hT.le) (psi_nonneg (T * u))

private lemma syzygyY_ratCast (x : Fin 4 → ℤ) (s : ℕ) :
    ((syzygyY (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℝ) =
      syzygyY (fun i => (x i : ℝ)) (s : ℝ) := by
  simp only [syzygyY]
  push_cast
  rfl

private lemma syzygyZ_ratCast (x : Fin 4 → ℤ) (s : ℕ) :
    ((syzygyZ (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℝ) =
      syzygyZ (fun i => (x i : ℝ)) (s : ℝ) := by
  simp only [syzygyZ]
  push_cast
  rfl

private lemma syzygyR_ratCast (x : Fin 4 → ℤ) (s : ℕ) :
    ((syzygyR (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℝ) =
      syzygyR (fun i => (x i : ℝ)) (s : ℝ) := by
  simp only [syzygyR]
  push_cast
  rfl

private lemma syzygyD_ratCast (x : Fin 4 → ℤ) (s : ℕ) :
    ((syzygyD (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℝ) =
      syzygyD (fun i => (x i : ℝ)) (s : ℝ) := by
  simp only [syzygyD, ← syzygyY_ratCast, ← syzygyZ_ratCast, ← syzygyR_ratCast]
  push_cast
  rfl

private lemma archWeight_neg (X T : ℝ) (s : ℕ) (η : ℝ → ℝ) (x : Fin 4 → ℤ) :
    archWeight X T s η (fun i => ((-x) i : ℝ)) =
      archWeight X T s η (fun i => (x i : ℝ)) := by
  have hy : syzygyY (fun i => ((-x) i : ℝ)) (s : ℝ) = syzygyY (fun i => (x i : ℝ)) (s : ℝ) := by
    simp only [syzygyY, Pi.neg_apply, Int.cast_neg]
    ring
  have hz : syzygyZ (fun i => ((-x) i : ℝ)) (s : ℝ) = syzygyZ (fun i => (x i : ℝ)) (s : ℝ) := by
    simp only [syzygyZ, Pi.neg_apply, Int.cast_neg]
    ring
  have hr : syzygyR (fun i => ((-x) i : ℝ)) (s : ℝ) = syzygyR (fun i => (x i : ℝ)) (s : ℝ) := by
    simp only [syzygyR, Pi.neg_apply, Int.cast_neg]
    ring
  have hD : syzygyD (fun i => ((-x) i : ℝ)) (s : ℝ) = syzygyD (fun i => (x i : ℝ)) (s : ℝ) := by
    simp only [syzygyD, hy, hz, hr]
  simp only [archWeight, hy, hz, hD]

private lemma Dnum_neg (x : Fin 4 → ℤ) : Dnum (-x) = Dnum x := by
  simp only [Dnum, Pi.neg_apply]
  ring

private lemma isNegDisc_sq_mul_fund {D₀ f : ℕ} (hD₀ : IsNegFundDisc D₀) (hf_odd : Odd f)
    (hpos : 0 < f ^ 2 * D₀) : IsNegDisc (f ^ 2 * D₀) := by
  refine ⟨hpos, ?_⟩
  obtain ⟨k, rfl⟩ := hf_odd
  have hfsq : (2 * k + 1) ^ 2 % 4 = 1 := by
    have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    omega
  rcases hD₀ with ⟨hmod, _⟩ | ⟨m, rfl, _, _⟩
  · right
    rw [Nat.mul_mod, hfsq, hmod]
  · left
    rw [Nat.mul_mod, hfsq]
    simp

private lemma finite_picOrder_of_gt_one (D₀ f : ℕ) (hD₀ : IsNegFundDisc D₀) (hf : 1 < f) :
    Finite (picOrder (f ^ 2 * D₀)) := by
  let H : Subgroup (conductorQuotGroup D₀ f) :=
    ((QuotientGroup.mk' (conductorZModMap D₀ f).range).comp
      (Units.map (Ideal.Quotient.mk (Ideal.span {(f : quadInt D₀)})).toMonoidHom)).range
  have hcox := picOrder_three_torsion_le_mul D₀ f hD₀ hf H rfl
  have hcomm : ∀ x y : conductorQuotGroup D₀ f, x * y = y * x := hcox.1.2.1
  have : H.Normal := ⟨fun _ ha _ => by
    rw [hcomm, inv_mul_cancel_left]
    exact ha⟩
  exact hcox.2.1.2

private lemma sum_le_tsum_subtype {α : Type*} (P : α → Prop) (A : Finset α)
    (hA : ∀ x ∈ A, P x) (g : α → ℝ) (hg_nonneg : ∀ x, P x → 0 ≤ g x)
    (hg_summ : Summable (fun x : {x : α // P x} => g x.1)) :
    ∑ x ∈ A, g x ≤ ∑' x : {x : α // P x}, g x.1 := by
  let emb : {x // x ∈ A} ↪ {x : α // P x} :=
    ⟨fun x => ⟨x.1, hA x.1 x.2⟩, fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
  calc ∑ x ∈ A, g x
      = ∑ x ∈ A.attach, g x.1 := (Finset.sum_attach A g).symm
    _ = ∑ x ∈ A.attach.map emb, g x.1 := by
        rw [Finset.sum_map]
        rfl
    _ ≤ ∑' x : {x : α // P x}, g x.1 :=
        hg_summ.sum_le_tsum (A.attach.map emb) (fun x _ => hg_nonneg x.1 x.2)

private lemma sum_sigma_decomp {α : Type*}
    (Tset : Finset α) (discOf : α → ℕ) (w : α → ℝ) (hw : ∀ t ∈ Tset, 0 ≤ w t)
    (Fset : Finset ℕ) (Dset : ℕ → Finset ℤ)
    (hcover : ∀ t ∈ Tset, ∃ f ∈ Fset, ∃ d ∈ Dset f, discOf t = f ^ 2 * d.natAbs) :
    ∑ t ∈ Tset, w t ≤
      ∑ f ∈ Fset, ∑ d ∈ Dset f,
        ∑ t ∈ Tset.filter (fun t => discOf t = f ^ 2 * d.natAbs), w t := by
  classical
  let FDset : Finset (Σ _f : ℕ, ℤ) := Fset.sigma Dset
  let fdOf : α → Σ _f : ℕ, ℤ := fun t =>
    if ht : t ∈ Tset then
      let f := Classical.choose (hcover t ht)
      let hf := Classical.choose_spec (hcover t ht)
      let d := Classical.choose hf.2
      ⟨f, d⟩
    else ⟨0, 0⟩
  have hmem : ∀ t ∈ Tset, fdOf t ∈ FDset := by
    intro t ht
    simp only [fdOf, dif_pos ht]
    exact Finset.mem_sigma.mpr
      ⟨(Classical.choose_spec (hcover t ht)).1,
       (Classical.choose_spec (Classical.choose_spec (hcover t ht)).2).1⟩
  have hdisc : ∀ t ∈ Tset, discOf t = (fdOf t).1 ^ 2 * (fdOf t).2.natAbs := by
    intro t ht
    simp only [fdOf, dif_pos ht]
    exact (Classical.choose_spec (Classical.choose_spec (hcover t ht)).2).2
  calc ∑ t ∈ Tset, w t
      = ∑ fd ∈ FDset, ∑ t ∈ Tset.filter (fun t => fdOf t = fd), w t :=
        (Finset.sum_fiberwise_of_maps_to hmem _).symm
    _ ≤ ∑ fd ∈ FDset, ∑ t ∈ Tset.filter (fun t => discOf t = fd.1 ^ 2 * fd.2.natAbs), w t := by
        refine Finset.sum_le_sum fun fd _ => Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun t ht _ => hw t (Finset.mem_filter.mp ht).1)
        intro t ht
        obtain ⟨ht_mem, hteq⟩ := Finset.mem_filter.mp ht
        refine Finset.mem_filter.mpr ⟨ht_mem, ?_⟩
        rw [← hteq]
        exact hdisc t ht_mem
    _ = ∑ f ∈ Fset, ∑ d ∈ Dset f,
          ∑ t ∈ Tset.filter (fun t => discOf t = f ^ 2 * d.natAbs), w t :=
        (Finset.sum_sigma' Fset Dset (fun f d =>
          ∑ t ∈ Tset.filter (fun t => discOf t = f ^ 2 * d.natAbs), w t)).symm

private def IsCaseDPred (X T : ℝ) (η : ℝ → ℝ) (s : ℕ) (x : Fin 4 → ℤ) : Prop :=
  x ∈ Ubase s ∧
  x 0 * x 1 ≠ 0 ∧
  0 < archWeight X T s η (fun i => (x i : ℝ)) ∧
  ∃ y z D : ℤ,
    y * (s : ℤ) ^ 2 = x 0 ^ 2 + x 1 * x 2 ∧
    z * (s : ℤ) ^ 2 = x 1 ^ 2 + x 0 * x 3 ∧
    D * (s : ℤ) ^ 6 = Dnum x ∧
    ∃ D₀ f : ℕ,
      IsNegFundDisc D₀ ∧
      Odd f ∧
      1 < f ∧
      D = (f : ℤ) ^ 2 * (D₀ : ℤ) ∧
      ∀ p : ℕ, Nat.Prime p → p ∣ f →
        X ^ (1 / 16 : ℝ) < (p : ℝ) ∧
        ¬ ((p : ℤ) ∣ 2 * (s : ℤ) * y * z)

private structure CaseDWitness (X T : ℝ) (η : ℝ → ℝ) (s : ℕ) (x : Fin 4 → ℤ) where
  y : ℤ
  z : ℤ
  D : ℕ
  f : ℕ
  D₀ : ℕ
  hvalid : IsOrderValid x (s : ℤ)
  hy : (y : ℚ) = syzygyY (fun i => (x i : ℚ)) (s : ℚ)
  hz : (z : ℚ) = syzygyZ (fun i => (x i : ℚ)) (s : ℚ)
  hD : (D : ℚ) = syzygyD (fun i => (x i : ℚ)) (s : ℚ)
  hy_pos : 1 ≤ y
  hz_pos : 1 ≤ z
  hD4 : 4 < D
  hD_le : (D : ℝ) ≤ 2 * X
  hD_neg : IsNegDisc D
  hD_eq : D = f ^ 2 * D₀
  hD₀ : IsNegFundDisc D₀
  hD₀_ge : 3 ≤ D₀
  hf_gt1 : 1 < f
  hf_odd : Odd f
  hf_cop6 : Nat.Coprime f 6
  hf_omega : f.primeFactors.card ≤ 7
  hf_low : X ^ (1 / 16 : ℝ) < (f : ℝ)
  hf_high : (f : ℝ) < X ^ (1 / 2 : ℝ)
  hgcd : Int.gcd (f : ℤ) ((s : ℤ) * y * z) = 1
  hneg_mem : IsCaseDPred X T η s (-x)
  hneg_ne : -x ≠ x
  α₁ : quadOrder D
  α₂ : quadOrder D
  γ : quadOrder D
  β₁ : quadOrder D
  β₂ : quadOrder D
  hα₁ : (α₁ : ℂ) = (((syzygyU1 (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℂ) +
    (x 0 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2
  hα₂ : (α₂ : ℂ) = (((syzygyU2 (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℂ) +
    (x 1 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2
  hγ : (γ : ℂ) = (((syzygyR (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℂ) +
    (s : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2
  hβ₁ : (β₁ : ℂ) = (((syzygyW1 (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℂ) +
    (x 2 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2
  hβ₂ : (β₂ : ℂ) = (((syzygyW2 (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℂ) +
    (x 3 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2
  I : Ideal (quadOrder D) × Ideal (quadOrder D)
  hI_prim1 : IsPrimitiveIdeal D I.1
  hI_prim2 : IsPrimitiveIdeal D I.2
  hI_inv1 : IsInvertibleIdeal D I.1
  hI_inv2 : IsInvertibleIdeal D I.2
  hI_cop1 : IsCoprimeIdeal D I.1 f
  hI_cop2 : IsCoprimeIdeal D I.2 f
  hI_norm1 : (idealNorm D I.1 : ℤ) = y
  hI_norm2 : (idealNorm D I.2 : ℤ) = z
  hI_eq1 : I.1 ^ 2 * Ideal.map (orderConj D).toRingHom I.2 = Ideal.span {α₁}
  hI_eq2 : Ideal.map (orderConj D).toRingHom I.1 * I.2 ^ 2 = Ideal.span {α₂}
  hI_eq3 : I.1 * I.2 = Ideal.span {γ}
  hI_eq4 : I.1 ^ 3 = Ideal.span {β₁}
  hI_eq5 : I.2 ^ 3 = Ideal.span {β₂}
  hI_pic : ∃ c ∈ pic3Subgroup D, RepresentsPicClass D I.1 c ∧ RepresentsPicClass D I.2 c⁻¹

private lemma exists_caseDWitness {X T : ℝ} (hX : X1 ≤ X) (hT : T = X ^ (1 / 400 : ℝ))
    {η : ℝ → ℝ} (hη_bounds : ∀ u : ℝ, 0 ≤ η u ∧ η u ≤ 1)
    (hη_zero : ∀ u : ℝ, u ∉ Set.Icc (1 / 4 : ℝ) 2 → η u = 0)
    {s : ℕ} (hs1 : 1 ≤ s) (hs2 : (s : ℝ) < 2 * T)
    {x : Fin 4 → ℤ} (hx : IsCaseDPred X T η s x) :
    Nonempty (CaseDWitness X T η s x) ∧
      ‖(fun i => (x i : ℝ))‖ < 3 * T ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ) := by
  have hX_gt_one : 1 < X := lt_of_lt_of_le one_lt_X1 hX
  have hX_pos : 0 < X := by linarith
  have hsp := sieve_param_bounds X T (X ^ (1 / 32 : ℝ))
    (3 * T ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ)) hX hT rfl rfl
  have hX16_gt3 : (3 : ℝ) < X ^ (1 / 16 : ℝ) := hsp.1.2.2.2.1
  rcases hx with ⟨hxU, hx01, hWpos, y', z', D', hy'mul, hz'mul, hD'mul, D₀, f,
    hD₀, hf_odd, hf_gt1, hD'eq, hf_primes⟩
  obtain ⟨y, z, r, D, u₁, u₂, w₁, w₂, hy, hz, hr, hD, hu₁, hu₂, hw₁, hw₂,
    hDnum, hD_low, hD_high, hD4, hDmod, hD_neg, hD_sqfree, _, hnormB, hy1, hz1, _⟩ :=
    hsp.2 η s x hη_bounds hη_zero hs1 hs2 hxU hWpos
  have hsQ_ne : (s : ℚ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have hy_eq : y' = y := by
    have hq : (y' : ℚ) = (y : ℚ) := by
      rw [hy, syzygyY]
      have hmul : (y' : ℚ) * (s : ℚ) ^ 2 = (x 0 : ℚ) ^ 2 + (x 1 : ℚ) * (x 2 : ℚ) := by
        exact_mod_cast hy'mul
      field_simp [hsQ_ne]
      linarith
    exact_mod_cast hq
  have hz_eq : z' = z := by
    have hq : (z' : ℚ) = (z : ℚ) := by
      rw [hz, syzygyZ]
      have hmul : (z' : ℚ) * (s : ℚ) ^ 2 = (x 1 : ℚ) ^ 2 + (x 0 : ℚ) * (x 3 : ℚ) := by
        exact_mod_cast hz'mul
      field_simp [hsQ_ne]
      linarith
    exact_mod_cast hq
  have hD_eq_int : D' = D := by
    have hq : (D' : ℚ) = (D : ℚ) := by
      rw [hDnum]
      have hmul : (D' : ℚ) * (s : ℚ) ^ 6 = ((Dnum x : ℤ) : ℚ) := by
        exact_mod_cast hD'mul
      field_simp [hsQ_ne]
      linarith
    exact_mod_cast hq
  rw [hy_eq] at hy'mul hf_primes
  rw [hz_eq] at hz'mul hf_primes
  rw [hD_eq_int] at hD'mul hD'eq
  set Dn : ℕ := D.toNat
  have hDn_cast : (Dn : ℤ) = D := Int.toNat_of_nonneg (by omega)
  have hDn_rat : (Dn : ℚ) = syzygyD (fun i => (x i : ℚ)) (s : ℚ) := by
    rw [← hD]; exact_mod_cast hDn_cast
  have hDn_real : (Dn : ℝ) = (D : ℝ) := by exact_mod_cast hDn_cast
  have hDn4 : 4 < Dn := by omega
  have hDn_eq : Dn = f ^ 2 * D₀ := by
    have : (Dn : ℤ) = ((f ^ 2 * D₀ : ℕ) : ℤ) := by
      push_cast; rw [hDn_cast, hD'eq]
    exact_mod_cast this
  have hD₀_pos : 1 ≤ D₀ := by
    by_contra h
    have : D₀ = 0 := by omega
    rw [this, mul_zero] at hDn_eq
    omega
  have hD₀_ge3 : 3 ≤ D₀ := (disc_unique_factorization D₀ hD₀_pos).1.2 hD₀
  have hf_low : X ^ (1 / 16 : ℝ) < (f : ℝ) := by
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : f ≠ 1)
    have hp_le : (p : ℝ) ≤ (f : ℝ) := Nat.cast_le.mpr (Nat.le_of_dvd (by omega) hpd)
    exact lt_of_lt_of_le (hf_primes p hp hpd).1 hp_le
  have hf_high : (f : ℝ) < X ^ (1 / 2 : ℝ) := by
    have hfsq_le : (f : ℝ) ^ 2 < X := by
      have h1 : (f : ℝ) ^ 2 * (D₀ : ℝ) = (Dn : ℝ) := by exact_mod_cast hDn_eq.symm
      have h3 : (3 : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hD₀_ge3
      have h2X : (f : ℝ) ^ 2 * (D₀ : ℝ) ≤ 2 * X := by linarith
      have h3f : 3 * (f : ℝ) ^ 2 ≤ (f : ℝ) ^ 2 * (D₀ : ℝ) := by nlinarith
      linarith
    have hsqrt : (f : ℝ) < Real.sqrt X := by
      rw [Real.lt_sqrt (Nat.cast_nonneg f)]
      exact hfsq_le
    rwa [Real.sqrt_eq_rpow] at hsqrt
  have hf_cop6 : Nat.Coprime f 6 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra h
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
    have hpf : p ∣ f := dvd_trans hpd (Nat.gcd_dvd_left f 6)
    have hp6 : p ∣ 6 := dvd_trans hpd (Nat.gcd_dvd_right f 6)
    have hpgt : (3 : ℝ) < (p : ℝ) := lt_trans hX16_gt3 (hf_primes p hp hpf).1
    have hpgt_nat : 3 < p := by exact_mod_cast hpgt
    have hp_le6 : p ≤ 6 := Nat.le_of_dvd (by norm_num) hp6
    interval_cases p
    · exact absurd hp (by decide)
    · exact absurd hp6 (by decide)
    · exact absurd hp (by decide)
  have hf_omega : f.primeFactors.card ≤ 7 := by
    have hprod_bound : (∏ _p ∈ f.primeFactors, X ^ (1 / 16 : ℝ)) ≤
        ∏ p ∈ f.primeFactors, (p : ℝ) := by
      apply Finset.prod_le_prod₀
      · intro _ _; positivity
      · intro p hp
        obtain ⟨hp', hpd, _⟩ := Nat.mem_primeFactors.mp hp
        exact (hf_primes p hp' hpd).1.le
    have hprod_le : (∏ p ∈ f.primeFactors, (p : ℝ)) ≤ (f : ℝ) := by
      rw [← Nat.cast_prod]
      exact Nat.cast_le.mpr (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd f))
    have hpow_eq : (∏ _p ∈ f.primeFactors, X ^ (1 / 16 : ℝ)) =
        X ^ ((f.primeFactors.card : ℝ) / 16) := by
      rw [Finset.prod_const, ← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
      congr 1
      ring
    have hlt_rpow : X ^ ((f.primeFactors.card : ℝ) / 16) < X ^ (1 / 2 : ℝ) := by
      rw [← hpow_eq]
      exact lt_of_le_of_lt (hprod_bound.trans hprod_le) hf_high
    have hlt_exp : (f.primeFactors.card : ℝ) / 16 < 1 / 2 :=
      (Real.rpow_lt_rpow_left_iff hX_gt_one).mp hlt_rpow
    have hcard_lt : (f.primeFactors.card : ℝ) < 8 := by linarith
    have hcard_nat : f.primeFactors.card < 8 := by exact_mod_cast hcard_lt
    omega
  have hgcd : Int.gcd (f : ℤ) ((s : ℤ) * y * z) = 1 := by
    by_contra h
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
    have hpf_int : (p : ℤ) ∣ (f : ℤ) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hpd) (Int.gcd_dvd_left _ _)
    have hpf : p ∣ f := Int.natCast_dvd_natCast.mp hpf_int
    have hpsyz : (p : ℤ) ∣ (s : ℤ) * y * z :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hpd) (Int.gcd_dvd_right _ _)
    have hp2syz : (p : ℤ) ∣ 2 * (s : ℤ) * y * z := by
      have : 2 * (s : ℤ) * y * z = 2 * ((s : ℤ) * y * z) := by ring
      rw [this]
      exact dvd_mul_of_dvd_right hpsyz 2
    exact (hf_primes p hp hpf).2 hp2syz
  have hloc : ∀ (p : ℕ) [Fact p.Prime], (p = 2 ∨ p ∣ s) →
      (fun i => (x i : PadicInt p)) ∈ localValidSet p s := by
    intro p hp hps
    apply hxU p
    rw [basePrimes, Finset.mem_insert, Nat.mem_primeFactors]
    rcases hps with rfl | hdvd
    · left; rfl
    · right; exact ⟨hp.out, hdvd, by omega⟩
  have hyQ_pos : 0 < syzygyY (fun i => (x i : ℚ)) (s : ℚ) := by
    rw [← hy]; exact_mod_cast (by omega : 0 < y)
  have hzQ_pos : 0 < syzygyZ (fun i => (x i : ℚ)) (s : ℚ) := by
    rw [← hz]; exact_mod_cast (by omega : 0 < z)
  have hDQ_gt4 : 4 < syzygyD (fun i => (x i : ℚ)) (s : ℚ) := by
    rw [← hD]; exact_mod_cast hD4
  have hvalid : IsOrderValid x (s : ℤ) :=
    (((isValid_iff_forall_localValidSet s hs1 x).1 hx01 hyQ_pos hzQ_pos hDQ_gt4).1.mpr hloc).1
  have hbij := orderValid_two_to_one x (s : ℤ) Dn f D₀ y z hvalid
    (by simpa using hy) (by simpa using hz) (by simpa using hDn_rat)
    hDn_eq hD₀ (by omega) hf_odd hgcd
  rcases hbij with ⟨⟨α₁, α₂, γ, β₁, β₂, hα₁, hα₂, hγ, hβ₁, hβ₂, huniq, hall⟩,
    hneg_pair_ne, hneg_valid, hneg_y, hneg_z, hneg_Dn⟩
  simp only [Int.cast_natCast] at hα₁ hα₂ hγ hβ₁ hβ₂ hneg_y hneg_z hneg_Dn
  rcases huniq with ⟨I, hI_prop, _⟩
  have hI_pic := (hall I hI_prop).1
  have hneg_x_ne : -x ≠ x := fun h => hneg_pair_ne (by rw [h])
  have hneg_x01 : (-x) 0 * (-x) 1 ≠ 0 := by
    simp only [Pi.neg_apply, neg_mul_neg]; exact hx01
  have hneg_yQ_pos : 0 < syzygyY (fun i => ((-x) i : ℚ)) (s : ℚ) := by
    rw [← hneg_y]; exact_mod_cast (by omega : 0 < y)
  have hneg_zQ_pos : 0 < syzygyZ (fun i => ((-x) i : ℚ)) (s : ℚ) := by
    rw [← hneg_z]; exact_mod_cast (by omega : 0 < z)
  have hneg_D : (D : ℚ) = syzygyD (fun i => ((-x) i : ℚ)) (s : ℚ) := by
    rw [← hneg_Dn]; exact_mod_cast hDn_cast.symm
  have hneg_DQ_gt4 : 4 < syzygyD (fun i => ((-x) i : ℚ)) (s : ℚ) := by
    rw [← hneg_D]; exact_mod_cast hD4
  have hneg_loc :=
    ((isValid_iff_forall_localValidSet s hs1 (-x)).1
      hneg_x01 hneg_yQ_pos hneg_zQ_pos hneg_DQ_gt4).1.mp
      ⟨hneg_valid, D, hneg_D, hD_sqfree⟩
  have hneg_U : -x ∈ Ubase s := by
    intro p hp hpmem
    rw [basePrimes, Finset.mem_insert, Nat.mem_primeFactors] at hpmem
    apply hneg_loc p
    rcases hpmem with rfl | ⟨_, hdvd, _⟩
    · left; rfl
    · right; exact hdvd
  have hneg_mem : IsCaseDPred X T η s (-x) := by
    refine ⟨hneg_U, hneg_x01, ?_, y, z, D, ?_, ?_, ?_,
      D₀, f, hD₀, hf_odd, hf_gt1, hD'eq, hf_primes⟩
    · rw [archWeight_neg]; exact hWpos
    · simp only [Pi.neg_apply]; linarith [hy'mul]
    · simp only [Pi.neg_apply]; linarith [hz'mul]
    · rw [Dnum_neg]; exact hD'mul
  refine ⟨⟨⟨y, z, Dn, f, D₀, hvalid, hy, hz, hDn_rat, hy1, hz1, hDn4,
    by linarith, hD_neg, hDn_eq, hD₀, hD₀_ge3, hf_gt1, hf_odd, hf_cop6, hf_omega,
    hf_low, hf_high, hgcd, hneg_mem, hneg_x_ne,
    α₁, α₂, γ, β₁, β₂, hα₁, hα₂, hγ, hβ₁, hβ₂,
    I, hI_prop.1, hI_prop.2.1, hI_prop.2.2.1, hI_prop.2.2.2.1,
    hI_prop.2.2.2.2.1, hI_prop.2.2.2.2.2.1, hI_prop.2.2.2.2.2.2.1,
    hI_prop.2.2.2.2.2.2.2.1, hI_prop.2.2.2.2.2.2.2.2.1,
    hI_prop.2.2.2.2.2.2.2.2.2.1, hI_prop.2.2.2.2.2.2.2.2.2.2.1,
    hI_prop.2.2.2.2.2.2.2.2.2.2.2.1, hI_prop.2.2.2.2.2.2.2.2.2.2.2.2,
    hI_pic⟩⟩, hnormB⟩

private lemma caseDWitness_sigma_eq_iff {X T : ℝ} {η : ℝ → ℝ}
    {s₁ s₂ : ℕ} {x₁ x₂ : Fin 4 → ℤ}
    (w₁ : CaseDWitness X T η s₁ x₁) (w₂ : CaseDWitness X T η s₂ x₂) :
    (⟨w₂.D, w₂.I⟩ : Σ D : ℕ, Ideal (quadOrder D) × Ideal (quadOrder D)) = ⟨w₁.D, w₁.I⟩ ↔
      (s₂, x₂) = (s₁, x₁) ∨ (s₂, x₂) = (s₁, -x₁) := by
  have hbij := (orderValid_two_to_one x₁ (s₁ : ℤ) w₁.D w₁.f w₁.D₀ w₁.y w₁.z
    w₁.hvalid (by simpa using w₁.hy) (by simpa using w₁.hz) (by simpa using w₁.hD)
    w₁.hD_eq w₁.hD₀ w₁.hf_gt1.le w₁.hf_odd w₁.hgcd).1
  rcases hbij with ⟨α₁, α₂, γ, β₁, β₂, hα₁, hα₂, hγ, hβ₁, hβ₂, _, hall⟩
  have hα₁_eq : α₁ = w₁.α₁ := Subtype.ext (by rw [hα₁, w₁.hα₁]; simp)
  have hα₂_eq : α₂ = w₁.α₂ := Subtype.ext (by rw [hα₂, w₁.hα₂]; simp)
  have hγ_eq : γ = w₁.γ := Subtype.ext (by rw [hγ, w₁.hγ]; simp)
  have hβ₁_eq : β₁ = w₁.β₁ := Subtype.ext (by rw [hβ₁, w₁.hβ₁]; simp)
  have hβ₂_eq : β₂ = w₁.β₂ := Subtype.ext (by rw [hβ₂, w₁.hβ₂]; simp)
  subst hα₁_eq; subst hα₂_eq; subst hγ_eq; subst hβ₁_eq; subst hβ₂_eq
  have hiff := (hall w₁.I ⟨w₁.hI_prim1, w₁.hI_prim2, w₁.hI_inv1, w₁.hI_inv2,
    w₁.hI_cop1, w₁.hI_cop2, w₁.hI_norm1, w₁.hI_norm2,
    w₁.hI_eq1, w₁.hI_eq2, w₁.hI_eq3, w₁.hI_eq4, w₁.hI_eq5⟩).2
    x₂ (s₂ : ℤ) w₂.D w₂.f w₂.D₀ w₂.y w₂.z
    w₂.hvalid (by simpa using w₂.hy) (by simpa using w₂.hz) (by simpa using w₂.hD)
    w₂.hD_eq w₂.hD₀ w₂.hf_gt1.le w₂.hf_odd w₂.hgcd
    w₂.α₁ w₂.α₂ w₂.γ w₂.β₁ w₂.β₂
    (by simpa using w₂.hα₁) (by simpa using w₂.hα₂) (by simpa using w₂.hγ)
    (by simpa using w₂.hβ₁) (by simpa using w₂.hβ₂)
    w₂.I ⟨w₂.hI_prim1, w₂.hI_prim2, w₂.hI_inv1, w₂.hI_inv2,
      w₂.hI_cop1, w₂.hI_cop2, w₂.hI_norm1, w₂.hI_norm2,
      w₂.hI_eq1, w₂.hI_eq2, w₂.hI_eq3, w₂.hI_eq4, w₂.hI_eq5⟩
  constructor
  · intro heq
    have hD : w₂.D = w₁.D := congrArg Sigma.fst heq
    have hI : HEq w₂.I w₁.I := (Sigma.ext_iff.mp heq).2
    have h1 : (-(w₁.D : ℤ) = -(w₂.D : ℤ) ∧ HEq w₁.I w₂.I) := ⟨by omega, hI.symm⟩
    rcases hiff.mp h1 with h | h
    · left
      have hx : x₂ = x₁ := congrArg Prod.fst h
      have hs : (s₂ : ℤ) = (s₁ : ℤ) := congrArg Prod.snd h
      exact Prod.ext (by exact_mod_cast hs) hx
    · right
      have hx : x₂ = -x₁ := congrArg Prod.fst h
      have hs : (s₂ : ℤ) = (s₁ : ℤ) := congrArg Prod.snd h
      exact Prod.ext (by exact_mod_cast hs) hx
  · intro h
    have h1 : (x₂, (s₂ : ℤ)) = (x₁, (s₁ : ℤ)) ∨ (x₂, (s₂ : ℤ)) = (-x₁, (s₁ : ℤ)) := by
      rcases h with h | h
      · obtain ⟨hs, hx⟩ := Prod.mk.inj h
        left; exact Prod.ext hx (by rw [hs])
      · obtain ⟨hs, hx⟩ := Prod.mk.inj h
        right; exact Prod.ext hx (by rw [hs])
    obtain ⟨hD, hI⟩ := hiff.mpr h1
    exact Sigma.ext (by change w₂.D = w₁.D; omega) hI.symm

private def idealPairWeight (T : ℝ)
    (t : Σ D : ℕ, Ideal (quadOrder D) × Ideal (quadOrder D)) : ℝ :=
  psiT T (Real.sqrt (t.1 : ℝ) / (2 * (idealNorm t.1 t.2.1 : ℝ))) *
    psiT T (Real.sqrt (t.1 : ℝ) / (2 * (idealNorm t.1 t.2.2 : ℝ)))

private lemma idealPairWeight_nonneg {T : ℝ} (hT : 0 < T)
    (t : Σ D : ℕ, Ideal (quadOrder D) × Ideal (quadOrder D)) :
    0 ≤ idealPairWeight T t :=
  mul_nonneg (psiT_nonneg hT _) (psiT_nonneg hT _)

private lemma archWeight_le_idealPairWeight {X T : ℝ} (hT : 0 < T)
    {η : ℝ → ℝ} (hη_le : ∀ u : ℝ, η u ≤ 1)
    {s : ℕ} {x : Fin 4 → ℤ} (w : CaseDWitness X T η s x) :
    archWeight X T s η (fun i => (x i : ℝ)) ≤ idealPairWeight T ⟨w.D, w.I⟩ := by
  have hyR : syzygyY (fun i => (x i : ℝ)) (s : ℝ) = (idealNorm w.D w.I.1 : ℝ) := by
    rw [← syzygyY_ratCast, ← w.hy, ← w.hI_norm1]
    push_cast
    rfl
  have hzR : syzygyZ (fun i => (x i : ℝ)) (s : ℝ) = (idealNorm w.D w.I.2 : ℝ) := by
    rw [← syzygyZ_ratCast, ← w.hz, ← w.hI_norm2]
    push_cast
    rfl
  have hDR : syzygyD (fun i => (x i : ℝ)) (s : ℝ) = (w.D : ℝ) := by
    rw [← syzygyD_ratCast, ← w.hD]
    push_cast
    rfl
  have hy_pos : 0 < (idealNorm w.D w.I.1 : ℝ) := by
    have : (0 : ℤ) < (idealNorm w.D w.I.1 : ℤ) := by linarith [w.hI_norm1, w.hy_pos]
    exact_mod_cast this
  have hz_pos : 0 < (idealNorm w.D w.I.2 : ℝ) := by
    have : (0 : ℤ) < (idealNorm w.D w.I.2 : ℤ) := by linarith [w.hI_norm2, w.hz_pos]
    exact_mod_cast this
  have hD_pos : 0 < (w.D : ℝ) := Nat.cast_pos.mpr (lt_trans (by norm_num) w.hD4)
  unfold archWeight idealPairWeight
  simp only [hyR, hzR, hDR, hy_pos, hz_pos, hD_pos, and_self, ↓reduceIte]
  rw [mul_assoc]
  have hprod_nn : 0 ≤ psiT T (Real.sqrt (w.D : ℝ) / (2 * (idealNorm w.D w.I.1 : ℝ))) *
      psiT T (Real.sqrt (w.D : ℝ) / (2 * (idealNorm w.D w.I.2 : ℝ))) :=
    mul_nonneg (psiT_nonneg hT _) (psiT_nonneg hT _)
  calc η ((w.D : ℝ) / X) *
        (psiT T (Real.sqrt (w.D : ℝ) / (2 * (idealNorm w.D w.I.1 : ℝ))) *
          psiT T (Real.sqrt (w.D : ℝ) / (2 * (idealNorm w.D w.I.2 : ℝ))))
      ≤ 1 * (psiT T (Real.sqrt (w.D : ℝ) / (2 * (idealNorm w.D w.I.1 : ℝ))) *
          psiT T (Real.sqrt (w.D : ℝ) / (2 * (idealNorm w.D w.I.2 : ℝ)))) :=
        mul_le_mul_of_nonneg_right (hη_le _) hprod_nn
    _ = _ := one_mul _

private lemma single_disc_pair_sum_le {T Cψ : ℝ} (hT4 : 4 ≤ T)
    (hCψ_pos : 0 < Cψ) (hCψ : ∀ z : UpperHalfPlane, eisenstein T z ≤ Cψ)
    (Dn D₀ f : ℕ) (hDn : Dn = f ^ 2 * D₀)
    (hD₀ : IsNegFundDisc D₀) (hf_gt1 : 1 < f) (hf_odd : Odd f)
    (hf_cop6 : Nat.Coprime f 6) (hf_omega : f.primeFactors.card ≤ 7)
    (hD4 : 4 < Dn)
    (P : Finset (Ideal (quadOrder Dn) × Ideal (quadOrder Dn)))
    (hP : ∀ I ∈ P,
      IsPrimitiveIdeal Dn I.1 ∧
      IsPrimitiveIdeal Dn I.2 ∧
      Nat.Coprime (idealNorm Dn I.1) f ∧
      Nat.Coprime (idealNorm Dn I.2) f ∧
      ∃ c ∈ pic3Subgroup Dn,
        RepresentsPicClass Dn I.1 c ∧
        RepresentsPicClass Dn I.2 c⁻¹) :
    ∑ I ∈ P,
        psiT T (Real.sqrt (Dn : ℝ) / (2 * (idealNorm Dn I.1 : ℝ))) *
          psiT T (Real.sqrt (Dn : ℝ) / (2 * (idealNorm Dn I.2 : ℝ))) ≤
      (3 : ℝ) ^ 8 * Cψ ^ 2 * (Nat.card (cl3Subgroup D₀) : ℝ) := by
  classical
  have hT_pos : 0 < T := by linarith
  have hDn_neg : IsNegDisc Dn := by
    rw [hDn]
    exact isNegDisc_sq_mul_fund hD₀ hf_odd (by omega)
  have : Finite (picOrder Dn) := by
    rw [hDn]
    exact finite_picOrder_of_gt_one D₀ f hD₀ hf_gt1
  have : Fintype (pic3Subgroup Dn) := Fintype.ofFinite (pic3Subgroup Dn)
  let g : Ideal (quadOrder Dn) → ℝ := fun J =>
    psiT T (Real.sqrt (Dn : ℝ) / (2 * (idealNorm Dn J : ℝ)))
  have hg_nn : ∀ J, 0 ≤ g J := fun _ => psiT_nonneg hT_pos _
  let classOf : Ideal (quadOrder Dn) × Ideal (quadOrder Dn) → pic3Subgroup Dn := fun I =>
    if hI : I ∈ P then
      let hex := (hP I hI).2.2.2.2
      ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
    else
      1
  let Pc : pic3Subgroup Dn → Finset (Ideal (quadOrder Dn) × Ideal (quadOrder Dn)) := fun c =>
    P.filter (fun I => classOf I = c)
  have hstep1 : ∑ I ∈ P, g I.1 * g I.2 = ∑ c : pic3Subgroup Dn, ∑ I ∈ Pc c, g I.1 * g I.2 :=
    (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
  have hclass_bound : ∀ c' : picOrder Dn,
      ∀ A : Finset (Ideal (quadOrder Dn)),
        (∀ J ∈ A, RepresentsPicClass Dn J c' ∧ IsPrimitiveIdeal Dn J ∧
          Nat.Coprime (idealNorm Dn J) f) →
        ∑ J ∈ A, g J ≤ Cψ := by
    intro c' A hA
    have hunf := unfolding_single_le Dn f D₀ hDn_neg hD4 hDn hD₀ (by omega) hf_odd c' T hT_pos
    have hsumm : Summable (fun I : {I : Ideal (quadOrder Dn) //
        RepresentsPicClass Dn I c' ∧ IsPrimitiveIdeal Dn I ∧ Nat.Coprime (idealNorm Dn I) f} =>
        g I.1) := summable_of_hasFiniteSupport hunf.1
    exact le_trans
      (sum_le_tsum_subtype _ A hA g (fun J _ => hg_nn J) hsumm)
      (le_trans hunf.2.1 (hCψ (cmPoint Dn c')))
  have hstep2 : ∀ c : pic3Subgroup Dn, ∑ I ∈ Pc c, g I.1 * g I.2 ≤ Cψ ^ 2 := by
    intro c
    let A₁ := (Pc c).image Prod.fst
    let A₂ := (Pc c).image Prod.snd
    have hprod_sub : Pc c ⊆ A₁ ×ˢ A₂ := fun I hI =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hI, Finset.mem_image_of_mem _ hI⟩
    have hrep_of_mem : ∀ I ∈ Pc c,
        RepresentsPicClass Dn I.1 c.1 ∧ RepresentsPicClass Dn I.2 c.1⁻¹ := by
      intro I hI
      obtain ⟨hIP, hceq⟩ := Finset.mem_filter.mp hI
      have hspec := (Classical.choose_spec (hP I hIP).2.2.2.2).2
      have hval : (classOf I).1 = c.1 := congrArg Subtype.val hceq
      have hch : Classical.choose (hP I hIP).2.2.2.2 = c.1 := by
        simpa [classOf, dif_pos hIP] using hval
      rwa [hch] at hspec
    have h1_le : ∑ J ∈ A₁, g J ≤ Cψ := by
      apply hclass_bound c.1 A₁
      intro J hJ
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hJ
      have hIP : I ∈ P := (Finset.mem_filter.mp hI).1
      obtain ⟨hprim1, _, hcop1, _, _⟩ := hP I hIP
      exact ⟨(hrep_of_mem I hI).1, hprim1, hcop1⟩
    have h2_le : ∑ J ∈ A₂, g J ≤ Cψ := by
      apply hclass_bound c.1⁻¹ A₂
      intro J hJ
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hJ
      have hIP : I ∈ P := (Finset.mem_filter.mp hI).1
      obtain ⟨_, hprim2, _, hcop2, _⟩ := hP I hIP
      exact ⟨(hrep_of_mem I hI).2, hprim2, hcop2⟩
    have h2_nn : 0 ≤ ∑ J ∈ A₂, g J := Finset.sum_nonneg (fun J _ => hg_nn J)
    calc ∑ I ∈ Pc c, g I.1 * g I.2
        ≤ ∑ I ∈ A₁ ×ˢ A₂, g I.1 * g I.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hprod_sub
            (fun I _ _ => mul_nonneg (hg_nn _) (hg_nn _))
      _ = (∑ J₁ ∈ A₁, g J₁) * (∑ J₂ ∈ A₂, g J₂) := by
          rw [Finset.sum_product, ← Finset.sum_mul_sum]
      _ ≤ Cψ * Cψ := mul_le_mul h1_le h2_le h2_nn hCψ_pos.le
      _ = Cψ ^ 2 := by ring
  have hstep3 : ∑ c : pic3Subgroup Dn, ∑ I ∈ Pc c, g I.1 * g I.2 ≤
      (Nat.card (pic3Subgroup Dn) : ℝ) * Cψ ^ 2 := by
    calc ∑ c : pic3Subgroup Dn, ∑ I ∈ Pc c, g I.1 * g I.2
        ≤ ∑ _c : pic3Subgroup Dn, Cψ ^ 2 := Finset.sum_le_sum (fun c _ => hstep2 c)
      _ = (Fintype.card (pic3Subgroup Dn) : ℝ) * Cψ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (Nat.card (pic3Subgroup Dn) : ℝ) * Cψ ^ 2 := by
          rw [Nat.card_eq_fintype_card]
  have hpic_le : Nat.card (pic3Subgroup Dn) ≤ 3 ^ 8 * Nat.card (cl3Subgroup D₀) := by
    have h1 : Nat.card (pic3Subgroup Dn) ≤
        3 ^ (f.primeFactors.card + 1) * Nat.card (cl3Subgroup D₀) := by
      rw [hDn]
      exact nonmaximal_pic_three_torsion_le D₀ f hD₀ (by omega) hf_cop6
    have h2 : 3 ^ (f.primeFactors.card + 1) ≤ 3 ^ 8 :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans h1 (Nat.mul_le_mul_right _ h2)
  have hpic_le_R : (Nat.card (pic3Subgroup Dn) : ℝ) ≤
      (3 : ℝ) ^ 8 * (Nat.card (cl3Subgroup D₀) : ℝ) := by
    exact_mod_cast hpic_le
  calc ∑ I ∈ P, g I.1 * g I.2
      = ∑ c : pic3Subgroup Dn, ∑ I ∈ Pc c, g I.1 * g I.2 := hstep1
    _ ≤ (Nat.card (pic3Subgroup Dn) : ℝ) * Cψ ^ 2 := hstep3
    _ ≤ ((3 : ℝ) ^ 8 * (Nat.card (cl3Subgroup D₀) : ℝ)) * Cψ ^ 2 :=
        mul_le_mul_of_nonneg_right hpic_le_R (sq_nonneg Cψ)
    _ = (3 : ℝ) ^ 8 * Cψ ^ 2 * (Nat.card (cl3Subgroup D₀) : ℝ) := by ring

private lemma sigma_fiber_sum_le {T Cψ : ℝ} (hT4 : 4 ≤ T)
    (hCψ_pos : 0 < Cψ) (hCψ : ∀ z : UpperHalfPlane, eisenstein T z ≤ Cψ)
    (Dn D₀ f : ℕ) (hDn : Dn = f ^ 2 * D₀)
    (hD₀ : IsNegFundDisc D₀) (hf_gt1 : 1 < f) (hf_odd : Odd f)
    (hf_cop6 : Nat.Coprime f 6) (hf_omega : f.primeFactors.card ≤ 7)
    (hD4 : 4 < Dn)
    (Tset : Finset (Σ D : ℕ, Ideal (quadOrder D) × Ideal (quadOrder D)))
    (hTset : ∀ t ∈ Tset, t.1 = Dn →
      IsPrimitiveIdeal t.1 t.2.1 ∧
      IsPrimitiveIdeal t.1 t.2.2 ∧
      Nat.Coprime (idealNorm t.1 t.2.1) f ∧
      Nat.Coprime (idealNorm t.1 t.2.2) f ∧
      ∃ c ∈ pic3Subgroup t.1,
        RepresentsPicClass t.1 t.2.1 c ∧
        RepresentsPicClass t.1 t.2.2 c⁻¹) :
    ∑ t ∈ Tset.filter (fun t => t.1 = Dn), idealPairWeight T t ≤
      (3 : ℝ) ^ 8 * Cψ ^ 2 * (Nat.card (cl3Subgroup D₀) : ℝ) := by
  let T_Dn := Tset.filter (fun t => t.1 = Dn)
  let castEmb : {t // t ∈ T_Dn} ↪ Ideal (quadOrder Dn) × Ideal (quadOrder Dn) :=
    ⟨fun t => (Finset.mem_filter.mp t.2).2 ▸ t.1.2, by
      rintro ⟨⟨D₁, I₁⟩, h₁⟩ ⟨⟨D₂, I₂⟩, h₂⟩ heq
      have hd₁ : D₁ = Dn := (Finset.mem_filter.mp h₁).2
      have hd₂ : D₂ = Dn := (Finset.mem_filter.mp h₂).2
      subst hd₁; subst hd₂
      exact Subtype.ext (Sigma.ext rfl (heq_of_eq heq))⟩
  let P : Finset (Ideal (quadOrder Dn) × Ideal (quadOrder Dn)) := T_Dn.attach.map castEmb
  have hsum_cast : ∑ t ∈ T_Dn, idealPairWeight T t =
      ∑ I ∈ P,
        psiT T (Real.sqrt (Dn : ℝ) / (2 * (idealNorm Dn I.1 : ℝ))) *
          psiT T (Real.sqrt (Dn : ℝ) / (2 * (idealNorm Dn I.2 : ℝ))) := by
    rw [← Finset.sum_attach T_Dn (idealPairWeight T), Finset.sum_map]
    apply Finset.sum_congr rfl
    rintro ⟨⟨D₁, I₁⟩, h₁⟩ _
    have hd₁ : D₁ = Dn := (Finset.mem_filter.mp h₁).2
    subst hd₁
    rfl
  rw [show Tset.filter (fun t => t.1 = Dn) = T_Dn from rfl, hsum_cast]
  apply single_disc_pair_sum_le hT4 hCψ_pos hCψ Dn D₀ f hDn hD₀ hf_gt1 hf_odd hf_cop6 hf_omega hD4 P
  intro I hI
  obtain ⟨⟨⟨D₁, I₁⟩, ht⟩, _, rfl⟩ := Finset.mem_map.mp hI
  obtain ⟨ht_Tset, hd₁⟩ := Finset.mem_filter.mp ht
  have hprop := hTset ⟨D₁, I₁⟩ ht_Tset hd₁
  subst hd₁
  exact hprop

set_option maxHeartbeats 400000 in
theorem sieve_caseD_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ X T : ℝ, X1 ≤ X → T = X ^ (1 / 400 : ℝ) →
        ∀ η : ℝ → ℝ,
          Measurable η →
          (∀ u : ℝ, 0 ≤ η u ∧ η u ≤ 1) →
          tsupport η ⊆ Set.Icc (1 / 4 : ℝ) 2 →
          (1 / 2 : ℝ) * (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
            ∑' x : {x : Fin 4 → ℤ //
              x ∈ Ubase s ∧
              x 0 * x 1 ≠ 0 ∧
              0 < archWeight X T s η (fun i => (x i : ℝ)) ∧
              ∃ y z D : ℤ,
                y * (s : ℤ) ^ 2 = x 0 ^ 2 + x 1 * x 2 ∧
                z * (s : ℤ) ^ 2 = x 1 ^ 2 + x 0 * x 3 ∧
                D * (s : ℤ) ^ 6 = Dnum x ∧
                ∃ D₀ f : ℕ,
                  IsNegFundDisc D₀ ∧
                  Odd f ∧
                  1 < f ∧
                  D = (f : ℤ) ^ 2 * (D₀ : ℤ) ∧
                  ∀ p : ℕ, Nat.Prime p → p ∣ f →
                    X ^ (1 / 16 : ℝ) < (p : ℝ) ∧
                    ¬ ((p : ℤ) ∣ 2 * (s : ℤ) * y * z)},
            archWeight X T s η (fun i => (x.1 i : ℝ))) ≤ C * X ^ (15 / 16 : ℝ) := by
  classical
  obtain ⟨Cψ, hCψ_pos, hCψ⟩ := eisenstein_uniform_bound
  obtain ⟨Cap, hCap_pos, hCap⟩ := apriori_linear_bound
  refine ⟨4 * (3 : ℝ) ^ 8 * Cψ ^ 2 * Cap, by positivity, ?_⟩
  intro X T hX hT η _hη_meas hη_bounds hη_supp
  have hX_gt_one : 1 < X := lt_of_lt_of_le one_lt_X1 hX
  have hX_pos : 0 < X := by linarith
  have hη_zero : ∀ u : ℝ, u ∉ Set.Icc (1 / 4 : ℝ) 2 → η u = 0 := fun u hu =>
    image_eq_zero_of_notMem_tsupport (fun h => hu (hη_supp h))
  set B : ℝ := 3 * T ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ)
  have hsp := sieve_param_bounds X T (X ^ (1 / 32 : ℝ)) B hX hT rfl rfl
  have hT4 : 4 ≤ T := le_of_lt hsp.1.2.1
  have hT_pos : 0 < T := by linarith
  have hX16_gt3 : (3 : ℝ) < X ^ (1 / 16 : ℝ) := hsp.1.2.2.2.1
  -- Step 1: Convert inner tsums to a single Finset sum over S
  set M : ℤ := ⌈B⌉
  let box : Finset (Fin 4 → ℤ) := Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-M) M)
  let S : Finset (ℕ × (Fin 4 → ℤ)) :=
    (Finset.Ico 1 ⌈2 * T⌉₊ ×ˢ box).filter (fun p => IsCaseDPred X T η p.1 p.2)
  have hmem_box : ∀ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, ∀ x : Fin 4 → ℤ,
      IsCaseDPred X T η s x → x ∈ box := by
    intro s hs x hx
    rw [Finset.mem_Ico] at hs
    have hnorm := (exists_caseDWitness hX hT hη_bounds hη_zero hs.1 (Nat.lt_ceil.mp hs.2) hx).2
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have habs : |(x i : ℝ)| ≤ (M : ℝ) := calc
      |(x i : ℝ)| = ‖(x i : ℝ)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(fun j => (x j : ℝ))‖ := norm_le_pi_norm (fun j => (x j : ℝ)) i
      _ ≤ B := le_of_lt hnorm
      _ ≤ (M : ℝ) := Int.le_ceil B
    have ⟨hlo, hhi⟩ := abs_le.mp habs
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  have hmem_S : ∀ p : ℕ × (Fin 4 → ℤ),
      p ∈ S ↔ p.1 ∈ Finset.Ico 1 ⌈2 * T⌉₊ ∧ IsCaseDPred X T η p.1 p.2 := by
    intro ⟨s, x⟩
    simp only [S, Finset.mem_filter, Finset.mem_product]
    constructor
    · intro ⟨⟨hs, _⟩, hx⟩; exact ⟨hs, hx⟩
    · intro ⟨hs, hx⟩; exact ⟨⟨hs, hmem_box s hs x hx⟩, hx⟩
  have hsum_eq_S :
      (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
        ∑' x : {x : Fin 4 → ℤ // IsCaseDPred X T η s x},
          archWeight X T s η (fun i => (x.1 i : ℝ))) =
        ∑ p ∈ S, archWeight X T p.1 η (fun i => (p.2 i : ℝ)) := by
    have hinner : ∀ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
        (∑' x : {x : Fin 4 → ℤ // IsCaseDPred X T η s x},
          archWeight X T s η (fun i => (x.1 i : ℝ))) =
          ∑ x ∈ box.filter (IsCaseDPred X T η s),
            archWeight X T s η (fun i => (x i : ℝ)) := by
      intro s hs
      have hiff : ∀ x : Fin 4 → ℤ,
          IsCaseDPred X T η s x ↔ x ∈ box.filter (IsCaseDPred X T η s) := fun x =>
        ⟨fun hx => Finset.mem_filter.mpr ⟨hmem_box s hs x hx, hx⟩,
         fun hx => (Finset.mem_filter.mp hx).2⟩
      let e : {x : Fin 4 → ℤ // IsCaseDPred X T η s x} ≃
          {x : Fin 4 → ℤ // x ∈ box.filter (IsCaseDPred X T η s)} :=
        Equiv.subtypeEquivRight hiff
      calc (∑' x : {x : Fin 4 → ℤ // IsCaseDPred X T η s x},
              archWeight X T s η (fun i => (x.1 i : ℝ)))
          = ∑' y : {x : Fin 4 → ℤ // x ∈ box.filter (IsCaseDPred X T η s)},
              archWeight X T s η (fun i => (y.1 i : ℝ)) :=
            e.tsum_eq (fun y => archWeight X T s η (fun i => (y.1 i : ℝ)))
        _ = ∑ y : {x : Fin 4 → ℤ // x ∈ box.filter (IsCaseDPred X T η s)},
              archWeight X T s η (fun i => (y.1 i : ℝ)) := tsum_fintype _
        _ = ∑ x ∈ box.filter (IsCaseDPred X T η s),
              archWeight X T s η (fun i => (x i : ℝ)) :=
            Finset.sum_coe_sort (box.filter (IsCaseDPred X T η s))
              (fun x => archWeight X T s η (fun i => (x i : ℝ)))
    rw [Finset.sum_congr rfl hinner]
    simp only [Finset.sum_filter, S]
    rw [← Finset.sum_product']
  -- Step 2: Apply the exact 2-to-1 bijection on S
  let wit : (p : ℕ × (Fin 4 → ℤ)) → p ∈ S → CaseDWitness X T η p.1 p.2 := fun p hp =>
    let ⟨hs, hx⟩ := (hmem_S p).mp hp
    let ⟨hs1, hs2⟩ := Finset.mem_Ico.mp hs
    Classical.choice (exists_caseDWitness hX hT hη_bounds hη_zero hs1 (Nat.lt_ceil.mp hs2) hx).1
  let φ : ℕ × (Fin 4 → ℤ) → Σ D : ℕ, Ideal (quadOrder D) × Ideal (quadOrder D) := fun p =>
    if hp : p ∈ S then ⟨(wit p hp).D, (wit p hp).I⟩ else ⟨0, (⊥, ⊥)⟩
  let Tset : Finset (Σ D : ℕ, Ideal (quadOrder D) × Ideal (quadOrder D)) := S.image φ
  have htwo_to_one :
      (1 / 2 : ℝ) * ∑ p ∈ S, archWeight X T p.1 η (fun i => (p.2 i : ℝ)) ≤
        ∑ t ∈ Tset, idealPairWeight T t := by
    have hfib : ∑ p ∈ S, archWeight X T p.1 η (fun i => (p.2 i : ℝ)) =
        ∑ t ∈ Tset, ∑ p ∈ S.filter (fun p => φ p = t),
          archWeight X T p.1 η (fun i => (p.2 i : ℝ)) :=
      (Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem φ hp) _).symm
    have hfib_le : ∀ t ∈ Tset,
        ∑ p ∈ S.filter (fun p => φ p = t),
          archWeight X T p.1 η (fun i => (p.2 i : ℝ)) ≤
          2 * idealPairWeight T t := by
      intro t ht
      obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp ht
      let w₀ := wit p₀ hp₀
      let q₀ : ℕ × (Fin 4 → ℤ) := (p₀.1, -p₀.2)
      have hq₀ : q₀ ∈ S := (hmem_S q₀).mpr ⟨((hmem_S p₀).mp hp₀).1, w₀.hneg_mem⟩
      have hq₀_ne : q₀ ≠ p₀ := fun h => w₀.hneg_ne (congrArg Prod.snd h)
      have hfilter_eq : S.filter (fun p => φ p = φ p₀) = {p₀, q₀} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ⟨hp, heq⟩
          simp only [φ, dif_pos hp, dif_pos hp₀] at heq
          exact (caseDWitness_sigma_eq_iff w₀ (wit p hp)).mp heq
        · rintro (rfl | rfl)
          · exact ⟨hp₀, rfl⟩
          · refine ⟨hq₀, ?_⟩
            simp only [φ, dif_pos hq₀, dif_pos hp₀]
            exact (caseDWitness_sigma_eq_iff w₀ (wit q₀ hq₀)).mpr (Or.inr rfl)
      rw [hfilter_eq, Finset.sum_pair hq₀_ne.symm]
      have hw_neg : archWeight X T q₀.1 η (fun i => (q₀.2 i : ℝ)) =
          archWeight X T p₀.1 η (fun i => (p₀.2 i : ℝ)) := archWeight_neg X T p₀.1 η p₀.2
      rw [hw_neg, ← two_mul]
      have hle : archWeight X T p₀.1 η (fun i => (p₀.2 i : ℝ)) ≤ idealPairWeight T (φ p₀) := by
        simp only [φ, dif_pos hp₀]
        exact archWeight_le_idealPairWeight hT_pos (fun u => (hη_bounds u).2) w₀
      linarith
    have hsum_le : ∑ p ∈ S, archWeight X T p.1 η (fun i => (p.2 i : ℝ)) ≤
        ∑ t ∈ Tset, 2 * idealPairWeight T t := by
      rw [hfib]
      exact Finset.sum_le_sum hfib_le
    rw [← Finset.mul_sum] at hsum_le
    linarith
  -- Step 3: Decompose Tset by conductor f and fundamental discriminant -D₀
  let Fset : Finset ℕ :=
    (Finset.Ioc ⌊X ^ (1 / 16 : ℝ)⌋₊ ⌊X ^ (1 / 2 : ℝ)⌋₊).filter
      (fun f => Odd f ∧ Nat.Coprime f 6 ∧ f.primeFactors.card ≤ 7)
  have hcover : ∀ t ∈ Tset, ∃ f ∈ Fset, ∃ d ∈ FMinus (2 * X / (f : ℝ) ^ 2),
      t.1 = f ^ 2 * d.natAbs := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    let w := wit p hp
    have hf_mem : w.f ∈ Fset := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩,
        w.hf_odd, w.hf_cop6, w.hf_omega⟩
      · exact (Nat.floor_lt (by positivity)).mpr w.hf_low
      · exact Nat.le_floor (le_of_lt w.hf_high)
    have hD₀_mem : -(w.D₀ : ℤ) ∈ FMinus (2 * X / (w.f : ℝ) ^ 2) := by
      rw [mem_FMinus_iff]
      refine ⟨w.D₀, by have := w.hD₀_ge; omega, ?_, w.hD₀, rfl⟩
      apply Nat.le_floor
      have hf_pos : (0 : ℝ) < (w.f : ℝ) :=
        Nat.cast_pos.mpr (lt_trans (by norm_num) w.hf_gt1)
      rw [le_div_iff₀ (sq_pos_of_pos hf_pos)]
      have hmul : (w.D₀ : ℝ) * (w.f : ℝ) ^ 2 = (w.D : ℝ) := by
        have : (w.f : ℝ) ^ 2 * (w.D₀ : ℝ) = (w.D : ℝ) := by exact_mod_cast w.hD_eq.symm
        linarith
      linarith [w.hD_le]
    refine ⟨w.f, hf_mem, -(w.D₀ : ℤ), hD₀_mem, ?_⟩
    simp only [φ, dif_pos hp, Int.natAbs_neg, Int.natAbs_natCast]
    exact w.hD_eq
  have hTset_decomp : ∑ t ∈ Tset, idealPairWeight T t ≤
      ∑ f ∈ Fset, ∑ d ∈ FMinus (2 * X / (f : ℝ) ^ 2),
        ∑ t ∈ Tset.filter (fun t => t.1 = f ^ 2 * d.natAbs), idealPairWeight T t :=
    sum_sigma_decomp Tset Sigma.fst (idealPairWeight T)
      (fun t _ => idealPairWeight_nonneg hT_pos t)
      Fset (fun f => FMinus (2 * X / (f : ℝ) ^ 2)) hcover
  -- Step 4: Bound each fixed (f, d) block via sigma_fiber_sum_le
  have hblock_le : ∀ f ∈ Fset, ∀ d ∈ FMinus (2 * X / (f : ℝ) ^ 2),
      ∑ t ∈ Tset.filter (fun t => t.1 = f ^ 2 * d.natAbs), idealPairWeight T t ≤
        (3 : ℝ) ^ 8 * Cψ ^ 2 * (Nat.card (cl3Subgroup d.natAbs) : ℝ) := by
    intro f hf d hd
    obtain ⟨hf_ioc, hf_odd, hf_cop6, hf_omega⟩ := Finset.mem_filter.mp hf
    obtain ⟨hf_gt_fl, _⟩ := Finset.mem_Ioc.mp hf_ioc
    have hf_low : X ^ (1 / 16 : ℝ) < (f : ℝ) := Nat.lt_of_floor_lt hf_gt_fl
    have hf_gt3 : (3 : ℝ) < (f : ℝ) := lt_trans hX16_gt3 hf_low
    have hf_ge4 : 4 ≤ f := by
      have : 3 < f := by exact_mod_cast hf_gt3
      omega
    obtain ⟨D₀, hD₀_ge1, _, hD₀, rfl⟩ := mem_FMinus_iff.mp hd
    have hD₀_ge3 : 3 ≤ D₀ := (disc_unique_factorization D₀ hD₀_ge1).1.2 hD₀
    have hnatAbs : (-(D₀ : ℤ)).natAbs = D₀ := by simp
    rw [hnatAbs]
    set Dn : ℕ := f ^ 2 * D₀
    have hD4 : 4 < Dn := calc
      4 < 4 ^ 2 * 3 := by norm_num
      _ ≤ f ^ 2 * D₀ := Nat.mul_le_mul (Nat.pow_le_pow_left hf_ge4 2) hD₀_ge3
    apply sigma_fiber_sum_le hT4 hCψ_pos (fun z => (hCψ T hT4 z).2)
      Dn D₀ f rfl hD₀ (by omega) hf_odd hf_cop6 hf_omega hD4 Tset
    intro t ht ht_eq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    let w := wit p hp
    have hφp : φ p = ⟨w.D, w.I⟩ := dif_pos hp
    have hDeq : w.D = Dn := by
      have : (φ p).1 = Dn := ht_eq
      rwa [hφp] at this
    have hwf_eq : w.f = f := by
      have hDn_neg : IsNegDisc Dn := isNegDisc_sq_mul_fund hD₀ hf_odd (by omega)
      have huniq := (disc_unique_factorization Dn (by omega)).2.1 hDn_neg
      have h1 : (w.f, w.D₀) = (f, D₀) :=
        huniq.unique ⟨w.hf_gt1.le, w.hD₀, hDeq.symm.trans w.hD_eq⟩ ⟨by omega, hD₀, rfl⟩
      exact congrArg Prod.fst h1
    rw [hφp, ← hwf_eq]
    exact ⟨w.hI_prim1, w.hI_prim2, w.hI_cop1.2, w.hI_cop2.2, w.hI_pic⟩
  -- Step 5: Sum over d ∈ FMinus (2 * X / f^2) via apriori_linear_bound
  have hf_sum_le : ∀ f ∈ Fset,
      ∑ d ∈ FMinus (2 * X / (f : ℝ) ^ 2),
        ∑ t ∈ Tset.filter (fun t => t.1 = f ^ 2 * d.natAbs), idealPairWeight T t ≤
        (2 * (3 : ℝ) ^ 8 * Cψ ^ 2 * Cap * X) * (1 / (f : ℝ) ^ 2) := by
    intro f hf
    obtain ⟨hf_ioc, _, _, _⟩ := Finset.mem_filter.mp hf
    obtain ⟨hf_gt_fl, hf_le_fl⟩ := Finset.mem_Ioc.mp hf_ioc
    have hf_low : X ^ (1 / 16 : ℝ) < (f : ℝ) := Nat.lt_of_floor_lt hf_gt_fl
    have hf_pos : (0 : ℝ) < (f : ℝ) := lt_trans (by linarith) hf_low
    have hf_le_sqrt : (f : ℝ) ≤ X ^ (1 / 2 : ℝ) :=
      le_trans (Nat.cast_le.mpr hf_le_fl) (Nat.floor_le (by positivity))
    have hfsq_le_X : (f : ℝ) ^ 2 ≤ X := by
      have h1 : (f : ℝ) ^ 2 ≤ (X ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hf_pos.le hf_le_sqrt 2
      have h2 : (X ^ (1 / 2 : ℝ)) ^ 2 = X := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
        norm_num
      linarith
    have hY_ge1 : (1 : ℝ) ≤ 2 * X / (f : ℝ) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hf_pos)]
      linarith
    calc ∑ d ∈ FMinus (2 * X / (f : ℝ) ^ 2),
            ∑ t ∈ Tset.filter (fun t => t.1 = f ^ 2 * d.natAbs), idealPairWeight T t
        ≤ ∑ d ∈ FMinus (2 * X / (f : ℝ) ^ 2),
            (3 : ℝ) ^ 8 * Cψ ^ 2 * (Nat.card (cl3Subgroup d.natAbs) : ℝ) :=
          Finset.sum_le_sum (fun d hd => hblock_le f hf d hd)
      _ = (3 : ℝ) ^ 8 * Cψ ^ 2 *
            ∑ d ∈ FMinus (2 * X / (f : ℝ) ^ 2), (Nat.card (cl3Subgroup d.natAbs) : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (3 : ℝ) ^ 8 * Cψ ^ 2 * (Cap * (2 * X / (f : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hCap _ hY_ge1) (by positivity)
      _ = (2 * (3 : ℝ) ^ 8 * Cψ ^ 2 * Cap * X) * (1 / (f : ℝ) ^ 2) := by ring
  -- Step 6: Sum 1 / f^2 over f ∈ Fset via hasSum_moebius_div_sq
  have htail := (hasSum_moebius_div_sq.2.2.2.1 (X ^ (1 / 16 : ℝ)) (by linarith)).1
  have hFset_tail : ∑ f ∈ Fset, 1 / (f : ℝ) ^ 2 ≤ 2 / X ^ (1 / 16 : ℝ) :=
    le_trans
      (sum_le_tsum_subtype (fun f : ℕ => X ^ (1 / 16 : ℝ) < (f : ℝ)) Fset
        (fun f hf => Nat.lt_of_floor_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hf).1).1)
        (fun f => 1 / (f : ℝ) ^ 2) (fun _ _ => by positivity) htail.1)
      htail.2
  -- Step 7: Combine all bounds
  have hrpow_div : X / X ^ (1 / 16 : ℝ) = X ^ (15 / 16 : ℝ) := by
    calc X / X ^ (1 / 16 : ℝ)
        = X ^ (1 : ℝ) / X ^ (1 / 16 : ℝ) := by rw [Real.rpow_one]
      _ = X ^ ((1 : ℝ) - 1 / 16) := (Real.rpow_sub hX_pos 1 (1 / 16)).symm
      _ = X ^ (15 / 16 : ℝ) := by norm_num
  change (1 / 2 : ℝ) * (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
      ∑' x : {x : Fin 4 → ℤ // IsCaseDPred X T η s x},
        archWeight X T s η (fun i => (x.1 i : ℝ))) ≤
    4 * (3 : ℝ) ^ 8 * Cψ ^ 2 * Cap * X ^ (15 / 16 : ℝ)
  calc (1 / 2 : ℝ) * (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
          ∑' x : {x : Fin 4 → ℤ // IsCaseDPred X T η s x},
            archWeight X T s η (fun i => (x.1 i : ℝ)))
      = (1 / 2 : ℝ) * ∑ p ∈ S, archWeight X T p.1 η (fun i => (p.2 i : ℝ)) := by
        rw [hsum_eq_S]
    _ ≤ ∑ t ∈ Tset, idealPairWeight T t := htwo_to_one
    _ ≤ ∑ f ∈ Fset, ∑ d ∈ FMinus (2 * X / (f : ℝ) ^ 2),
          ∑ t ∈ Tset.filter (fun t => t.1 = f ^ 2 * d.natAbs), idealPairWeight T t :=
        hTset_decomp
    _ ≤ ∑ f ∈ Fset, (2 * (3 : ℝ) ^ 8 * Cψ ^ 2 * Cap * X) * (1 / (f : ℝ) ^ 2) :=
        Finset.sum_le_sum hf_sum_le
    _ = (2 * (3 : ℝ) ^ 8 * Cψ ^ 2 * Cap * X) * ∑ f ∈ Fset, 1 / (f : ℝ) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * (3 : ℝ) ^ 8 * Cψ ^ 2 * Cap * X) * (2 / X ^ (1 / 16 : ℝ)) :=
        mul_le_mul_of_nonneg_left hFset_tail (by positivity)
    _ = 4 * (3 : ℝ) ^ 8 * Cψ ^ 2 * Cap * (X / X ^ (1 / 16 : ℝ)) := by ring
    _ = 4 * (3 : ℝ) ^ 8 * Cψ ^ 2 * Cap * X ^ (15 / 16 : ℝ) := by rw [hrpow_div]

end Cl3DhN2Lattice
end
