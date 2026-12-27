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
import Formal.Cl3DhN2Lattice.D_syzygy
import Formal.Cl3DhN2Lattice.D_psi
import Formal.Cl3DhN2Lattice.D_W_Sfund
import Formal.Cl3DhN2Lattice.D_sieve
import Formal.Cl3DhN2Lattice.L_divisor_1
import Formal.Cl3DhN2Lattice.L_sieve_params
import Formal.Cl3DhN2Lattice.D_Dp
import Formal.Cl3DhN2Lattice.D_disc
import Formal.Cl3DhN2Lattice.D_local_U
import Formal.Cl3DhN2Lattice.D_local_quad
import Formal.Cl3DhN2Lattice.D_mobius_R
import Formal.Cl3DhN2Lattice.D_padic_meas
import Formal.Cl3DhN2Lattice.D_quad_field
import Formal.Cl3DhN2Lattice.D_quad_order
import Formal.Cl3DhN2Lattice.D_rescaled
import Formal.Cl3DhN2Lattice.D_valid

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma psi_nonneg (u : ℝ) : 0 ≤ psi u := by
  unfold psi psiNormConst
  have hnorm : 0 ≤ ∫ t in Set.Ioi (0 : ℝ), psiBump t / t ^ 2 :=
    MeasureTheory.integral_nonneg fun t => div_nonneg psiBump.nonneg (sq_nonneg t)
  exact mul_nonneg (div_nonneg Real.pi_nonneg (mul_nonneg (by norm_num) hnorm)) psiBump.nonneg

private lemma psiT_nonneg {T : ℝ} (hT : 0 ≤ T) (u : ℝ) : 0 ≤ psiT T u :=
  mul_nonneg (inv_nonneg.mpr hT) (psi_nonneg _)

private lemma archWeight_nonneg {X T : ℝ} (hT : 0 ≤ T) (s : ℕ) {η : ℝ → ℝ}
    (hη : ∀ u : ℝ, 0 ≤ η u) (x : Fin 4 → ℝ) :
    0 ≤ archWeight X T s η x := by
  unfold archWeight
  dsimp only
  split_ifs
  · exact mul_nonneg (mul_nonneg (hη _) (psiT_nonneg hT _)) (psiT_nonneg hT _)
  · exact le_rfl

private lemma abs_moebius_cast_le_one (d : ℕ) :
    |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
  by_cases h : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    simp

theorem sieve_degen_v1v2_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ X : ℝ, X1 ≤ X →
        ∀ η : ℝ → ℝ, Measurable η →
          (∀ u : ℝ, 0 ≤ η u ∧ η u ≤ 1) →
          tsupport η ⊆ Set.Icc (1 / 4 : ℝ) 2 →
          |(1 / 2 : ℝ) * ∑ s ∈ Finset.Ico 1 ⌈2 * X ^ (1 / 400 : ℝ)⌉₊,
            ∑ d ∈ (Finset.Icc 1 ⌊X ^ (1 / 32 : ℝ)⌋₊).filter
              (fun d : ℕ => Nat.Coprime d (2 * s)),
              (ArithmeticFunction.moebius d : ℝ) *
                (∑' x : Fin 4 → ℤ,
                  Set.indicator
                    {y : Fin 4 → ℤ |
                      y ∈ Ubase s ∧ y 0 * y 1 = 0 ∧ (d : ℤ) ^ 2 ∣ Dnum y}
                    (fun y : Fin 4 → ℤ =>
                      archWeight X (X ^ (1 / 400 : ℝ)) s η (fun i => (y i : ℝ)))
                    x)| ≤
            C * X ^ (76 / 100 : ℝ) := by
  classical
  obtain ⟨Cτ, hCτ_ge_one, hCτ⟩ := tau_le_const_rpow.1 (1 / 1000 : ℝ) (by norm_num)
  have hCτ_pos : 0 < Cτ := by linarith
  let M : ℝ := ⨆ u : ℝ, |psi u|
  refine ⟨1458 * Cτ * (2 : ℝ) ^ (1 / 1000 : ℝ) * (M ^ 2 + 1), by positivity, ?_⟩
  intro X hX η _hη_meas hη_bnd hη_supp
  set T : ℝ := X ^ (1 / 400 : ℝ) with hT_def
  set D₁ : ℝ := X ^ (1 / 32 : ℝ) with hD₁_def
  set B : ℝ := 3 * T ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ) with hB_def
  have hparams := sieve_param_bounds X T D₁ B hX hT_def hD₁_def hB_def
  have hT_ge8 : 8 ≤ T := hparams.1.1
  have hT_pos : 0 < T := by linarith
  have hX_ge_one : (1 : ℝ) ≤ X := by
    have hX1 : (1 : ℝ) ≤ X1 := by
      unfold X1
      exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 8)
    linarith
  have hX_pos : 0 < X := by linarith
  have hB_ge_one : (1 : ℝ) ≤ B := by
    have hT32 : (1 : ℝ) ≤ T ^ (3 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hX14 : (1 : ℝ) ≤ X ^ (1 / 4 : ℝ) := Real.one_le_rpow hX_ge_one (by norm_num)
    have hmul : (1 : ℝ) ≤ T ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ) :=
      one_le_mul_of_one_le_of_one_le hT32 hX14
    linarith [hB_def]
  have hη_nonneg : ∀ u : ℝ, 0 ≤ η u := fun u => (hη_bnd u).1
  have hη_zero : ∀ u : ℝ, u ∉ Set.Icc (1 / 4 : ℝ) 2 → η u = 0 :=
    fun u hu => image_eq_zero_of_notMem_tsupport fun h => hu (hη_supp h)
  -- Finite box covering all `x ∈ ℤ⁴` with `‖x‖_∞ < B` and `x 0 * x 1 = 0`.
  let N : ℕ := ⌊B⌋₊
  let I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hI_card : I.card = 2 * N + 1 := by
    simp only [I, Int.card_Icc]
    omega
  let box0 : Finset (Fin 4 → ℤ) :=
    Fintype.piFinset (fun i : Fin 4 => if i = 0 then ({0} : Finset ℤ) else I)
  let box1 : Finset (Fin 4 → ℤ) :=
    Fintype.piFinset (fun i : Fin 4 => if i = 1 then ({0} : Finset ℤ) else I)
  let boxDeg : Finset (Fin 4 → ℤ) := box0 ∪ box1
  have hbox0_card : box0.card = I.card ^ 3 := by
    rw [Fintype.card_piFinset, Fin.prod_univ_four]
    simp
    ring
  have hbox1_card : box1.card = I.card ^ 3 := by
    rw [Fintype.card_piFinset, Fin.prod_univ_four]
    simp
    ring
  have hboxDeg_card_nat : boxDeg.card ≤ 2 * I.card ^ 3 := by
    calc boxDeg.card ≤ box0.card + box1.card := Finset.card_union_le box0 box1
      _ = 2 * I.card ^ 3 := by rw [hbox0_card, hbox1_card]; ring
  have hboxDeg_card : (boxDeg.card : ℝ) ≤ 54 * B ^ 3 := by
    have hN_le : (N : ℝ) ≤ B := Nat.floor_le (by linarith)
    have hI_le : (I.card : ℝ) ≤ 3 * B := by
      rw [hI_card]
      push_cast
      linarith
    calc (boxDeg.card : ℝ)
        ≤ ((2 * I.card ^ 3 : ℕ) : ℝ) := by exact_mod_cast hboxDeg_card_nat
      _ = 2 * (I.card : ℝ) ^ 3 := by push_cast; ring
      _ ≤ 2 * (3 * B) ^ 3 := by gcongr
      _ = 54 * B ^ 3 := by ring
  have hmem_boxDeg : ∀ x : Fin 4 → ℤ,
      x 0 * x 1 = 0 → ‖(fun i => (x i : ℝ))‖ < B → x ∈ boxDeg := by
    intro x hx01 hnorm
    have hcoord : ∀ i : Fin 4, x i ∈ I := by
      intro i
      have hi : |(x i : ℝ)| < B := by
        calc |(x i : ℝ)| = ‖(x i : ℝ)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖(fun j => (x j : ℝ))‖ := norm_le_pi_norm (fun j => (x j : ℝ)) i
          _ < B := hnorm
      have habs : (x i).natAbs ≤ N := by
        apply Nat.le_floor
        rw [abs_lt] at hi
        rcases le_total 0 (x i) with hpos | hneg
        · have h1 : ((x i).natAbs : ℤ) = x i := Int.natAbs_of_nonneg hpos
          calc ((x i).natAbs : ℝ) = (((x i).natAbs : ℤ) : ℝ) := (Int.cast_natCast _).symm
            _ = (x i : ℝ) := by rw [h1]
            _ ≤ B := hi.2.le
        · have h1 : ((x i).natAbs : ℤ) = -x i := Int.ofNat_natAbs_of_nonpos hneg
          calc ((x i).natAbs : ℝ) = (((x i).natAbs : ℤ) : ℝ) := (Int.cast_natCast _).symm
            _ = ((-x i : ℤ) : ℝ) := by rw [h1]
            _ = -(x i : ℝ) := Int.cast_neg _
            _ ≤ B := by linarith
      rw [Finset.mem_Icc]
      omega
    rcases mul_eq_zero.mp hx01 with h0 | h1
    · refine Finset.mem_union_left _ (Fintype.mem_piFinset.mpr fun i => ?_)
      split_ifs with hi
      · subst hi; simp [h0]
      · exact hcoord i
    · refine Finset.mem_union_right _ (Fintype.mem_piFinset.mpr fun i => ?_)
      split_ifs with hi
      · subst hi; simp [h1]
      · exact hcoord i
  -- Per-tuple upper bound and per-`s` upper bound.
  let termBound : ℝ := Cτ * (2 * X) ^ (1 / 1000 : ℝ) * (M ^ 2 * T ^ (-2 : ℤ))
  have htermBound_nonneg : 0 ≤ termBound := by
    have : 0 ≤ T ^ (-2 : ℤ) := zpow_nonneg hT_pos.le _
    positivity
  have hper_s : ∀ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
      |∑ d ∈ (Finset.Icc 1 ⌊D₁⌋₊).filter (fun d : ℕ => Nat.Coprime d (2 * s)),
        (ArithmeticFunction.moebius d : ℝ) *
          (∑' x : Fin 4 → ℤ,
            Set.indicator
              {y : Fin 4 → ℤ |
                y ∈ Ubase s ∧ y 0 * y 1 = 0 ∧ (d : ℤ) ^ 2 ∣ Dnum y}
              (fun y : Fin 4 → ℤ =>
                archWeight X T s η (fun i => (y i : ℝ)))
              x)| ≤
      (boxDeg.card : ℝ) * termBound := by
    intro s hs
    rw [Finset.mem_Ico] at hs
    have hs_ge1 : 1 ≤ s := hs.1
    have hs_lt : (s : ℝ) < 2 * T := Nat.lt_ceil.mp hs.2
    let Sd : Finset ℕ := (Finset.Icc 1 ⌊D₁⌋₊).filter (fun d : ℕ => Nat.Coprime d (2 * s))
    let f : ℕ → (Fin 4 → ℤ) → ℝ := fun d x =>
      Set.indicator
        {y : Fin 4 → ℤ | y ∈ Ubase s ∧ y 0 * y 1 = 0 ∧ (d : ℤ) ^ 2 ∣ Dnum y}
        (fun y : Fin 4 → ℤ => archWeight X T s η (fun i => (y i : ℝ)))
        x
    -- Replace each `tsum` by a finite sum over `boxDeg`.
    have htsum_eq : ∀ d : ℕ, ∑' x : Fin 4 → ℤ, f d x = ∑ x ∈ boxDeg, f d x := by
      intro d
      apply tsum_eq_sum
      intro x hx_not
      by_contra hne
      simp only [f, Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_right_iff, not_forall] at hne
      obtain ⟨⟨hxU, hx01, _⟩, hW_ne⟩ := hne
      have hW_pos : 0 < archWeight X T s η (fun i => (x i : ℝ)) :=
        lt_of_le_of_ne (archWeight_nonneg hT_pos.le s hη_nonneg _) (Ne.symm hW_ne)
      obtain ⟨_, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnorm, _, _, _, _, _, _⟩ :=
        hparams.2 η s x hη_bnd hη_zero hs_ge1 hs_lt hxU hW_pos
      exact hx_not (hmem_boxDeg x hx01 hnorm)
    change |∑ d ∈ Sd, (ArithmeticFunction.moebius d : ℝ) * ∑' x : Fin 4 → ℤ, f d x| ≤ _
    simp_rw [htsum_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc ∑ x ∈ boxDeg, |∑ d ∈ Sd, (ArithmeticFunction.moebius d : ℝ) * f d x|
        ≤ ∑ _x ∈ boxDeg, termBound := by
          refine Finset.sum_le_sum fun x _hx => ?_
          by_cases hx_good :
              x ∈ Ubase s ∧ x 0 * x 1 = 0 ∧ 0 < archWeight X T s η (fun i => (x i : ℝ))
          · obtain ⟨hxU, hx01, hW_pos⟩ := hx_good
            obtain ⟨_, _, _, D, _, _, _, _,
              _, _, _, _, _, _, _, _, _, _, hD_le, hD_gt4, _, _, _, hdvd_iff, _,
              _, _, _, _, _, hW_le⟩ :=
              hparams.2 η s x hη_bnd hη_zero hs_ge1 hs_lt hxU hW_pos
            set w : ℝ := archWeight X T s η (fun i => (x i : ℝ))
            have hD_ge1 : 1 ≤ D.toNat := by omega
            have hD_eq : (D.toNat : ℤ) = D := Int.toNat_of_nonneg (by omega)
            have hD_cast : (D.toNat : ℝ) = (D : ℝ) := by exact_mod_cast hD_eq
            have hsub :
                Sd.filter (fun d : ℕ => (d : ℤ) ^ 2 ∣ Dnum x) ⊆ D.toNat.divisors := by
              intro d hd
              rw [Finset.mem_filter] at hd
              have hd_cop : Nat.Coprime d (2 * s) := (Finset.mem_filter.mp hd.1).2
              have hgcd : Int.gcd (d : ℤ) (2 * (s : ℤ)) = 1 := by
                have h2s : (2 * (s : ℤ)) = ((2 * s : ℕ) : ℤ) := by push_cast; rfl
                rw [h2s, Int.gcd_natCast_natCast]
                exact hd_cop
              have hd_sq_D : (d : ℤ) ^ 2 ∣ D := (hdvd_iff (d : ℤ) hgcd).mp hd.2
              have hd_D : (d : ℤ) ∣ D :=
                dvd_trans (dvd_pow_self (d : ℤ) (by norm_num)) hd_sq_D
              have hd_Dnat : d ∣ D.toNat := Int.ofNat_dvd.mp (hD_eq.symm ▸ hd_D)
              exact Nat.mem_divisors.mpr ⟨hd_Dnat, by omega⟩
            calc |∑ d ∈ Sd, (ArithmeticFunction.moebius d : ℝ) * f d x|
                ≤ ∑ d ∈ Sd, |(ArithmeticFunction.moebius d : ℝ) * f d x| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ d ∈ Sd, (if (d : ℤ) ^ 2 ∣ Dnum x then w else 0) := by
                  refine Finset.sum_le_sum fun d _hd => ?_
                  rw [abs_mul]
                  have hf_nonneg : 0 ≤ f d x := by
                    simp only [f, Set.indicator_apply]
                    split_ifs
                    · exact hW_pos.le
                    · exact le_rfl
                  have h1 : |(ArithmeticFunction.moebius d : ℝ)| * |f d x| ≤ f d x := by
                    rw [abs_of_nonneg hf_nonneg]
                    exact mul_le_of_le_one_left hf_nonneg (abs_moebius_cast_le_one d)
                  have hf_eq : f d x = if (d : ℤ) ^ 2 ∣ Dnum x then w else 0 := by
                    simp only [f, Set.indicator_apply, Set.mem_ofPred_eq, hxU, hx01, true_and, w]
                  linarith
              _ = ((Sd.filter (fun d : ℕ => (d : ℤ) ^ 2 ∣ Dnum x)).card : ℝ) * w := by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              _ ≤ ((D.toNat.divisors).card : ℝ) * w := by
                  gcongr
              _ ≤ (Cτ * (D.toNat : ℝ) ^ (1 / 1000 : ℝ)) * (M ^ 2 * T ^ (-2 : ℤ)) := by
                  have htau := hCτ D.toNat hD_ge1
                  exact mul_le_mul htau hW_le hW_pos.le (by positivity)
              _ ≤ termBound := by
                  have hrpow : (D.toNat : ℝ) ^ (1 / 1000 : ℝ) ≤ (2 * X) ^ (1 / 1000 : ℝ) :=
                    Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) (by norm_num)
                  have hT_zpow : 0 ≤ T ^ (-2 : ℤ) := zpow_nonneg hT_pos.le _
                  dsimp only [termBound]
                  gcongr
          · have hzero : ∀ d ∈ Sd, (ArithmeticFunction.moebius d : ℝ) * f d x = 0 := by
              intro d _hd
              have hfd : f d x = 0 := by
                simp only [f, Set.indicator_apply, Set.mem_ofPred_eq]
                split_ifs with hcond
                · have hnn : 0 ≤ archWeight X T s η (fun i => (x i : ℝ)) :=
                    archWeight_nonneg hT_pos.le s hη_nonneg _
                  have hnotpos : ¬ (0 < archWeight X T s η (fun i => (x i : ℝ))) :=
                    fun hp => hx_good ⟨hcond.1, hcond.2.1, hp⟩
                  linarith
                · rfl
              rw [hfd, mul_zero]
            rw [Finset.sum_eq_zero hzero, abs_zero]
            exact htermBound_nonneg
      _ = (boxDeg.card : ℝ) * termBound := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- Bound the number of integers `1 ≤ s < 2 T`.
  have hs_card : ((Finset.Ico 1 ⌈2 * T⌉₊).card : ℝ) ≤ 2 * T := by
    rw [Nat.card_Ico]
    by_cases h0 : ⌈2 * T⌉₊ = 0
    · simp [h0]; linarith
    · have hlt : ⌈2 * T⌉₊ - 1 < ⌈2 * T⌉₊ :=
        Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos
      exact (Nat.lt_ceil.mp hlt).le
  -- Combine bounds and simplify the exponents of `X`.
  have hT_pow32 : T ^ (3 / 2 : ℝ) = X ^ (3 / 800 : ℝ) := by
    rw [hT_def, ← Real.rpow_mul hX_pos.le]
    norm_num
  have hB_pow3 : B ^ 3 = 27 * X ^ (609 / 800 : ℝ) := by
    rw [hB_def, hT_pow32]
    have hprod : X ^ (3 / 800 : ℝ) * X ^ (1 / 4 : ℝ) = X ^ (203 / 800 : ℝ) := by
      rw [← Real.rpow_add hX_pos]
      norm_num
    have hcube : (X ^ (203 / 800 : ℝ)) ^ 3 = X ^ (609 / 800 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
      norm_num
    calc (3 * X ^ (3 / 800 : ℝ) * X ^ (1 / 4 : ℝ)) ^ 3
        = 27 * (X ^ (3 / 800 : ℝ) * X ^ (1 / 4 : ℝ)) ^ 3 := by ring
      _ = 27 * (X ^ (203 / 800 : ℝ)) ^ 3 := by rw [hprod]
      _ = 27 * X ^ (609 / 800 : ℝ) := by rw [hcube]
  have hT_inv : T * T ^ (-2 : ℤ) = X ^ (-(1 / 400 : ℝ)) := by
    have h1 : T * T ^ (-2 : ℤ) = T⁻¹ := by
      rw [zpow_neg, zpow_two]
      field_simp
    rw [h1, hT_def, ← Real.rpow_neg hX_pos.le]
  have h2X_rpow : (2 * X) ^ (1 / 1000 : ℝ) = (2 : ℝ) ^ (1 / 1000 : ℝ) * X ^ (1 / 1000 : ℝ) :=
    Real.mul_rpow (by norm_num) hX_pos.le
  have hX_exp :
      X ^ (609 / 800 : ℝ) * X ^ (1 / 1000 : ℝ) * X ^ (-(1 / 400 : ℝ)) ≤ X ^ (76 / 100 : ℝ) := by
    rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
    exact Real.rpow_le_rpow_of_exponent_le hX_ge_one (by norm_num)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc (1 / 2 : ℝ) * |∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
          ∑ d ∈ (Finset.Icc 1 ⌊D₁⌋₊).filter (fun d : ℕ => Nat.Coprime d (2 * s)),
            (ArithmeticFunction.moebius d : ℝ) *
              (∑' x : Fin 4 → ℤ,
                Set.indicator
                  {y : Fin 4 → ℤ |
                    y ∈ Ubase s ∧ y 0 * y 1 = 0 ∧ (d : ℤ) ^ 2 ∣ Dnum y}
                  (fun y : Fin 4 → ℤ =>
                    archWeight X T s η (fun i => (y i : ℝ)))
                  x)|
      ≤ (1 / 2 : ℝ) * ∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
          |∑ d ∈ (Finset.Icc 1 ⌊D₁⌋₊).filter (fun d : ℕ => Nat.Coprime d (2 * s)),
            (ArithmeticFunction.moebius d : ℝ) *
              (∑' x : Fin 4 → ℤ,
                Set.indicator
                  {y : Fin 4 → ℤ |
                    y ∈ Ubase s ∧ y 0 * y 1 = 0 ∧ (d : ℤ) ^ 2 ∣ Dnum y}
                  (fun y : Fin 4 → ℤ =>
                    archWeight X T s η (fun i => (y i : ℝ)))
                  x)| := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (1 / 2 : ℝ) * ∑ _s ∈ Finset.Ico 1 ⌈2 * T⌉₊, ((boxDeg.card : ℝ) * termBound) := by
        gcongr with s hs
        exact hper_s s hs
    _ = (1 / 2 : ℝ) * ((Finset.Ico 1 ⌈2 * T⌉₊).card : ℝ) * ((boxDeg.card : ℝ) * termBound) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ (1 / 2 : ℝ) * (2 * T) * ((54 * B ^ 3) * termBound) := by
        gcongr
    _ = 1458 * Cτ * (2 : ℝ) ^ (1 / 1000 : ℝ) * M ^ 2 *
          (X ^ (609 / 800 : ℝ) * X ^ (1 / 1000 : ℝ) * X ^ (-(1 / 400 : ℝ))) := by
        dsimp only [termBound]
        rw [hB_pow3, h2X_rpow]
        calc (1 / 2 : ℝ) * (2 * T) *
              (54 * (27 * X ^ (609 / 800 : ℝ)) *
                (Cτ * ((2 : ℝ) ^ (1 / 1000 : ℝ) * X ^ (1 / 1000 : ℝ)) * (M ^ 2 * T ^ (-2 : ℤ))))
            = 1458 * Cτ * (2 : ℝ) ^ (1 / 1000 : ℝ) * M ^ 2 *
                (X ^ (609 / 800 : ℝ) * X ^ (1 / 1000 : ℝ) * (T * T ^ (-2 : ℤ))) := by ring
          _ = 1458 * Cτ * (2 : ℝ) ^ (1 / 1000 : ℝ) * M ^ 2 *
                (X ^ (609 / 800 : ℝ) * X ^ (1 / 1000 : ℝ) * X ^ (-(1 / 400 : ℝ))) := by
              rw [hT_inv]
    _ ≤ 1458 * Cτ * (2 : ℝ) ^ (1 / 1000 : ℝ) * (M ^ 2 + 1) * X ^ (76 / 100 : ℝ) := by
        have hM_le : M ^ 2 ≤ M ^ 2 + 1 := by linarith
        gcongr

end Cl3DhN2Lattice
end
