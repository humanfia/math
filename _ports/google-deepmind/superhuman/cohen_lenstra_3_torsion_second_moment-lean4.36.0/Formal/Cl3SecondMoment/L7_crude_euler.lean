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
import Formal.Cl3SecondMoment.D_local_type
import Formal.Cl3SecondMoment.D_bad_data
import Formal.Cl3SecondMoment.D_adm_spec
import Formal.Cl3SecondMoment.L1_euler_prod_sum
import Formal.Cl3SecondMoment.L1_mertens_explicit
import Formal.Cl3SecondMoment.L5_2a
import Formal.Cl3SecondMoment.L5_3b
import Formal.Cl3SecondMoment.D_arith_funcs
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_rank2_pair
import Formal.Cl3SecondMoment.D_refined_lattice

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma geom_sum_le_inv_one_sub {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, ρ ^ k ≤ 1 / (1 - ρ) := by
  have hmul : (1 - ρ) * ∑ k ∈ Finset.range n, ρ ^ k = 1 - ρ ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hpos : 0 < 1 - ρ := by linarith
  have hpow : 0 ≤ ρ ^ n := pow_nonneg hρ0 n
  rw [le_div_iff₀ hpos, mul_comm]
  linarith

private lemma add_one_le_ten_mul_pow (k : ℕ) :
    (k + 1 : ℝ) ≤ 10 * (11 / 10 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ (11 / 10 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_succ]
    linarith

private def localWeight (p : ℕ) (τ : LocalType) : ℝ :=
  ((p : ℝ) ^ ((τ.e + 5) / 6 + τ.extra))⁻¹

private lemma localWeight_nonneg (p : ℕ) (τ : LocalType) : 0 ≤ localWeight p τ := by
  unfold localWeight
  positivity

private lemma local_saving_le_s2_and_s3 {p : ℕ} {τ : LocalType} (hτ : τ.IsValid p) :
    (((τ.e + 5) / 6 + τ.extra : ℕ) : ℤ) ≤ (τ.s2 : ℤ) ∧
    (((τ.e + 5) / 6 + τ.extra : ℕ) : ℤ) ≤ τ.s3 := by
  have he : 1 ≤ τ.e := hτ.e_pos
  have hs2 : (τ.e + τ.a + 1) / 2 + τ.extra ≤ τ.s2 := (s2_ge_ceil_half hτ).1
  have hs3 : Int.ceil ((τ.e : ℝ) / 6) + 3 * (τ.extra : ℤ) ≤ τ.s3 :=
    ((s3_ge_ceil_sixth hτ.prime).1 τ hτ).1
  have hceil : (τ.e : ℝ) / 6 ≤ (Int.ceil ((τ.e : ℝ) / 6) : ℝ) := Int.le_ceil _
  have hceilZ : (τ.e : ℤ) ≤ 6 * Int.ceil ((τ.e : ℝ) / 6) := by
    have h : ((τ.e : ℤ) : ℝ) ≤ ((6 * Int.ceil ((τ.e : ℝ) / 6) : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h
  constructor <;> omega

private lemma zpow_neg_s2_and_s3_le {p : ℕ} {τ : LocalType} (hτ : τ.IsValid p) :
    (p : ℝ) ^ (-((τ.s2 : ℕ) : ℤ)) ≤ localWeight p τ ∧
    (p : ℝ) ^ (-τ.s3) ≤ localWeight p τ := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
    have : 1 ≤ p := hτ.prime.one_le
    exact_mod_cast this
  rcases local_saving_le_s2_and_s3 hτ with ⟨h2, h3⟩
  have hlw : (p : ℝ) ^ (-(((τ.e + 5) / 6 + τ.extra : ℕ) : ℤ)) = localWeight p τ := by
    unfold localWeight
    rw [zpow_neg, zpow_natCast]
  constructor
  · rw [← hlw]
    exact zpow_le_zpow_right₀ hp1 (by omega)
  · rw [← hlw]
    exact zpow_le_zpow_right₀ hp1 (by omega)

private def candAt (e extra : ℕ) : Finset LocalType :=
  (Fintype.piFinset (fun _ : Fin 7 => Finset.range (e + 1))).image
    (fun v => ⟨e, v 0, v 1, v 2, v 3, v 4, v 5, v 6, extra⟩)

private def candFinset (N M : ℕ) : Finset LocalType :=
  ((Finset.Icc 1 N) ×ˢ (Finset.range (M + 1))).biUnion (fun p => candAt p.1 p.2)

private lemma mem_candFinset_of_isCandidate {τ : LocalType} {N M : ℕ}
    (hc : τ.IsCandidate) (he : τ.e ≤ N) (hex : τ.extra ≤ M) :
    τ ∈ candFinset N M := by
  unfold candFinset
  rw [Finset.mem_biUnion]
  refine ⟨(τ.e, τ.extra), ?_, ?_⟩
  · rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    exact ⟨⟨hc.e_pos, he⟩, Nat.lt_succ_of_le hex⟩
  · unfold candAt
    rw [Finset.mem_image]
    let v : Fin 7 → ℕ := ![τ.a, τ.b2, τ.b3, τ.b4, τ.f2, τ.f3, τ.f4]
    refine ⟨v, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range]
      fin_cases i
      · exact Nat.lt_succ_of_le hc.a_le
      · exact Nat.lt_succ_of_le hc.b2_le
      · exact Nat.lt_succ_of_le hc.b3_le
      · exact Nat.lt_succ_of_le hc.b4_le
      · exact Nat.lt_succ_of_le hc.f2_le
      · exact Nat.lt_succ_of_le hc.f3_le
      · exact Nat.lt_succ_of_le hc.f4_le
    · cases τ
      rfl

private lemma card_candAt_le (e extra : ℕ) :
    (candAt e extra).card ≤ (e + 1) ^ 7 := by
  unfold candAt
  calc
    ((Fintype.piFinset (fun _ : Fin 7 => Finset.range (e + 1))).image
        (fun v => (⟨e, v 0, v 1, v 2, v 3, v 4, v 5, v 6, extra⟩ : LocalType))).card
        ≤ (Fintype.piFinset (fun _ : Fin 7 => Finset.range (e + 1))).card :=
          Finset.card_image_le
    _ = ∏ _ : Fin 7, (Finset.range (e + 1)).card := Fintype.card_piFinset _
    _ = (e + 1) ^ 7 := by simp

private lemma sum_localWeight_candAt_le (p e extra : ℕ) :
    ∑ τ ∈ candAt e extra, localWeight p τ ≤
      ((e + 1 : ℝ) ^ (7 : ℕ)) * ((p : ℝ) ^ ((e + 5) / 6 + extra))⁻¹ := by
  have hconst : ∀ τ ∈ candAt e extra,
      localWeight p τ = ((p : ℝ) ^ ((e + 5) / 6 + extra))⁻¹ := by
    intro τ hτ
    rcases Finset.mem_image.mp hτ with ⟨v, _, rfl⟩
    rfl
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((candAt e extra).card : ℝ) ≤ (e + 1 : ℝ) ^ (7 : ℕ) := by
    have h := card_candAt_le e extra
    exact_mod_cast h
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

private def cLoc : ℝ :=
  2 * (6 * (7 : ℝ) ^ (7 : ℕ) * (10 : ℝ) ^ (7 : ℕ) / (1 - (11 / 10 : ℝ) ^ (7 : ℕ) / 2))

private lemma cLoc_pos : 0 < cLoc := by
  unfold cLoc
  norm_num

private lemma sum_localWeight_candFinset_le (N M : ℕ) {p : ℕ} (hp : p.Prime) :
    ∑ τ ∈ candFinset N M, localWeight p τ ≤ cLoc * ((1 : ℝ) / (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hppos : (0 : ℝ) < (p : ℝ) := by linarith
  have hdisj : Set.PairwiseDisjoint (↑((Finset.Icc 1 N) ×ˢ (Finset.range (M + 1))))
      (fun x : ℕ × ℕ => candAt x.1 x.2) := by
    intro x _ y _ hxy
    change Disjoint (candAt x.1 x.2) (candAt y.1 y.2)
    rw [Finset.disjoint_left]
    intro τ hx hy
    unfold candAt at hx hy
    rcases Finset.mem_image.mp hx with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨_, _, heq⟩
    apply hxy
    exact Prod.ext (congrArg LocalType.e heq).symm (congrArg LocalType.extra heq).symm
  have hsplit :
      ∑ τ ∈ candFinset N M, localWeight p τ ≤
        (∑ e ∈ Finset.Icc 1 N, ((e + 1 : ℝ) ^ (7 : ℕ)) * ((p : ℝ) ^ ((e + 5) / 6))⁻¹) *
        (∑ extra ∈ Finset.range (M + 1), ((p : ℝ) ^ extra)⁻¹) := by
    unfold candFinset
    rw [Finset.sum_biUnion hdisj]
    calc
      ∑ x ∈ (Finset.Icc 1 N) ×ˢ (Finset.range (M + 1)), ∑ τ ∈ candAt x.1 x.2, localWeight p τ
          ≤ ∑ x ∈ (Finset.Icc 1 N) ×ˢ (Finset.range (M + 1)),
              ((x.1 + 1 : ℝ) ^ (7 : ℕ)) * ((p : ℝ) ^ ((x.1 + 5) / 6 + x.2))⁻¹ :=
            Finset.sum_le_sum fun x _ => sum_localWeight_candAt_le p x.1 x.2
      _ = (∑ e ∈ Finset.Icc 1 N, ((e + 1 : ℝ) ^ (7 : ℕ)) * ((p : ℝ) ^ ((e + 5) / 6))⁻¹) *
          (∑ extra ∈ Finset.range (M + 1), ((p : ℝ) ^ extra)⁻¹) := by
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun extra _ => ?_
            rw [pow_add, mul_inv]
            ring
  have hfac2 : ∑ extra ∈ Finset.range (M + 1), ((p : ℝ) ^ extra)⁻¹ ≤ 2 := by
    calc
      ∑ extra ∈ Finset.range (M + 1), ((p : ℝ) ^ extra)⁻¹
          ≤ ∑ extra ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ extra := by
            refine Finset.sum_le_sum fun extra _ => ?_
            rw [one_div, inv_pow]
            exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hp2 extra)
      _ ≤ 1 / (1 - (1 / 2 : ℝ)) := geom_sum_le_inv_one_sub (by norm_num) (by norm_num) (M + 1)
      _ = 2 := by norm_num
  have hfac1_step1 :
      ∑ e ∈ Finset.Icc 1 N, ((e + 1 : ℝ) ^ (7 : ℕ)) * ((p : ℝ) ^ ((e + 5) / 6))⁻¹ ≤
        ((1 : ℝ) / (p : ℝ)) *
          ∑ e ∈ Finset.Icc 1 N, ((e + 1 : ℝ) ^ (7 : ℕ)) * (1 / 2 : ℝ) ^ ((e + 5) / 6 - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
    have hpow_eq : (e + 5) / 6 = ((e + 5) / 6 - 1) + 1 := by omega
    have hden : (p : ℝ) * (2 : ℝ) ^ ((e + 5) / 6 - 1) ≤ (p : ℝ) ^ ((e + 5) / 6) := by
      rw [hpow_eq, pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hp2 _) hppos.le
    have hinv : ((p : ℝ) ^ ((e + 5) / 6))⁻¹ ≤
        ((1 : ℝ) / (p : ℝ)) * (1 / 2 : ℝ) ^ ((e + 5) / 6 - 1) := by
      calc
        ((p : ℝ) ^ ((e + 5) / 6))⁻¹
            ≤ ((p : ℝ) * (2 : ℝ) ^ ((e + 5) / 6 - 1))⁻¹ :=
              inv_anti₀ (by positivity) hden
        _ = ((1 : ℝ) / (p : ℝ)) * (1 / 2 : ℝ) ^ ((e + 5) / 6 - 1) := by
              rw [mul_inv, one_div, one_div, inv_pow]
    calc
      ((e + 1 : ℝ) ^ (7 : ℕ)) * ((p : ℝ) ^ ((e + 5) / 6))⁻¹
          ≤ ((e + 1 : ℝ) ^ (7 : ℕ)) * (((1 : ℝ) / (p : ℝ)) * (1 / 2 : ℝ) ^ ((e + 5) / 6 - 1)) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = ((1 : ℝ) / (p : ℝ)) * (((e + 1 : ℝ) ^ (7 : ℕ)) * (1 / 2 : ℝ) ^ ((e + 5) / 6 - 1)) := by
            ring
  have hfac1_step2 :
      ∑ e ∈ Finset.Icc 1 N, ((e + 1 : ℝ) ^ (7 : ℕ)) * (1 / 2 : ℝ) ^ ((e + 5) / 6 - 1) ≤
        6 * (7 : ℝ) ^ (7 : ℕ) * (10 : ℝ) ^ (7 : ℕ) / (1 - (11 / 10 : ℝ) ^ (7 : ℕ) / 2) := by
    let g : ℕ → ℝ := fun e => ((e + 1 : ℝ) ^ (7 : ℕ)) * (1 / 2 : ℝ) ^ ((e + 5) / 6 - 1)
    have hsub : Finset.Icc 1 N ⊆
        ((Finset.range (N + 1)) ×ˢ (Finset.Icc 1 6)).image (fun kr => 6 * kr.1 + kr.2) := by
      intro e he
      rw [Finset.mem_Icc] at he
      rw [Finset.mem_image]
      refine ⟨((e - 1) / 6, (e - 1) % 6 + 1), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
        omega
      · dsimp only
        omega
    have hinj : Set.InjOn (fun kr : ℕ × ℕ => 6 * kr.1 + kr.2)
        ↑((Finset.range (N + 1)) ×ˢ (Finset.Icc 1 6)) := by
      rintro ⟨k₁, r₁⟩ h₁ ⟨k₂, r₂⟩ h₂ heq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range,
        Finset.mem_Icc] at h₁ h₂
      dsimp only at heq
      ext <;> dsimp only <;> omega
    have hgeom :
        ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℝ) ^ (7 : ℕ)) * (1 / 2 : ℝ) ^ k ≤
          (10 : ℝ) ^ (7 : ℕ) / (1 - (11 / 10 : ℝ) ^ (7 : ℕ) / 2) := by
      calc
        ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℝ) ^ (7 : ℕ)) * (1 / 2 : ℝ) ^ k
            ≤ ∑ k ∈ Finset.range (N + 1),
                (10 : ℝ) ^ (7 : ℕ) * ((11 / 10 : ℝ) ^ (7 : ℕ) / 2) ^ k := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hk : ((k + 1 : ℝ) ^ (7 : ℕ)) ≤ (10 * (11 / 10 : ℝ) ^ k) ^ (7 : ℕ) :=
                pow_le_pow_left₀ (by positivity) (add_one_le_ten_mul_pow k) 7
              calc
                ((k + 1 : ℝ) ^ (7 : ℕ)) * (1 / 2 : ℝ) ^ k
                    ≤ (10 * (11 / 10 : ℝ) ^ k) ^ (7 : ℕ) * (1 / 2 : ℝ) ^ k :=
                      mul_le_mul_of_nonneg_right hk (by positivity)
                _ = (10 : ℝ) ^ (7 : ℕ) * ((11 / 10 : ℝ) ^ (7 : ℕ) / 2) ^ k := by
                      rw [mul_pow, ← pow_mul, mul_comm k 7, pow_mul, mul_assoc, ← mul_pow]
                      ring
        _ = (10 : ℝ) ^ (7 : ℕ) *
              ∑ k ∈ Finset.range (N + 1), ((11 / 10 : ℝ) ^ (7 : ℕ) / 2) ^ k := by
              rw [Finset.mul_sum]
        _ ≤ (10 : ℝ) ^ (7 : ℕ) * (1 / (1 - (11 / 10 : ℝ) ^ (7 : ℕ) / 2)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact geom_sum_le_inv_one_sub (by norm_num) (by norm_num) (N + 1)
        _ = (10 : ℝ) ^ (7 : ℕ) / (1 - (11 / 10 : ℝ) ^ (7 : ℕ) / 2) := by ring
    calc
      ∑ e ∈ Finset.Icc 1 N, g e
          ≤ ∑ e ∈ ((Finset.range (N + 1)) ×ˢ (Finset.Icc 1 6)).image (fun kr => 6 * kr.1 + kr.2),
              g e :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by dsimp [g]; positivity
      _ = ∑ kr ∈ (Finset.range (N + 1)) ×ˢ (Finset.Icc 1 6), g (6 * kr.1 + kr.2) :=
            Finset.sum_image hinj
      _ ≤ ∑ kr ∈ (Finset.range (N + 1)) ×ˢ (Finset.Icc 1 6),
            ((7 : ℝ) ^ (7 : ℕ)) * (((kr.1 + 1 : ℝ) ^ (7 : ℕ)) * (1 / 2 : ℝ) ^ kr.1) := by
            refine Finset.sum_le_sum fun kr hkr => ?_
            rcases Finset.mem_product.mp hkr with ⟨_, hr⟩
            rcases Finset.mem_Icc.mp hr with ⟨hr1, hr6⟩
            have hdiv : (6 * kr.1 + kr.2 + 5) / 6 - 1 = kr.1 := by omega
            have hbase : ((6 * kr.1 + kr.2 : ℕ) + 1 : ℝ) ≤ 7 * (kr.1 + 1 : ℝ) := by
              have hnat : 6 * kr.1 + kr.2 + 1 ≤ 7 * (kr.1 + 1) := by omega
              exact_mod_cast hnat
            dsimp only [g]
            rw [hdiv]
            calc
              (((6 * kr.1 + kr.2 : ℕ) + 1 : ℝ) ^ (7 : ℕ)) * (1 / 2 : ℝ) ^ kr.1
                  ≤ (7 * (kr.1 + 1 : ℝ)) ^ (7 : ℕ) * (1 / 2 : ℝ) ^ kr.1 :=
                    mul_le_mul_of_nonneg_right
                      (pow_le_pow_left₀ (by positivity) hbase 7) (by positivity)
              _ = ((7 : ℝ) ^ (7 : ℕ)) * (((kr.1 + 1 : ℝ) ^ (7 : ℕ)) * (1 / 2 : ℝ) ^ kr.1) := by
                    rw [mul_pow, mul_assoc]
      _ = 6 * (7 : ℝ) ^ (7 : ℕ) *
            ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℝ) ^ (7 : ℕ)) * (1 / 2 : ℝ) ^ k := by
            rw [Finset.sum_product]
            simp only [Finset.sum_const, Nat.card_Icc, show 6 + 1 - 1 = 6 by decide, nsmul_eq_mul]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
      _ ≤ 6 * (7 : ℝ) ^ (7 : ℕ) * ((10 : ℝ) ^ (7 : ℕ) / (1 - (11 / 10 : ℝ) ^ (7 : ℕ) / 2)) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 6 * (7 : ℝ) ^ (7 : ℕ) * (10 : ℝ) ^ (7 : ℕ) / (1 - (11 / 10 : ℝ) ^ (7 : ℕ) / 2) := by
            ring
  have hfac1 :
      ∑ e ∈ Finset.Icc 1 N, ((e + 1 : ℝ) ^ (7 : ℕ)) * ((p : ℝ) ^ ((e + 5) / 6))⁻¹ ≤
        ((1 : ℝ) / (p : ℝ)) *
          (6 * (7 : ℝ) ^ (7 : ℕ) * (10 : ℝ) ^ (7 : ℕ) / (1 - (11 / 10 : ℝ) ^ (7 : ℕ) / 2)) :=
    hfac1_step1.trans (mul_le_mul_of_nonneg_left hfac1_step2 (by positivity))
  have hfac1_nonneg :
      0 ≤ ∑ e ∈ Finset.Icc 1 N, ((e + 1 : ℝ) ^ (7 : ℕ)) * ((p : ℝ) ^ ((e + 5) / 6))⁻¹ :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hfac2_nonneg :
      0 ≤ ∑ extra ∈ Finset.range (M + 1), ((p : ℝ) ^ extra)⁻¹ :=
    Finset.sum_nonneg fun _ _ => by positivity
  calc
    ∑ τ ∈ candFinset N M, localWeight p τ
        ≤ (∑ e ∈ Finset.Icc 1 N, ((e + 1 : ℝ) ^ (7 : ℕ)) * ((p : ℝ) ^ ((e + 5) / 6))⁻¹) *
          (∑ extra ∈ Finset.range (M + 1), ((p : ℝ) ^ extra)⁻¹) := hsplit
    _ ≤ (((1 : ℝ) / (p : ℝ)) *
          (6 * (7 : ℝ) ^ (7 : ℕ) * (10 : ℝ) ^ (7 : ℕ) / (1 - (11 / 10 : ℝ) ^ (7 : ℕ) / 2))) *
          2 := mul_le_mul hfac1 hfac2 hfac2_nonneg (by positivity)
    _ = cLoc * ((1 : ℝ) / (p : ℝ)) := by
          unfold cLoc
          ring

private lemma sum_spec_localWeight_le_exp
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (N M : ℕ)
    (specs : Finset BadPrimeSpec)
    (hspecs : ∀ S ∈ specs, S.primes ⊆ P ∧ ∀ p ∈ S.primes, S.tau p ∈ candFinset N M) :
    (∑ S ∈ specs, ∏ p ∈ S.primes, localWeight p (S.tau p)) ≤
      Real.exp (∑ p ∈ P, ∑ τ ∈ candFinset N M, localWeight p τ) := by
  classical
  let T : ℕ → Finset LocalType := fun _ => candFinset N M
  let φ : BadPrimeSpec → Σ Q : Finset ℕ, ∀ p ∈ Q, LocalType :=
    fun S => ⟨S.primes, fun p _ => S.tau p⟩
  have hφ_inj : Function.Injective φ := by
    intro S₁ S₂ h
    have hPeq : S₁.primes = S₂.primes := congrArg Sigma.fst h
    apply BadPrimeSpec.ext_primes hPeq
    intro p hp
    have hval : ∀ (x y : Σ Q : Finset ℕ, ∀ q ∈ Q, LocalType),
        x = y → ∀ (q : ℕ) (hq₁ : q ∈ x.1) (hq₂ : q ∈ y.1), x.2 q hq₁ = y.2 q hq₂ := by
      rintro x _ rfl q hq₁ hq₂
      rfl
    have hp₂ : p ∈ S₂.primes := hPeq ▸ hp
    exact hval (φ S₁) (φ S₂) h p hp hp₂
  have hsub : specs.image φ ⊆ P.powerset.sigma (fun Q : Finset ℕ => Q.pi T) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨S, hS, rfl⟩
    rcases hspecs S hS with ⟨hSP, hStau⟩
    rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_pi]
    exact ⟨hSP, fun p hp => hStau p hp⟩
  have heuler := spec_sum_eq_euler_prod (α := fun _ => LocalType) P hP T localWeight
    (fun p _ τ _ => localWeight_nonneg p τ)
  calc
    ∑ S ∈ specs, ∏ p ∈ S.primes, localWeight p (S.tau p)
        = ∑ S ∈ specs, ∏ p ∈ (φ S).1.attach, localWeight p.1 ((φ S).2 p.1 p.2) := by
            refine Finset.sum_congr rfl fun S _ => ?_
            exact (Finset.prod_attach S.primes (fun p => localWeight p (S.tau p))).symm
    _ = ∑ x ∈ specs.image φ, ∏ p ∈ x.1.attach, localWeight p.1 (x.2 p.1 p.2) := by
          rw [Finset.sum_image (fun _ _ _ _ h => hφ_inj h)]
    _ ≤ ∑ x ∈ P.powerset.sigma (fun Q : Finset ℕ => Q.pi T),
          ∏ p ∈ x.1.attach, localWeight p.1 (x.2 p.1 p.2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            Finset.prod_nonneg fun _ _ => localWeight_nonneg _ _
    _ = ∏ p ∈ P, (1 + ∑ τ ∈ candFinset N M, localWeight p τ) := heuler.1
    _ ≤ Real.exp (∑ p ∈ P, ∑ τ ∈ candFinset N M, localWeight p τ) := heuler.2

theorem crude_euler_spec_sum (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ B : ℝ, 2 ≤ B →
        ∀ specs : Finset BadPrimeSpec,
          (∀ S ∈ specs,
            S.IsValid ∧ (S.Mbad : ℝ) < 16 * B ^ (3 : ℕ) ∧ (S.Eext : ℝ) < 2 * B ^ (2 : ℕ)) →
          (∑ S ∈ specs, ∏ p ∈ S.primes, (p : ℝ) ^ (-((S.tau p).s2 : ℤ))) ≤ C * B ^ η ∧
          (∑ S ∈ specs, ∏ p ∈ S.primes, (p : ℝ) ^ (-(S.tau p).s3)) ≤ C * B ^ η := by
  let α : ℝ := η / (7 * cLoc)
  let K : ℝ := cLoc * (4 - Real.log α)
  refine ⟨Real.exp K, Real.exp_pos K, ?_⟩
  intro B hB specs hspecs
  have hBpos : 0 < B := by linarith
  have hU2 : 2 ≤ 16 * B ^ (3 : ℕ) := by nlinarith [sq_nonneg B]
  let U : ℝ := 16 * B ^ (3 : ℕ)
  let N : ℕ := Nat.floor U
  let M : ℕ := Nat.floor (2 * B ^ (2 : ℕ))
  let P : Finset ℕ := (Finset.Iic N).filter Nat.Prime
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hspecs_mem : ∀ S ∈ specs, S.primes ⊆ P ∧ ∀ p ∈ S.primes, S.tau p ∈ candFinset N M := by
    intro S hS
    rcases hspecs S hS with ⟨hvalid, hMbad, hEext⟩
    have hMbad_le : S.Mbad ≤ N := Nat.le_floor hMbad.le
    have hEext_le : S.Eext ≤ M := Nat.le_floor hEext.le
    have hpow_Mbad : ∀ p ∈ S.primes, p ^ (S.tau p).e ≤ N := by
      intro p hp
      have hle : p ^ (S.tau p).e ≤ S.Mbad := by
        unfold BadPrimeSpec.Mbad
        exact Finset.single_le_prod' (f := fun q => q ^ (S.tau q).e)
          (fun q hq => Nat.one_le_pow (S.tau q).e q (S.prime_of_mem_primes hq).pos) hp
      exact hle.trans hMbad_le
    have hpow_Eext : ∀ p ∈ S.primes, p ^ (S.tau p).extra ≤ M := by
      intro p hp
      have hle : p ^ (S.tau p).extra ≤ S.Eext := by
        unfold BadPrimeSpec.Eext
        exact Finset.single_le_prod' (f := fun q => q ^ (S.tau q).extra)
          (fun q hq => Nat.one_le_pow (S.tau q).extra q (S.prime_of_mem_primes hq).pos) hp
      exact hle.trans hEext_le
    refine ⟨?_, ?_⟩
    · intro p hp
      have hpr : p.Prime := S.prime_of_mem_primes hp
      have he1 : 1 ≤ (S.tau p).e := (hvalid p hp).e_pos
      have hp_le : p ≤ N := by
        calc
          p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (S.tau p).e := Nat.pow_le_pow_right hpr.pos he1
          _ ≤ N := hpow_Mbad p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hp_le, hpr⟩
    · intro p hp
      have hpr : p.Prime := S.prime_of_mem_primes hp
      have he_le : (S.tau p).e ≤ N := by
        calc
          (S.tau p).e ≤ 2 ^ (S.tau p).e := Nat.le_of_lt Nat.lt_two_pow_self
          _ ≤ p ^ (S.tau p).e := Nat.pow_le_pow_left hpr.two_le _
          _ ≤ N := hpow_Mbad p hp
      have hex_le : (S.tau p).extra ≤ M := by
        calc
          (S.tau p).extra ≤ 2 ^ (S.tau p).extra := Nat.le_of_lt Nat.lt_two_pow_self
          _ ≤ p ^ (S.tau p).extra := Nat.pow_le_pow_left hpr.two_le _
          _ ≤ M := hpow_Eext p hp
      exact mem_candFinset_of_isCandidate (hvalid p hp).isCandidate he_le hex_le
  have hmain :
      (∑ S ∈ specs, ∏ p ∈ S.primes, localWeight p (S.tau p)) ≤ Real.exp K * B ^ η := by
    have hstep1 := sum_spec_localWeight_le_exp P hP_prime N M specs hspecs_mem
    have hstep2 :
        ∑ p ∈ P, ∑ τ ∈ candFinset N M, localWeight p τ ≤
          cLoc * (Real.log (Real.log U) + 4) := by
      calc
        ∑ p ∈ P, ∑ τ ∈ candFinset N M, localWeight p τ
            ≤ ∑ p ∈ P, cLoc * ((1 : ℝ) / (p : ℝ)) :=
              Finset.sum_le_sum fun p hp => sum_localWeight_candFinset_le N M (hP_prime p hp)
        _ = cLoc * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ cLoc * (Real.log (Real.log U) + 4) :=
              mul_le_mul_of_nonneg_left (sum_inv_prime_explicit.2 U hU2) cLoc_pos.le
    have hstep3 : cLoc * (Real.log (Real.log U) + 4) ≤ K + η * Real.log B := by
      have hlogB_pos : 0 < Real.log B := Real.log_pos (by linarith)
      have hU_gt1 : 1 < U := by linarith
      have hlogU_pos : 0 < Real.log U := Real.log_pos hU_gt1
      have hU_le : U ≤ B ^ (7 : ℕ) := by
        have h16 : (16 : ℝ) ≤ B ^ (4 : ℕ) := by
          calc
            (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
            _ ≤ B ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) hB 4
        calc
          U = 16 * B ^ (3 : ℕ) := rfl
          _ ≤ B ^ (4 : ℕ) * B ^ (3 : ℕ) := mul_le_mul_of_nonneg_right h16 (by positivity)
          _ = B ^ (7 : ℕ) := by ring
      have hlogU_le : Real.log U ≤ 7 * Real.log B := by
        calc
          Real.log U ≤ Real.log (B ^ (7 : ℕ)) := Real.log_le_log (by linarith) hU_le
          _ = 7 * Real.log B := by rw [Real.log_pow]; norm_num
      have hloglog : Real.log (Real.log U) ≤ Real.log (7 * Real.log B) :=
        Real.log_le_log hlogU_pos hlogU_le
      have hα_pos : 0 < α := div_pos hη (mul_pos (by norm_num) cLoc_pos)
      have h7logB_pos : 0 < 7 * Real.log B := mul_pos (by norm_num) hlogB_pos
      have hlog_lin : Real.log (7 * Real.log B) ≤ α * (7 * Real.log B) - Real.log α := by
        have h1 := Real.log_le_sub_one_of_pos (mul_pos hα_pos h7logB_pos)
        rw [Real.log_mul hα_pos.ne' h7logB_pos.ne'] at h1
        linarith
      have hα_mul : cLoc * (α * (7 * Real.log B)) = η * Real.log B := by
        dsimp only [α]
        have hc0 : cLoc ≠ 0 := cLoc_pos.ne'
        field_simp [hc0]
      have hcomb : Real.log (Real.log U) + 4 ≤ α * (7 * Real.log B) - Real.log α + 4 := by
        linarith
      calc
        cLoc * (Real.log (Real.log U) + 4)
            ≤ cLoc * (α * (7 * Real.log B) - Real.log α + 4) :=
              mul_le_mul_of_nonneg_left hcomb cLoc_pos.le
        _ = cLoc * (α * (7 * Real.log B)) + cLoc * (4 - Real.log α) := by ring
        _ = K + η * Real.log B := by
              rw [hα_mul]
              dsimp only [K]
              ring
    calc
      ∑ S ∈ specs, ∏ p ∈ S.primes, localWeight p (S.tau p)
          ≤ Real.exp (∑ p ∈ P, ∑ τ ∈ candFinset N M, localWeight p τ) := hstep1
      _ ≤ Real.exp (cLoc * (Real.log (Real.log U) + 4)) := Real.exp_le_exp.mpr hstep2
      _ ≤ Real.exp (K + η * Real.log B) := Real.exp_le_exp.mpr hstep3
      _ = Real.exp K * Real.exp (Real.log B * η) := by rw [Real.exp_add, mul_comm η (Real.log B)]
      _ = Real.exp K * B ^ η := by rw [← Real.rpow_def_of_pos hBpos]
  constructor
  · refine le_trans ?_ hmain
    refine Finset.sum_le_sum fun S hS => ?_
    have hvalid : S.IsValid := (hspecs S hS).1
    have key : ∀ s : Finset ℕ, (∀ p ∈ s, (S.tau p).IsValid p) →
        ∏ p ∈ s, (p : ℝ) ^ (-((S.tau p).s2 : ℤ)) ≤ ∏ p ∈ s, localWeight p (S.tau p) := by
      intro s hs
      revert hs
      refine Finset.induction_on s ?_ ?_
      · intro _
        simp
      · intro a t ha ih hs
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        refine (mul_le_mul_of_nonneg_right ?_ ?_).trans (mul_le_mul_of_nonneg_left ?_ ?_)
        · exact (zpow_neg_s2_and_s3_le (hs a (Finset.mem_insert_self a t))).1
        · exact Finset.prod_nonneg fun p hp => zpow_nonneg (Nat.cast_nonneg p) _
        · exact ih fun p hp => hs p (Finset.mem_insert_of_mem hp)
        · exact localWeight_nonneg a (S.tau a)
    exact key S.primes fun p hp => hvalid p hp
  · refine le_trans ?_ hmain
    refine Finset.sum_le_sum fun S hS => ?_
    have hvalid : S.IsValid := (hspecs S hS).1
    have key : ∀ s : Finset ℕ, (∀ p ∈ s, (S.tau p).IsValid p) →
        ∏ p ∈ s, (p : ℝ) ^ (-(S.tau p).s3) ≤ ∏ p ∈ s, localWeight p (S.tau p) := by
      intro s hs
      revert hs
      refine Finset.induction_on s ?_ ?_
      · intro _
        simp
      · intro a t ha ih hs
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        refine (mul_le_mul_of_nonneg_right ?_ ?_).trans (mul_le_mul_of_nonneg_left ?_ ?_)
        · exact (zpow_neg_s2_and_s3_le (hs a (Finset.mem_insert_self a t))).2
        · exact Finset.prod_nonneg fun p hp => zpow_nonneg (Nat.cast_nonneg p) _
        · exact ih fun p hp => hs p (Finset.mem_insert_of_mem hp)
        · exact localWeight_nonneg a (S.tau a)
    exact key S.primes fun p hp => hvalid p hp

end Cl3SecondMoment
end
