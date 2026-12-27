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
import Formal.Cl3SecondMoment.D_refined_lattice
import Formal.Cl3SecondMoment.D_adm_spec
import Formal.Cl3SecondMoment.L1_harmonic_and_power_sums
import Formal.Cl3SecondMoment.L5_2a
import Formal.Cl3SecondMoment.L5_2b
import Formal.Cl3SecondMoment.L5_3b
import Formal.Cl3SecondMoment.L5_4
import Formal.Cl3SecondMoment.D_arith_funcs
import Formal.Cl3SecondMoment.D_bad_data
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_rank2_pair

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private abbrev AdmLocalSub (p E : ℕ) :=
  {τ : LocalType // IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E}

private abbrev RedLocalSub (p E : ℕ) :=
  {t : ℕ × ℕ × ℕ × ℕ × ℕ //
    1 ≤ t.1 ∧ t.1 ≤ E ∧ t.2.1 ≤ t.1 ∧
    t.2.2.1 ≤ t.1 ∧ t.2.2.2.1 ≤ t.1 ∧ t.2.2.2.2 ≤ t.1 ∧
    min (3 * t.2.1) (t.2.2.1 + t.2.2.2.1 + t.2.2.2.2) ≤ t.1 ∧
    (min (3 * t.2.1) (t.2.2.1 + t.2.2.2.1 + t.2.2.2.2) < t.1 →
      3 * t.2.1 = t.2.2.1 + t.2.2.2.1 + t.2.2.2.2) ∧
    (2 < p → (t.1, t.2.1, t.2.2.1 + t.2.2.2.1 + t.2.2.2.2) ≠ (1, 0, 0))}

private lemma finite_admLocalSub (p E : ℕ) : Finite (AdmLocalSub p E) := by
  let f : AdmLocalSub p E → Fin 9 → Fin (E + 1) := fun τ i =>
    have hv := τ.2.1.1
    have he := τ.2.2.1
    have hex := τ.2.2.2
    match i.val with
    | 0 => ⟨τ.1.e, by omega⟩
    | 1 => ⟨τ.1.a, by have := hv.a_le; omega⟩
    | 2 => ⟨τ.1.b2, by have := hv.b2_le; omega⟩
    | 3 => ⟨τ.1.b3, by have := hv.b3_le; omega⟩
    | 4 => ⟨τ.1.b4, by have := hv.b4_le; omega⟩
    | 5 => ⟨τ.1.f2, by have := hv.f2_le; omega⟩
    | 6 => ⟨τ.1.f3, by have := hv.f3_le; omega⟩
    | 7 => ⟨τ.1.f4, by have := hv.f4_le; omega⟩
    | _ => ⟨τ.1.extra, by omega⟩
  refine Finite.of_injective f ?_
  intro x y h
  apply Subtype.ext
  ext
  · exact congrArg Fin.val (congrFun h 0)
  · exact congrArg Fin.val (congrFun h 1)
  · exact congrArg Fin.val (congrFun h 2)
  · exact congrArg Fin.val (congrFun h 3)
  · exact congrArg Fin.val (congrFun h 4)
  · exact congrArg Fin.val (congrFun h 5)
  · exact congrArg Fin.val (congrFun h 6)
  · exact congrArg Fin.val (congrFun h 7)
  · exact congrArg Fin.val (congrFun h 8)

private lemma finite_redLocalSub (p E : ℕ) : Finite (RedLocalSub p E) := by
  let f : RedLocalSub p E → Fin 5 → Fin (E + 1) := fun t i =>
    have h := t.2
    match i.val with
    | 0 => ⟨t.1.1, by omega⟩
    | 1 => ⟨t.1.2.1, by omega⟩
    | 2 => ⟨t.1.2.2.1, by omega⟩
    | 3 => ⟨t.1.2.2.2.1, by omega⟩
    | _ => ⟨t.1.2.2.2.2, by omega⟩
  refine Finite.of_injective f ?_
  intro x y h
  apply Subtype.ext
  refine Prod.ext (congrArg Fin.val (congrFun h 0))
    (Prod.ext (congrArg Fin.val (congrFun h 1))
      (Prod.ext (congrArg Fin.val (congrFun h 2))
        (Prod.ext (congrArg Fin.val (congrFun h 3))
          (congrArg Fin.val (congrFun h 4)))))

private lemma card_admLocalSub_fiber_le {p E : ℕ}
    (S : Finset (AdmLocalSub p E)) (e ex : ℕ) :
    (S.filter (fun τ => (τ.1.e, τ.1.extra) = (e, ex))).card ≤ (e + 1) ^ 7 := by
  let g : AdmLocalSub p E → Fin 7 → ℕ := fun τ i =>
    match i.val with
    | 0 => τ.1.a
    | 1 => τ.1.b2
    | 2 => τ.1.b3
    | 3 => τ.1.b4
    | 4 => τ.1.f2
    | 5 => τ.1.f3
    | _ => τ.1.f4
  let T : Finset (Fin 7 → ℕ) := Fintype.piFinset (fun _ : Fin 7 => Finset.range (e + 1))
  have hmaps : Set.MapsTo g
      (S.filter (fun τ => (τ.1.e, τ.1.extra) = (e, ex)) : Set (AdmLocalSub p E))
      (T : Set (Fin 7 → ℕ)) := by
    intro τ hτ
    have hτ' := (Finset.mem_filter.mp (Finset.mem_coe.mp hτ)).2
    have heq : τ.1.e = e := (Prod.ext_iff.mp hτ').1
    have hv := τ.2.1.1
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | n, hi⟩
    · have := hv.a_le; change τ.1.a < e + 1; omega
    · have := hv.b2_le; change τ.1.b2 < e + 1; omega
    · have := hv.b3_le; change τ.1.b3 < e + 1; omega
    · have := hv.b4_le; change τ.1.b4 < e + 1; omega
    · have := hv.f2_le; change τ.1.f2 < e + 1; omega
    · have := hv.f3_le; change τ.1.f3 < e + 1; omega
    · have := hv.f4_le; change τ.1.f4 < e + 1; omega
    · omega
  have hinj : Set.InjOn g
      (S.filter (fun τ => (τ.1.e, τ.1.extra) = (e, ex)) : Set (AdmLocalSub p E)) := by
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    apply Subtype.ext
    ext
    · exact ((Prod.ext_iff.mp hx').1).trans ((Prod.ext_iff.mp hy').1).symm
    · exact congrFun hxy 0
    · exact congrFun hxy 1
    · exact congrFun hxy 2
    · exact congrFun hxy 3
    · exact congrFun hxy 4
    · exact congrFun hxy 5
    · exact congrFun hxy 6
    · exact ((Prod.ext_iff.mp hx').2).trans ((Prod.ext_iff.mp hy').2).symm
  calc (S.filter (fun τ => (τ.1.e, τ.1.extra) = (e, ex))).card
      ≤ T.card := Finset.card_le_card_of_injOn g hmaps hinj
    _ = (e + 1) ^ 7 := by simp [T]

private lemma card_redLocalSub_fiber_le {p E : ℕ}
    (S : Finset (RedLocalSub p E)) (e : ℕ) :
    (S.filter (fun t => t.1.1 = e)).card ≤ (e + 1) ^ 4 := by
  let g : RedLocalSub p E → Fin 4 → ℕ := fun t i =>
    match i.val with
    | 0 => t.1.2.1
    | 1 => t.1.2.2.1
    | 2 => t.1.2.2.2.1
    | _ => t.1.2.2.2.2
  let T : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ : Fin 4 => Finset.range (e + 1))
  have hmaps : Set.MapsTo g
      (S.filter (fun t => t.1.1 = e) : Set (RedLocalSub p E))
      (T : Set (Fin 4 → ℕ)) := by
    intro t ht
    have heq : t.1.1 = e := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2
    have h := t.2
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    rcases i with ⟨_ | _ | _ | _ | n, hi⟩
    · change t.1.2.1 < e + 1; omega
    · change t.1.2.2.1 < e + 1; omega
    · change t.1.2.2.2.1 < e + 1; omega
    · change t.1.2.2.2.2 < e + 1; omega
    · omega
  have hinj : Set.InjOn g
      (S.filter (fun t => t.1.1 = e) : Set (RedLocalSub p E)) := by
    intro x hx y hy hxy
    have hx' : x.1.1 = e := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hy' : y.1.1 = e := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    apply Subtype.ext
    refine Prod.ext (hx'.trans hy'.symm)
      (Prod.ext (congrFun hxy 0)
        (Prod.ext (congrFun hxy 1)
          (Prod.ext (congrFun hxy 2) (congrFun hxy 3))))
  calc (S.filter (fun t => t.1.1 = e)).card
      ≤ T.card := Finset.card_le_card_of_injOn g hmaps hinj
    _ = (e + 1) ^ 4 := by simp [T]

private lemma sum_admLocalSub_le_mul {p E : ℕ}
    (S : Finset (AdmLocalSub p E)) (se sex : Finset ℕ)
    (f : AdmLocalSub p E → ℝ) (g1 g2 : ℕ → ℝ)
    (hmaps : ∀ τ ∈ S, τ.1.e ∈ se ∧ τ.1.extra ∈ sex)
    (hfg : ∀ τ ∈ S, f τ ≤ g1 τ.1.e * g2 τ.1.extra)
    (hg1 : ∀ e ∈ se, 0 ≤ g1 e) (hg2 : ∀ ex ∈ sex, 0 ≤ g2 ex) :
    ∑ τ ∈ S, f τ ≤
      (∑ e ∈ se, ((e : ℝ) + 1) ^ 7 * g1 e) * (∑ ex ∈ sex, g2 ex) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun τ : AdmLocalSub p E => (τ.1.e, τ.1.extra))
    (t := se ×ˢ sex) (fun τ hτ => Finset.mem_product.mpr (hmaps τ hτ))]
  calc ∑ pair ∈ se ×ˢ sex, ∑ τ ∈ S.filter (fun τ => (τ.1.e, τ.1.extra) = pair), f τ
      ≤ ∑ pair ∈ se ×ˢ sex, (((pair.1 : ℝ) + 1) ^ 7 * g1 pair.1) * g2 pair.2 := by
        refine Finset.sum_le_sum fun pair hpair => ?_
        rcases Finset.mem_product.mp hpair with ⟨he, hex⟩
        have hgnn : 0 ≤ g1 pair.1 * g2 pair.2 := mul_nonneg (hg1 pair.1 he) (hg2 pair.2 hex)
        calc ∑ τ ∈ S.filter (fun τ => (τ.1.e, τ.1.extra) = pair), f τ
            ≤ ∑ _τ ∈ S.filter (fun τ => (τ.1.e, τ.1.extra) = pair), g1 pair.1 * g2 pair.2 := by
              refine Finset.sum_le_sum fun τ hτ => ?_
              rcases Finset.mem_filter.mp hτ with ⟨hτS, hτeq⟩
              rw [← (Prod.ext_iff.mp hτeq).1, ← (Prod.ext_iff.mp hτeq).2]
              exact hfg τ hτS
          _ = ((S.filter (fun τ => (τ.1.e, τ.1.extra) = pair)).card : ℝ) *
                (g1 pair.1 * g2 pair.2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (((pair.1 + 1 : ℕ) ^ 7 : ℕ) : ℝ) * (g1 pair.1 * g2 pair.2) := by
              exact mul_le_mul_of_nonneg_right
                (Nat.cast_le.mpr (card_admLocalSub_fiber_le S pair.1 pair.2)) hgnn
          _ = (((pair.1 : ℝ) + 1) ^ 7 * g1 pair.1) * g2 pair.2 := by
              push_cast; ring
    _ = (∑ e ∈ se, ((e : ℝ) + 1) ^ 7 * g1 e) * (∑ ex ∈ sex, g2 ex) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]

private lemma sum_redLocalSub_le {p E : ℕ}
    (S : Finset (RedLocalSub p E)) (se : Finset ℕ)
    (f : RedLocalSub p E → ℝ) (g : ℕ → ℝ)
    (hmaps : ∀ t ∈ S, t.1.1 ∈ se)
    (hfg : ∀ t ∈ S, f t ≤ g t.1.1)
    (hg : ∀ e ∈ se, 0 ≤ g e) :
    ∑ t ∈ S, f t ≤ ∑ e ∈ se, ((e : ℝ) + 1) ^ 4 * g e := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : RedLocalSub p E => t.1.1)
    (t := se) (fun t ht => hmaps t ht)]
  refine Finset.sum_le_sum fun e he => ?_
  calc ∑ t ∈ S.filter (fun t => t.1.1 = e), f t
      ≤ ∑ _t ∈ S.filter (fun t => t.1.1 = e), g e := by
        refine Finset.sum_le_sum fun t ht => ?_
        rcases Finset.mem_filter.mp ht with ⟨htS, hteq⟩
        rw [← hteq]
        exact hfg t htS
    _ = ((S.filter (fun t => t.1.1 = e)).card : ℝ) * g e := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((e + 1 : ℕ) ^ 4 : ℕ) : ℝ) * g e :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_redLocalSub_fiber_le S e)) (hg e he)
    _ = ((e : ℝ) + 1) ^ 4 * g e := by push_cast; ring

private lemma sum_geom_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (s : Finset ℕ) :
    ∑ n ∈ s, r ^ n ≤ (1 - r)⁻¹ := by
  have hs : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
  calc ∑ n ∈ s, r ^ n
      ≤ ∑' n : ℕ, r ^ n := hs.sum_le_tsum s (fun n _ => pow_nonneg hr0 n)
    _ = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr0 hr1

private lemma exists_sum_poly_geom_bound (k : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : Finset ℕ, ∑ n ∈ s, ((n : ℝ) + 1) ^ k * r ^ n ≤ B := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨(1 - r)⁻¹, inv_nonneg.mpr (by linarith), fun s => ?_⟩
    simpa using sum_geom_le_inv_one_sub hr0.le hr1 s
  · set q : ℝ := Real.sqrt r
    have hq0 : 0 < q := Real.sqrt_pos.mpr hr0
    have hq1 : q < 1 := by
      have : r < 1 ^ 2 := by simpa using hr1
      exact (Real.sqrt_lt' one_pos).mpr this
    have hq_sq : q ^ 2 = r := Real.sq_sqrt hr0.le
    have hlog : Real.log q < 0 := Real.log_neg hq0 hq1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    set t : ℝ := -Real.log q / (k : ℝ)
    have ht0 : 0 < t := div_pos (by linarith) hk_pos
    have hpt : ∀ n : ℕ, ((n : ℝ) + 1) ^ k * r ^ n ≤ (t ^ k * q)⁻¹ * q ^ n := by
      intro n
      have h1 : t * ((n : ℝ) + 1) ≤ Real.exp (t * ((n : ℝ) + 1)) := by
        linarith [Real.add_one_le_exp (t * ((n : ℝ) + 1))]
      have h2 : (t * ((n : ℝ) + 1)) ^ k ≤ (Real.exp (t * ((n : ℝ) + 1))) ^ k :=
        pow_le_pow_left₀ (by positivity) h1 k
      have hexp : (Real.exp (t * ((n : ℝ) + 1))) ^ k = (q ^ (n + 1))⁻¹ := by
        rw [← Real.exp_nat_mul]
        have harg : (k : ℝ) * (t * ((n : ℝ) + 1)) = -(((n + 1 : ℕ) : ℝ) * Real.log q) := by
          dsimp [t]
          field_simp [hk_pos.ne']
          push_cast
          ring
        rw [harg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hq0]
      rw [hexp, mul_pow] at h2
      have h3 : t ^ k * ((n : ℝ) + 1) ^ k * q ^ (n + 1) ≤ 1 := by
        have hqn : 0 < q ^ (n + 1) := pow_pos hq0 (n + 1)
        calc t ^ k * ((n : ℝ) + 1) ^ k * q ^ (n + 1)
            ≤ (q ^ (n + 1))⁻¹ * q ^ (n + 1) :=
              mul_le_mul_of_nonneg_right h2 hqn.le
          _ = 1 := inv_mul_cancel₀ hqn.ne'
      have h4 : ((n : ℝ) + 1) ^ k * q ^ n ≤ (t ^ k * q)⁻¹ := by
        have htkq : 0 < t ^ k * q := by positivity
        rw [le_inv_comm₀ (by positivity) htkq]
        rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
        calc t ^ k * q * (((n : ℝ) + 1) ^ k * q ^ n)
            = t ^ k * ((n : ℝ) + 1) ^ k * (q ^ n * q) := by ring
          _ = t ^ k * ((n : ℝ) + 1) ^ k * q ^ (n + 1) := by rw [← pow_succ]
          _ ≤ 1 := h3
      calc ((n : ℝ) + 1) ^ k * r ^ n
          = ((n : ℝ) + 1) ^ k * (q ^ 2) ^ n := by rw [hq_sq]
        _ = (((n : ℝ) + 1) ^ k * q ^ n) * q ^ n := by
            rw [← pow_mul, two_mul, pow_add]; ring
        _ ≤ (t ^ k * q)⁻¹ * q ^ n :=
            mul_le_mul_of_nonneg_right h4 (pow_nonneg hq0.le n)
    refine ⟨(t ^ k * q)⁻¹ * (1 - q)⁻¹, by positivity, fun s => ?_⟩
    calc ∑ n ∈ s, ((n : ℝ) + 1) ^ k * r ^ n
        ≤ ∑ n ∈ s, (t ^ k * q)⁻¹ * q ^ n := Finset.sum_le_sum fun n _ => hpt n
      _ = (t ^ k * q)⁻¹ * ∑ n ∈ s, q ^ n := by rw [← Finset.mul_sum]
      _ ≤ (t ^ k * q)⁻¹ * (1 - q)⁻¹ :=
          mul_le_mul_of_nonneg_left (sum_geom_le_inv_one_sub hq0.le hq1 s) (by positivity)

private lemma exists_sum_poly_rpow_tail (k : ℕ) {α : ℝ} (hα : 0 < α) (e0 : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (p : ℕ), 2 ≤ p → ∀ (s : Finset ℕ), (∀ e ∈ s, e0 ≤ e) →
      ∑ e ∈ s, ((e : ℝ) + 1) ^ k * (p : ℝ) ^ (-α * (e : ℝ)) ≤
        M * (p : ℝ) ^ (-α * (e0 : ℝ)) := by
  have hr0 : 0 < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : (2 : ℝ) ^ (-α) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith : -α < 0)
  obtain ⟨B, hB0, hB⟩ := exists_sum_poly_geom_bound k hr0 hr1
  refine ⟨(2 : ℝ) ^ (α * (e0 : ℝ)) * B, by positivity, fun p hp s hs => ?_⟩
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hterm : ∀ e ∈ s, ((e : ℝ) + 1) ^ k * (p : ℝ) ^ (-α * (e : ℝ)) ≤
      (2 : ℝ) ^ (α * (e0 : ℝ)) * (p : ℝ) ^ (-α * (e0 : ℝ)) *
        (((e : ℝ) + 1) ^ k * ((2 : ℝ) ^ (-α)) ^ e) := by
    intro e he
    have hee0 : (e0 : ℝ) ≤ (e : ℝ) := Nat.cast_le.mpr (hs e he)
    have hsplit_p : (p : ℝ) ^ (-α * (e : ℝ)) =
        (p : ℝ) ^ (-α * (e0 : ℝ)) * (p : ℝ) ^ (-α * ((e : ℝ) - (e0 : ℝ))) := by
      rw [← Real.rpow_add hp0]; congr 1; ring
    have hple : (p : ℝ) ^ (-α * ((e : ℝ) - (e0 : ℝ))) ≤
        (2 : ℝ) ^ (-α * ((e : ℝ) - (e0 : ℝ))) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp) (by nlinarith)
    have hsplit_2 : (2 : ℝ) ^ (-α * ((e : ℝ) - (e0 : ℝ))) =
        (2 : ℝ) ^ (α * (e0 : ℝ)) * ((2 : ℝ) ^ (-α)) ^ e := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)) e,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have hpow_le : (p : ℝ) ^ (-α * (e : ℝ)) ≤
        (2 : ℝ) ^ (α * (e0 : ℝ)) * (p : ℝ) ^ (-α * (e0 : ℝ)) * ((2 : ℝ) ^ (-α)) ^ e := by
      calc (p : ℝ) ^ (-α * (e : ℝ))
          = (p : ℝ) ^ (-α * (e0 : ℝ)) * (p : ℝ) ^ (-α * ((e : ℝ) - (e0 : ℝ))) := hsplit_p
        _ ≤ (p : ℝ) ^ (-α * (e0 : ℝ)) * (2 : ℝ) ^ (-α * ((e : ℝ) - (e0 : ℝ))) :=
            mul_le_mul_of_nonneg_left hple (Real.rpow_nonneg hp0.le _)
        _ = (2 : ℝ) ^ (α * (e0 : ℝ)) * (p : ℝ) ^ (-α * (e0 : ℝ)) * ((2 : ℝ) ^ (-α)) ^ e := by
            rw [hsplit_2]; ring
    calc ((e : ℝ) + 1) ^ k * (p : ℝ) ^ (-α * (e : ℝ))
        ≤ ((e : ℝ) + 1) ^ k *
            ((2 : ℝ) ^ (α * (e0 : ℝ)) * (p : ℝ) ^ (-α * (e0 : ℝ)) * ((2 : ℝ) ^ (-α)) ^ e) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (2 : ℝ) ^ (α * (e0 : ℝ)) * (p : ℝ) ^ (-α * (e0 : ℝ)) *
            (((e : ℝ) + 1) ^ k * ((2 : ℝ) ^ (-α)) ^ e) := by ring
  calc ∑ e ∈ s, ((e : ℝ) + 1) ^ k * (p : ℝ) ^ (-α * (e : ℝ))
      ≤ ∑ e ∈ s, (2 : ℝ) ^ (α * (e0 : ℝ)) * (p : ℝ) ^ (-α * (e0 : ℝ)) *
          (((e : ℝ) + 1) ^ k * ((2 : ℝ) ^ (-α)) ^ e) := Finset.sum_le_sum hterm
    _ = (2 : ℝ) ^ (α * (e0 : ℝ)) * (p : ℝ) ^ (-α * (e0 : ℝ)) *
          ∑ e ∈ s, ((e : ℝ) + 1) ^ k * ((2 : ℝ) ^ (-α)) ^ e := by rw [← Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ (α * (e0 : ℝ)) * (p : ℝ) ^ (-α * (e0 : ℝ)) * B :=
          mul_le_mul_of_nonneg_left (hB s) (by positivity)
    _ = (2 : ℝ) ^ (α * (e0 : ℝ)) * B * (p : ℝ) ^ (-α * (e0 : ℝ)) := by ring

private lemma euler_prod_le_const {β M_small M_large : ℝ} (hβ : 1 < β)
    (hMs : 0 ≤ M_small) (hMl : 0 ≤ M_large) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℕ) (u : ℕ → ℝ),
      (∀ p ∈ S, 0 ≤ u p) →
      (∀ p ∈ S, p < 7 → u p ≤ M_small) →
      (∀ p ∈ S, 7 ≤ p → u p ≤ M_large * (p : ℝ) ^ (-β)) →
      ∏ p ∈ S, (1 + u p) ≤ C := by
  have hsum : Summable (fun m : ℕ => (m : ℝ) ^ (-β)) :=
    (harmonic_and_power_sum_bounds.2.2.1 β hβ).1
  have hmono : ∀ (s : Finset ℕ) (f g : ℕ → ℝ),
      (∀ i ∈ s, f i ≤ g i) → (∀ i ∈ s, 0 ≤ f i) →
      ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
    intro s f g hle hnn
    have hgnn : ∀ i ∈ s, 0 ≤ g i := fun i hi => le_trans (hnn i hi) (hle i hi)
    apply Finset.prod_le_prod₀
    all_goals assumption
  refine ⟨Real.exp (7 * M_small + M_large * ∑' m : ℕ, (m : ℝ) ^ (-β)), Real.exp_pos _,
    fun S u hu0 hsmall hlarge => ?_⟩
  have hprod : ∏ p ∈ S, (1 + u p) ≤ Real.exp (∑ p ∈ S, u p) := by
    rw [Real.exp_sum]
    refine hmono _ _ _ ?_ ?_
    · intro p hp
      show (1 + u p) ≤ Real.exp (u p)
      linarith [Real.add_one_le_exp (u p)]
    · intro p hp
      show (0 : ℝ) ≤ 1 + u p
      linarith [hu0 p hp]
  refine hprod.trans (Real.exp_le_exp.mpr ?_)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p < 7)]
  refine add_le_add ?_ ?_
  · have hsub : S.filter (fun p => p < 7) ⊆ Finset.range 7 := fun p hp =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    calc ∑ p ∈ S.filter (fun p => p < 7), u p
        ≤ ∑ _p ∈ S.filter (fun p => p < 7), M_small :=
          Finset.sum_le_sum fun p hp =>
            hsmall p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
      _ = ((S.filter (fun p => p < 7)).card : ℝ) * M_small := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Finset.range 7).card : ℝ) * M_small :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hMs
      _ = 7 * M_small := by simp
  · calc ∑ p ∈ S.filter (fun p => ¬ p < 7), u p
        ≤ ∑ p ∈ S.filter (fun p => ¬ p < 7), M_large * (p : ℝ) ^ (-β) :=
          Finset.sum_le_sum fun p hp =>
            hlarge p (Finset.mem_filter.mp hp).1 (by have := (Finset.mem_filter.mp hp).2; omega)
      _ = M_large * ∑ p ∈ S.filter (fun p => ¬ p < 7), (p : ℝ) ^ (-β) := by
          rw [← Finset.mul_sum]
      _ ≤ M_large * ∑' m : ℕ, (m : ℝ) ^ (-β) :=
          mul_le_mul_of_nonneg_left
            (hsum.sum_le_tsum _ (fun m _ => Real.rpow_nonneg (Nat.cast_nonneg m) _)) hMl

private lemma s2_le_s2Star (p : ℕ) (τ : LocalType) : (τ.s2 : ℝ) ≤ s2Star p τ := by
  unfold s2Star; split_ifs <;> linarith

private lemma s3_le_s3Star (p : ℕ) (τ : LocalType) : (τ.s3 : ℝ) ≤ s3Star p τ := by
  unfold s3Star; split_ifs <;> linarith

private lemma s2_add_one_le_s2Star {p : ℕ} {τ : LocalType} (h : IsTypePlin p τ) :
    (τ.s2 : ℝ) + 1 ≤ s2Star p τ := by
  unfold s2Star; rw [if_pos h]; split_ifs <;> linarith

private lemma s3_add_one_le_s3Star {p : ℕ} {τ : LocalType} (h : IsTypePlin p τ) :
    (τ.s3 : ℝ) + 1 ≤ s3Star p τ := by
  unfold s3Star; rw [if_pos h]; split_ifs <;> linarith

private lemma s3_add_quarter_le_s3Star {p : ℕ} {τ : LocalType} (h : IsTypeQ3Star p τ) :
    (τ.s3 : ℝ) + 1 / 4 ≤ s3Star p τ := by
  unfold s3Star; rw [if_pos h]; split_ifs <;> linarith

private lemma s2Star_exp_general {p : ℕ} {τ : LocalType} (hv : τ.IsValid p) :
    -s2Star p τ + ((τ.e : ℝ) + (τ.a : ℝ)) / 48 ≤
      -(23 / 48 : ℝ) * (τ.e : ℝ) + (-1 : ℝ) * (τ.extra : ℝ) := by
  have hs2 := (s2_ge_ceil_half hv).1
  have hnat : τ.e + τ.a + 2 * τ.extra ≤ 2 * τ.s2 := by omega
  have hreal : (τ.e : ℝ) + (τ.a : ℝ) + 2 * (τ.extra : ℝ) ≤ 2 * (τ.s2 : ℝ) := by
    exact_mod_cast hnat
  have ha0 : (0 : ℝ) ≤ (τ.a : ℝ) := Nat.cast_nonneg _
  linarith [s2_le_s2Star p τ]

private lemma s2Star_exp_small_e {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) {τ : LocalType}
    (hv : τ.IsValid p) (he2 : τ.e ≤ 2) :
    -s2Star p τ + ((τ.e : ℝ) + (τ.a : ℝ)) / 48 ≤ -(7 / 6 : ℝ) := by
  have hs2_ge1 : 1 ≤ τ.s2 := by have := s2_ge_ceil_half hv; omega
  by_cases h2 : 2 ≤ τ.s2
  · have h2r : (2 : ℝ) ≤ (τ.s2 : ℝ) := by exact_mod_cast h2
    have her : (τ.e : ℝ) ≤ 2 := by exact_mod_cast he2
    have har : (τ.a : ℝ) ≤ (τ.e : ℝ) := Nat.cast_le.mpr hv.a_le
    linarith [s2_le_s2Star p τ]
  · have hs2_1 : τ.s2 = 1 := by omega
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    have hcls := (s2_eq_one_iff hp (by omega) τ).mp ⟨hv, hs2_1⟩
    rcases hcls with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hlin : IsTypePlin p ⟨1, 1, 0, 0, 1, 0, 0, 1, 0⟩ :=
        Or.inl ⟨hp_odd, rfl, rfl, rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)⟩
      have hge := s2_add_one_le_s2Star hlin
      rw [hs2_1] at hge
      push_cast at hge ⊢; linarith
    · have hlin : IsTypePlin p ⟨1, 1, 0, 1, 0, 0, 1, 0, 0⟩ :=
        Or.inl ⟨hp_odd, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)⟩
      have hge := s2_add_one_le_s2Star hlin
      rw [hs2_1] at hge
      push_cast at hge ⊢; linarith
    · have hlin : IsTypePlin p ⟨1, 1, 1, 0, 0, 1, 0, 0, 0⟩ :=
        Or.inl ⟨hp_odd, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      have hge := s2_add_one_le_s2Star hlin
      rw [hs2_1] at hge
      push_cast at hge ⊢; linarith
    · have hlin : IsTypePlin p ⟨2, 0, 0, 0, 0, 1, 1, 1, 0⟩ :=
        Or.inr (Or.inl ⟨hp_odd, rfl⟩)
      have hge := s2_add_one_le_s2Star hlin
      rw [hs2_1] at hge
      push_cast at hge ⊢; linarith
    · have hlin : IsTypePlin p ⟨2, 0, 0, 0, 0, 1, 1, 2, 0⟩ :=
        Or.inr (Or.inr ⟨hp_odd, rfl, rfl, rfl, rfl, rfl, rfl,
          Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩)
      have hge := s2_add_one_le_s2Star hlin
      rw [hs2_1] at hge
      push_cast at hge ⊢; linarith
    · have hlin : IsTypePlin p ⟨2, 0, 0, 0, 0, 1, 2, 1, 0⟩ :=
        Or.inr (Or.inr ⟨hp_odd, rfl, rfl, rfl, rfl, rfl, rfl,
          Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩)
      have hge := s2_add_one_le_s2Star hlin
      rw [hs2_1] at hge
      push_cast at hge ⊢; linarith
    · have hlin : IsTypePlin p ⟨2, 0, 0, 0, 0, 2, 1, 1, 0⟩ :=
        Or.inr (Or.inr ⟨hp_odd, rfl, rfl, rfl, rfl, rfl, rfl,
          Or.inl ⟨rfl, rfl, rfl⟩⟩)
      have hge := s2_add_one_le_s2Star hlin
      rw [hs2_1] at hge
      push_cast at hge ⊢; linarith

private lemma s3Star_exp_general {p : ℕ} (hp : p.Prime) {τ : LocalType} (hv : τ.IsValid p) :
    -s3Star p τ + ((τ.e : ℝ) + (τ.a : ℝ)) / 48 ≤
      -(1 / 8 : ℝ) * (τ.e : ℝ) + (-3 : ℝ) * (τ.extra : ℝ) := by
  have hs3 := ((s3_ge_ceil_sixth hp).1 τ hv).1
  have hreal : (⌈(τ.e : ℝ) / 6⌉ : ℝ) + 3 * (τ.extra : ℝ) ≤ (τ.s3 : ℝ) := by
    exact_mod_cast hs3
  have hceil : (τ.e : ℝ) / 6 ≤ (⌈(τ.e : ℝ) / 6⌉ : ℝ) := Int.le_ceil _
  have har : (τ.a : ℝ) ≤ (τ.e : ℝ) := Nat.cast_le.mpr hv.a_le
  linarith [s3_le_s3Star p τ]

private lemma s3Star_exp_small_e {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) {τ : LocalType}
    (hadm : IsAdmissibleLocalType p τ) (he12 : τ.e ≤ 12) :
    -s3Star p τ + ((τ.e : ℝ) + (τ.a : ℝ)) / 48 ≤ -(7 / 6 : ℝ) := by
  have hv := hadm.1
  have hs3_ge1 : (1 : ℤ) ≤ τ.s3 := by
    have h := (s3_ge_ceil_sixth hp).1 τ hv
    omega
  by_cases h2 : (2 : ℤ) ≤ τ.s3
  · have h2r : (2 : ℝ) ≤ (τ.s3 : ℝ) := by exact_mod_cast h2
    have her : (τ.e : ℝ) ≤ 12 := by exact_mod_cast he12
    have har : (τ.a : ℝ) ≤ (τ.e : ℝ) := Nat.cast_le.mpr hv.a_le
    linarith [s3_le_s3Star p τ]
  · have hs3_1 : τ.s3 = 1 := by omega
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    obtain ⟨F1, F2, F3, F4, hF1, hF2, hF3, hF4, hiff, _⟩ := s3_eq_one_iff hp (by omega)
    have hmem := ((hiff τ).mp ⟨hv, hs3_1⟩).2
    rcases hmem with h1 | h2 | h3 | h4
    · rw [hF1] at h1
      rcases h1 with ⟨hex, he, ha, hcases⟩
      have hlin : IsTypePlin p τ := by
        refine Or.inl ⟨hp_odd, he, ha, hex, ?_⟩
        rcases hcases with ⟨hb2, hf2, hb3, hf3, hb4, hf4⟩ |
          ⟨hb3, hf3, hb2, hf2, hb4, hf4⟩ | ⟨hb4, hf4, hb2, hf2, hb3, hf3⟩
        · exact Or.inl ⟨hb2, hb3, hb4, hf2, hf3, hf4⟩
        · exact Or.inr (Or.inl ⟨hb2, hb3, hb4, hf2, hf3, hf4⟩)
        · exact Or.inr (Or.inr ⟨hb2, hb3, hb4, hf2, hf3, hf4⟩)
      have hge := s3_add_one_le_s3Star hlin
      rw [hs3_1] at hge
      rw [he, ha]
      push_cast at hge ⊢; linarith
    · rw [hF2] at h2
      rcases h2 with ⟨hex, he, ha, hb2, hb3, hb4, hf2, hf3, hf4⟩
      have htau : τ = ⟨2, 0, 0, 0, 0, 1, 1, 1, 0⟩ := by
        ext <;> assumption
      have hlin : IsTypePlin p τ := Or.inr (Or.inl ⟨hp_odd, htau⟩)
      have hge := s3_add_one_le_s3Star hlin
      rw [hs3_1] at hge
      rw [he, ha]
      push_cast at hge ⊢; linarith
    · rw [hF3] at h3
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at h3
      rcases h3 with ⟨hex, he, ha, hb2, hb3, hb4, hf2, hf3, hf4⟩
      have hq3 : IsTypeQ3Star p τ :=
        ⟨hp7, he, ha, hex, hf2, hf3, hf4,
          ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      have hge := s3_add_quarter_le_s3Star hq3
      rw [hs3_1] at hge
      rw [he, ha]
      push_cast at hge ⊢; linarith
    · rw [hF4] at h4
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at h4
      exfalso
      apply hadm.2.1 (by omega)
      rcases h4 with ⟨hex, he, ha, hcases⟩
      refine ⟨he, ha, hex, ?_⟩
      rcases hcases with ⟨hf2, hb2, hf3, hb3, hf4, hb4⟩ |
        ⟨hf3, hb3, hf2, hb2, hf4, hb4⟩ | ⟨hf4, hb4, hf2, hb2, hf3, hb3⟩
      · exact Or.inl ⟨hf2, hf3, hf4, hb2, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · exact Or.inr (Or.inl ⟨hf2, hf3, hf4, hb3, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
      · exact Or.inr (Or.inr ⟨hf2, hf3, hf4, hb4, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)

private lemma exists_bSum2_bounds :
    ∃ (Ms Ml : ℝ), 0 ≤ Ms ∧ 0 ≤ Ml ∧ ∀ (E p : ℕ), p.Prime →
      (∑' τ : AdmLocalSub p E,
        (p : ℝ) ^ (-s2Star p τ.1 + ((τ.1.e : ℝ) + (τ.1.a : ℝ)) / 48)) ≤ Ms ∧
      (7 ≤ p →
        (∑' τ : AdmLocalSub p E,
          (p : ℝ) ^ (-s2Star p τ.1 + ((τ.1.e : ℝ) + (τ.1.a : ℝ)) / 48)) ≤
          Ml * (p : ℝ) ^ (-(7 / 6 : ℝ))) := by
  obtain ⟨Me1, hMe1_nn, hMe1⟩ := exists_sum_poly_rpow_tail 7 (by norm_num : (0 : ℝ) < 23 / 48) 1
  obtain ⟨Me3, hMe3_nn, hMe3⟩ := exists_sum_poly_rpow_tail 7 (by norm_num : (0 : ℝ) < 23 / 48) 3
  obtain ⟨Mx0, hMx0_nn, hMx0⟩ := exists_sum_poly_rpow_tail 0 (by norm_num : (0 : ℝ) < 1) 0
  obtain ⟨Mx1, hMx1_nn, hMx1⟩ := exists_sum_poly_rpow_tail 0 (by norm_num : (0 : ℝ) < 1) 1
  set K : ℝ := ∑ e ∈ (Finset.Icc 1 2 : Finset ℕ), ((e : ℝ) + 1) ^ 7
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨Me1 * Mx0, Me1 * Mx1 + Me3 + K, by positivity, by positivity, fun E p hp => ?_⟩
  haveI : Finite (AdmLocalSub p E) := finite_admLocalSub p E
  letI : Fintype (AdmLocalSub p E) := Fintype.ofFinite (AdmLocalSub p E)
  rw [tsum_fintype]
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hgen : ∀ τ : AdmLocalSub p E,
      (p : ℝ) ^ (-s2Star p τ.1 + ((τ.1.e : ℝ) + (τ.1.a : ℝ)) / 48) ≤
        (p : ℝ) ^ (-(23 / 48 : ℝ) * (τ.1.e : ℝ)) * (p : ℝ) ^ ((-1 : ℝ) * (τ.1.extra : ℝ)) := by
    intro τ
    rw [← Real.rpow_add hp_pos]
    exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (s2Star_exp_general τ.2.1.1)
  constructor
  · calc ∑ τ : AdmLocalSub p E,
          (p : ℝ) ^ (-s2Star p τ.1 + ((τ.1.e : ℝ) + (τ.1.a : ℝ)) / 48)
        ≤ (∑ e ∈ Finset.Icc 1 E, ((e : ℝ) + 1) ^ 7 * (p : ℝ) ^ (-(23 / 48 : ℝ) * (e : ℝ))) *
            (∑ ex ∈ Finset.Icc 0 E, (p : ℝ) ^ ((-1 : ℝ) * (ex : ℝ))) :=
          sum_admLocalSub_le_mul Finset.univ (Finset.Icc 1 E) (Finset.Icc 0 E) _ _ _
            (fun τ _ => ⟨Finset.mem_Icc.mpr ⟨τ.2.1.1.e_pos, τ.2.2.1⟩,
              Finset.mem_Icc.mpr ⟨Nat.zero_le _, τ.2.2.2⟩⟩)
            (fun τ _ => hgen τ)
            (fun _ _ => Real.rpow_nonneg hp_pos.le _)
            (fun _ _ => Real.rpow_nonneg hp_pos.le _)
      _ ≤ (Me1 * (p : ℝ) ^ (-(23 / 48 : ℝ) * ((1 : ℕ) : ℝ))) *
            (Mx0 * (p : ℝ) ^ ((-1 : ℝ) * ((0 : ℕ) : ℝ))) := by
          refine mul_le_mul
            (hMe1 p hp2 _ (fun e he => (Finset.mem_Icc.mp he).1))
            ?_ (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg hp_pos.le _) (by positivity)
          simpa using hMx0 p hp2 (Finset.Icc 0 E) (fun _ _ => Nat.zero_le _)
      _ ≤ Me1 * Mx0 := by
          have hp_neg : (p : ℝ) ^ (-(23 / 48 : ℝ) * ((1 : ℕ) : ℝ)) ≤ 1 := by
            simpa using Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num : -(23 / 48 : ℝ) * 1 ≤ 0)
          have hp_zero : (p : ℝ) ^ ((-1 : ℝ) * ((0 : ℕ) : ℝ)) = 1 := by simp
          rw [hp_zero, mul_one]
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hMe1_nn hp_neg) hMx0_nn
  · intro hp7
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun τ : AdmLocalSub p E => 1 ≤ τ.1.extra)]
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun τ : AdmLocalSub p E => ¬ 1 ≤ τ.1.extra))
      (fun τ : AdmLocalSub p E => 3 ≤ τ.1.e)]
    have hpiece1 :
        ∑ τ ∈ Finset.univ.filter (fun τ : AdmLocalSub p E => 1 ≤ τ.1.extra),
          (p : ℝ) ^ (-s2Star p τ.1 + ((τ.1.e : ℝ) + (τ.1.a : ℝ)) / 48) ≤
        Me1 * Mx1 * (p : ℝ) ^ (-(7 / 6 : ℝ)) := by
      calc _ ≤ (∑ e ∈ Finset.Icc 1 E, ((e : ℝ) + 1) ^ 7 * (p : ℝ) ^ (-(23 / 48 : ℝ) * (e : ℝ))) *
                (∑ ex ∈ Finset.Icc 1 E, (p : ℝ) ^ ((-1 : ℝ) * (ex : ℝ))) :=
              sum_admLocalSub_le_mul _ (Finset.Icc 1 E) (Finset.Icc 1 E) _ _ _
                (fun τ hτ => ⟨Finset.mem_Icc.mpr ⟨τ.2.1.1.e_pos, τ.2.2.1⟩,
                  Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hτ).2, τ.2.2.2⟩⟩)
                (fun τ _ => hgen τ)
                (fun _ _ => Real.rpow_nonneg hp_pos.le _)
                (fun _ _ => Real.rpow_nonneg hp_pos.le _)
        _ ≤ (Me1 * (p : ℝ) ^ (-(23 / 48 : ℝ) * ((1 : ℕ) : ℝ))) *
              (Mx1 * (p : ℝ) ^ ((-1 : ℝ) * ((1 : ℕ) : ℝ))) := by
              refine mul_le_mul
                (hMe1 p hp2 _ (fun e he => (Finset.mem_Icc.mp he).1))
                ?_ (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg hp_pos.le _) (by positivity)
              simpa using hMx1 p hp2 (Finset.Icc 1 E) (fun ex hex => (Finset.mem_Icc.mp hex).1)
        _ = Me1 * Mx1 * ((p : ℝ) ^ (-(23 / 48 : ℝ) * 1 + (-1 : ℝ) * 1)) := by
              push_cast; rw [Real.rpow_add hp_pos]; ring
        _ ≤ Me1 * Mx1 * (p : ℝ) ^ (-(7 / 6 : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num)) (by positivity)
    have hpiece2 :
        ∑ τ ∈ (Finset.univ.filter (fun τ : AdmLocalSub p E => ¬ 1 ≤ τ.1.extra)).filter
            (fun τ : AdmLocalSub p E => 3 ≤ τ.1.e),
          (p : ℝ) ^ (-s2Star p τ.1 + ((τ.1.e : ℝ) + (τ.1.a : ℝ)) / 48) ≤
        Me3 * (p : ℝ) ^ (-(7 / 6 : ℝ)) := by
      calc _ ≤ (∑ e ∈ Finset.Icc 3 E, ((e : ℝ) + 1) ^ 7 * (p : ℝ) ^ (-(23 / 48 : ℝ) * (e : ℝ))) *
                (∑ _ex ∈ ({0} : Finset ℕ), (1 : ℝ)) :=
              sum_admLocalSub_le_mul _ (Finset.Icc 3 E) {0} _ _ (fun _ => 1)
                (fun τ hτ => by
                  rcases Finset.mem_filter.mp hτ with ⟨hτ1, he3⟩
                  have hx0 : τ.1.extra = 0 := by have := (Finset.mem_filter.mp hτ1).2; omega
                  exact ⟨Finset.mem_Icc.mpr ⟨he3, τ.2.2.1⟩, Finset.mem_singleton.mpr hx0⟩)
                (fun τ hτ => by
                  have hx0 : τ.1.extra = 0 := by
                    have := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).2; omega
                  simpa [hx0] using hgen τ)
                (fun _ _ => Real.rpow_nonneg hp_pos.le _)
                (fun _ _ => zero_le_one)
        _ = ∑ e ∈ Finset.Icc 3 E, ((e : ℝ) + 1) ^ 7 * (p : ℝ) ^ (-(23 / 48 : ℝ) * (e : ℝ)) := by
              simp
        _ ≤ Me3 * (p : ℝ) ^ (-(23 / 48 : ℝ) * ((3 : ℕ) : ℝ)) :=
              hMe3 p hp2 _ (fun e he => (Finset.mem_Icc.mp he).1)
        _ ≤ Me3 * (p : ℝ) ^ (-(7 / 6 : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num)) hMe3_nn
    have hpiece3 :
        ∑ τ ∈ (Finset.univ.filter (fun τ : AdmLocalSub p E => ¬ 1 ≤ τ.1.extra)).filter
            (fun τ : AdmLocalSub p E => ¬ 3 ≤ τ.1.e),
          (p : ℝ) ^ (-s2Star p τ.1 + ((τ.1.e : ℝ) + (τ.1.a : ℝ)) / 48) ≤
        K * (p : ℝ) ^ (-(7 / 6 : ℝ)) := by
      calc _ ≤ (∑ e ∈ (Finset.Icc 1 2 : Finset ℕ), ((e : ℝ) + 1) ^ 7 * (p : ℝ) ^ (-(7 / 6 : ℝ))) *
                (∑ _ex ∈ ({0} : Finset ℕ), (1 : ℝ)) :=
              sum_admLocalSub_le_mul _ (Finset.Icc 1 2) {0} _
                (fun _ => (p : ℝ) ^ (-(7 / 6 : ℝ))) (fun _ => 1)
                (fun τ hτ => by
                  rcases Finset.mem_filter.mp hτ with ⟨hτ1, he2⟩
                  have hx0 : τ.1.extra = 0 := by have := (Finset.mem_filter.mp hτ1).2; omega
                  exact ⟨Finset.mem_Icc.mpr ⟨τ.2.1.1.e_pos, by omega⟩,
                    Finset.mem_singleton.mpr hx0⟩)
                (fun τ hτ => by
                  have he2 : τ.1.e ≤ 2 := by have := (Finset.mem_filter.mp hτ).2; omega
                  rw [mul_one]
                  exact Real.rpow_le_rpow_of_exponent_le hp_ge1
                    (s2Star_exp_small_e hp hp7 τ.2.1.1 he2))
                (fun _ _ => Real.rpow_nonneg hp_pos.le _)
                (fun _ _ => zero_le_one)
        _ = K * (p : ℝ) ^ (-(7 / 6 : ℝ)) := by
              rw [Finset.sum_singleton, mul_one, ← Finset.sum_mul]
    linarith

private lemma exists_bSum3_bounds :
    ∃ (Ms Ml : ℝ), 0 ≤ Ms ∧ 0 ≤ Ml ∧ ∀ (E p : ℕ), p.Prime →
      (∑' τ : AdmLocalSub p E,
        (p : ℝ) ^ (-s3Star p τ.1 + ((τ.1.e : ℝ) + (τ.1.a : ℝ)) / 48)) ≤ Ms ∧
      (7 ≤ p →
        (∑' τ : AdmLocalSub p E,
          (p : ℝ) ^ (-s3Star p τ.1 + ((τ.1.e : ℝ) + (τ.1.a : ℝ)) / 48)) ≤
          Ml * (p : ℝ) ^ (-(7 / 6 : ℝ))) := by
  obtain ⟨Me1, hMe1_nn, hMe1⟩ := exists_sum_poly_rpow_tail 7 (by norm_num : (0 : ℝ) < 1 / 8) 1
  obtain ⟨Me13, hMe13_nn, hMe13⟩ := exists_sum_poly_rpow_tail 7 (by norm_num : (0 : ℝ) < 1 / 8) 13
  obtain ⟨Mx0, hMx0_nn, hMx0⟩ := exists_sum_poly_rpow_tail 0 (by norm_num : (0 : ℝ) < 3) 0
  obtain ⟨Mx1, hMx1_nn, hMx1⟩ := exists_sum_poly_rpow_tail 0 (by norm_num : (0 : ℝ) < 3) 1
  set K : ℝ := ∑ e ∈ (Finset.Icc 1 12 : Finset ℕ), ((e : ℝ) + 1) ^ 7
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨Me1 * Mx0, Me1 * Mx1 + Me13 + K, by positivity, by positivity, fun E p hp => ?_⟩
  haveI : Finite (AdmLocalSub p E) := finite_admLocalSub p E
  letI : Fintype (AdmLocalSub p E) := Fintype.ofFinite (AdmLocalSub p E)
  rw [tsum_fintype]
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hgen : ∀ τ : AdmLocalSub p E,
      (p : ℝ) ^ (-s3Star p τ.1 + ((τ.1.e : ℝ) + (τ.1.a : ℝ)) / 48) ≤
        (p : ℝ) ^ (-(1 / 8 : ℝ) * (τ.1.e : ℝ)) * (p : ℝ) ^ ((-3 : ℝ) * (τ.1.extra : ℝ)) := by
    intro τ
    rw [← Real.rpow_add hp_pos]
    exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (s3Star_exp_general hp τ.2.1.1)
  constructor
  · calc ∑ τ : AdmLocalSub p E,
          (p : ℝ) ^ (-s3Star p τ.1 + ((τ.1.e : ℝ) + (τ.1.a : ℝ)) / 48)
        ≤ (∑ e ∈ Finset.Icc 1 E, ((e : ℝ) + 1) ^ 7 * (p : ℝ) ^ (-(1 / 8 : ℝ) * (e : ℝ))) *
            (∑ ex ∈ Finset.Icc 0 E, (p : ℝ) ^ ((-3 : ℝ) * (ex : ℝ))) :=
          sum_admLocalSub_le_mul Finset.univ (Finset.Icc 1 E) (Finset.Icc 0 E) _ _ _
            (fun τ _ => ⟨Finset.mem_Icc.mpr ⟨τ.2.1.1.e_pos, τ.2.2.1⟩,
              Finset.mem_Icc.mpr ⟨Nat.zero_le _, τ.2.2.2⟩⟩)
            (fun τ _ => hgen τ)
            (fun _ _ => Real.rpow_nonneg hp_pos.le _)
            (fun _ _ => Real.rpow_nonneg hp_pos.le _)
      _ ≤ (Me1 * (p : ℝ) ^ (-(1 / 8 : ℝ) * ((1 : ℕ) : ℝ))) *
            (Mx0 * (p : ℝ) ^ ((-3 : ℝ) * ((0 : ℕ) : ℝ))) := by
          refine mul_le_mul
            (hMe1 p hp2 _ (fun e he => (Finset.mem_Icc.mp he).1))
            ?_ (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg hp_pos.le _) (by positivity)
          simpa using hMx0 p hp2 (Finset.Icc 0 E) (fun _ _ => Nat.zero_le _)
      _ ≤ Me1 * Mx0 := by
          have hp_neg : (p : ℝ) ^ (-(1 / 8 : ℝ) * ((1 : ℕ) : ℝ)) ≤ 1 := by
            simpa using Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num : -(1 / 8 : ℝ) * 1 ≤ 0)
          have hp_zero : (p : ℝ) ^ ((-3 : ℝ) * ((0 : ℕ) : ℝ)) = 1 := by simp
          rw [hp_zero, mul_one]
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hMe1_nn hp_neg) hMx0_nn
  · intro hp7
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun τ : AdmLocalSub p E => 1 ≤ τ.1.extra)]
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun τ : AdmLocalSub p E => ¬ 1 ≤ τ.1.extra))
      (fun τ : AdmLocalSub p E => 13 ≤ τ.1.e)]
    have hpiece1 :
        ∑ τ ∈ Finset.univ.filter (fun τ : AdmLocalSub p E => 1 ≤ τ.1.extra),
          (p : ℝ) ^ (-s3Star p τ.1 + ((τ.1.e : ℝ) + (τ.1.a : ℝ)) / 48) ≤
        Me1 * Mx1 * (p : ℝ) ^ (-(7 / 6 : ℝ)) := by
      calc _ ≤ (∑ e ∈ Finset.Icc 1 E, ((e : ℝ) + 1) ^ 7 * (p : ℝ) ^ (-(1 / 8 : ℝ) * (e : ℝ))) *
                (∑ ex ∈ Finset.Icc 1 E, (p : ℝ) ^ ((-3 : ℝ) * (ex : ℝ))) :=
              sum_admLocalSub_le_mul _ (Finset.Icc 1 E) (Finset.Icc 1 E) _ _ _
                (fun τ hτ => ⟨Finset.mem_Icc.mpr ⟨τ.2.1.1.e_pos, τ.2.2.1⟩,
                  Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hτ).2, τ.2.2.2⟩⟩)
                (fun τ _ => hgen τ)
                (fun _ _ => Real.rpow_nonneg hp_pos.le _)
                (fun _ _ => Real.rpow_nonneg hp_pos.le _)
        _ ≤ (Me1 * (p : ℝ) ^ (-(1 / 8 : ℝ) * ((1 : ℕ) : ℝ))) *
              (Mx1 * (p : ℝ) ^ ((-3 : ℝ) * ((1 : ℕ) : ℝ))) := by
              refine mul_le_mul
                (hMe1 p hp2 _ (fun e he => (Finset.mem_Icc.mp he).1))
                ?_ (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg hp_pos.le _) (by positivity)
              simpa using hMx1 p hp2 (Finset.Icc 1 E) (fun ex hex => (Finset.mem_Icc.mp hex).1)
        _ = Me1 * Mx1 * ((p : ℝ) ^ (-(1 / 8 : ℝ) * 1 + (-3 : ℝ) * 1)) := by
              push_cast; rw [Real.rpow_add hp_pos]; ring
        _ ≤ Me1 * Mx1 * (p : ℝ) ^ (-(7 / 6 : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num)) (by positivity)
    have hpiece2 :
        ∑ τ ∈ (Finset.univ.filter (fun τ : AdmLocalSub p E => ¬ 1 ≤ τ.1.extra)).filter
            (fun τ : AdmLocalSub p E => 13 ≤ τ.1.e),
          (p : ℝ) ^ (-s3Star p τ.1 + ((τ.1.e : ℝ) + (τ.1.a : ℝ)) / 48) ≤
        Me13 * (p : ℝ) ^ (-(7 / 6 : ℝ)) := by
      calc _ ≤ (∑ e ∈ Finset.Icc 13 E, ((e : ℝ) + 1) ^ 7 * (p : ℝ) ^ (-(1 / 8 : ℝ) * (e : ℝ))) *
                (∑ _ex ∈ ({0} : Finset ℕ), (1 : ℝ)) :=
              sum_admLocalSub_le_mul _ (Finset.Icc 13 E) {0} _ _ (fun _ => 1)
                (fun τ hτ => by
                  rcases Finset.mem_filter.mp hτ with ⟨hτ1, he13⟩
                  have hx0 : τ.1.extra = 0 := by have := (Finset.mem_filter.mp hτ1).2; omega
                  exact ⟨Finset.mem_Icc.mpr ⟨he13, τ.2.2.1⟩, Finset.mem_singleton.mpr hx0⟩)
                (fun τ hτ => by
                  have hx0 : τ.1.extra = 0 := by
                    have := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).2; omega
                  simpa [hx0] using hgen τ)
                (fun _ _ => Real.rpow_nonneg hp_pos.le _)
                (fun _ _ => zero_le_one)
        _ = ∑ e ∈ Finset.Icc 13 E, ((e : ℝ) + 1) ^ 7 * (p : ℝ) ^ (-(1 / 8 : ℝ) * (e : ℝ)) := by
              simp
        _ ≤ Me13 * (p : ℝ) ^ (-(1 / 8 : ℝ) * ((13 : ℕ) : ℝ)) :=
              hMe13 p hp2 _ (fun e he => (Finset.mem_Icc.mp he).1)
        _ ≤ Me13 * (p : ℝ) ^ (-(7 / 6 : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num)) hMe13_nn
    have hpiece3 :
        ∑ τ ∈ (Finset.univ.filter (fun τ : AdmLocalSub p E => ¬ 1 ≤ τ.1.extra)).filter
            (fun τ : AdmLocalSub p E => ¬ 13 ≤ τ.1.e),
          (p : ℝ) ^ (-s3Star p τ.1 + ((τ.1.e : ℝ) + (τ.1.a : ℝ)) / 48) ≤
        K * (p : ℝ) ^ (-(7 / 6 : ℝ)) := by
      calc _ ≤ (∑ e ∈ (Finset.Icc 1 12 : Finset ℕ), ((e : ℝ) + 1) ^ 7 * (p : ℝ) ^ (-(7 / 6 : ℝ))) *
                (∑ _ex ∈ ({0} : Finset ℕ), (1 : ℝ)) :=
              sum_admLocalSub_le_mul _ (Finset.Icc 1 12) {0} _
                (fun _ => (p : ℝ) ^ (-(7 / 6 : ℝ))) (fun _ => 1)
                (fun τ hτ => by
                  rcases Finset.mem_filter.mp hτ with ⟨hτ1, he12⟩
                  have hx0 : τ.1.extra = 0 := by have := (Finset.mem_filter.mp hτ1).2; omega
                  exact ⟨Finset.mem_Icc.mpr ⟨τ.2.1.1.e_pos, by omega⟩,
                    Finset.mem_singleton.mpr hx0⟩)
                (fun τ hτ => by
                  have he12 : τ.1.e ≤ 12 := by have := (Finset.mem_filter.mp hτ).2; omega
                  rw [mul_one]
                  exact Real.rpow_le_rpow_of_exponent_le hp_ge1
                    (s3Star_exp_small_e hp hp7 τ.2.1 he12))
                (fun _ _ => Real.rpow_nonneg hp_pos.le _)
                (fun _ _ => zero_le_one)
        _ = K * (p : ℝ) ^ (-(7 / 6 : ℝ)) := by
              rw [Finset.sum_singleton, mul_one, ← Finset.sum_mul]
    linarith

private lemma exists_redSum_bounds :
    ∃ (Ms Ml : ℝ), 0 ≤ Ms ∧ 0 ≤ Ml ∧ ∀ (E p : ℕ), p.Prime →
      (p < 7 →
        (∑' τ0 : RedLocalSub p E,
          (p : ℝ) ^ (2 * (if 7 ≤ p ∧ τ0.1.1 = 3 ∧ τ0.1.2.1 = 1 ∧
              1 ≤ min τ0.1.2.2.1 (min τ0.1.2.2.2.1 τ0.1.2.2.2.2) then (1 : ℝ) else 0) -
            (7 / 8 : ℝ) * ((τ0.1.1 : ℝ) + (τ0.1.2.1 : ℝ)))) ≤ Ms) ∧
      (7 ≤ p →
        (∑' τ0 : RedLocalSub p E,
          (p : ℝ) ^ (2 * (if 7 ≤ p ∧ τ0.1.1 = 3 ∧ τ0.1.2.1 = 1 ∧
              1 ≤ min τ0.1.2.2.1 (min τ0.1.2.2.2.1 τ0.1.2.2.2.2) then (1 : ℝ) else 0) -
            (7 / 8 : ℝ) * ((τ0.1.1 : ℝ) + (τ0.1.2.1 : ℝ)))) ≤
          Ml * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
  obtain ⟨Me1, hMe1_nn, hMe1⟩ := exists_sum_poly_rpow_tail 4 (by norm_num : (0 : ℝ) < 7 / 8) 1
  obtain ⟨Me4, hMe4_nn, hMe4⟩ := exists_sum_poly_rpow_tail 4 (by norm_num : (0 : ℝ) < 7 / 8) 4
  set K : ℝ := ∑ e ∈ (Finset.Icc 1 3 : Finset ℕ), ((e : ℝ) + 1) ^ 4
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨Me1, Me4 + K, hMe1_nn, by positivity, fun E p hp => ?_⟩
  haveI : Finite (RedLocalSub p E) := finite_redLocalSub p E
  letI : Fintype (RedLocalSub p E) := Fintype.ofFinite (RedLocalSub p E)
  rw [tsum_fintype]
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  constructor
  · intro hp7
    calc ∑ τ0 : RedLocalSub p E,
          (p : ℝ) ^ (2 * (if 7 ≤ p ∧ τ0.1.1 = 3 ∧ τ0.1.2.1 = 1 ∧
              1 ≤ min τ0.1.2.2.1 (min τ0.1.2.2.2.1 τ0.1.2.2.2.2) then (1 : ℝ) else 0) -
            (7 / 8 : ℝ) * ((τ0.1.1 : ℝ) + (τ0.1.2.1 : ℝ)))
        ≤ ∑ e ∈ Finset.Icc 1 E, ((e : ℝ) + 1) ^ 4 * (p : ℝ) ^ (-(7 / 8 : ℝ) * (e : ℝ)) :=
          sum_redLocalSub_le Finset.univ (Finset.Icc 1 E) _ _
            (fun t _ => Finset.mem_Icc.mpr ⟨t.2.1, t.2.2.1⟩)
            (fun t _ => by
              rw [if_neg (by omega)]
              refine Real.rpow_le_rpow_of_exponent_le hp_ge1 ?_
              have ha0 : (0 : ℝ) ≤ (t.1.2.1 : ℝ) := Nat.cast_nonneg _
              linarith)
            (fun _ _ => Real.rpow_nonneg hp_pos.le _)
      _ ≤ Me1 * (p : ℝ) ^ (-(7 / 8 : ℝ) * ((1 : ℕ) : ℝ)) :=
          hMe1 p hp2 _ (fun e he => (Finset.mem_Icc.mp he).1)
      _ ≤ Me1 := by
          have : (p : ℝ) ^ (-(7 / 8 : ℝ) * ((1 : ℕ) : ℝ)) ≤ 1 := by
            simpa using Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num : -(7 / 8 : ℝ) * 1 ≤ 0)
          exact mul_le_of_le_one_right hMe1_nn this
  · intro hp7
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun t : RedLocalSub p E => 4 ≤ t.1.1)]
    have hpiece1 :
        ∑ τ0 ∈ Finset.univ.filter (fun t : RedLocalSub p E => 4 ≤ t.1.1),
          (p : ℝ) ^ (2 * (if 7 ≤ p ∧ τ0.1.1 = 3 ∧ τ0.1.2.1 = 1 ∧
              1 ≤ min τ0.1.2.2.1 (min τ0.1.2.2.2.1 τ0.1.2.2.2.2) then (1 : ℝ) else 0) -
            (7 / 8 : ℝ) * ((τ0.1.1 : ℝ) + (τ0.1.2.1 : ℝ))) ≤
        Me4 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
      calc _ ≤ ∑ e ∈ Finset.Icc 4 E, ((e : ℝ) + 1) ^ 4 * (p : ℝ) ^ (-(7 / 8 : ℝ) * (e : ℝ)) :=
              sum_redLocalSub_le _ (Finset.Icc 4 E) _ _
                (fun t ht => Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp ht).2, t.2.2.1⟩)
                (fun t ht => by
                  have h4 : 4 ≤ t.1.1 := (Finset.mem_filter.mp ht).2
                  rw [if_neg (by omega)]
                  refine Real.rpow_le_rpow_of_exponent_le hp_ge1 ?_
                  have ha0 : (0 : ℝ) ≤ (t.1.2.1 : ℝ) := Nat.cast_nonneg _
                  linarith)
                (fun _ _ => Real.rpow_nonneg hp_pos.le _)
        _ ≤ Me4 * (p : ℝ) ^ (-(7 / 8 : ℝ) * ((4 : ℕ) : ℝ)) :=
              hMe4 p hp2 _ (fun e he => (Finset.mem_Icc.mp he).1)
        _ ≤ Me4 * (p : ℝ) ^ (-(3 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num)) hMe4_nn
    have hpiece2 :
        ∑ τ0 ∈ Finset.univ.filter (fun t : RedLocalSub p E => ¬ 4 ≤ t.1.1),
          (p : ℝ) ^ (2 * (if 7 ≤ p ∧ τ0.1.1 = 3 ∧ τ0.1.2.1 = 1 ∧
              1 ≤ min τ0.1.2.2.1 (min τ0.1.2.2.2.1 τ0.1.2.2.2.2) then (1 : ℝ) else 0) -
            (7 / 8 : ℝ) * ((τ0.1.1 : ℝ) + (τ0.1.2.1 : ℝ))) ≤
        K * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
      calc _ ≤ ∑ e ∈ (Finset.Icc 1 3 : Finset ℕ), ((e : ℝ) + 1) ^ 4 * (p : ℝ) ^ (-(3 / 2 : ℝ)) :=
              sum_redLocalSub_le _ (Finset.Icc 1 3) _ (fun _ => (p : ℝ) ^ (-(3 / 2 : ℝ)))
                (fun t ht => Finset.mem_Icc.mpr ⟨t.2.1, by have := (Finset.mem_filter.mp ht).2; omega⟩)
                (fun t ht => by
                  refine Real.rpow_le_rpow_of_exponent_le hp_ge1 ?_
                  have hlt4 : ¬ 4 ≤ t.1.1 := (Finset.mem_filter.mp ht).2
                  rcases t.2 with ⟨he_pos, _, ha_le, _, _, _, _, heq_min, hodd⟩
                  rcases (by omega : t.1.1 = 1 ∨ t.1.1 = 2 ∨ t.1.1 = 3) with he1 | he2 | he3
                  · rw [if_neg (by omega)]
                    have ha1 : t.1.2.1 = 1 := by
                      by_contra hne
                      have ha0 : t.1.2.1 = 0 := by omega
                      have hbs0 : t.1.2.2.1 + t.1.2.2.2.1 + t.1.2.2.2.2 = 0 := by
                        have hmin := heq_min (by omega)
                        omega
                      exact hodd (by omega) (Prod.ext he1 (Prod.ext ha0 hbs0))
                    rw [he1, ha1]; norm_num
                  · rw [if_neg (by omega), he2]
                    have ha0 : (0 : ℝ) ≤ (t.1.2.1 : ℝ) := Nat.cast_nonneg _
                    push_cast; linarith
                  · split_ifs with hq
                    · rcases hq with ⟨_, he, ha, _⟩
                      rw [he, ha]; norm_num
                    · rw [he3]
                      have ha0 : (0 : ℝ) ≤ (t.1.2.1 : ℝ) := Nat.cast_nonneg _
                      push_cast; linarith)
                (fun _ _ => Real.rpow_nonneg hp_pos.le _)
        _ = K * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [← Finset.sum_mul]
    linarith

private lemma aSum_le_bSum (sStar : ℕ → LocalType → ℝ) (E p : ℕ) (hp : p.Prime) :
    (∑' τ : AdmLocalSub p E, (p : ℝ) ^ (-sStar p τ.1)) ≤
    (∑' τ : AdmLocalSub p E,
      (p : ℝ) ^ (-sStar p τ.1 + ((τ.1.e : ℝ) + (τ.1.a : ℝ)) / 48)) := by
  haveI : Finite (AdmLocalSub p E) := finite_admLocalSub p E
  letI : Fintype (AdmLocalSub p E) := Fintype.ofFinite (AdmLocalSub p E)
  rw [tsum_fintype, tsum_fintype]
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  refine Finset.sum_le_sum fun τ _ => Real.rpow_le_rpow_of_exponent_le hp1 ?_
  have : (0 : ℝ) ≤ ((τ.1.e : ℝ) + (τ.1.a : ℝ)) / 48 := by positivity
  linarith

private lemma aProd_le_bProd_sq (sStar : ℕ → LocalType → ℝ) (E : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S,
      (1 + 21 * ((p : ℝ) / ((p : ℝ) - 1)) *
        (∑' τ : AdmLocalSub p E, (p : ℝ) ^ (-sStar p τ.1)))) ≤
    (∏ p ∈ S,
      (1 + 21 *
        (∑' τ : AdmLocalSub p E,
          (p : ℝ) ^ (-sStar p τ.1 + ((τ.1.e : ℝ) + (τ.1.a : ℝ)) / 48)))) ^ 2 := by
  rw [← Finset.prod_pow]
  have hmono : ∀ (s : Finset ℕ) (f g : ℕ → ℝ),
      (∀ i ∈ s, f i ≤ g i) → (∀ i ∈ s, 0 ≤ f i) →
      ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
    intro s f g hle hnn
    have hgnn : ∀ i ∈ s, 0 ≤ g i := fun i hi => le_trans (hnn i hi) (hle i hi)
    apply Finset.prod_le_prod₀
    all_goals assumption
  refine hmono _ _ _ ?_ ?_
  · intro p hp
    have hpr := hS p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    have ha0 : 0 ≤ ∑' τ : AdmLocalSub p E, (p : ℝ) ^ (-sStar p τ.1) :=
      tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg p) _
    have hab := aSum_le_bSum sStar E p hpr
    have hfrac0 : 0 ≤ (p : ℝ) / ((p : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
    have hfrac : (p : ℝ) / ((p : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) - 1)]
      linarith
    nlinarith
  · intro p hp
    have hpr := hS p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    have ha0 : 0 ≤ ∑' τ : AdmLocalSub p E, (p : ℝ) ^ (-sStar p τ.1) :=
      tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg p) _
    have hfrac0 : 0 ≤ (p : ℝ) / ((p : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
    first
      | positivity
      | nlinarith

theorem step2_euler_products_bounded :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ), 2 ≤ X → ∀ (E : ℕ), 1 ≤ E →
      (∀ sStar : ℕ → LocalType → ℝ, (sStar = s2Star ∨ sStar = s3Star) →
        (∀ p : ℕ, p.Prime →
          (∑' τ : {τ : LocalType // IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E},
            (p : ℝ) ^ (-sStar p τ.1)) ≤
          (∑' τ : {τ : LocalType // IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E},
            (p : ℝ) ^ (-sStar p τ.1 + ((τ.1.e : ℝ) + (τ.1.a : ℝ)) / 48))) ∧
        (∏ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime,
          (1 + 21 *
            (∑' τ : {τ : LocalType // IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E},
              (p : ℝ) ^ (-sStar p τ.1 + ((τ.1.e : ℝ) + (τ.1.a : ℝ)) / 48)))) ≤ C ∧
        (∏ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime,
          (1 + 21 * ((p : ℝ) / ((p : ℝ) - 1)) *
            (∑' τ : {τ : LocalType // IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E},
              (p : ℝ) ^ (-sStar p τ.1)))) ≤ C ^ 2) ∧
      (∏ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime,
        (1 + (∑' τ0 : {t : ℕ × ℕ × ℕ × ℕ × ℕ //
            1 ≤ t.1 ∧ t.1 ≤ E ∧ t.2.1 ≤ t.1 ∧
            t.2.2.1 ≤ t.1 ∧ t.2.2.2.1 ≤ t.1 ∧ t.2.2.2.2 ≤ t.1 ∧
            min (3 * t.2.1) (t.2.2.1 + t.2.2.2.1 + t.2.2.2.2) ≤ t.1 ∧
            (min (3 * t.2.1) (t.2.2.1 + t.2.2.2.1 + t.2.2.2.2) < t.1 →
              3 * t.2.1 = t.2.2.1 + t.2.2.2.1 + t.2.2.2.2) ∧
            (2 < p → (t.1, t.2.1, t.2.2.1 + t.2.2.2.1 + t.2.2.2.2) ≠ (1, 0, 0))},
          (p : ℝ) ^ (2 * (if 7 ≤ p ∧ τ0.1.1 = 3 ∧ τ0.1.2.1 = 1 ∧
              1 ≤ min τ0.1.2.2.1 (min τ0.1.2.2.2.1 τ0.1.2.2.2.2) then (1 : ℝ) else 0) -
            (7 / 8 : ℝ) * ((τ0.1.1 : ℝ) + (τ0.1.2.1 : ℝ)))))) ≤ C := by
  obtain ⟨Ms2, Ml2, hMs2, hMl2, hb2⟩ := exists_bSum2_bounds
  obtain ⟨Ms3, Ml3, hMs3, hMl3, hb3⟩ := exists_bSum3_bounds
  obtain ⟨Ms0, Ml0, hMs0, hMl0, hb0⟩ := exists_redSum_bounds
  obtain ⟨C2, hC2_pos, hC2⟩ := euler_prod_le_const (β := 7 / 6) (M_small := 21 * Ms2)
    (M_large := 21 * Ml2) (by norm_num) (by positivity) (by positivity)
  obtain ⟨C3, hC3_pos, hC3⟩ := euler_prod_le_const (β := 7 / 6) (M_small := 21 * Ms3)
    (M_large := 21 * Ml3) (by norm_num) (by positivity) (by positivity)
  obtain ⟨C0, hC0_pos, hC0⟩ := euler_prod_le_const (β := 3 / 2) (M_small := Ms0)
    (M_large := Ml0) (by norm_num) hMs0 hMl0
  refine ⟨max C2 (max C3 C0), lt_of_lt_of_le hC2_pos (le_max_left _ _), fun X _ E _ => ?_⟩
  set P : Finset ℕ := (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  refine ⟨fun sStar hs => ?_, ?_⟩
  · have hb_le :
        (∏ p ∈ P,
          (1 + 21 *
            (∑' τ : AdmLocalSub p E,
              (p : ℝ) ^ (-sStar p τ.1 + ((τ.1.e : ℝ) + (τ.1.a : ℝ)) / 48)))) ≤
        max C2 (max C3 C0) := by
      rcases hs with rfl | rfl
      · refine (hC2 P _ ?_ ?_ ?_).trans (le_max_left _ _)
        · intro p _
          exact mul_nonneg (by norm_num)
            (tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
        · intro p hp _
          exact mul_le_mul_of_nonneg_left (hb2 E p (hP p hp)).1 (by norm_num)
        · intro p hp hp7
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left ((hb2 E p (hP p hp)).2 hp7) (by norm_num)
      · refine (hC3 P _ ?_ ?_ ?_).trans ((le_max_left _ _).trans (le_max_right _ _))
        · intro p _
          exact mul_nonneg (by norm_num)
            (tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
        · intro p hp _
          exact mul_le_mul_of_nonneg_left (hb3 E p (hP p hp)).1 (by norm_num)
        · intro p hp hp7
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left ((hb3 E p (hP p hp)).2 hp7) (by norm_num)
    have hb_nn :
        0 ≤ ∏ p ∈ P,
          (1 + 21 *
            (∑' τ : AdmLocalSub p E,
              (p : ℝ) ^ (-sStar p τ.1 + ((τ.1.e : ℝ) + (τ.1.a : ℝ)) / 48))) :=
      Finset.prod_nonneg fun p _ => by
        have : 0 ≤ ∑' τ : AdmLocalSub p E,
            (p : ℝ) ^ (-sStar p τ.1 + ((τ.1.e : ℝ) + (τ.1.a : ℝ)) / 48) :=
          tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg p) _
        linarith
    exact ⟨fun p hp => aSum_le_bSum sStar E p hp, hb_le,
      (aProd_le_bProd_sq sStar E P hP).trans (pow_le_pow_left₀ hb_nn hb_le 2)⟩
  · refine (hC0 P _ ?_ ?_ ?_).trans ((le_max_right _ _).trans (le_max_right _ _))
    · intro p _
      exact tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg p) _
    · intro p hp hp7
      exact (hb0 E p (hP p hp)).1 hp7
    · intro p hp hp7
      exact (hb0 E p (hP p hp)).2 hp7

end Cl3SecondMoment
end
