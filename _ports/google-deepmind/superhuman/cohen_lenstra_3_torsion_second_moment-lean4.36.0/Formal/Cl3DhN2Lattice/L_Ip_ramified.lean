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
import Formal.Cl3DhN2Lattice.D_Dp
import Formal.Cl3DhN2Lattice.D_padic_meas
import Formal.Cl3DhN2Lattice.D_local_quad
import Formal.Cl3DhN2Lattice.D_local_U
import Formal.Cl3DhN2Lattice.D_local_Ip
import Formal.Cl3DhN2Lattice.L_padic_linear_measure
import Formal.Cl3DhN2Lattice.L_local_order_membership
import Formal.Cl3DhN2Lattice.L_norm_fiber_general
import Formal.Cl3DhN2Lattice.L_norm_fiber_c_index
import Formal.Cl3DhN2Lattice.L_norm_fiber_c
import Formal.Cl3DhN2Lattice.L_sigma_fiber_bij
import Formal.Cl3DhN2Lattice.L_sigma_integral_red
import Formal.Cl3DhN2Lattice.D_syzygy

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private def ramPadicShell (p : ℕ) [Fact p.Prime] (m : ℕ) : Set (PadicInt p) :=
  {x : PadicInt p | ∃ u : (PadicInt p)ˣ, x = (p : PadicInt p) ^ m * (u : PadicInt p)}

private lemma padicInt2_norm_two : ‖(2 : PadicInt 2)‖ = (2 : ℝ)⁻¹ := by
  simpa using (PadicInt.norm_p (p := 2))

private lemma ram_setLIntegral_union {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) {s t : Set α} (hst : Disjoint s t)
    (ht : MeasurableSet t) (f : α → ENNReal) :
    MeasureTheory.lintegral (μ.restrict (s ∪ t)) f =
      MeasureTheory.lintegral (μ.restrict s) f + MeasureTheory.lintegral (μ.restrict t) f := by
  rw [MeasureTheory.Measure.restrict_union hst ht, MeasureTheory.lintegral_add_measure]

private lemma ram_setLIntegral_biUnion_finset {α ι : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (I : Finset ι) {s : ι → Set α}
    (hdisj : Set.PairwiseDisjoint (I : Set ι) s)
    (hmeas : ∀ i ∈ I, MeasurableSet (s i)) (f : α → ENNReal) :
    MeasureTheory.lintegral (μ.restrict (⋃ i ∈ I, s i)) f =
      ∑ i ∈ I, MeasureTheory.lintegral (μ.restrict (s i)) f := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have hiu : (⋃ i ∈ insert a I, s i) = s a ∪ ⋃ i ∈ I, s i := by
      ext x; simp
    have hdisj' : Disjoint (s a) (⋃ i ∈ I, s i) := by
      rw [Set.disjoint_left]
      intro x hxa hxI
      simp only [Set.mem_iUnion] at hxI
      rcases hxI with ⟨i, hi, hxi⟩
      exact Set.disjoint_left.mp
        (hdisj (Finset.mem_insert_self a I) (Finset.mem_insert_of_mem hi)
          (fun h => ha (h ▸ hi)))
        hxa hxi
    have hmeas_rest : MeasurableSet (⋃ i ∈ I, s i) :=
      MeasurableSet.biUnion I.countable_toSet (fun i hi => hmeas i (Finset.mem_insert_of_mem hi))
    rw [hiu, ram_setLIntegral_union μ hdisj' hmeas_rest, Finset.sum_insert ha,
      ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a I)))
        (fun i hi => hmeas i (Finset.mem_insert_of_mem hi))]

private lemma ramPadicInt_norm_unit {p : ℕ} [Fact p.Prime] (u : (PadicInt p)ˣ) :
    ‖(u : PadicInt p)‖ = 1 := by
  have h1 : ‖u.val‖ ≤ 1 := PadicInt.norm_le_one _
  have h2 : ‖u.inv‖ ≤ 1 := PadicInt.norm_le_one _
  have hmul : ‖u.val‖ * ‖u.inv‖ = 1 := by
    rw [← norm_mul, u.val_inv, norm_one]
  have hpos : 0 ≤ ‖u.val‖ := norm_nonneg _
  nlinarith

private lemma ramPadicInt_norm_add_eq_max {p : ℕ} [Fact p.Prime] {x y : PadicInt p}
    (h : ‖x‖ ≠ ‖y‖) : ‖x + y‖ = max ‖x‖ ‖y‖ := by
  have hle : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := PadicInt.nonarchimedean x y
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [max_eq_right hlt.le] at hle ⊢
    have hback : ‖y‖ ≤ max ‖x + y‖ ‖-x‖ := by
      simpa [add_assoc, add_comm, add_left_comm] using
        (PadicInt.nonarchimedean (x + y) (-x))
    rw [norm_neg] at hback
    rcases le_max_iff.mp hback with h1 | h2
    · exact le_antisymm hle h1
    · exact absurd h2 (not_le_of_gt hlt)
  · rw [max_eq_left hgt.le] at hle ⊢
    have hback : ‖x‖ ≤ max ‖x + y‖ ‖-y‖ := by
      simpa [add_assoc] using (PadicInt.nonarchimedean (x + y) (-y))
    rw [norm_neg] at hback
    rcases le_max_iff.mp hback with h1 | h2
    · exact le_antisymm hle h1
    · exact absurd h2 (not_le_of_gt hgt)

private lemma mem_ramPadicShell_iff_norm {p : ℕ} [Fact p.Prime] {m : ℕ} {x : PadicInt p} :
    x ∈ ramPadicShell p m ↔ ‖x‖ = ((p : ℝ) ^ m)⁻¹ := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  constructor
  · rintro ⟨u, rfl⟩
    rw [norm_mul, norm_pow, PadicInt.norm_p, ramPadicInt_norm_unit, mul_one, inv_pow]
  · intro hx
    have hpos : (0 : ℝ) < ((p : ℝ) ^ m)⁻¹ := by positivity
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hx
      linarith
    have hspec := PadicInt.unitCoeff_spec hx0
    have hxn : ‖x‖ = ((p : ℝ) ^ x.valuation)⁻¹ := by
      conv_lhs => rw [hspec]
      rw [norm_mul, ramPadicInt_norm_unit, one_mul, norm_pow, PadicInt.norm_p, inv_pow]
    have hpow : (p : ℝ) ^ x.valuation = (p : ℝ) ^ m := inv_injective (hxn.symm.trans hx)
    have hval : x.valuation = m := pow_right_injective₀ (by positivity) hp1.ne' hpow
    exact ⟨PadicInt.unitCoeff hx0, by rw [mul_comm, ← hval]; exact hspec⟩

private lemma ramPadicShell_exists {p : ℕ} [Fact p.Prime] {x : PadicInt p} (hx : x ≠ 0) :
    ∃ n : ℕ, x ∈ ramPadicShell p n :=
  ⟨x.valuation, PadicInt.unitCoeff hx, by rw [mul_comm]; exact PadicInt.unitCoeff_spec hx⟩

private lemma ramPadicPow_dvd_iff_norm_le {p : ℕ} [Fact p.Prime] {r : ℕ} {x : PadicInt p} :
    (p : PadicInt p) ^ r ∣ x ↔ ‖x‖ ≤ ((p : ℝ) ^ r)⁻¹ := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  constructor
  · rintro ⟨w, rfl⟩
    rw [norm_mul, norm_pow, PadicInt.norm_p, inv_pow]
    calc ((p : ℝ) ^ r)⁻¹ * ‖w‖ ≤ ((p : ℝ) ^ r)⁻¹ * 1 := by
          gcongr
          exact PadicInt.norm_le_one w
      _ = ((p : ℝ) ^ r)⁻¹ := mul_one _
  · intro hx
    by_cases hx0 : x = 0
    · rw [hx0]; exact dvd_zero _
    · rcases ramPadicShell_exists hx0 with ⟨n, hn⟩
      rw [mem_ramPadicShell_iff_norm] at hn
      rw [hn] at hx
      have hpow : (p : ℝ) ^ r ≤ (p : ℝ) ^ n :=
        (inv_le_inv₀ (by positivity) (by positivity)).mp hx
      have hrn : r ≤ n := (pow_le_pow_iff_right₀ hp1).mp hpow
      rcases mem_ramPadicShell_iff_norm.mpr hn with ⟨u, rfl⟩
      exact dvd_mul_of_dvd_left (pow_dvd_pow (p : PadicInt p) hrn) _

private lemma ramPadic_dvd_iff_norm_le {p : ℕ} [Fact p.Prime] {x : PadicInt p} :
    (p : PadicInt p) ∣ x ↔ ‖x‖ ≤ (p : ℝ)⁻¹ := by
  simpa using (ramPadicPow_dvd_iff_norm_le (p := p) (r := 1) (x := x))

private lemma ramPadicShell_dvd_iff {p : ℕ} [Fact p.Prime] {a n : ℕ} {y x : PadicInt p}
    (hy : y ∈ ramPadicShell p a) (hx : x ∈ ramPadicShell p n) :
    y ∣ x ↔ a ≤ n := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  constructor
  · rintro ⟨z, rfl⟩
    rw [mem_ramPadicShell_iff_norm] at hy hx
    have hle : ((p : ℝ) ^ n)⁻¹ ≤ ((p : ℝ) ^ a)⁻¹ := by
      rw [← hx, norm_mul, hy]
      calc ((p : ℝ) ^ a)⁻¹ * ‖z‖ ≤ ((p : ℝ) ^ a)⁻¹ * 1 := by
            gcongr; exact PadicInt.norm_le_one z
        _ = ((p : ℝ) ^ a)⁻¹ := mul_one _
    have hpow : (p : ℝ) ^ a ≤ (p : ℝ) ^ n :=
      (inv_le_inv₀ (by positivity) (by positivity)).mp hle
    exact (pow_le_pow_iff_right₀ hp1).mp hpow
  · intro han
    rcases hy with ⟨v, rfl⟩
    rcases hx with ⟨u, rfl⟩
    refine ⟨(p : PadicInt p) ^ (n - a) * (u.val * v.inv), ?_⟩
    have hpow : (p : PadicInt p) ^ a * (p : PadicInt p) ^ (n - a) = (p : PadicInt p) ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' han]
    have hv : v.val * v.inv = 1 := v.val_inv
    calc (p : PadicInt p) ^ n * u.val
        = (p : PadicInt p) ^ a * (p : PadicInt p) ^ (n - a) * u.val * (v.val * v.inv) := by
            rw [hpow, hv, mul_one]
      _ = (p : PadicInt p) ^ a * v.val * ((p : PadicInt p) ^ (n - a) * (u.val * v.inv)) := by
            ring

private lemma ramPadicShell_div_mem {p : ℕ} [Fact p.Prime] {a n : ℕ} {x y z : PadicInt p}
    (hx : x ∈ ramPadicShell p n) (hy : y ∈ ramPadicShell p a) (hxyz : x = y * z) :
    z ∈ ramPadicShell p (n - a) := by
  have han : a ≤ n := (ramPadicShell_dvd_iff hy hx).mp ⟨z, hxyz⟩
  rw [mem_ramPadicShell_iff_norm] at hx hy ⊢
  have hmul : ((p : ℝ) ^ n)⁻¹ = ((p : ℝ) ^ a)⁻¹ * ‖z‖ := by
    rw [← hx, hxyz, norm_mul, hy]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have ha0 : ((p : ℝ) ^ a)⁻¹ ≠ 0 := by positivity
  have hpow : (p : ℝ) ^ a * (p : ℝ) ^ (n - a) = (p : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' han]
  apply mul_left_cancel₀ ha0
  rw [← hmul, ← hpow, mul_inv]

private lemma ramPadicShell_ne_zero {p : ℕ} [Fact p.Prime] {m : ℕ} {x : PadicInt p}
    (hx : x ∈ ramPadicShell p m) : x ≠ 0 := by
  rw [mem_ramPadicShell_iff_norm] at hx
  intro h0
  rw [h0, norm_zero] at hx
  have hp : (0 : ℝ) < ((p : ℝ) ^ m)⁻¹ := by
    have : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    positivity
  linarith

private lemma ramPadicShell_disjoint {p : ℕ} [Fact p.Prime] {a b : ℕ} (hab : a ≠ b) :
    Disjoint (ramPadicShell p a) (ramPadicShell p b) := by
  rw [Set.disjoint_left]
  intro x ha hb
  rw [mem_ramPadicShell_iff_norm] at ha hb
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpow : (p : ℝ) ^ a = (p : ℝ) ^ b := inv_injective (ha.symm.trans hb)
  exact hab (pow_right_injective₀ (by positivity) hp1.ne' hpow)

private lemma measurableSet_ramPadicShell (p m : ℕ) [Fact p.Prime] :
    MeasurableSet (ramPadicShell p m) := by
  have h : ramPadicShell p m = {x : PadicInt p | ‖x‖ = ((p : ℝ) ^ m)⁻¹} := by
    ext x; exact mem_ramPadicShell_iff_norm
  rw [h]
  exact (isClosed_eq continuous_norm continuous_const).measurableSet

private lemma measurableSet_ramPadicPow_dvd (p r : ℕ) [Fact p.Prime] :
    MeasurableSet {x : PadicInt p | (p : PadicInt p) ^ r ∣ x} := by
  have h : {x : PadicInt p | (p : PadicInt p) ^ r ∣ x} =
      {x : PadicInt p | ‖x‖ ≤ ((p : ℝ) ^ r)⁻¹} := by
    ext x; exact ramPadicPow_dvd_iff_norm_le
  rw [h]
  exact (isClosed_le continuous_norm continuous_const).measurableSet

private lemma padicMeas_ramPadicShell (p m : ℕ) [Fact p.Prime] :
    padicMeas p (ramPadicShell p m) = ((p : ENNReal) ^ m)⁻¹ * (1 - (p : ENNReal)⁻¹) := by
  have h := (padicMeas_linear_image p 1 le_rfl).1.2 m
  have hset : ramPadicShell p m =
      Set.range (fun u : (PadicInt p)ˣ => (p : PadicInt p) ^ m * (u : PadicInt p)) := by
    ext x; simp [ramPadicShell, eq_comm]
  rw [hset, h]

private lemma padicMeas_p_dvd (p : ℕ) [Fact p.Prime] :
    padicMeas p {x : PadicInt p | (p : PadicInt p) ∣ x} = (p : ENNReal)⁻¹ := by
  have hp : p.Prime := Fact.out
  have hunion : ramPadicShell p 0 ∪ {x : PadicInt p | (p : PadicInt p) ∣ x} = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_cases hx0 : x = 0
    · right; rw [hx0]; exact dvd_zero _
    · rcases ramPadicShell_exists hx0 with ⟨n, hn⟩
      rcases n with _ | n
      · left; exact hn
      · right
        rcases hn with ⟨u, rfl⟩
        exact dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero n)) _
  have hdisj : Disjoint (ramPadicShell p 0) {x : PadicInt p | (p : PadicInt p) ∣ x} := by
    rw [Set.disjoint_left]
    intro x h0 h1
    rw [mem_ramPadicShell_iff_norm, pow_zero, inv_one] at h0
    rw [Set.mem_ofPred_eq, ramPadic_dvd_iff_norm_le] at h1
    have hinv : ((p : ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    linarith
  have hmeas : MeasurableSet {x : PadicInt p | (p : PadicInt p) ∣ x} := by
    simpa using measurableSet_ramPadicPow_dvd p 1
  have hsum : padicMeas p (ramPadicShell p 0) +
      padicMeas p {x : PadicInt p | (p : PadicInt p) ∣ x} = 1 := by
    rw [← MeasureTheory.measure_union hdisj hmeas, hunion, MeasureTheory.measure_univ]
  rw [padicMeas_ramPadicShell p 0, pow_zero, inv_one, one_mul] at hsum
  have hple : (p : ENNReal)⁻¹ ≤ 1 := by
    rw [ENNReal.inv_le_one]
    exact_mod_cast hp.one_lt.le
  have hne : (1 - (p : ENNReal)⁻¹) ≠ ⊤ := ne_of_lt (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top)
  have hsum' : (1 - (p : ENNReal)⁻¹) + (p : ENNReal)⁻¹ = 1 := tsub_add_cancel_of_le hple
  exact (ENNReal.add_right_inj hne).mp (hsum.trans hsum'.symm)

private lemma padicMeas_four_dvd_two :
    padicMeas 2 {x : PadicInt 2 | (2 : PadicInt 2) ^ 2 ∣ x} = (4 : ENNReal)⁻¹ := by
  have hunion : ramPadicShell 2 1 ∪ {x : PadicInt 2 | (2 : PadicInt 2) ^ 2 ∣ x} =
      {x : PadicInt 2 | (2 : PadicInt 2) ∣ x} := by
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨u, rfl⟩ | h2)
      · exact ⟨u, by simp⟩
      · exact dvd_trans (dvd_pow_self _ (by decide)) h2
    · intro h1
      by_cases hx0 : x = 0
      · right; rw [hx0]; exact dvd_zero _
      · rcases ramPadicShell_exists hx0 with ⟨n, hn⟩
        rcases n with _ | _ | n
        · exfalso
          rw [mem_ramPadicShell_iff_norm] at hn
          have h1' : ‖x‖ ≤ (2 : ℝ)⁻¹ := by
            simpa using (ramPadic_dvd_iff_norm_le (p := 2) (x := x)).mp (by simpa using h1)
          norm_num at hn h1'
          linarith
        · left; exact hn
        · right
          rcases hn with ⟨u, rfl⟩
          have hpow : (2 : PadicInt 2) ^ 2 ∣ ((2 : ℕ) : PadicInt 2) ^ (n + 2) := by
            rw [Nat.cast_ofNat]
            exact pow_dvd_pow (2 : PadicInt 2) (by omega)
          exact dvd_mul_of_dvd_left hpow _
  have hdisj : Disjoint (ramPadicShell 2 1) {x : PadicInt 2 | (2 : PadicInt 2) ^ 2 ∣ x} := by
    rw [Set.disjoint_left]
    intro x h1 h2
    rw [mem_ramPadicShell_iff_norm] at h1
    have h2' : ‖x‖ ≤ ((2 : ℝ) ^ 2)⁻¹ := by
      simpa using (ramPadicPow_dvd_iff_norm_le (p := 2) (r := 2) (x := x)).mp (by simpa using h2)
    norm_num at h1 h2'
    linarith
  have hmeas2 : MeasurableSet {x : PadicInt 2 | (2 : PadicInt 2) ^ 2 ∣ x} := by
    simpa using measurableSet_ramPadicPow_dvd 2 2
  have hsum : padicMeas 2 (ramPadicShell 2 1) +
      padicMeas 2 {x : PadicInt 2 | (2 : PadicInt 2) ^ 2 ∣ x} = (2 : ENNReal)⁻¹ := by
    rw [← MeasureTheory.measure_union hdisj hmeas2, hunion]
    simpa using padicMeas_p_dvd 2
  have hs1 : padicMeas 2 (ramPadicShell 2 1) = (4 : ENNReal)⁻¹ := by
    rw [padicMeas_ramPadicShell 2 1, pow_one, Nat.cast_ofNat]
    have h1 : (1 : ENNReal) - (2 : ENNReal)⁻¹ = (2 : ENNReal)⁻¹ := by
      have : (2 : ENNReal)⁻¹ + (2 : ENNReal)⁻¹ = 1 := by
        rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
      exact ENNReal.sub_eq_of_eq_add (by norm_num) this.symm
    rw [h1, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  rw [hs1] at hsum
  have hsum' : (4 : ENNReal)⁻¹ + (4 : ENNReal)⁻¹ = (2 : ENNReal)⁻¹ := by
    have h4 : (4 : ENNReal) = 2 * 2 := by norm_num
    rw [← two_mul, h4, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  exact (ENNReal.add_right_inj (by norm_num)).mp (hsum.trans hsum'.symm)

private lemma padicInt2_unit_eq_one_add_two_mul {x : PadicInt 2}
    (hx : x ∈ ramPadicShell 2 0) : ∃ w : PadicInt 2, x = 1 + 2 * w := by
  have hunit_ne : ∀ y : PadicInt 2, IsUnit y → PadicInt.toZMod y ≠ 0 := by
    rintro y ⟨u, rfl⟩ h0
    have hmul := congrArg PadicInt.toZMod u.val_inv
    rw [map_mul, map_one, h0, zero_mul] at hmul
    exact (by decide : (0 : ZMod 2) ≠ 1) hmul
  have hx_unit : IsUnit x := by
    rcases hx with ⟨u, rfl⟩
    rw [pow_zero, one_mul]
    exact u.isUnit
  have hz : PadicInt.toZMod x ≠ 0 := hunit_ne x hx_unit
  have h1 : PadicInt.toZMod x = 1 := by
    have hdec : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    exact hdec _ hz
  have hsub : PadicInt.toZMod (x - 1) = 0 := by
    rw [map_sub, h1, map_one, sub_self]
  have hnotu : ¬ IsUnit (x - 1) := fun hu => hunit_ne (x - 1) hu hsub
  have hdvd : (2 : PadicInt 2) ∣ x - 1 := by
    by_cases h0 : x - 1 = 0
    · rw [h0]; exact dvd_zero _
    · rcases ramPadicShell_exists h0 with ⟨n, hn⟩
      rcases n with _ | n
      · exfalso
        rcases hn with ⟨u, hu⟩
        rw [pow_zero, one_mul] at hu
        exact hnotu (hu ▸ u.isUnit)
      · rcases hn with ⟨u, hu⟩
        rw [hu]
        have h2 : (2 : PadicInt 2) ∣ ((2 : ℕ) : PadicInt 2) ^ (n + 1) := by
          rw [Nat.cast_ofNat]
          exact dvd_pow_self (2 : PadicInt 2) (Nat.succ_ne_zero n)
        exact dvd_mul_of_dvd_left h2 _
  rcases hdvd with ⟨w, hw⟩
  exact ⟨w, by linear_combination hw⟩

private lemma ramified_mem_localFundDisc {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (hD : IsLocalQuadRamified p D) : D ∈ localFundDisc p := by
  unfold IsLocalQuadRamified at hD
  unfold localFundDisc
  by_cases hp2 : p = 2 <;> simp only [hp2, ↓reduceIte] at hD ⊢
  · rcases hD with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · exact hD.2

private lemma ramified_p_dvd {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (hD : IsLocalQuadRamified p D) : (p : PadicInt p) ∣ D := by
  unfold IsLocalQuadRamified at hD
  by_cases hp2 : p = 2 <;> simp only [hp2, ↓reduceIte] at hD
  · subst hp2
    rw [Nat.cast_ofNat]
    rcases hD with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨2 + 8 * m, by ring⟩
    · exact ⟨4 + 8 * m, by ring⟩
  · exact hD.1

private lemma not_exists_three_add_four_mul_of_four_dvd {D : PadicInt 2}
    (h4 : (4 : PadicInt 2) ∣ D) : ¬ ∃ m : PadicInt 2, D = 3 + 4 * m := by
  rintro ⟨m, hm⟩
  rcases h4 with ⟨q, hq⟩
  have h2 : (2 : PadicInt 2) ∣ 1 := by
    refine ⟨2 * q - 2 * m - 1, ?_⟩
    linear_combination hq - hm
  have h2' : ‖(1 : PadicInt 2)‖ ≤ (2 : ℝ)⁻¹ := by
    simpa using (ramPadic_dvd_iff_norm_le (p := 2) (x := 1)).mp (by simpa using h2)
  norm_num at h2'

private lemma ramified_traceCoeff_eq_zero {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (hD : IsLocalQuadRamified p D) : localOrderTraceCoeff p D = 0 := by
  unfold localOrderTraceCoeff
  split_ifs with hp2 h3
  · subst hp2
    unfold IsLocalQuadRamified at hD
    simp only [↓reduceIte] at hD
    exfalso
    rcases hD with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact not_exists_three_add_four_mul_of_four_dvd ⟨1 + 4 * m, by ring⟩ h3
    · exact not_exists_three_add_four_mul_of_four_dvd ⟨2 + 4 * m, by ring⟩ h3
  · rfl
  · rfl

private lemma ramified_normCoeff_two_of_eq_four_mul {D a : PadicInt 2} (h : D = 4 * a) :
    localOrderNormCoeff 2 D = a := by
  unfold localOrderNormCoeff
  have hnot : ¬ ∃ m : PadicInt 2, D = 3 + 4 * m :=
    not_exists_three_add_four_mul_of_four_dvd ⟨a, h⟩
  have h4 : ∃ k : PadicInt 2, D = 4 * k := ⟨a, h⟩
  simp only [↓reduceIte, hnot, ↓reduceDIte, h4]
  have hc := Classical.choose_spec h4
  have h4ne : (4 : PadicInt 2) ≠ 0 := by
    intro h0
    have : ‖(4 : PadicInt 2)‖ = 0 := by rw [h0, norm_zero]
    have h4eq : (4 : PadicInt 2) = (2 : PadicInt 2) ^ 2 := by norm_num
    rw [h4eq, norm_pow, padicInt2_norm_two] at this
    norm_num at this
  exact mul_left_cancel₀ h4ne (hc.symm.trans h)

private lemma localQuadNorm_one {p : ℕ} [Fact p.Prime] {D : PadicInt p} :
    localQuadNorm (1 : localQuadAlg p D) = 1 := by
  simp [localQuadNorm, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

private lemma localQuadNorm_mul {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (z w : localQuadAlg p D) :
    localQuadNorm (z * w) = localQuadNorm z * localQuadNorm w := by
  simp only [localQuadNorm, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  ring

private lemma localQuadNorm_pow {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (z : localQuadAlg p D) (n : ℕ) :
    localQuadNorm (z ^ n) = localQuadNorm z ^ n := by
  induction n with
  | zero => simp [localQuadNorm_one]
  | succ n ih => rw [pow_succ, pow_succ, localQuadNorm_mul, ih]

private lemma localQuadNorm_conj {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (z : localQuadAlg p D) :
    localQuadNorm (localQuadConj z) = localQuadNorm z := by
  simp only [localQuadNorm, localQuadConj]
  ring

private lemma localQuadNorm_algebraMap {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (c : Padic p) :
    localQuadNorm (algebraMap (Padic p) (localQuadAlg p D) c) = c ^ 2 := by
  simp [localQuadNorm]

private lemma localQuadAlg_unitOfNormNeZero {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    {z : localQuadAlg p D} (hz : localQuadNorm z ≠ 0) :
    ∃ u : (localQuadAlg p D)ˣ, (u : localQuadAlg p D) = z := by
  let inv : localQuadAlg p D := ⟨z.re / localQuadNorm z, -z.im / localQuadNorm z⟩
  have hmul : z * inv = 1 := by
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [inv, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]
      have hN : localQuadNorm z = z.re ^ 2 + (D : Padic p) * z.im ^ 2 := rfl
      field_simp [hz]
      rw [hN]
    · simp only [inv, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]
      field_simp [hz]
      ring
  exact ⟨⟨z, inv, hmul, by rw [mul_comm, hmul]⟩, rfl⟩

private lemma localOrderToAlg_smul {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (c : PadicInt p) (α : localMaxOrder p D) :
    localOrderToAlg p D (c • α) =
      algebraMap (Padic p) (localQuadAlg p D) (c : Padic p) * localOrderToAlg p D α := by
  unfold localOrderToAlg
  rw [QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul, smul_eq_mul,
    PadicInt.coe_mul, PadicInt.coe_mul, map_mul, map_mul]
  ring

private lemma localOrderToAlg_conj_ramified {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (hD : IsLocalQuadRamified p D) (α : localMaxOrder p D) :
    localOrderToAlg p D (localOrderConj p D α) = localQuadConj (localOrderToAlg p D α) := by
  have hτ : localOrderTraceCoeff p D = 0 := ramified_traceCoeff_eq_zero hD
  have hωre : (localOmega p D).re = 0 := by
    unfold localOmega
    split_ifs with hp2 h3
    · subst hp2
      unfold IsLocalQuadRamified at hD
      simp only [↓reduceIte] at hD
      exfalso
      rcases hD with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact not_exists_three_add_four_mul_of_four_dvd ⟨1 + 4 * m, by ring⟩ h3
      · exact not_exists_three_add_four_mul_of_four_dvd ⟨2 + 4 * m, by ring⟩ h3
    · rfl
    · rfl
  refine QuadraticAlgebra.ext ?_ ?_
  · simp [localOrderToAlg, localOrderConj, localQuadConj, hτ, hωre]
  · simp [localOrderToAlg, localOrderConj, localQuadConj, hτ, hωre]

private lemma localY0_mem_ramPadicShell (p k : ℕ) [Fact p.Prime] :
    localY0 p k ∈ ramPadicShell p k := by
  unfold localY0
  split_ifs with hp2
  · subst hp2
    exact ⟨1, by simp⟩
  · have hp : p.Prime := Fact.out
    have hnot2 : ¬ ((p : PadicInt p) ∣ 2) := by
      intro hdvd
      rcases hp.odd_of_ne_two hp2 with ⟨q, hq⟩
      have h1 : (p : PadicInt p) ∣ 1 := by
        have hcast : (p : PadicInt p) = 2 * (q : PadicInt p) + 1 := by
          exact_mod_cast hq
        have hsub : (1 : PadicInt p) = (p : PadicInt p) - 2 * (q : PadicInt p) := by
          linear_combination -hcast
        rw [hsub]
        exact dvd_sub dvd_rfl (dvd_mul_of_dvd_left hdvd _)
      rw [ramPadic_dvd_iff_norm_le, norm_one] at h1
      have hinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
      linarith
    have h2ne : (2 : PadicInt p) ≠ 0 := fun h0 => hnot2 (by rw [h0]; exact dvd_zero _)
    have h2u : IsUnit (2 : PadicInt p) := by
      rcases ramPadicShell_exists h2ne with ⟨n, hn⟩
      rcases n with _ | n
      · rcases hn with ⟨u, hu⟩
        rw [pow_zero, one_mul] at hu
        exact hu ▸ u.isUnit
      · exfalso
        rcases hn with ⟨u, hu⟩
        exact hnot2 (hu ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero n)) _)
    rcases h2u with ⟨u, hu⟩
    refine ⟨u⁻¹, ?_⟩
    rw [mul_comm, ← hu, Ring.inverse_unit]

private lemma localGamma_norm_ne_zero {p : ℕ} [Fact p.Prime] {k : ℕ} {D : PadicInt p}
    (hD : IsLocalQuadRamified p D) (x₀ : PadicInt p) :
    localOrderNorm p D (localGamma p k D x₀) ≠ 0 := by
  have hfund := ramified_mem_localFundDisc hD
  have hnorm_eq := (localOrder_mem_iff p D hfund).1.2.2.2.2.2.1 x₀ (localY0 p k)
  have hram := (ramified_norm_index_two p D hD).1
  have hy0 : localY0 p k ≠ 0 := ramPadicShell_ne_zero (localY0_mem_ramPadicShell p k)
  have hne : ((x₀ : Padic p), (localY0 p k : Padic p)) ≠ (0, 0) := by
    intro h
    have hy : (localY0 p k : Padic p) = 0 := congrArg Prod.snd h
    exact hy0 (PadicInt.coe_eq_zero.mp hy)
  have hq : localQuadNorm (localOrderToAlg p D (localGamma p k D x₀)) ≠ 0 := by
    unfold localGamma localOrderToAlg
    rw [hram.1]
    exact hram.2.1 _ _ hne
  intro h0
  apply hq
  have : localOrderNorm p D (localGamma p k D x₀) =
      x₀ ^ 2 + localOrderTraceCoeff p D * x₀ * localY0 p k +
        localOrderNormCoeff p D * localY0 p k ^ 2 := rfl
  rw [localGamma, hnorm_eq, ← this, h0, PadicInt.coe_zero]

private def ramNormSet (p : ℕ) [Fact p.Prime] (D : PadicInt p) : Set (PadicInt p) :=
  {x : PadicInt p | ∃ ξ : (localQuadAlg p D)ˣ,
    localQuadNorm (ξ : localQuadAlg p D) = (x : Padic p)}

private lemma measurableSet_ramNormSet {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (hD : IsLocalQuadRamified p D) : MeasurableSet (ramNormSet p D) := by
  have hfund := ramified_mem_localFundDisc hD
  have hnorm_eq := (localOrder_mem_iff p D hfund).1.2.2.2.2.2.1
  have hord := (ramified_norm_index_two p D hD).1.2.2
  let f : (Fin 2 → PadicInt p) → PadicInt p := fun v =>
    v 0 ^ 2 + localOrderTraceCoeff p D * v 0 * v 1 + localOrderNormCoeff p D * v 1 ^ 2
  have heq : ramNormSet p D = {x : PadicInt p | x ≠ 0} ∩ Set.range f := by
    ext x
    simp only [ramNormSet, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨ξ, hξ⟩
      have hx0 : x ≠ 0 := by
        intro h0
        rw [h0, PadicInt.coe_zero] at hξ
        have h1 : localQuadNorm (ξ.val * ξ.inv) = 1 := by
          rw [ξ.val_inv, localQuadNorm_one]
        rw [localQuadNorm_mul, hξ, zero_mul] at h1
        exact zero_ne_one h1
      have hle : ‖localQuadNorm ξ.val‖ ≤ 1 := by
        rw [hξ]
        exact PadicInt.norm_le_one x
      have hmem : ξ.val ∈ localMaxOrderSet p D := by
        rw [hord]; exact hle
      rcases hmem with ⟨α, hα⟩
      refine ⟨hx0, ![α.re, α.im], ?_⟩
      apply Subtype.ext
      rw [← hξ, ← hα]
      symm
      exact hnorm_eq α.re α.im
    · rintro ⟨hx0, v, rfl⟩
      have hq : localQuadNorm (localOrderToAlg p D ⟨v 0, v 1⟩) = (f v : Padic p) :=
        hnorm_eq (v 0) (v 1)
      have hne : localQuadNorm (localOrderToAlg p D ⟨v 0, v 1⟩) ≠ 0 := by
        rw [hq]
        exact mt PadicInt.coe_eq_zero.mp hx0
      rcases localQuadAlg_unitOfNormNeZero hne with ⟨u, hu⟩
      exact ⟨u, hu ▸ hq⟩
  rw [heq]
  have hcont : Continuous f := by
    unfold f
    fun_prop
  exact isOpen_ne.measurableSet.inter (isCompact_range hcont).isClosed.measurableSet

private lemma ramNormSet_mul_gamma_iff {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (hD : IsLocalQuadRamified p D) {γ : localMaxOrder p D} {y z : PadicInt p}
    (hN : localOrderNorm p D γ = y * z) (hN0 : localOrderNorm p D γ ≠ 0) :
    y ^ 2 * z ∈ ramNormSet p D ↔ y ∈ ramNormSet p D := by
  have hfund := ramified_mem_localFundDisc hD
  have hGnorm : localQuadNorm (localOrderToAlg p D γ) = (localOrderNorm p D γ : Padic p) :=
    (localOrder_mem_iff p D hfund).1.2.2.2.2.2.1 γ.re γ.im
  have hGne : localQuadNorm (localOrderToAlg p D γ) ≠ 0 := by
    rw [hGnorm]
    exact mt PadicInt.coe_eq_zero.mp hN0
  rcases localQuadAlg_unitOfNormNeZero hGne with ⟨gU, hgU⟩
  have hy2z : ((y ^ 2 * z : PadicInt p) : Padic p) =
      (y : Padic p) * localQuadNorm gU.val := by
    rw [hgU, hGnorm, hN]
    push_cast
    ring
  have hg_inv : localQuadNorm gU.val * localQuadNorm gU.inv = 1 := by
    rw [← localQuadNorm_mul, gU.val_inv, localQuadNorm_one]
  constructor
  · rintro ⟨ξ, hξ⟩
    refine ⟨ξ * gU⁻¹, ?_⟩
    rw [Units.val_mul, localQuadNorm_mul, hξ, hy2z, mul_assoc]
    change (y : Padic p) * (localQuadNorm gU.val * localQuadNorm gU.inv) = (y : Padic p)
    rw [hg_inv, mul_one]
  · rintro ⟨ξ, hξ⟩
    refine ⟨ξ * gU, ?_⟩
    rw [Units.val_mul, localQuadNorm_mul, hξ, hy2z]

private lemma normFiberMeas_ramified_fiber_eq_zero {p k : ℕ} [Fact p.Prime] {D : PadicInt p}
    (hD : IsLocalQuadRamified p D) (γ : localMaxOrder p D) (y z : PadicInt p)
    (hk : 1 ≤ k) (hbad : (p : PadicInt p) ^ 2 ∣ y ∨ (p : PadicInt p) ^ 2 ∣ z) :
    normFiberMeas p D (y ^ 2 * z) (localFiberSet p k D γ y z) = 0 := by
  have hpD : (p : PadicInt p) ∣ D := ramified_p_dvd hD
  have hempty : ∀ α : localMaxOrder p D, α ∉ localFiberSet p k D γ y z := by
    rintro α ⟨_, _, _, _, _, _, hcond⟩
    have ⟨hny, hnz⟩ := (hcond hk).1 hpD
    exact hbad.elim hny hnz
  unfold normFiberMeas
  simp [hempty]

private lemma normFiberMeas_ramified_fiber_eq_univ {p k : ℕ} [Fact p.Prime] {D : PadicInt p}
    (hD : IsLocalQuadRamified p D) {γ : localMaxOrder p D} {y z : PadicInt p}
    (hy : y ≠ 0) (hz : z ≠ 0) (hN : localOrderNorm p D γ = y * z)
    (hadm : k = 0 ∨ (¬ ((p : PadicInt p) ^ 2 ∣ y) ∧ ¬ ((p : PadicInt p) ^ 2 ∣ z))) :
    normFiberMeas p D (y ^ 2 * z) (localFiberSet p k D γ y z) =
      normFiberMeas p D (y ^ 2 * z) Set.univ := by
  have hfund := ramified_mem_localFundDisc hD
  have hpD : (p : PadicInt p) ∣ D := ramified_p_dvd hD
  have hmem := localOrder_mem_iff p D hfund
  have hinj : Function.Injective (localOrderToAlg p D) := hmem.1.1
  rcases hmem.1.2.1 with ⟨φ, hφ⟩
  have hord := (ramified_norm_index_two p D hD).1.2.2
  have hGnorm : localQuadNorm (localOrderToAlg p D γ) = ((y * z : PadicInt p) : Padic p) := by
    rw [← hN]
    exact hmem.1.2.2.2.2.2.1 γ.re γ.im
  have hyQ : (y : Padic p) ≠ 0 := mt PadicInt.coe_eq_zero.mp hy
  have hzQ : (z : Padic p) ≠ 0 := mt PadicInt.coe_eq_zero.mp hz
  have hmul_toAlg : ∀ a b : localMaxOrder p D,
      localOrderToAlg p D (a * b) = localOrderToAlg p D a * localOrderToAlg p D b := by
    intro a b; rw [← hφ, ← hφ, ← hφ, map_mul]
  have hpow_toAlg : ∀ (a : localMaxOrder p D) (n : ℕ),
      localOrderToAlg p D (a ^ n) = localOrderToAlg p D a ^ n := by
    intro a n; rw [← hφ, ← hφ, map_pow]
  have hmem_fiber : ∀ α₁ : localMaxOrder p D,
      localQuadNorm (localOrderToAlg p D α₁) = ((y ^ 2 * z : PadicInt p) : Padic p) →
      α₁ ∈ localFiberSet p k D γ y z := by
    intro α₁ hα₁
    let A₁ := localOrderToAlg p D α₁
    let G := localOrderToAlg p D γ
    let A₂ := algebraMap (Padic p) (localQuadAlg p D) (y : Padic p)⁻¹ *
      (localQuadConj A₁ * G)
    let B₁ := algebraMap (Padic p) (localQuadAlg p D) (z : Padic p)⁻¹ * (A₁ * G)
    let B₂ := algebraMap (Padic p) (localQuadAlg p D) ((y : Padic p) ^ 2)⁻¹ *
      (localQuadConj A₁ * G ^ 2)
    have hA₂ : A₂ ∈ localMaxOrderSet p D := by
      rw [hord, Set.mem_ofPred_eq]
      have hnorm : localQuadNorm A₂ = ((y * z ^ 2 : PadicInt p) : Padic p) := by
        simp only [A₂, localQuadNorm_mul, localQuadNorm_algebraMap, localQuadNorm_conj,
          A₁, G, hα₁, hGnorm]
        push_cast
        field_simp [hyQ]
      rw [hnorm]
      exact PadicInt.norm_le_one (y * z ^ 2)
    have hB₁ : B₁ ∈ localMaxOrderSet p D := by
      rw [hord, Set.mem_ofPred_eq]
      have hnorm : localQuadNorm B₁ = ((y ^ 3 : PadicInt p) : Padic p) := by
        simp only [B₁, localQuadNorm_mul, localQuadNorm_algebraMap, A₁, G, hα₁, hGnorm]
        push_cast
        field_simp [hzQ]
      rw [hnorm]
      exact PadicInt.norm_le_one (y ^ 3)
    have hB₂ : B₂ ∈ localMaxOrderSet p D := by
      rw [hord, Set.mem_ofPred_eq]
      have hnorm : localQuadNorm B₂ = ((z ^ 3 : PadicInt p) : Padic p) := by
        simp only [B₂, localQuadNorm_mul, localQuadNorm_algebraMap, localQuadNorm_conj,
          localQuadNorm_pow, A₁, G, hα₁, hGnorm]
        push_cast
        field_simp [hyQ]
      rw [hnorm]
      exact PadicInt.norm_le_one (z ^ 3)
    rcases hA₂ with ⟨α₂, hα₂⟩
    rcases hB₁ with ⟨β₁, hβ₁⟩
    rcases hB₂ with ⟨β₂, hβ₂⟩
    refine ⟨α₂, β₁, β₂, ?_, ?_, ?_, ?_⟩
    · apply hinj
      rw [localOrderToAlg_smul, hα₂, hmul_toAlg, localOrderToAlg_conj_ramified hD]
      simp only [A₂, A₁, G, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hyQ, map_one, one_mul]
    · apply hinj
      rw [localOrderToAlg_smul, hβ₁, hmul_toAlg]
      simp only [B₁, A₁, G, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hzQ, map_one, one_mul]
    · apply hinj
      rw [localOrderToAlg_smul, hβ₂, hmul_toAlg, localOrderToAlg_conj_ramified hD, hpow_toAlg]
      have hy2 : ((y ^ 2 : PadicInt p) : Padic p) = (y : Padic p) ^ 2 := by push_cast; rfl
      rw [hy2]
      simp only [B₂, A₁, G, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ (pow_ne_zero 2 hyQ), map_one, one_mul]
    · intro hk
      refine ⟨fun _ => ?_, fun hnot => absurd hpD hnot⟩
      rcases hadm with rfl | h
      · omega
      · exact h
  unfold normFiberMeas
  congr 1; funext y₁; congr 1; funext x₁
  dsimp only
  have hiff :
      (localQuadTrace (localOrderToAlg p D ⟨x₁, y₁⟩) ≠ 0 ∧
        (⟨x₁, y₁⟩ : localMaxOrder p D) ∈ localFiberSet p k D γ y z ∧
        localQuadNorm (localOrderToAlg p D ⟨x₁, y₁⟩) = ((y ^ 2 * z : PadicInt p) : Padic p)) ↔
      (localQuadTrace (localOrderToAlg p D ⟨x₁, y₁⟩) ≠ 0 ∧
        (⟨x₁, y₁⟩ : localMaxOrder p D) ∈ (Set.univ : Set (localMaxOrder p D)) ∧
        localQuadNorm (localOrderToAlg p D ⟨x₁, y₁⟩) = ((y ^ 2 * z : PadicInt p) : Padic p)) := by
    constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, trivial, h3⟩
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, hmem_fiber ⟨x₁, y₁⟩ h3, h3⟩
  by_cases hL :
      localQuadTrace (localOrderToAlg p D ⟨x₁, y₁⟩) ≠ 0 ∧
        (⟨x₁, y₁⟩ : localMaxOrder p D) ∈ localFiberSet p k D γ y z ∧
        localQuadNorm (localOrderToAlg p D ⟨x₁, y₁⟩) = ((y ^ 2 * z : PadicInt p) : Padic p)
  · rw [if_pos hL, if_pos (hiff.mp hL)]
  · rw [if_neg hL, if_neg (mt hiff.mpr hL)]

private lemma ramified_inner_lintegral {p k n : ℕ} [Fact p.Prime] {D : PadicInt p}
    (hD : IsLocalQuadRamified p D) {x₀ : PadicInt p}
    (hN : localOrderNorm p D (localGamma p k D x₀) ∈ ramPadicShell p n) :
    (let γ := localGamma p k D x₀
     let Nγ := localOrderNorm p D γ
     MeasureTheory.lintegral
       ((padicMeas p).restrict {y : PadicInt p | y ≠ 0 ∧ y ∣ Nγ})
       (fun y : PadicInt p =>
         open Classical in
         if h : ∃ z : PadicInt p, Nγ = y * z then
           let z := Classical.choose h
           ENNReal.ofReal (1 / ‖y‖) *
             normFiberMeas p D (y ^ 2 * z) (localFiberSet p k D γ y z)
         else 0)) =
      ∑ a ∈ Finset.range (n + 1),
        if k = 0 ∨ (a ≤ 1 ∧ n - a ≤ 1) then (1 - (p : ENNReal)⁻¹) else 0 := by
  classical
  dsimp only
  set γ := localGamma p k D x₀
  set Nγ := localOrderNorm p D γ
  have hN0 : Nγ ≠ 0 := ramPadicShell_ne_zero hN
  have hdom : {y : PadicInt p | y ≠ 0 ∧ y ∣ Nγ} =
      ⋃ a ∈ Finset.range (n + 1), ramPadicShell p a := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨hy0, hdvd⟩
      rcases ramPadicShell_exists hy0 with ⟨a, ha⟩
      exact ⟨a, (ramPadicShell_dvd_iff ha hN).mp hdvd, ha⟩
    · rintro ⟨a, han, ha⟩
      exact ⟨ramPadicShell_ne_zero ha, (ramPadicShell_dvd_iff ha hN).mpr han⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (n + 1)) : Set ℕ) (ramPadicShell p) := by
    intro a _ b _ hab
    exact ramPadicShell_disjoint hab
  rw [hdom, ram_setLIntegral_biUnion_finset (padicMeas p) (Finset.range (n + 1)) hdisj
    (fun a _ => measurableSet_ramPadicShell p a)]
  apply Finset.sum_congr rfl
  intro a ha_mem
  have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha_mem)
  have hshell_meas : MeasurableSet (ramPadicShell p a) := measurableSet_ramPadicShell p a
  split_ifs with hadm
  · have hcongr : ∀ y ∈ ramPadicShell p a,
        (if h : ∃ z : PadicInt p, Nγ = y * z then
          ENNReal.ofReal (1 / ‖y‖) *
            normFiberMeas p D (y ^ 2 * Classical.choose h)
              (localFiberSet p k D γ y (Classical.choose h))
         else 0) =
        (ramNormSet p D).indicator (fun _ => (p : ENNReal) ^ a * 2) y := by
      intro y hy
      have hex : ∃ z : PadicInt p, Nγ = y * z := (ramPadicShell_dvd_iff hy hN).mpr han
      rw [dif_pos hex]
      set z := Classical.choose hex
      have hz_eq : Nγ = y * z := Classical.choose_spec hex
      have hy0 : y ≠ 0 := ramPadicShell_ne_zero hy
      have hz_shell : z ∈ ramPadicShell p (n - a) := ramPadicShell_div_mem hN hy hz_eq
      have hz0 : z ≠ 0 := ramPadicShell_ne_zero hz_shell
      have hadm_dvd : k = 0 ∨ (¬ ((p : PadicInt p) ^ 2 ∣ y) ∧ ¬ ((p : PadicInt p) ^ 2 ∣ z)) := by
        rcases hadm with rfl | ⟨ha1, hna1⟩
        · exact Or.inl rfl
        · right
          have hp : p.Prime := Fact.out
          have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
          constructor
          · intro h2
            rw [ramPadicPow_dvd_iff_norm_le, mem_ramPadicShell_iff_norm.mp hy] at h2
            have : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ a :=
              (inv_le_inv₀ (by positivity) (by positivity)).mp h2
            have : 2 ≤ a := (pow_le_pow_iff_right₀ hp1).mp this
            omega
          · intro h2
            rw [ramPadicPow_dvd_iff_norm_le, mem_ramPadicShell_iff_norm.mp hz_shell] at h2
            have : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (n - a) :=
              (inv_le_inv₀ (by positivity) (by positivity)).mp h2
            have : 2 ≤ n - a := (pow_le_pow_iff_right₀ hp1).mp this
            omega
      have hnf_eq := normFiberMeas_ramified_fiber_eq_univ hD hy0 hz0 hz_eq hadm_dvd
      have hy_norm : ENNReal.ofReal (1 / ‖y‖) = (p : ENNReal) ^ a := by
        rw [mem_ramPadicShell_iff_norm.mp hy, one_div, inv_inv,
          ENNReal.ofReal_pow (Nat.cast_nonneg p), ENNReal.ofReal_natCast]
      have hM0 : y ^ 2 * z ≠ 0 := mul_ne_zero (pow_ne_zero 2 hy0) hz0
      have hnf := (normFiberMeas_ramified p D hD).2.2 (y ^ 2 * z) hM0
      refine (congr (congrArg (· * ·) hy_norm) hnf_eq).trans ?_
      by_cases hyN : y ∈ ramNormSet p D
      · exact (congrArg ((p : ENNReal) ^ a * ·)
          (hnf.1 ((ramNormSet_mul_gamma_iff hD hz_eq hN0).mpr hyN))).trans
          (Set.indicator_of_mem hyN (fun _ => (p : ENNReal) ^ a * 2)).symm
      · exact ((congrArg ((p : ENNReal) ^ a * ·)
          (hnf.2 (mt (ramNormSet_mul_gamma_iff hD hz_eq hN0).mp hyN))).trans (mul_zero _)).trans
          (Set.indicator_of_notMem hyN (fun _ => (p : ENNReal) ^ a * 2)).symm
    rw [MeasureTheory.setLIntegral_congr_fun hshell_meas hcongr,
      MeasureTheory.lintegral_indicator (measurableSet_ramNormSet hD),
      MeasureTheory.setLIntegral_const,
      MeasureTheory.Measure.restrict_apply (measurableSet_ramNormSet hD),
      Set.inter_comm]
    have hmeas_eq := (normFiberMeas_ramified p D hD).2.1 a
    change (p : ENNReal) ^ a * 2 * padicMeas p (ramPadicShell p a ∩ ramNormSet p D) = _
    rw [show padicMeas p (ramPadicShell p a ∩ ramNormSet p D) =
        (2 : ENNReal)⁻¹ * ((p : ENNReal) ^ a)⁻¹ * (1 - (p : ENNReal)⁻¹) from hmeas_eq]
    have hp0 : (p : ENNReal) ^ a ≠ 0 :=
      pow_ne_zero a (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have hptop : (p : ENNReal) ^ a ≠ ⊤ :=
      ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
    calc (p : ENNReal) ^ a * 2 *
            ((2 : ENNReal)⁻¹ * ((p : ENNReal) ^ a)⁻¹ * (1 - (p : ENNReal)⁻¹))
        = ((p : ENNReal) ^ a * ((p : ENNReal) ^ a)⁻¹) * (2 * (2 : ENNReal)⁻¹) *
            (1 - (p : ENNReal)⁻¹) := by ring
      _ = 1 * 1 * (1 - (p : ENNReal)⁻¹) := by
          rw [ENNReal.mul_inv_cancel hp0 hptop,
            ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
      _ = 1 - (p : ENNReal)⁻¹ := by ring
  · have hcongr : ∀ y ∈ ramPadicShell p a,
        (if h : ∃ z : PadicInt p, Nγ = y * z then
          ENNReal.ofReal (1 / ‖y‖) *
            normFiberMeas p D (y ^ 2 * Classical.choose h)
              (localFiberSet p k D γ y (Classical.choose h))
         else 0) = 0 := by
      intro y hy
      have hex : ∃ z : PadicInt p, Nγ = y * z := (ramPadicShell_dvd_iff hy hN).mpr han
      rw [dif_pos hex]
      set z := Classical.choose hex
      have hz_eq : Nγ = y * z := Classical.choose_spec hex
      have hz_shell : z ∈ ramPadicShell p (n - a) := ramPadicShell_div_mem hN hy hz_eq
      have hk0 : k ≠ 0 := fun h => hadm (Or.inl h)
      have hnot : ¬ (a ≤ 1 ∧ n - a ≤ 1) := fun h => hadm (Or.inr h)
      have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hbad : (p : PadicInt p) ^ 2 ∣ y ∨ (p : PadicInt p) ^ 2 ∣ z := by
        by_cases ha1 : a ≤ 1
        · right
          have h2 : 2 ≤ n - a := by omega
          rcases hz_shell with ⟨u, hu⟩
          rw [hu]
          exact dvd_mul_of_dvd_left (pow_dvd_pow _ h2) _
        · left
          have h2 : 2 ≤ a := by omega
          rcases hy with ⟨u, rfl⟩
          exact dvd_mul_of_dvd_left (pow_dvd_pow _ h2) _
      exact (congrArg (ENNReal.ofReal (1 / ‖y‖) * ·)
        (normFiberMeas_ramified_fiber_eq_zero hD γ y z hk hbad)).trans (mul_zero _)
    rw [MeasureTheory.setLIntegral_congr_fun hshell_meas hcongr, MeasureTheory.lintegral_zero]

private lemma ofReal_one_sub_inv_prime (p : ℕ) [Fact p.Prime] :
    (1 : ENNReal) - (p : ENNReal)⁻¹ = ENNReal.ofReal (1 - (p : ℝ)⁻¹) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_inv_of_pos hp0, ENNReal.ofReal_natCast]

private lemma ofReal_inv_prime (p : ℕ) [Fact p.Prime] :
    (p : ENNReal)⁻¹ = ENNReal.ofReal (p : ℝ)⁻¹ := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [ENNReal.ofReal_inv_of_pos hp0, ENNReal.ofReal_natCast]

private lemma ramified_sum_kpos_ge3 {k n : ℕ} (hk : k ≠ 0) (hn : 3 ≤ n) (c : ENNReal) :
    (∑ a ∈ Finset.range (n + 1), if k = 0 ∨ (a ≤ 1 ∧ n - a ≤ 1) then c else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  rw [if_neg]
  intro h
  rcases h with rfl | ⟨h1, h2⟩
  · exact hk rfl
  · omega

theorem Ip_ramified_eq (p k : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadRamified p D) :
    localIpENN p k D =
        ENNReal.ofReal ((1 - (p : ℝ)⁻¹ ^ 2) * (Nat.totient (p ^ k) : ℝ) / (p : ℝ) ^ k) ∧
      localIp p k D = (1 - (p : ℝ)⁻¹ ^ 2) * (Nat.totient (p ^ k) : ℝ) / (p : ℝ) ^ k := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hinv_le : (p : ℝ)⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ hp1).le
  have h1sub_nonneg : 0 ≤ 1 - (p : ℝ)⁻¹ := by linarith
  have h1sub_sq_nonneg : 0 ≤ 1 - (p : ℝ)⁻¹ ^ 2 := by nlinarith [inv_nonneg.mpr hp_pos.le]
  have hR_nonneg :
      0 ≤ (1 - (p : ℝ)⁻¹ ^ 2) * (Nat.totient (p ^ k) : ℝ) / (p : ℝ) ^ k := by
    positivity
  suffices hENN : localIpENN p k D =
      ENNReal.ofReal ((1 - (p : ℝ)⁻¹ ^ 2) * (Nat.totient (p ^ k) : ℝ) / (p : ℝ) ^ k) by
    exact ⟨hENN, by rw [localIp, hENN, ENNReal.toReal_ofReal hR_nonneg]⟩
  have hτ : localOrderTraceCoeff p D = 0 := ramified_traceCoeff_eq_zero hD
  have hnorm_formula : ∀ x₀ : PadicInt p,
      localOrderNorm p D (localGamma p k D x₀) =
        x₀ ^ 2 + localOrderNormCoeff p D * localY0 p k ^ 2 := by
    intro x₀
    simp [localOrderNorm, localGamma, hτ]
  set t : PadicInt p := localOrderNormCoeff p D * localY0 p k ^ 2
  set c : ENNReal := 1 - (p : ENNReal)⁻¹
  let F : PadicInt p → ENNReal := fun x₀ =>
    open Classical in
    let γ := localGamma p k D x₀
    let Nγ := localOrderNorm p D γ
    MeasureTheory.lintegral
      ((padicMeas p).restrict {y : PadicInt p | y ≠ 0 ∧ y ∣ Nγ})
      (fun y : PadicInt p =>
        if h : ∃ z : PadicInt p, Nγ = y * z then
          let z := Classical.choose h
          ENNReal.ofReal (1 / ‖y‖) *
            normFiberMeas p D (y ^ 2 * z) (localFiberSet p k D γ y z)
        else 0)
  have hIp_eq : localIpENN p k D = MeasureTheory.lintegral (padicMeas p) F := by
    have huniv : {x₀ : PadicInt p | localOrderNorm p D (localGamma p k D x₀) ≠ 0} = Set.univ := by
      ext x₀
      simp [localGamma_norm_ne_zero hD x₀]
    unfold localIpENN
    rw [huniv, MeasureTheory.Measure.restrict_univ]
  refine hIp_eq.trans ?_
  have hF_eval : ∀ (x₀ : PadicInt p) (n : ℕ),
      x₀ ^ 2 + t ∈ ramPadicShell p n →
      F x₀ = ∑ a ∈ Finset.range (n + 1),
        if k = 0 ∨ (a ≤ 1 ∧ n - a ≤ 1) then c else 0 := by
    intro x₀ n hx
    rw [← hnorm_formula x₀] at hx
    exact ramified_inner_lintegral hD hx
  have hpart1 : ramPadicShell p 0 ∪ {x₀ : PadicInt p | (p : PadicInt p) ∣ x₀} = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_cases hx0 : x = 0
    · right; rw [hx0]; exact dvd_zero _
    · rcases ramPadicShell_exists hx0 with ⟨n, hn⟩
      rcases n with _ | n
      · left; exact hn
      · right; rcases hn with ⟨u, rfl⟩
        exact dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero n)) _
  have hdisj1 : Disjoint (ramPadicShell p 0) {x₀ : PadicInt p | (p : PadicInt p) ∣ x₀} := by
    rw [Set.disjoint_left]
    intro x h0 h1
    rw [mem_ramPadicShell_iff_norm, pow_zero, inv_one] at h0
    rw [Set.mem_ofPred_eq, ramPadic_dvd_iff_norm_le] at h1
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    linarith
  have hmeas_pdvd : MeasurableSet {x₀ : PadicInt p | (p : PadicInt p) ∣ x₀} := by
    simpa using measurableSet_ramPadicPow_dvd p 1
  have hpart2 : (ramPadicShell p 0 ∪ ramPadicShell p 1) ∪
      {x₀ : PadicInt p | (p : PadicInt p) ^ 2 ∣ x₀} = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_cases hx0 : x = 0
    · right; rw [hx0]; exact dvd_zero _
    · rcases ramPadicShell_exists hx0 with ⟨n, hn⟩
      rcases n with _ | _ | n
      · left; left; exact hn
      · left; right; exact hn
      · right; rcases hn with ⟨u, rfl⟩
        exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have hdisj01 : Disjoint (ramPadicShell p 0) (ramPadicShell p 1) :=
    ramPadicShell_disjoint (by decide)
  have hdisj01_2 : Disjoint (ramPadicShell p 0 ∪ ramPadicShell p 1)
      {x₀ : PadicInt p | (p : PadicInt p) ^ 2 ∣ x₀} := by
    rw [Set.disjoint_left]
    intro x h01 h2
    rw [Set.mem_ofPred_eq, ramPadicPow_dvd_iff_norm_le] at h2
    rcases h01 with h0 | h1
    · rw [mem_ramPadicShell_iff_norm, pow_zero, inv_one] at h0
      have : ((p : ℝ) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
      linarith
    · rw [mem_ramPadicShell_iff_norm, pow_one] at h1
      have : ((p : ℝ) ^ 2)⁻¹ < (p : ℝ)⁻¹ := inv_strictAnti₀ hp_pos (by nlinarith)
      linarith
  have hcase_k0_norm : k = 0 → ‖t‖ = (p : ℝ)⁻¹ →
      MeasureTheory.lintegral (padicMeas p) F =
        ENNReal.ofReal ((1 - (p : ℝ)⁻¹ ^ 2) * (Nat.totient (p ^ k) : ℝ) / (p : ℝ) ^ k) := by
    intro hk0 ht
    subst hk0
    have hsplit : MeasureTheory.lintegral (padicMeas p) F =
        MeasureTheory.lintegral ((padicMeas p).restrict (ramPadicShell p 0)) F +
        MeasureTheory.lintegral
          ((padicMeas p).restrict {x₀ : PadicInt p | (p : PadicInt p) ∣ x₀}) F := by
      rw [← ram_setLIntegral_union (padicMeas p) hdisj1 hmeas_pdvd, hpart1,
        MeasureTheory.Measure.restrict_univ]
    rw [hsplit]
    have h0 : ∀ x₀ ∈ ramPadicShell p 0, F x₀ = c := by
      intro x₀ hx₀
      have hn : x₀ ^ 2 + t ∈ ramPadicShell p 0 := by
        rw [mem_ramPadicShell_iff_norm, pow_zero, inv_one] at hx₀ ⊢
        have hx2 : ‖x₀ ^ 2‖ = 1 := by rw [norm_pow, hx₀, one_pow]
        have hlt : ‖t‖ < ‖x₀ ^ 2‖ := by rw [ht, hx2]; exact inv_lt_one_of_one_lt₀ hp1
        rw [ramPadicInt_norm_add_eq_max hlt.ne', max_eq_left hlt.le, hx2]
      refine (hF_eval x₀ 0 hn).trans ?_
      simp
    have h1 : ∀ x₀ ∈ {x₀ : PadicInt p | (p : PadicInt p) ∣ x₀}, F x₀ = 2 * c := by
      intro x₀ hx₀
      have hn : x₀ ^ 2 + t ∈ ramPadicShell p 1 := by
        rw [Set.mem_ofPred_eq, ramPadic_dvd_iff_norm_le] at hx₀
        rw [mem_ramPadicShell_iff_norm, pow_one]
        have hx2 : ‖x₀ ^ 2‖ ≤ (p : ℝ)⁻¹ ^ 2 := by rw [norm_pow]; gcongr
        have hlt : ‖x₀ ^ 2‖ < ‖t‖ := by
          rw [ht]
          have : (p : ℝ)⁻¹ ^ 2 < (p : ℝ)⁻¹ := by
            rw [sq]; exact mul_lt_of_lt_one_left (by positivity) (inv_lt_one_of_one_lt₀ hp1)
          linarith
        rw [ramPadicInt_norm_add_eq_max hlt.ne, max_eq_right hlt.le, ht]
      refine (hF_eval x₀ 1 hn).trans ?_
      simp [two_mul]
    rw [MeasureTheory.setLIntegral_congr_fun (measurableSet_ramPadicShell p 0) h0,
      MeasureTheory.setLIntegral_congr_fun hmeas_pdvd h1,
      MeasureTheory.setLIntegral_const, MeasureTheory.setLIntegral_const,
      padicMeas_ramPadicShell p 0, pow_zero, inv_one, one_mul, padicMeas_p_dvd p]
    simp only [c, pow_zero, Nat.totient_one, Nat.cast_one, mul_one, div_one]
    rw [ofReal_one_sub_inv_prime p, ofReal_inv_prime p]
    have h2 : (2 : ENNReal) = ENNReal.ofReal 2 := by norm_num
    rw [h2, ← ENNReal.ofReal_mul h1sub_nonneg, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hcase_kpos_norm : k ≠ 0 → ‖t‖ ≤ ((p : ℝ) ^ 3)⁻¹ →
      MeasureTheory.lintegral (padicMeas p) F =
        ENNReal.ofReal ((1 - (p : ℝ)⁻¹ ^ 2) * (Nat.totient (p ^ k) : ℝ) / (p : ℝ) ^ k) := by
    intro hk0 ht
    have hsplit : MeasureTheory.lintegral (padicMeas p) F =
        MeasureTheory.lintegral ((padicMeas p).restrict (ramPadicShell p 0)) F +
        MeasureTheory.lintegral ((padicMeas p).restrict (ramPadicShell p 1)) F +
        MeasureTheory.lintegral
          ((padicMeas p).restrict {x₀ : PadicInt p | (p : PadicInt p) ^ 2 ∣ x₀}) F := by
      rw [← ram_setLIntegral_union (padicMeas p) hdisj01 (measurableSet_ramPadicShell p 1),
        ← ram_setLIntegral_union (padicMeas p) hdisj01_2 (measurableSet_ramPadicPow_dvd p 2),
        hpart2, MeasureTheory.Measure.restrict_univ]
    rw [hsplit]
    have h0 : ∀ x₀ ∈ ramPadicShell p 0, F x₀ = c := by
      intro x₀ hx₀
      have hn : x₀ ^ 2 + t ∈ ramPadicShell p 0 := by
        rw [mem_ramPadicShell_iff_norm, pow_zero, inv_one] at hx₀ ⊢
        have hx2 : ‖x₀ ^ 2‖ = 1 := by rw [norm_pow, hx₀, one_pow]
        have hlt : ‖t‖ < ‖x₀ ^ 2‖ := by
          rw [hx2]
          have : ((p : ℝ) ^ 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp1 (by decide))
          linarith
        rw [ramPadicInt_norm_add_eq_max hlt.ne', max_eq_left hlt.le, hx2]
      refine (hF_eval x₀ 0 hn).trans ?_
      simp
    have h1 : ∀ x₀ ∈ ramPadicShell p 1, F x₀ = c := by
      intro x₀ hx₀
      have hn : x₀ ^ 2 + t ∈ ramPadicShell p 2 := by
        rw [mem_ramPadicShell_iff_norm, pow_one] at hx₀
        rw [mem_ramPadicShell_iff_norm]
        have hx2 : ‖x₀ ^ 2‖ = ((p : ℝ) ^ 2)⁻¹ := by rw [norm_pow, hx₀, inv_pow]
        have hlt : ‖t‖ < ‖x₀ ^ 2‖ := by
          rw [hx2]
          have : ((p : ℝ) ^ 3)⁻¹ < ((p : ℝ) ^ 2)⁻¹ :=
            inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ hp1 (by decide))
          linarith
        rw [ramPadicInt_norm_add_eq_max hlt.ne', max_eq_left hlt.le, hx2]
      refine (hF_eval x₀ 2 hn).trans ?_
      simp [Finset.sum_range_succ, hk0]
    have h2 : ∀ x₀ ∈ {x₀ : PadicInt p | (p : PadicInt p) ^ 2 ∣ x₀}, F x₀ = 0 := by
      intro x₀ hx₀
      have hne0 : x₀ ^ 2 + t ≠ 0 := by
        rw [← hnorm_formula x₀]; exact localGamma_norm_ne_zero hD x₀
      rcases ramPadicShell_exists hne0 with ⟨n, hn⟩
      have hle3 : ‖x₀ ^ 2 + t‖ ≤ ((p : ℝ) ^ 3)⁻¹ := by
        rw [Set.mem_ofPred_eq, ramPadicPow_dvd_iff_norm_le] at hx₀
        have hx2 : ‖x₀ ^ 2‖ ≤ ((p : ℝ) ^ 3)⁻¹ := by
          rw [norm_pow]
          calc ‖x₀‖ ^ 2 ≤ (((p : ℝ) ^ 2)⁻¹) ^ 2 := by gcongr
            _ = ((p : ℝ) ^ 4)⁻¹ := by rw [← inv_pow, ← pow_mul, show 2 * 2 = 4 from rfl, inv_pow]
            _ ≤ ((p : ℝ) ^ 3)⁻¹ :=
              (inv_le_inv₀ (by positivity) (by positivity)).mpr
                (pow_le_pow_right₀ hp1.le (by decide))
        exact le_trans (PadicInt.nonarchimedean (x₀ ^ 2) t) (max_le hx2 ht)
      rw [mem_ramPadicShell_iff_norm.mp hn] at hle3
      have hpow : (p : ℝ) ^ 3 ≤ (p : ℝ) ^ n :=
        (inv_le_inv₀ (by positivity) (by positivity)).mp hle3
      have hn3 : 3 ≤ n := (pow_le_pow_iff_right₀ hp1).mp hpow
      refine (hF_eval x₀ n hn).trans (ramified_sum_kpos_ge3 hk0 hn3 c)
    rw [MeasureTheory.setLIntegral_congr_fun (measurableSet_ramPadicShell p 0) h0,
      MeasureTheory.setLIntegral_congr_fun (measurableSet_ramPadicShell p 1) h1,
      MeasureTheory.setLIntegral_congr_fun (measurableSet_ramPadicPow_dvd p 2) h2,
      MeasureTheory.setLIntegral_const, MeasureTheory.setLIntegral_const,
      MeasureTheory.lintegral_zero, add_zero,
      padicMeas_ramPadicShell p 0, padicMeas_ramPadicShell p 1,
      pow_zero, inv_one, one_mul, pow_one]
    simp only [c]
    rw [ofReal_one_sub_inv_prime p, ofReal_inv_prime p]
    rw [← ENNReal.ofReal_mul h1sub_nonneg,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hp_pos.le),
      ← ENNReal.ofReal_mul h1sub_nonneg,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [Nat.totient_prime_pow hp (Nat.pos_of_ne_zero hk0)]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    have hpk : (p : ℝ) ^ k = (p : ℝ) ^ (k - 1) * (p : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]
    have hpk1 : (p : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hp_ne
    rw [hpk]
    field_simp [hp_ne, hpk1]
    ring
  have hy0_norm : ‖localY0 p k‖ = ((p : ℝ) ^ k)⁻¹ :=
    mem_ramPadicShell_iff_norm.mp (localY0_mem_ramPadicShell p k)
  by_cases hp2 : p = 2
  · subst hp2
    simp only [Nat.cast_ofNat] at hpart1 hdisj1 hmeas_pdvd hpart2 hdisj01_2
    have hD2 : (∃ m : PadicInt 2, D = 4 + 16 * m) ∨ (∃ m : PadicInt 2, D = 8 + 16 * m) := by
      simpa [IsLocalQuadRamified] using hD
    rcases hD2 with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hν : localOrderNormCoeff 2 (4 + 16 * m) = 1 + 4 * m :=
        ramified_normCoeff_two_of_eq_four_mul (by ring)
      have hν_norm : ‖(1 + 4 * m : PadicInt 2)‖ = 1 := by
        have h4m : ‖(4 * m : PadicInt 2)‖ < ‖(1 : PadicInt 2)‖ := by
          have : ‖(4 : PadicInt 2)‖ = 1 / 4 := by
            rw [show (4 : PadicInt 2) = (2 : PadicInt 2) ^ 2 by norm_num, norm_pow,
              padicInt2_norm_two]
            norm_num
          rw [norm_mul, this, norm_one]
          nlinarith [PadicInt.norm_le_one m, norm_nonneg m]
        rw [ramPadicInt_norm_add_eq_max h4m.ne', max_eq_left h4m.le, norm_one]
      have h1add2_norm : ∀ w : PadicInt 2, ‖(1 + 2 * w : PadicInt 2)‖ = 1 := by
        intro w
        have h2w : ‖(2 * w : PadicInt 2)‖ < ‖(1 : PadicInt 2)‖ := by
          rw [norm_mul, padicInt2_norm_two, norm_one]
          nlinarith [PadicInt.norm_le_one w, norm_nonneg w]
        rw [ramPadicInt_norm_add_eq_max h2w.ne', max_eq_left h2w.le, norm_one]
      rcases k with _ | _ | k'
      · have ht_eq : t = 1 + 4 * m := by simp [t, hν, localY0]
        have hsplit : MeasureTheory.lintegral (padicMeas 2) F =
            MeasureTheory.lintegral ((padicMeas 2).restrict (ramPadicShell 2 0)) F +
            MeasureTheory.lintegral
              ((padicMeas 2).restrict {x₀ : PadicInt 2 | (2 : PadicInt 2) ∣ x₀}) F := by
          rw [← ram_setLIntegral_union (padicMeas 2) hdisj1 hmeas_pdvd, hpart1,
            MeasureTheory.Measure.restrict_univ]
        rw [hsplit]
        have h0 : ∀ x₀ ∈ ramPadicShell 2 0, F x₀ = 2 * c := by
          intro x₀ hx₀
          rcases padicInt2_unit_eq_one_add_two_mul hx₀ with ⟨w, rfl⟩
          have hn : (1 + 2 * w) ^ 2 + t ∈ ramPadicShell 2 1 := by
            rw [ht_eq, mem_ramPadicShell_iff_norm, pow_one, Nat.cast_ofNat]
            have hfac : (1 + 2 * w) ^ 2 + (1 + 4 * m) =
                (2 : PadicInt 2) * (1 + 2 * (w + w ^ 2 + m)) := by ring
            rw [hfac, norm_mul, padicInt2_norm_two, h1add2_norm, mul_one]
          refine (hF_eval _ 1 hn).trans ?_
          simp [two_mul]
        have h1 : ∀ x₀ ∈ {x₀ : PadicInt 2 | (2 : PadicInt 2) ∣ x₀}, F x₀ = c := by
          intro x₀ hx₀
          rcases hx₀ with ⟨w, rfl⟩
          have hn : (2 * w) ^ 2 + t ∈ ramPadicShell 2 0 := by
            rw [ht_eq, mem_ramPadicShell_iff_norm, pow_zero, inv_one]
            have hfac : (2 * w) ^ 2 + (1 + 4 * m) = 1 + 2 * (2 * (w ^ 2 + m)) := by ring
            rw [hfac, h1add2_norm]
          refine (hF_eval _ 0 hn).trans ?_
          simp
        have hmp2 : padicMeas 2 {x₀ : PadicInt 2 | (2 : PadicInt 2) ∣ x₀} =
            ((2 : ℕ) : ENNReal)⁻¹ := by
          simpa using padicMeas_p_dvd 2
        rw [MeasureTheory.setLIntegral_congr_fun (measurableSet_ramPadicShell 2 0) h0,
          MeasureTheory.setLIntegral_congr_fun hmeas_pdvd h1,
          MeasureTheory.setLIntegral_const, MeasureTheory.setLIntegral_const,
          padicMeas_ramPadicShell 2 0, pow_zero, inv_one, one_mul, hmp2]
        simp only [c, pow_zero, Nat.totient_one, Nat.cast_one, mul_one, div_one]
        rw [ofReal_one_sub_inv_prime 2, ofReal_inv_prime 2]
        simp only [Nat.cast_ofNat]
        have h2 : (2 : ENNReal) = ENNReal.ofReal 2 := by norm_num
        rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        congr 1; norm_num
      · have ht_eq : t = 4 * (1 + 4 * m) := by simp [t, hν, localY0]; ring
        have hmeas4 : MeasurableSet {x₀ : PadicInt 2 | (2 : PadicInt 2) ^ 2 ∣ x₀} := by
          simpa using measurableSet_ramPadicPow_dvd 2 2
        have hsplit : MeasureTheory.lintegral (padicMeas 2) F =
            MeasureTheory.lintegral ((padicMeas 2).restrict (ramPadicShell 2 0)) F +
            MeasureTheory.lintegral ((padicMeas 2).restrict (ramPadicShell 2 1)) F +
            MeasureTheory.lintegral
              ((padicMeas 2).restrict {x₀ : PadicInt 2 | (2 : PadicInt 2) ^ 2 ∣ x₀}) F := by
          rw [← ram_setLIntegral_union (padicMeas 2) hdisj01 (measurableSet_ramPadicShell 2 1),
            ← ram_setLIntegral_union (padicMeas 2) hdisj01_2 hmeas4,
            hpart2, MeasureTheory.Measure.restrict_univ]
        rw [hsplit]
        have h0 : ∀ x₀ ∈ ramPadicShell 2 0, F x₀ = c := by
          intro x₀ hx₀
          have hn : x₀ ^ 2 + t ∈ ramPadicShell 2 0 := by
            rw [mem_ramPadicShell_iff_norm, pow_zero, inv_one] at hx₀ ⊢
            have hx2 : ‖x₀ ^ 2‖ = 1 := by rw [norm_pow, hx₀, one_pow]
            have htn : ‖t‖ = 1 / 4 := by
              rw [ht_eq, norm_mul, hν_norm, mul_one,
                show (4 : PadicInt 2) = (2 : PadicInt 2) ^ 2 by norm_num,
                norm_pow, padicInt2_norm_two]
              norm_num
            have hlt : ‖t‖ < ‖x₀ ^ 2‖ := by linarith
            rw [ramPadicInt_norm_add_eq_max hlt.ne', max_eq_left hlt.le, hx2]
          refine (hF_eval _ 0 hn).trans ?_
          simp
        have h1 : ∀ x₀ ∈ ramPadicShell 2 1, F x₀ = 0 := by
          intro x₀ hx₀
          rcases hx₀ with ⟨u, rfl⟩
          have hu : (u : PadicInt 2) ∈ ramPadicShell 2 0 := ⟨u, by simp⟩
          rcases padicInt2_unit_eq_one_add_two_mul hu with ⟨w, hw⟩
          have hn : (((2 : ℕ) : PadicInt 2) ^ 1 * (u : PadicInt 2)) ^ 2 + t ∈
              ramPadicShell 2 3 := by
            rw [pow_one, Nat.cast_ofNat, hw, ht_eq, mem_ramPadicShell_iff_norm, Nat.cast_ofNat]
            have hfac : (2 * (1 + 2 * w)) ^ 2 + 4 * (1 + 4 * m) =
                (2 : PadicInt 2) ^ 3 * (1 + 2 * (w + w ^ 2 + m)) := by ring
            rw [hfac, norm_mul, norm_pow, padicInt2_norm_two, h1add2_norm, mul_one, inv_pow]
          refine (hF_eval _ 3 hn).trans ?_
          simp [Finset.sum_range_succ]
        have h2 : ∀ x₀ ∈ {x₀ : PadicInt 2 | (2 : PadicInt 2) ^ 2 ∣ x₀}, F x₀ = c := by
          intro x₀ hx₀
          rcases hx₀ with ⟨w, rfl⟩
          have hn : ((2 : PadicInt 2) ^ 2 * w) ^ 2 + t ∈ ramPadicShell 2 2 := by
            rw [ht_eq, mem_ramPadicShell_iff_norm, Nat.cast_ofNat]
            have hfac : ((2 : PadicInt 2) ^ 2 * w) ^ 2 + 4 * (1 + 4 * m) =
                (2 : PadicInt 2) ^ 2 * (1 + 2 * (2 * (w ^ 2 + m))) := by ring
            rw [hfac, norm_mul, norm_pow, padicInt2_norm_two, h1add2_norm, mul_one, inv_pow]
          refine (hF_eval _ 2 hn).trans ?_
          simp [Finset.sum_range_succ]
        rw [MeasureTheory.setLIntegral_congr_fun (measurableSet_ramPadicShell 2 0) h0,
          MeasureTheory.setLIntegral_congr_fun (measurableSet_ramPadicShell 2 1) h1,
          MeasureTheory.setLIntegral_congr_fun hmeas4 h2,
          MeasureTheory.setLIntegral_const, MeasureTheory.lintegral_zero, add_zero,
          MeasureTheory.setLIntegral_const,
          padicMeas_ramPadicShell 2 0, pow_zero, inv_one, one_mul, padicMeas_four_dvd_two]
        have h4 : (4 : ENNReal)⁻¹ = ENNReal.ofReal ((4 : ℝ)⁻¹) := by
          rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
        simp only [c]
        rw [ofReal_one_sub_inv_prime 2, h4]
        simp only [Nat.cast_ofNat]
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        congr 1; norm_num
      · apply hcase_kpos_norm (by omega)
        have htn : ‖t‖ = ((2 : ℝ) ^ ((k' + 2) * 2))⁻¹ := by
          simp only [t, hν, norm_mul, norm_pow, hν_norm, one_mul, hy0_norm, Nat.cast_ofNat]
          rw [← inv_pow, ← pow_mul, inv_pow]
        rw [htn, Nat.cast_ofNat]
        exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
          (pow_le_pow_right₀ (by norm_num) (by omega))
    · have hν : localOrderNormCoeff 2 (8 + 16 * m) = 2 * (1 + 2 * m) :=
        ramified_normCoeff_two_of_eq_four_mul (by ring)
      have hν_norm : ‖localOrderNormCoeff 2 (8 + 16 * m)‖ = (2 : ℝ)⁻¹ := by
        rw [hν, norm_mul, padicInt2_norm_two]
        have h2m : ‖(2 * m : PadicInt 2)‖ < ‖(1 : PadicInt 2)‖ := by
          rw [norm_mul, padicInt2_norm_two, norm_one]
          nlinarith [PadicInt.norm_le_one m, norm_nonneg m]
        rw [ramPadicInt_norm_add_eq_max h2m.ne', max_eq_left h2m.le, norm_one, mul_one]
      have htn : ‖t‖ = ((2 : ℝ) ^ (k * 2 + 1))⁻¹ := by
        simp only [t, norm_mul, norm_pow, hν_norm, hy0_norm, Nat.cast_ofNat]
        rw [← inv_pow, ← pow_mul, inv_pow, ← mul_inv, mul_comm (2 : ℝ), ← pow_succ]
      rcases k with _ | k'
      · exact hcase_k0_norm rfl (by simpa using htn)
      · apply hcase_kpos_norm (Nat.succ_ne_zero k')
        rw [htn, Nat.cast_ofNat]
        exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
          (pow_le_pow_right₀ (by norm_num) (by omega))
  · have hDodd : (p : PadicInt p) ∣ D ∧ ¬ ((p : PadicInt p) ^ 2 ∣ D) := by
      simpa [IsLocalQuadRamified, hp2] using hD
    have hν : localOrderNormCoeff p D = D := by simp [localOrderNormCoeff, hp2]
    have hD_norm : ‖D‖ = (p : ℝ)⁻¹ := by
      have hD0 : D ≠ 0 := fun h0 => hDodd.2 (by rw [h0]; exact dvd_zero _)
      rcases ramPadicShell_exists hD0 with ⟨n, hn⟩
      rcases n with _ | _ | n
      · exfalso
        have hle := ramPadic_dvd_iff_norm_le.mp hDodd.1
        rw [mem_ramPadicShell_iff_norm.mp hn, pow_zero, inv_one] at hle
        linarith [inv_lt_one_of_one_lt₀ hp1]
      · simpa using mem_ramPadicShell_iff_norm.mp hn
      · exfalso
        rcases hn with ⟨u, rfl⟩
        exact hDodd.2 (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
    have htn : ‖t‖ = ((p : ℝ) ^ (k * 2 + 1))⁻¹ := by
      simp only [t, hν, norm_mul, norm_pow, hD_norm, hy0_norm]
      rw [← inv_pow, ← pow_mul, inv_pow, ← mul_inv, mul_comm (p : ℝ), ← pow_succ]
    rcases k with _ | k'
    · exact hcase_k0_norm rfl (by simpa using htn)
    · apply hcase_kpos_norm (Nat.succ_ne_zero k')
      rw [htn]
      exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
        (pow_le_pow_right₀ hp1.le (by omega))

end Cl3DhN2Lattice
end
