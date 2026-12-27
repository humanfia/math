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
import Formal.Cl3SecondMoment.D_m1_zero_quartic
import Formal.Cl3SecondMoment.L4_2_recovery_lat
import Formal.Cl3SecondMoment.D_arith_funcs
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

private lemma m1ZeroLattice_dvd_quadFormQ {d2 : ℕ} {lam a b : ℤ}
    (hlam : Int.ModEq (d2 : ℤ) (lam ^ 2 + lam + 1) 0)
    (hv : (![a, b] : Fin 2 → ℤ) ∈ m1ZeroLattice d2 lam) :
    (d2 : ℤ) ∣ quadFormQ a b := by
  have hlam_dvd : (d2 : ℤ) ∣ lam ^ 2 + lam + 1 := by
    simpa using Int.modEq_iff_dvd.mp hlam.symm
  have hv_dvd : (d2 : ℤ) ∣ b - lam * a := by
    have h1 : Int.ModEq (d2 : ℤ) b (lam * a) := hv
    simpa using Int.modEq_iff_dvd.mp h1.symm
  rcases hlam_dvd with ⟨t, ht⟩
  rcases hv_dvd with ⟨m, hm⟩
  have hb : b = lam * a + (d2 : ℤ) * m := by linarith
  refine ⟨t * a ^ 2 + a * m + 2 * lam * a * m + (d2 : ℤ) * m ^ 2, ?_⟩
  unfold quadFormQ
  rw [hb]
  linear_combination a ^ 2 * ht

private lemma exists_minkowski_basis_m1ZeroLattice (d2 : ℕ) (lam : ℤ) (hd2 : 1 ≤ d2) :
    ∃ a1 b1 a2 b2 : ℤ,
      (![a1, b1] : Fin 2 → ℤ) ∈ m1ZeroLattice d2 lam ∧
      (![a2, b2] : Fin 2 → ℤ) ∈ m1ZeroLattice d2 lam ∧
      (∀ v : Fin 2 → ℤ, v ∈ m1ZeroLattice d2 lam →
        ∃! sk : ℤ × ℤ, v = sk.1 • (![a1, b1] : Fin 2 → ℤ) + sk.2 • (![a2, b2] : Fin 2 → ℤ)) ∧
      a1 * b2 - a2 * b1 = (d2 : ℤ) ∧
      2 * |a1 * a2 + b1 * b2| ≤ a1 ^ 2 + b1 ^ 2 ∧
      1 ≤ a1 ^ 2 + b1 ^ 2 ∧
      a1 ^ 2 + b1 ^ 2 ≤ a2 ^ 2 + b2 ^ 2 := by
  classical
  let P : ℕ → Prop := fun n =>
    ∃ a b : ℤ, (![a, b] : Fin 2 → ℤ) ∈ m1ZeroLattice d2 lam ∧
      (a ≠ 0 ∨ b ≠ 0) ∧ a.natAbs ^ 2 + b.natAbs ^ 2 = n
  have hP_ex : ∃ n : ℕ, P n := by
    refine ⟨d2 ^ 2, 0, (d2 : ℤ), ?_, Or.inr (by omega), by simp⟩
    change Int.ModEq (d2 : ℤ) (d2 : ℤ) (lam * 0)
    exact Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
  let n0 : ℕ := Nat.find hP_ex
  rcases Nat.find_spec hP_ex with ⟨a1, b1, he1_mem, he1_ne, he1_norm⟩
  have hnat_sq : ∀ x y : ℤ, ((x.natAbs ^ 2 + y.natAbs ^ 2 : ℕ) : ℤ) = x ^ 2 + y ^ 2 := by
    intro x y
    push_cast
    simp
  have hmin : ∀ a b : ℤ, (![a, b] : Fin 2 → ℤ) ∈ m1ZeroLattice d2 lam →
      (a ≠ 0 ∨ b ≠ 0) → a1 ^ 2 + b1 ^ 2 ≤ a ^ 2 + b ^ 2 := by
    intro a b hab hne
    by_contra hlt
    push Not at hlt
    have hlt_nat : a.natAbs ^ 2 + b.natAbs ^ 2 < n0 := by
      have h1 : ((a.natAbs ^ 2 + b.natAbs ^ 2 : ℕ) : ℤ) <
          ((a1.natAbs ^ 2 + b1.natAbs ^ 2 : ℕ) : ℤ) := by
        rwa [hnat_sq, hnat_sq]
      rw [he1_norm] at h1
      exact_mod_cast h1
    exact Nat.find_min hP_ex hlt_nat ⟨a, b, hab, hne, rfl⟩
  have hq1_dvd : (d2 : ℤ) ∣ b1 - lam * a1 := by
    have h1 : Int.ModEq (d2 : ℤ) b1 (lam * a1) := he1_mem
    simpa using Int.modEq_iff_dvd.mp h1.symm
  rcases hq1_dvd with ⟨q1, hq1⟩
  have hb1 : b1 = lam * a1 + (d2 : ℤ) * q1 := by linarith
  have hpq1_ne : a1 ≠ 0 ∨ q1 ≠ 0 := by
    rcases he1_ne with ha1 | hb1_ne
    · exact Or.inl ha1
    · by_cases ha1 : a1 = 0
      · right
        intro hq0
        apply hb1_ne
        rw [hb1, ha1, hq0]
        ring
      · exact Or.inl ha1
  let g : ℕ := Nat.gcd a1.natAbs q1.natAbs
  have hg_pos : 1 ≤ g := by
    apply Nat.pos_of_ne_zero
    intro hg0
    have ha0 : a1.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp hg0).1
    have hq0 : q1.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp hg0).2
    rcases hpq1_ne with ha | hq
    · exact ha (Int.natAbs_eq_zero.mp ha0)
    · exact hq (Int.natAbs_eq_zero.mp hq0)
  have hg_eq_one : g = 1 := by
    have hga : (g : ℤ) ∣ a1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_left a1.natAbs q1.natAbs)
    have hgq : (g : ℤ) ∣ q1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right a1.natAbs q1.natAbs)
    rcases hga with ⟨a1', ha1'⟩
    rcases hgq with ⟨q1', hq1'⟩
    let b1' : ℤ := lam * a1' + (d2 : ℤ) * q1'
    have hb1' : b1 = (g : ℤ) * b1' := by
      rw [hb1, ha1', hq1']
      dsimp [b1']
      ring
    have he1'_mem : (![a1', b1'] : Fin 2 → ℤ) ∈ m1ZeroLattice d2 lam := by
      change Int.ModEq (d2 : ℤ) b1' (lam * a1')
      exact Int.modEq_iff_dvd.mpr ⟨-q1', by dsimp [b1']; ring⟩
    have he1'_ne : a1' ≠ 0 ∨ b1' ≠ 0 := by
      rcases he1_ne with ha | hb
      · left
        intro h0
        apply ha
        rw [ha1', h0, mul_zero]
      · right
        intro h0
        apply hb
        rw [hb1', h0, mul_zero]
    have hle := hmin a1' b1' he1'_mem he1'_ne
    have hsq_pos : 1 ≤ a1' ^ 2 + b1' ^ 2 := by
      rcases he1'_ne with ha | hb
      · linarith only [sq_pos_of_ne_zero ha, sq_nonneg b1']
      · linarith only [sq_nonneg a1', sq_pos_of_ne_zero hb]
    have hsq_mul : a1 ^ 2 + b1 ^ 2 = (g : ℤ) ^ 2 * (a1' ^ 2 + b1' ^ 2) := by
      rw [ha1', hb1']
      ring
    have hg_sq : (g : ℤ) ^ 2 ≤ 1 := by nlinarith only [hle, hsq_pos, hsq_mul]
    have hg_le : (g : ℤ) ≤ 1 := by nlinarith only [hg_sq]
    omega
  have hbez : (1 : ℤ) = a1 * Int.gcdA a1 q1 + q1 * Int.gcdB a1 q1 := by
    have h := Int.gcd_eq_gcd_ab a1 q1
    have hgcd_eq : Int.gcd a1 q1 = 1 := hg_eq_one
    rw [hgcd_eq] at h
    simpa using h
  let p2 : ℤ := -Int.gcdB a1 q1
  let q2 : ℤ := Int.gcdA a1 q1
  have hdet_pq : a1 * q2 - q1 * p2 = 1 := by
    dsimp [p2, q2]
    linarith
  let c2 : ℤ := p2
  let e2y : ℤ := lam * p2 + (d2 : ℤ) * q2
  let M : ℤ := a1 ^ 2 + b1 ^ 2
  have hM_ge_one : 1 ≤ M := by
    dsimp [M]
    rcases he1_ne with ha | hb
    · linarith only [sq_pos_of_ne_zero ha, sq_nonneg b1]
    · linarith only [sq_nonneg a1, sq_pos_of_ne_zero hb]
  let D : ℤ := a1 * c2 + b1 * e2y
  let r : ℤ := -⌊((2 * D + M : ℤ) : ℝ) / ((2 * M : ℤ) : ℝ)⌋
  let a2 : ℤ := c2 + r * a1
  let b2 : ℤ := e2y + r * b1
  let p2' : ℤ := p2 + r * a1
  let q2' : ℤ := q2 + r * q1
  have ha2_eq : a2 = p2' := rfl
  have hb2_eq : b2 = lam * p2' + (d2 : ℤ) * q2' := by
    dsimp [b2, e2y, p2', q2']
    rw [hb1]
    ring
  have hdet_pq' : a1 * q2' - q1 * p2' = 1 := by
    dsimp [p2', q2']
    linear_combination hdet_pq
  have he2_mem : (![a2, b2] : Fin 2 → ℤ) ∈ m1ZeroLattice d2 lam := by
    change Int.ModEq (d2 : ℤ) b2 (lam * a2)
    exact Int.modEq_iff_dvd.mpr ⟨-q2', by rw [ha2_eq, hb2_eq]; ring⟩
  have hdet : a1 * b2 - a2 * b1 = (d2 : ℤ) := by
    rw [ha2_eq, hb2_eq, hb1]
    calc a1 * (lam * p2' + (d2 : ℤ) * q2') - p2' * (lam * a1 + (d2 : ℤ) * q1)
        = (d2 : ℤ) * (a1 * q2' - q1 * p2') := by ring
      _ = (d2 : ℤ) := by rw [hdet_pq', mul_one]
  have hdot : 2 * |a1 * a2 + b1 * b2| ≤ a1 ^ 2 + b1 ^ 2 := by
    have h2M_pos : (0 : ℝ) < ((2 * M : ℤ) : ℝ) := by
      exact_mod_cast (by linarith only [hM_ge_one] : (0 : ℤ) < 2 * M)
    let xr : ℝ := ((2 * D + M : ℤ) : ℝ) / ((2 * M : ℤ) : ℝ)
    have hfl_le : (⌊xr⌋ : ℝ) * ((2 * M : ℤ) : ℝ) ≤ ((2 * D + M : ℤ) : ℝ) :=
      (le_div_iff₀ h2M_pos).mp (Int.floor_le xr)
    have hfl_lt : ((2 * D + M : ℤ) : ℝ) < ((⌊xr⌋ : ℝ) + 1) * ((2 * M : ℤ) : ℝ) :=
      (div_lt_iff₀ h2M_pos).mp (Int.lt_floor_add_one xr)
    have hr_cast : (r : ℝ) = -(⌊xr⌋ : ℝ) := by
      dsimp [r, xr]; push_cast; rfl
    have hexp : a1 * a2 + b1 * b2 = D + r * M := by
      dsimp [a2, b2, D, M]; ring
    have h2dot_r : 2 * ((a1 : ℝ) * (a2 : ℝ) + (b1 : ℝ) * (b2 : ℝ)) =
        ((2 * D + M : ℤ) : ℝ) - (⌊xr⌋ : ℝ) * ((2 * M : ℤ) : ℝ) - (M : ℝ) := by
      have hexp_r : (a1 : ℝ) * (a2 : ℝ) + (b1 : ℝ) * (b2 : ℝ) = (D : ℝ) + (r : ℝ) * (M : ℝ) := by
        exact_mod_cast hexp
      rw [hexp_r, hr_cast]
      push_cast
      ring
    have habs_r : |2 * ((a1 : ℝ) * (a2 : ℝ) + (b1 : ℝ) * (b2 : ℝ))| ≤ (M : ℝ) := by
      rw [h2dot_r, abs_le]
      push_cast at hfl_le hfl_lt ⊢
      constructor <;> linarith only [hfl_le, hfl_lt]
    have hdot_r : 2 * |(a1 : ℝ) * (a2 : ℝ) + (b1 : ℝ) * (b2 : ℝ)| ≤
        (a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs_r
      simpa [M] using habs_r
    exact_mod_cast hdot_r
  have he2_ne : a2 ≠ 0 ∨ b2 ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨ha20, hb20⟩
    rw [ha20, hb20] at hdet
    norm_num at hdet
    omega
  have hnorm_le : a1 ^ 2 + b1 ^ 2 ≤ a2 ^ 2 + b2 ^ 2 := hmin a2 b2 he2_mem he2_ne
  refine ⟨a1, b1, a2, b2, he1_mem, he2_mem, ?_, hdet, hdot, hM_ge_one, hnorm_le⟩
  intro v hv
  have hv_dvd : (d2 : ℤ) ∣ v 1 - lam * v 0 := by
    have h1 : Int.ModEq (d2 : ℤ) (v 1) (lam * v 0) := hv
    simpa using Int.modEq_iff_dvd.mp h1.symm
  rcases hv_dvd with ⟨q, hq⟩
  have hv1 : v 1 = lam * v 0 + (d2 : ℤ) * q := by linarith
  let s0 : ℤ := q2' * v 0 - p2' * q
  let k0 : ℤ := -q1 * v 0 + a1 * q
  have hrep : v = s0 • (![a1, b1] : Fin 2 → ℤ) + k0 • (![a2, b2] : Fin 2 → ℤ) := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero]
      rw [ha2_eq]
      dsimp [s0, k0]
      linear_combination -(v 0) * hdet_pq'
    · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hv1, hb1, hb2_eq]
      dsimp [s0, k0]
      linear_combination -(lam * v 0 + (d2 : ℤ) * q) * hdet_pq'
  refine ⟨(s0, k0), hrep, ?_⟩
  rintro ⟨s', k'⟩ hsk'
  have h0 : s' * a1 + k' * a2 = s0 * a1 + k0 * a2 := by
    have := congr_fun (hsk'.symm.trans hrep) 0
    simpa [Matrix.cons_val_zero] using this
  have h1 : s' * b1 + k' * b2 = s0 * b1 + k0 * b2 := by
    have := congr_fun (hsk'.symm.trans hrep) 1
    simpa [Matrix.cons_val_one, Matrix.cons_val_zero] using this
  have hd2_ne : (d2 : ℤ) ≠ 0 := by omega
  have hs_mul : (s' - s0) * (d2 : ℤ) = 0 := by
    linear_combination b2 * h0 - a2 * h1 - (s' - s0) * hdet
  have hk_mul : (k' - k0) * (d2 : ℤ) = 0 := by
    linear_combination -b1 * h0 + a1 * h1 - (k' - k0) * hdet
  have hs_eq : s' = s0 := sub_eq_zero.mp ((mul_eq_zero.mp hs_mul).resolve_right hd2_ne)
  have hk_eq : k' = k0 := sub_eq_zero.mp ((mul_eq_zero.mp hk_mul).resolve_right hd2_ne)
  exact Prod.ext hs_eq hk_eq

private lemma minkowski_basis_coord_bounds
    {d2 H0 : ℕ} {a1 b1 a2 b2 : ℤ}
    (hdet : a1 * b2 - a2 * b1 = (d2 : ℤ))
    (hdot_sq : 4 * (a1 * a2 + b1 * b2) ^ 2 ≤ (a1 ^ 2 + b1 ^ 2) ^ 2)
    (hN1_ge1 : 1 ≤ a1 ^ 2 + b1 ^ 2)
    (hnorm_le : a1 ^ 2 + b1 ^ 2 ≤ a2 ^ 2 + b2 ^ 2)
    (Z2' Z3' s k : ℤ)
    (hZ : (![Z2', Z3'] : Fin 2 → ℤ) =
      s • (![a1, b1] : Fin 2 → ℤ) + k • (![a2, b2] : Fin 2 → ℤ))
    (hZ2' : 0 < Z2') (hZ3' : 0 < Z3') (hsum : Z2' + Z3' < (H0 : ℤ))
    (hgcd_Z : Nat.gcd (Nat.gcd Z2'.natAbs Z3'.natAbs) d2 = 1) :
    |(s : ℝ)| < 2 * (H0 : ℝ) / Real.sqrt ((a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2) ∧
      |(k : ℝ)| < 2 * (H0 : ℝ) / Real.sqrt ((a2 : ℝ) ^ 2 + (b2 : ℝ) ^ 2) ∧
      Nat.gcd k.natAbs (Nat.gcd a1.natAbs b1.natAbs) = 1 := by
  have hZ2_eq : Z2' = s * a1 + k * a2 := by
    have := congr_fun hZ 0
    simpa [Matrix.cons_val_zero] using this
  have hZ3_eq : Z3' = s * b1 + k * b2 := by
    have := congr_fun hZ 1
    simpa [Matrix.cons_val_one, Matrix.cons_val_zero] using this
  have hZ_sq_lt : Z2' ^ 2 + Z3' ^ 2 < (H0 : ℤ) ^ 2 := by
    nlinarith only [hZ2', hZ3', hsum]
  have hZ_norm : Z2' ^ 2 + Z3' ^ 2 =
      s ^ 2 * (a1 ^ 2 + b1 ^ 2) + 2 * s * k * (a1 * a2 + b1 * b2) + k ^ 2 * (a2 ^ 2 + b2 ^ 2) := by
    rw [hZ2_eq, hZ3_eq]; ring
  have hN1N2_dot : 4 * (a1 * a2 + b1 * b2) ^ 2 ≤ (a1 ^ 2 + b1 ^ 2) * (a2 ^ 2 + b2 ^ 2) := by
    nlinarith only [hdot_sq, hnorm_le, hN1_ge1]
  have hs_sq_bound : 3 * s ^ 2 * (a1 ^ 2 + b1 ^ 2) ≤ 4 * (Z2' ^ 2 + Z3' ^ 2) := by
    have hid : (a2 ^ 2 + b2 ^ 2) *
        (4 * (Z2' ^ 2 + Z3' ^ 2) - 3 * s ^ 2 * (a1 ^ 2 + b1 ^ 2)) =
        (2 * k * (a2 ^ 2 + b2 ^ 2) + 2 * s * (a1 * a2 + b1 * b2)) ^ 2 +
          s ^ 2 * ((a1 ^ 2 + b1 ^ 2) * (a2 ^ 2 + b2 ^ 2) - 4 * (a1 * a2 + b1 * b2) ^ 2) := by
      rw [hZ_norm]; ring
    have hrhs : 0 ≤ (a2 ^ 2 + b2 ^ 2) *
        (4 * (Z2' ^ 2 + Z3' ^ 2) - 3 * s ^ 2 * (a1 ^ 2 + b1 ^ 2)) := by
      rw [hid]
      nlinarith only [hN1N2_dot,
        sq_nonneg (2 * k * (a2 ^ 2 + b2 ^ 2) + 2 * s * (a1 * a2 + b1 * b2)), sq_nonneg s]
    nlinarith only [hrhs, hN1_ge1, hnorm_le]
  have hk_sq_bound : 3 * k ^ 2 * (a2 ^ 2 + b2 ^ 2) ≤ 4 * (Z2' ^ 2 + Z3' ^ 2) := by
    have hid : (a1 ^ 2 + b1 ^ 2) *
        (4 * (Z2' ^ 2 + Z3' ^ 2) - 3 * k ^ 2 * (a2 ^ 2 + b2 ^ 2)) =
        (2 * s * (a1 ^ 2 + b1 ^ 2) + 2 * k * (a1 * a2 + b1 * b2)) ^ 2 +
          k ^ 2 * ((a1 ^ 2 + b1 ^ 2) * (a2 ^ 2 + b2 ^ 2) - 4 * (a1 * a2 + b1 * b2) ^ 2) := by
      rw [hZ_norm]; ring
    have hrhs : 0 ≤ (a1 ^ 2 + b1 ^ 2) *
        (4 * (Z2' ^ 2 + Z3' ^ 2) - 3 * k ^ 2 * (a2 ^ 2 + b2 ^ 2)) := by
      rw [hid]
      nlinarith only [hN1N2_dot,
        sq_nonneg (2 * s * (a1 ^ 2 + b1 ^ 2) + 2 * k * (a1 * a2 + b1 * b2)), sq_nonneg k]
    nlinarith only [hrhs, hN1_ge1]
  have hH0_pos_r : (0 : ℝ) < (H0 : ℝ) := by
    exact_mod_cast (by linarith only [hZ2', hZ3', hsum] : (0 : ℤ) < (H0 : ℤ))
  refine ⟨?_, ?_, ?_⟩
  · have hN1_pos_r : (0 : ℝ) < (a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2 := by
      exact_mod_cast (by linarith only [hN1_ge1] : (0 : ℤ) < a1 ^ 2 + b1 ^ 2)
    have hsqrt_pos : 0 < Real.sqrt ((a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2) :=
      Real.sqrt_pos.mpr hN1_pos_r
    rw [lt_div_iff₀ hsqrt_pos]
    have hs_lt_z : s ^ 2 * (a1 ^ 2 + b1 ^ 2) < 4 * (H0 : ℤ) ^ 2 := by
      nlinarith only [hs_sq_bound, hZ_sq_lt, sq_nonneg s, hN1_ge1]
    have hs_lt_r : (s : ℝ) ^ 2 * ((a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2) < 4 * (H0 : ℝ) ^ 2 := by
      exact_mod_cast hs_lt_z
    have hsq : (|(s : ℝ)| * Real.sqrt ((a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2)) ^ 2 <
        (2 * (H0 : ℝ)) ^ 2 := by
      rw [mul_pow, sq_abs, Real.sq_sqrt hN1_pos_r.le]
      linarith only [hs_lt_r]
    nlinarith only [hsq, hH0_pos_r, mul_nonneg (abs_nonneg (s : ℝ)) hsqrt_pos.le]
  · have hN2_pos_r : (0 : ℝ) < (a2 : ℝ) ^ 2 + (b2 : ℝ) ^ 2 := by
      exact_mod_cast (by linarith only [hN1_ge1, hnorm_le] : (0 : ℤ) < a2 ^ 2 + b2 ^ 2)
    have hsqrt_pos : 0 < Real.sqrt ((a2 : ℝ) ^ 2 + (b2 : ℝ) ^ 2) :=
      Real.sqrt_pos.mpr hN2_pos_r
    rw [lt_div_iff₀ hsqrt_pos]
    have hk_lt_z : k ^ 2 * (a2 ^ 2 + b2 ^ 2) < 4 * (H0 : ℤ) ^ 2 := by
      nlinarith only [hk_sq_bound, hZ_sq_lt, sq_nonneg k, hN1_ge1, hnorm_le]
    have hk_lt_r : (k : ℝ) ^ 2 * ((a2 : ℝ) ^ 2 + (b2 : ℝ) ^ 2) < 4 * (H0 : ℝ) ^ 2 := by
      exact_mod_cast hk_lt_z
    have hsq : (|(k : ℝ)| * Real.sqrt ((a2 : ℝ) ^ 2 + (b2 : ℝ) ^ 2)) ^ 2 <
        (2 * (H0 : ℝ)) ^ 2 := by
      rw [mul_pow, sq_abs, Real.sq_sqrt hN2_pos_r.le]
      linarith only [hk_lt_r]
    nlinarith only [hsq, hH0_pos_r, mul_nonneg (abs_nonneg (k : ℝ)) hsqrt_pos.le]
  · let m : ℕ := Nat.gcd k.natAbs (Nat.gcd a1.natAbs b1.natAbs)
    have hm_k : (m : ℤ) ∣ k := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hm_a1 : (m : ℤ) ∣ a1 :=
      Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    have hm_b1 : (m : ℤ) ∣ b1 :=
      Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
    have hm_Z2 : m ∣ Z2'.natAbs := by
      rw [← Int.natCast_dvd, hZ2_eq]
      exact dvd_add (dvd_mul_of_dvd_right hm_a1 s) (dvd_mul_of_dvd_left hm_k a2)
    have hm_Z3 : m ∣ Z3'.natAbs := by
      rw [← Int.natCast_dvd, hZ3_eq]
      exact dvd_add (dvd_mul_of_dvd_right hm_b1 s) (dvd_mul_of_dvd_left hm_k b2)
    have hm_d2 : m ∣ d2 := by
      have h : (m : ℤ) ∣ (d2 : ℤ) := by
        rw [← hdet]
        exact dvd_sub (dvd_mul_of_dvd_left hm_a1 b2) (dvd_mul_of_dvd_right hm_b1 a2)
      exact_mod_cast h
    have hm_one : m ∣ 1 := by
      rw [← hgcd_Z]
      exact Nat.dvd_gcd (Nat.dvd_gcd hm_Z2 hm_Z3) hm_d2
    exact Nat.dvd_one.mp hm_one

private lemma quartic_poly_coeff_and_deg (c4 c3 c2 c1 c0 : ℤ) :
    let P : Polynomial ℤ :=
      Polynomial.C c4 * Polynomial.X ^ 4 + Polynomial.C c3 * Polynomial.X ^ 3 +
        Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0
    P.coeff 4 = c4 ∧ P.coeff 3 = c3 ∧ P.coeff 2 = c2 ∧
      (c4 ≠ 0 → P.natDegree = 4 ∧ P.leadingCoeff = c4) := by
  intro P
  have hc4 : P.coeff 4 = c4 := by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    rw [if_pos trivial, if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide)]
    ring
  have hc3 : P.coeff 3 = c3 := by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    rw [if_neg (by decide), if_pos trivial, if_neg (by decide), if_neg (by decide),
      if_neg (by decide)]
    ring
  have hc2 : P.coeff 2 = c2 := by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    rw [if_neg (by decide), if_neg (by decide), if_pos trivial, if_neg (by decide),
      if_neg (by decide)]
    ring
  refine ⟨hc4, hc3, hc2, fun hne => ?_⟩
  have hle : P.natDegree ≤ 4 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]
    ring
  have hge : 4 ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero (by rwa [hc4])
  have hdeg : P.natDegree = 4 := by omega
  refine ⟨hdeg, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg, hc4]

private lemma m1ZeroQuartic_props
    {d2 h gh h1 d' H0 : ℕ} {a1 b1 a2 b2 q11 q12 q22 : ℤ}
    (hd2 : 1 ≤ d2) (hh : 1 ≤ h) (hgh : 1 ≤ gh)
    (hh1 : h1 = h / gh) (hh_eq_z : (h : ℤ) = (gh : ℤ) * (h1 : ℤ))
    (hh1_ge1 : 1 ≤ h1) (hd' : d' = h * gh * d2)
    (hd'_eq_z : (d' : ℤ) = (h : ℤ) * (gh : ℤ) * (d2 : ℤ))
    (hH0_eq_z : (H0 : ℤ) = (h : ℤ) * (gh : ℤ) ^ 2 * (d2 : ℤ) ^ 2)
    (hN1_ge1 : 1 ≤ a1 ^ 2 + b1 ^ 2)
    (hq11 : q11 = quadFormQ a1 b1 / (d2 : ℤ))
    (hq12 : q12 = quadBilinQ a1 b1 a2 b2 / (d2 : ℤ))
    (hq22 : q22 = quadFormQ a2 b2 / (d2 : ℤ))
    (hq11_mul : (d2 : ℤ) * q11 = quadFormQ a1 b1)
    (hq12_mul : (d2 : ℤ) * q12 = quadBilinQ a1 b1 a2 b2)
    (hq22_mul : (d2 : ℤ) * q22 = quadFormQ a2 b2)
    (hq11_ge1 : 1 ≤ q11)
    (k : ℤ) :
    (m1ZeroQuartic d2 h gh a1 b1 a2 b2 k).natDegree = 4 ∧
      (∀ Z2 Z3 Z4 S2 : Polynomial ℤ,
        Z2 = Polynomial.C (h : ℤ) * (Polynomial.C a1 * Polynomial.X + Polynomial.C (a2 * k)) →
        Z3 = Polynomial.C (h : ℤ) * (Polynomial.C b1 * Polynomial.X + Polynomial.C (b2 * k)) →
        Z4 = Polynomial.C ((d' : ℤ) ^ 2) - Z2 - Z3 →
        S2 = Z2 * Z3 + Z2 * Z4 + Z3 * Z4 →
        Polynomial.C ((d' : ℤ) ^ 2) * m1ZeroQuartic d2 h gh a1 b1 a2 b2 k =
          Polynomial.C (4 * (d' : ℤ) ^ 2) * Z2 * Z3 * Z4 - S2 ^ 2) ∧
      (m1ZeroQuartic d2 h gh a1 b1 a2 b2 k).leadingCoeff = -((h1 : ℤ) ^ 2) * q11 ^ 2 ∧
      (m1ZeroQuartic d2 h gh a1 b1 a2 b2 k).coeff 4 = -((h1 : ℤ) ^ 2) * q11 ^ 2 ∧
      0 < (h : ℝ) ^ 4 * ((a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2) ^ 2 / (4 * (d' : ℝ) ^ 2) ∧
      (h : ℝ) ^ 4 * ((a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2) ^ 2 / (4 * (d' : ℝ) ^ 2) ≤
        |((m1ZeroQuartic d2 h gh a1 b1 a2 b2 k).coeff 4 : ℝ)| ∧
      (m1ZeroQuartic d2 h gh a1 b1 a2 b2 k).coeff 3 =
        -4 * (h : ℤ) ^ 3 * a1 * b1 * (a1 + b1) +
          2 * (h : ℤ) ^ 3 * (d2 : ℤ) * (a1 + b1) * q11 -
          2 * (h1 : ℤ) ^ 2 * k * q11 * q12 ∧
      (m1ZeroQuartic d2 h gh a1 b1 a2 b2 k).coeff 2 =
        -((h1 : ℤ) ^ 2) * k ^ 2 * q12 ^ 2 -
          4 * (h : ℤ) ^ 3 * k *
            (a1 ^ 2 * b2 + 2 * a1 * a2 * b1 + 2 * a1 * b1 * b2 + a2 * b1 ^ 2) -
          (a1 - b1) ^ 2 * (d2 : ℤ) ^ 2 * (gh : ℤ) ^ 2 * (h : ℤ) ^ 4 +
          2 * (a1 + b1) * (d2 : ℤ) * (h : ℤ) ^ 3 * k * q12 +
          2 * (a2 + b2) * (d2 : ℤ) * (h : ℤ) ^ 3 * k * q11 -
          2 * (h1 : ℤ) ^ 2 * k ^ 2 * q11 * q22 := by
  let x : Polynomial ℤ := Polynomial.C a1 * Polynomial.X + Polynomial.C (a2 * k)
  let y : Polynomial ℤ := Polynomial.C b1 * Polynomial.X + Polynomial.C (b2 * k)
  let z : Polynomial ℤ := Polynomial.C (H0 : ℤ) - x - y
  let U : Polynomial ℤ :=
    Polynomial.C ((d' : ℤ) * (h : ℤ)) * (x + y) -
      Polynomial.C (h1 : ℤ) *
        (Polynomial.C q11 * Polynomial.X ^ 2 +
          Polynomial.C (q12 * k) * Polynomial.X +
          Polynomial.C (q22 * k ^ 2))
  have hF_def : m1ZeroQuartic d2 h gh a1 b1 a2 b2 k =
      Polynomial.C (4 * (h : ℤ) ^ 3) * x * y * z - U ^ 2 := by
    unfold m1ZeroQuartic
    dsimp only
    rw [← hh1, ← hd'_eq_z, ← hH0_eq_z, ← hq11, ← hq12, ← hq22]
  have hpoly_id : ∀ Z2 Z3 Z4 S2 : Polynomial ℤ,
      Z2 = Polynomial.C (h : ℤ) * (Polynomial.C a1 * Polynomial.X + Polynomial.C (a2 * k)) →
      Z3 = Polynomial.C (h : ℤ) * (Polynomial.C b1 * Polynomial.X + Polynomial.C (b2 * k)) →
      Z4 = Polynomial.C ((d' : ℤ) ^ 2) - Z2 - Z3 →
      S2 = Z2 * Z3 + Z2 * Z4 + Z3 * Z4 →
      Polynomial.C ((d' : ℤ) ^ 2) * m1ZeroQuartic d2 h gh a1 b1 a2 b2 k =
        Polynomial.C (4 * (d' : ℤ) ^ 2) * Z2 * Z3 * Z4 - S2 ^ 2 := by
    intro Z2 Z3 Z4 S2 hZ2 hZ3 hZ4 hS2
    have hZ2' : Z2 = Polynomial.C (h : ℤ) * x := hZ2
    have hZ3' : Z3 = Polynomial.C (h : ℤ) * y := hZ3
    have hd'sq : (d' : ℤ) ^ 2 = (h : ℤ) * (H0 : ℤ) := by
      rw [hd'_eq_z, hH0_eq_z]; ring
    have hZ4' : Z4 = Polynomial.C (h : ℤ) * z := by
      rw [hZ4, hZ2', hZ3', hd'sq]
      dsimp [z]
      simp only [map_mul]
      ring
    have hQ_poly : x ^ 2 + x * y + y ^ 2 =
        Polynomial.C (d2 : ℤ) *
          (Polynomial.C q11 * Polynomial.X ^ 2 +
            Polynomial.C (q12 * k) * Polynomial.X +
            Polynomial.C (q22 * k ^ 2)) := by
      have h11 : (d2 : ℤ) * q11 = a1 ^ 2 + a1 * b1 + b1 ^ 2 := hq11_mul
      have h12 : (d2 : ℤ) * q12 = 2 * a1 * a2 + a1 * b2 + a2 * b1 + 2 * b1 * b2 := hq12_mul
      have h22 : (d2 : ℤ) * q22 = a2 ^ 2 + a2 * b2 + b2 ^ 2 := hq22_mul
      dsimp [x, y]
      calc (Polynomial.C a1 * Polynomial.X + Polynomial.C (a2 * k)) ^ 2 +
            (Polynomial.C a1 * Polynomial.X + Polynomial.C (a2 * k)) *
              (Polynomial.C b1 * Polynomial.X + Polynomial.C (b2 * k)) +
            (Polynomial.C b1 * Polynomial.X + Polynomial.C (b2 * k)) ^ 2
          = Polynomial.C (a1 ^ 2 + a1 * b1 + b1 ^ 2) * Polynomial.X ^ 2 +
            Polynomial.C ((2 * a1 * a2 + a1 * b2 + a2 * b1 + 2 * b1 * b2) * k) * Polynomial.X +
            Polynomial.C ((a2 ^ 2 + a2 * b2 + b2 ^ 2) * k ^ 2) := by
              simp only [map_add, map_mul, map_pow, map_ofNat]; ring
        _ = Polynomial.C ((d2 : ℤ) * q11) * Polynomial.X ^ 2 +
            Polynomial.C ((d2 : ℤ) * q12 * k) * Polynomial.X +
            Polynomial.C ((d2 : ℤ) * q22 * k ^ 2) := by
              rw [h11, h12, h22]
        _ = Polynomial.C (d2 : ℤ) *
              (Polynomial.C q11 * Polynomial.X ^ 2 +
                Polynomial.C (q12 * k) * Polynomial.X +
                Polynomial.C (q22 * k ^ 2)) := by
              simp only [map_mul, map_pow]; ring
    have hd'h1 : (h : ℤ) ^ 2 * (d2 : ℤ) = (d' : ℤ) * (h1 : ℤ) := by
      rw [hd'_eq_z, hh_eq_z]; ring
    have hS2' : S2 = Polynomial.C (d' : ℤ) * U := by
      rw [hS2, hZ4, hZ2', hZ3']
      have hstep : Polynomial.C (h : ℤ) * x * (Polynomial.C (h : ℤ) * y) +
          Polynomial.C (h : ℤ) * x *
            (Polynomial.C ((d' : ℤ) ^ 2) - Polynomial.C (h : ℤ) * x - Polynomial.C (h : ℤ) * y) +
          Polynomial.C (h : ℤ) * y *
            (Polynomial.C ((d' : ℤ) ^ 2) - Polynomial.C (h : ℤ) * x - Polynomial.C (h : ℤ) * y) =
          Polynomial.C ((d' : ℤ) ^ 2) * Polynomial.C (h : ℤ) * (x + y) -
            Polynomial.C ((h : ℤ) ^ 2) * (x ^ 2 + x * y + y ^ 2) := by
        simp only [map_pow]; ring
      rw [hstep, hQ_poly]
      have hmulC : Polynomial.C ((h : ℤ) ^ 2) * Polynomial.C (d2 : ℤ) =
          Polynomial.C (d' : ℤ) * Polynomial.C (h1 : ℤ) := by
        rw [← map_mul, hd'h1, map_mul]
      dsimp [U]
      calc Polynomial.C ((d' : ℤ) ^ 2) * Polynomial.C (h : ℤ) * (x + y) -
            Polynomial.C ((h : ℤ) ^ 2) *
              (Polynomial.C (d2 : ℤ) *
                (Polynomial.C q11 * Polynomial.X ^ 2 +
                  Polynomial.C (q12 * k) * Polynomial.X +
                  Polynomial.C (q22 * k ^ 2)))
          = Polynomial.C ((d' : ℤ) ^ 2) * Polynomial.C (h : ℤ) * (x + y) -
            (Polynomial.C ((h : ℤ) ^ 2) * Polynomial.C (d2 : ℤ)) *
              (Polynomial.C q11 * Polynomial.X ^ 2 +
                Polynomial.C (q12 * k) * Polynomial.X +
                Polynomial.C (q22 * k ^ 2)) := by ring
        _ = Polynomial.C (d' : ℤ) *
              (Polynomial.C ((d' : ℤ) * (h : ℤ)) * (x + y) -
                Polynomial.C (h1 : ℤ) *
                  (Polynomial.C q11 * Polynomial.X ^ 2 +
                    Polynomial.C (q12 * k) * Polynomial.X +
                    Polynomial.C (q22 * k ^ 2))) := by
              rw [hmulC]
              simp only [map_mul, map_pow]
              ring
    rw [hF_def, hZ2', hZ3', hZ4', hS2']
    simp only [map_mul, map_pow, map_ofNat]
    ring
  let z1 : ℤ := -(a1 + b1)
  let z0 : ℤ := (H0 : ℤ) - a2 * k - b2 * k
  let u2 : ℤ := -(h1 : ℤ) * q11
  let u1 : ℤ := (d' : ℤ) * (h : ℤ) * (a1 + b1) - (h1 : ℤ) * (q12 * k)
  let u0 : ℤ := (d' : ℤ) * (h : ℤ) * (a2 * k + b2 * k) - (h1 : ℤ) * (q22 * k ^ 2)
  let c4' : ℤ := -u2 ^ 2
  let c3' : ℤ := 4 * (h : ℤ) ^ 3 * (a1 * b1 * z1) - 2 * u2 * u1
  let c2' : ℤ := 4 * (h : ℤ) ^ 3 * (a1 * b1 * z0 + (a1 * (b2 * k) + (a2 * k) * b1) * z1) -
    (u1 ^ 2 + 2 * u2 * u0)
  let c1' : ℤ := 4 * (h : ℤ) ^ 3 *
    ((a1 * (b2 * k) + (a2 * k) * b1) * z0 + (a2 * k) * (b2 * k) * z1) - 2 * u1 * u0
  let c0' : ℤ := 4 * (h : ℤ) ^ 3 * ((a2 * k) * (b2 * k) * z0) - u0 ^ 2
  have hF_expand : m1ZeroQuartic d2 h gh a1 b1 a2 b2 k =
      Polynomial.C c4' * Polynomial.X ^ 4 + Polynomial.C c3' * Polynomial.X ^ 3 +
        Polynomial.C c2' * Polynomial.X ^ 2 + Polynomial.C c1' * Polynomial.X +
        Polynomial.C c0' := by
    have hz_eq : z = Polynomial.C z1 * Polynomial.X + Polynomial.C z0 := by
      dsimp [z, x, y, z1, z0]
      simp only [map_add, map_sub, map_neg]
      ring
    have hU_eq : U = Polynomial.C u2 * Polynomial.X ^ 2 + Polynomial.C u1 * Polynomial.X +
        Polynomial.C u0 := by
      dsimp [U, x, y, u2, u1, u0]
      simp only [map_add, map_sub, map_mul, map_neg]
      ring
    rw [hF_def, hz_eq, hU_eq]
    dsimp [x, y, c4', c3', c2', c1', c0']
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
    ring
  have hc4_eq : c4' = -((h1 : ℤ) ^ 2) * q11 ^ 2 := by
    dsimp [c4', u2]; ring
  have hc3_eq : c3' = -4 * (h : ℤ) ^ 3 * a1 * b1 * (a1 + b1) +
      2 * (h : ℤ) ^ 3 * (d2 : ℤ) * (a1 + b1) * q11 -
      2 * (h1 : ℤ) ^ 2 * k * q11 * q12 := by
    dsimp [c3', z1, u2, u1]
    rw [hd'_eq_z, hh_eq_z]
    ring
  have hc2_eq : c2' = -((h1 : ℤ) ^ 2) * k ^ 2 * q12 ^ 2 -
      4 * (h : ℤ) ^ 3 * k *
        (a1 ^ 2 * b2 + 2 * a1 * a2 * b1 + 2 * a1 * b1 * b2 + a2 * b1 ^ 2) -
      (a1 - b1) ^ 2 * (d2 : ℤ) ^ 2 * (gh : ℤ) ^ 2 * (h : ℤ) ^ 4 +
      2 * (a1 + b1) * (d2 : ℤ) * (h : ℤ) ^ 3 * k * q12 +
      2 * (a2 + b2) * (d2 : ℤ) * (h : ℤ) ^ 3 * k * q11 -
      2 * (h1 : ℤ) ^ 2 * k ^ 2 * q11 * q22 := by
    dsimp [c2', z1, z0, u2, u1, u0]
    rw [hH0_eq_z, hd'_eq_z, hh_eq_z]
    ring
  have hc4_ne : c4' ≠ 0 := by
    rw [hc4_eq]
    have h1_pos : (0 : ℤ) < (h1 : ℤ) := by omega
    have hq_pos : (0 : ℤ) < q11 := by omega
    nlinarith only [sq_pos_of_pos h1_pos, sq_pos_of_pos hq_pos]
  rcases quartic_poly_coeff_and_deg c4' c3' c2' c1' c0' with ⟨hcf4, hcf3, hcf2, hdeg_lead⟩
  rcases hdeg_lead hc4_ne with ⟨hdeg, hlead⟩
  rw [← hF_expand] at hcf4 hcf3 hcf2 hdeg hlead
  have hd'_pos_r : (0 : ℝ) < (d' : ℝ) := by
    have hd'_pos : 0 < d' := by
      rw [hd']
      positivity
    exact_mod_cast hd'_pos
  have hh_pos_r : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hN1_pos_r : (0 : ℝ) < (a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2 := by
    exact_mod_cast (by linarith only [hN1_ge1] : (0 : ℤ) < a1 ^ 2 + b1 ^ 2)
  refine ⟨hdeg, hpoly_id, hlead.trans hc4_eq, hcf4.trans hc4_eq, by positivity, ?_,
    hcf3.trans hc3_eq, hcf2.trans hc2_eq⟩
  rw [hcf4.trans hc4_eq]
  push_cast
  rw [abs_of_nonpos (by nlinarith only [sq_nonneg ((h1 : ℝ) * (q11 : ℝ))])]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (d' : ℝ) ^ 2)]
  have hQ1_lb : a1 ^ 2 + b1 ^ 2 ≤ 2 * ((d2 : ℤ) * q11) := by
    rw [hq11_mul]; unfold quadFormQ
    nlinarith only [sq_nonneg (a1 + b1)]
  have hQ1_sq : (a1 ^ 2 + b1 ^ 2) ^ 2 ≤ 4 * (d2 : ℤ) ^ 2 * q11 ^ 2 := by
    have h1 : (a1 ^ 2 + b1 ^ 2) ^ 2 ≤ (2 * ((d2 : ℤ) * q11)) ^ 2 := by
      nlinarith only [hQ1_lb, hN1_ge1]
    linarith only [h1]
  have hbound_z : (h : ℤ) ^ 4 * (a1 ^ 2 + b1 ^ 2) ^ 2 ≤
      ((h1 : ℤ) ^ 2 * q11 ^ 2) * (4 * (d' : ℤ) ^ 2) := by
    have hrhs : ((h1 : ℤ) ^ 2 * q11 ^ 2) * (4 * (d' : ℤ) ^ 2) =
        (h : ℤ) ^ 4 * (4 * (d2 : ℤ) ^ 2 * q11 ^ 2) := by
      rw [hd'_eq_z, hh_eq_z]; ring
    rw [hrhs]
    exact mul_le_mul_of_nonneg_left hQ1_sq (by positivity)
  have hbound_r : (h : ℝ) ^ 4 * ((a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2) ^ 2 ≤
      ((h1 : ℝ) ^ 2 * (q11 : ℝ) ^ 2) * (4 * (d' : ℝ) ^ 2) := by exact_mod_cast hbound_z
  linarith only [hbound_r]

theorem m1_zero_quartic_poly
    (d2 h gh h1 d' H0 : ℕ) (lam : ℤ)
    (hd2 : 1 ≤ d2) (hh : 1 ≤ h) (hgh : 1 ≤ gh) (hgh_dvd : gh ∣ h)
    (hh1 : h1 = h / gh) (hd' : d' = h * gh * d2) (hH0 : H0 = d' ^ 2 / h)
    (hlam : Int.ModEq (d2 : ℤ) (lam ^ 2 + lam + 1) 0) :
    ∃ a1 b1 a2 b2 q11 q12 q22 : ℤ,
      ((![a1, b1] : Fin 2 → ℤ) ∈ m1ZeroLattice d2 lam ∧
        (![a2, b2] : Fin 2 → ℤ) ∈ m1ZeroLattice d2 lam ∧
        (∀ v : Fin 2 → ℤ, v ∈ m1ZeroLattice d2 lam →
          ∃! sk : ℤ × ℤ, v = sk.1 • (![a1, b1] : Fin 2 → ℤ) + sk.2 • (![a2, b2] : Fin 2 → ℤ)) ∧
        a1 * b2 - a2 * b1 = (d2 : ℤ) ∧
        |(a1 : ℝ) * (a2 : ℝ) + (b1 : ℝ) * (b2 : ℝ)| ≤ (1 / 2 : ℝ) * ((a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2) ∧
        Real.sqrt ((2 : ℝ) / 3) * Real.sqrt (d2 : ℝ) ≤ Real.sqrt ((a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2) ∧
        Real.sqrt ((a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2) ≤ Real.sqrt ((a2 : ℝ) ^ 2 + (b2 : ℝ) ^ 2) ∧
        Real.sqrt ((a2 : ℝ) ^ 2 + (b2 : ℝ) ^ 2) ≤ Real.sqrt 2 * Real.sqrt (d2 : ℝ)) ∧
      (∀ Z2' Z3' s k : ℤ,
        (![Z2', Z3'] : Fin 2 → ℤ) =
          s • (![a1, b1] : Fin 2 → ℤ) + k • (![a2, b2] : Fin 2 → ℤ) →
        0 < Z2' →
        0 < Z3' →
        Z2' + Z3' < (H0 : ℤ) →
        Nat.gcd (Nat.gcd Z2'.natAbs Z3'.natAbs) d2 = 1 →
        |(s : ℝ)| < 2 * (H0 : ℝ) / Real.sqrt ((a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2) ∧
          |(k : ℝ)| < 2 * (H0 : ℝ) / Real.sqrt ((a2 : ℝ) ^ 2 + (b2 : ℝ) ^ 2) ∧
          Nat.gcd k.natAbs (Nat.gcd a1.natAbs b1.natAbs) = 1) ∧
      ((d2 : ℤ) ∣ quadFormQ a1 b1 ∧
        (d2 : ℤ) ∣ quadBilinQ a1 b1 a2 b2 ∧
        (d2 : ℤ) ∣ quadFormQ a2 b2 ∧
        q11 = quadFormQ a1 b1 / (d2 : ℤ) ∧
        q12 = quadBilinQ a1 b1 a2 b2 / (d2 : ℤ) ∧
        q22 = quadFormQ a2 b2 / (d2 : ℤ) ∧
        q12 ^ 2 - 4 * q11 * q22 = -3) ∧
      (∀ k : ℤ,
        (m1ZeroQuartic d2 h gh a1 b1 a2 b2 k).natDegree = 4 ∧
          (∀ Z2 Z3 Z4 S2 : Polynomial ℤ,
            Z2 = Polynomial.C (h : ℤ) * (Polynomial.C a1 * Polynomial.X + Polynomial.C (a2 * k)) →
            Z3 = Polynomial.C (h : ℤ) * (Polynomial.C b1 * Polynomial.X + Polynomial.C (b2 * k)) →
            Z4 = Polynomial.C ((d' : ℤ) ^ 2) - Z2 - Z3 →
            S2 = Z2 * Z3 + Z2 * Z4 + Z3 * Z4 →
            Polynomial.C ((d' : ℤ) ^ 2) * m1ZeroQuartic d2 h gh a1 b1 a2 b2 k =
              Polynomial.C (4 * (d' : ℤ) ^ 2) * Z2 * Z3 * Z4 - S2 ^ 2) ∧
          (m1ZeroQuartic d2 h gh a1 b1 a2 b2 k).leadingCoeff = -((h1 : ℤ) ^ 2) * q11 ^ 2 ∧
          (m1ZeroQuartic d2 h gh a1 b1 a2 b2 k).coeff 4 = -((h1 : ℤ) ^ 2) * q11 ^ 2 ∧
          0 < (h : ℝ) ^ 4 * ((a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2) ^ 2 / (4 * (d' : ℝ) ^ 2) ∧
          (h : ℝ) ^ 4 * ((a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2) ^ 2 / (4 * (d' : ℝ) ^ 2) ≤
            |((m1ZeroQuartic d2 h gh a1 b1 a2 b2 k).coeff 4 : ℝ)| ∧
          (m1ZeroQuartic d2 h gh a1 b1 a2 b2 k).coeff 3 =
            -4 * (h : ℤ) ^ 3 * a1 * b1 * (a1 + b1) +
              2 * (h : ℤ) ^ 3 * (d2 : ℤ) * (a1 + b1) * q11 -
              2 * (h1 : ℤ) ^ 2 * k * q11 * q12 ∧
          (m1ZeroQuartic d2 h gh a1 b1 a2 b2 k).coeff 2 =
            -((h1 : ℤ) ^ 2) * k ^ 2 * q12 ^ 2 -
              4 * (h : ℤ) ^ 3 * k *
                (a1 ^ 2 * b2 + 2 * a1 * a2 * b1 + 2 * a1 * b1 * b2 + a2 * b1 ^ 2) -
              (a1 - b1) ^ 2 * (d2 : ℤ) ^ 2 * (gh : ℤ) ^ 2 * (h : ℤ) ^ 4 +
              2 * (a1 + b1) * (d2 : ℤ) * (h : ℤ) ^ 3 * k * q12 +
              2 * (a2 + b2) * (d2 : ℤ) * (h : ℤ) ^ 3 * k * q11 -
              2 * (h1 : ℤ) ^ 2 * k ^ 2 * q11 * q22) := by
  rcases exists_minkowski_basis_m1ZeroLattice d2 lam hd2 with
    ⟨a1, b1, a2, b2, he1_mem, he2_mem, hbasis, hdet, hdot, hN1_ge1, hnorm_le⟩
  have hdvd_Q1 : (d2 : ℤ) ∣ quadFormQ a1 b1 := m1ZeroLattice_dvd_quadFormQ hlam he1_mem
  have hdvd_Q2 : (d2 : ℤ) ∣ quadFormQ a2 b2 := m1ZeroLattice_dvd_quadFormQ hlam he2_mem
  have he12_mem : (![a1 + a2, b1 + b2] : Fin 2 → ℤ) ∈ m1ZeroLattice d2 lam := by
    have hsum := (m1ZeroLattice d2 lam).add_mem he1_mem he2_mem
    have heq : (![a1, b1] : Fin 2 → ℤ) + (![a2, b2] : Fin 2 → ℤ) = ![a1 + a2, b1 + b2] := by
      ext i; fin_cases i <;> simp
    rwa [heq] at hsum
  have hdvd_Q12 : (d2 : ℤ) ∣ quadFormQ (a1 + a2) (b1 + b2) :=
    m1ZeroLattice_dvd_quadFormQ hlam he12_mem
  have hdvd_B : (d2 : ℤ) ∣ quadBilinQ a1 b1 a2 b2 := by
    have hB_eq : quadBilinQ a1 b1 a2 b2 =
        quadFormQ (a1 + a2) (b1 + b2) - quadFormQ a1 b1 - quadFormQ a2 b2 := by
      unfold quadBilinQ quadFormQ; ring
    rw [hB_eq]
    exact dvd_sub (dvd_sub hdvd_Q12 hdvd_Q1) hdvd_Q2
  let q11 : ℤ := quadFormQ a1 b1 / (d2 : ℤ)
  let q12 : ℤ := quadBilinQ a1 b1 a2 b2 / (d2 : ℤ)
  let q22 : ℤ := quadFormQ a2 b2 / (d2 : ℤ)
  have hq11_mul : (d2 : ℤ) * q11 = quadFormQ a1 b1 := Int.mul_ediv_cancel' hdvd_Q1
  have hq12_mul : (d2 : ℤ) * q12 = quadBilinQ a1 b1 a2 b2 := Int.mul_ediv_cancel' hdvd_B
  have hq22_mul : (d2 : ℤ) * q22 = quadFormQ a2 b2 := Int.mul_ediv_cancel' hdvd_Q2
  have hdisc : q12 ^ 2 - 4 * q11 * q22 = -3 := by
    have hd2_sq_ne : ((d2 : ℤ) ^ 2) ≠ 0 := by positivity
    apply mul_left_cancel₀ hd2_sq_ne
    calc (d2 : ℤ) ^ 2 * (q12 ^ 2 - 4 * q11 * q22)
        = ((d2 : ℤ) * q12) ^ 2 - 4 * ((d2 : ℤ) * q11) * ((d2 : ℤ) * q22) := by ring
      _ = (quadBilinQ a1 b1 a2 b2) ^ 2 - 4 * quadFormQ a1 b1 * quadFormQ a2 b2 := by
          rw [hq11_mul, hq12_mul, hq22_mul]
      _ = -3 * (a1 * b2 - a2 * b1) ^ 2 := by unfold quadBilinQ quadFormQ; ring
      _ = (d2 : ℤ) ^ 2 * (-3) := by rw [hdet]; ring
  have hQ1_pos : 0 < quadFormQ a1 b1 := by
    unfold quadFormQ
    nlinarith only [hN1_ge1, sq_nonneg (a1 + b1)]
  have hd2_le_Q1 : (d2 : ℤ) ≤ quadFormQ a1 b1 := Int.le_of_dvd hQ1_pos hdvd_Q1
  have h2d2_le_3N1 : 2 * (d2 : ℤ) ≤ 3 * (a1 ^ 2 + b1 ^ 2) := by
    have hQ1_ub : 2 * quadFormQ a1 b1 ≤ 3 * (a1 ^ 2 + b1 ^ 2) := by
      unfold quadFormQ
      nlinarith only [sq_nonneg (a1 - b1)]
    linarith only [hd2_le_Q1, hQ1_ub]
  have hdot_sq : 4 * (a1 * a2 + b1 * b2) ^ 2 ≤ (a1 ^ 2 + b1 ^ 2) ^ 2 := by
    have h1 : (2 * |a1 * a2 + b1 * b2|) ^ 2 ≤ (a1 ^ 2 + b1 ^ 2) ^ 2 := by
      nlinarith only [hdot, abs_nonneg (a1 * a2 + b1 * b2)]
    rw [mul_pow, sq_abs] at h1
    linarith only [h1]
  have hN2_le_2d2 : a2 ^ 2 + b2 ^ 2 ≤ 2 * (d2 : ℤ) := by
    have hlag : (a1 ^ 2 + b1 ^ 2) * (a2 ^ 2 + b2 ^ 2) - (a1 * a2 + b1 * b2) ^ 2 = (d2 : ℤ) ^ 2 := by
      rw [← hdet]; ring
    have hN1N2 : 3 * (a1 ^ 2 + b1 ^ 2) * (a2 ^ 2 + b2 ^ 2) ≤ 4 * (d2 : ℤ) ^ 2 := by
      nlinarith only [hlag, hdot_sq, hnorm_le, hN1_ge1]
    have hmul : 2 * (d2 : ℤ) * (a2 ^ 2 + b2 ^ 2) ≤ 4 * (d2 : ℤ) ^ 2 := by
      nlinarith only [hN1N2, h2d2_le_3N1, hnorm_le, hN1_ge1]
    have hd2_pos_z : (0 : ℤ) < (d2 : ℤ) := by omega
    nlinarith only [hmul, hd2_pos_z]
  have hh_eq_nat : h = gh * h1 := by
    rw [hh1]
    exact (Nat.mul_div_cancel' hgh_dvd).symm
  have hh_eq_z : (h : ℤ) = (gh : ℤ) * (h1 : ℤ) := by exact_mod_cast hh_eq_nat
  have hh1_ge1 : 1 ≤ h1 := by
    by_contra hlt
    have h0 : h1 = 0 := by omega
    rw [h0, mul_zero] at hh_eq_nat
    omega
  have hd'_eq_z : (d' : ℤ) = (h : ℤ) * (gh : ℤ) * (d2 : ℤ) := by exact_mod_cast hd'
  have hH0_eq_nat : H0 = h * gh ^ 2 * d2 ^ 2 := by
    rw [hH0, hd']
    have hsq : (h * gh * d2) ^ 2 = h * (h * gh ^ 2 * d2 ^ 2) := by ring
    rw [hsq, Nat.mul_div_cancel_left _ (by omega : 0 < h)]
  have hH0_eq_z : (H0 : ℤ) = (h : ℤ) * (gh : ℤ) ^ 2 * (d2 : ℤ) ^ 2 := by exact_mod_cast hH0_eq_nat
  have hq11_ge1 : 1 ≤ q11 := by
    have hd2_pos_z : (0 : ℤ) < (d2 : ℤ) := by omega
    nlinarith only [hd2_le_Q1, hq11_mul, hd2_pos_z]
  refine ⟨a1, b1, a2, b2, q11, q12, q22, ?_, ?_, ?_, ?_⟩
  · refine ⟨he1_mem, he2_mem, hbasis, hdet, ?_, ?_, ?_, ?_⟩
    · have hdot_r : 2 * |(a1 : ℝ) * (a2 : ℝ) + (b1 : ℝ) * (b2 : ℝ)| ≤
          (a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2 := by exact_mod_cast hdot
      linarith only [hdot_r]
    · rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      apply Real.sqrt_le_sqrt
      have hr : 2 * (d2 : ℝ) ≤ 3 * ((a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2) := by exact_mod_cast h2d2_le_3N1
      linarith only [hr]
    · apply Real.sqrt_le_sqrt
      exact_mod_cast hnorm_le
    · rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      apply Real.sqrt_le_sqrt
      exact_mod_cast hN2_le_2d2
  · exact minkowski_basis_coord_bounds hdet hdot_sq hN1_ge1 hnorm_le
  · exact ⟨hdvd_Q1, hdvd_B, hdvd_Q2, rfl, rfl, rfl, hdisc⟩
  · exact m1ZeroQuartic_props hd2 hh hgh hh1 hh_eq_z hh1_ge1 hd' hd'_eq_z hH0_eq_z
      hN1_ge1 rfl rfl rfl hq11_mul hq12_mul hq22_mul hq11_ge1

end Cl3SecondMoment
end
