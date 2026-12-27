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
import Formal.Cl3DhN2Lattice.D_local_U
import Formal.Cl3DhN2Lattice.D_W_Sfund
import Formal.Cl3DhN2Lattice.D_rescaled
import Formal.Cl3DhN2Lattice.L_psi_props
import Formal.Cl3DhN2Lattice.P_densities
import Formal.Cl3DhN2Lattice.L_fiber_integral
import Formal.Cl3DhN2Lattice.L_totient_weighted_sum
import Formal.Cl3DhN2Lattice.L_boundary_term_int
import Formal.Cl3DhN2Lattice.D_Dp
import Formal.Cl3DhN2Lattice.D_disc
import Formal.Cl3DhN2Lattice.D_local_Ip
import Formal.Cl3DhN2Lattice.D_local_quad
import Formal.Cl3DhN2Lattice.D_padic_meas
import Formal.Cl3DhN2Lattice.D_quad_field
import Formal.Cl3DhN2Lattice.D_quad_order
import Formal.Cl3DhN2Lattice.D_syzygy
import Formal.Cl3DhN2Lattice.D_valid

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private def boxI : Set ℝ := Set.Ioo (1 / 2 : ℝ) 2

private def boxQ : Set (ℝ × ℝ) := boxI ×ˢ boxI

private lemma measurableSet_boxI : MeasurableSet boxI := measurableSet_Ioo

private lemma measurableSet_boxQ : MeasurableSet boxQ :=
  measurableSet_boxI.prod measurableSet_boxI

private lemma volume_real_boxI : MeasureTheory.volume.real boxI = 3 / 2 := by
  rw [boxI, MeasureTheory.measureReal_def, Real.volume_Ioo]
  norm_num

private lemma volume_real_boxQ : MeasureTheory.volume.real boxQ = 9 / 4 := by
  rw [boxQ, boxI, MeasureTheory.measureReal_def, MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.Measure.prod_prod, Real.volume_Ioo, ENNReal.toReal_mul]
  norm_num

private lemma isFiniteMeasure_boxI :
    MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict boxI) :=
  ⟨by
    rw [MeasureTheory.Measure.restrict_apply_univ, boxI, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩

private lemma isFiniteMeasure_boxQ :
    MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict boxQ) :=
  ⟨by
    rw [MeasureTheory.Measure.restrict_apply_univ, boxQ, boxI,
      MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩

private def pairU (T : ℝ) (p : ℝ × ℝ) : ℝ :=
  T / Real.sqrt (p.1 * p.2)

private def psiWeight (p : ℝ × ℝ) : ℝ :=
  psi p.1 * psi p.2 / (p.1 * p.2) ^ (3 / 2 : ℝ)

private def totientKernel (U : ℝ) (s : ℕ) : ℝ :=
  ((Nat.totient s : ℝ) / (s : ℝ)) * (Real.sqrt (1 - ((s : ℝ) / U) ^ 2))⁻¹

private def termFun (T : ℝ) (s : ℕ) (p : ℝ × ℝ) : ℝ :=
  Set.indicator {q : ℝ × ℝ | (s : ℝ) * Real.sqrt (q.1 * q.2) < T}
    (fun q => psiWeight q * ((1 / T) * totientKernel (pairU T q) s)) p

private def mainIntegrand (p : ℝ × ℝ) : ℝ :=
  psiWeight p * ((3 / Real.pi) / Real.sqrt (p.1 * p.2))

private def boundaryRaw (T b x : ℝ) : ℝ :=
  Set.indicator {a : ℝ | T / Real.sqrt (a * b) ∉ Set.range (Int.cast : ℤ → ℝ)}
    (fun a : ℝ =>
      (T / Real.sqrt (a * b)) ^ (1 / 2 : ℝ) /
        Real.sqrt (T / Real.sqrt (a * b) - (Int.floor (T / Real.sqrt (a * b)) : ℝ)))
    x

private def boundaryDom (T : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / T) * boundaryRaw T p.2 p.1

private lemma measurable_pairU (T : ℝ) : Measurable (pairU T) :=
  measurable_const.div (measurable_fst.mul measurable_snd).sqrt

private lemma measurable_psiWeight : Measurable psiWeight := by
  have hpsi : Measurable psi := psi_integral_eq.1.1.continuous.measurable
  exact ((hpsi.comp measurable_fst).mul (hpsi.comp measurable_snd)).div
    ((measurable_fst.mul measurable_snd).pow_const (3 / 2 : ℝ))

private lemma measurable_termFun (T : ℝ) (s : ℕ) : Measurable (termFun T s) := by
  unfold termFun
  have hset : MeasurableSet {q : ℝ × ℝ | (s : ℝ) * Real.sqrt (q.1 * q.2) < T} :=
    measurableSet_lt (measurable_const.mul (measurable_fst.mul measurable_snd).sqrt)
      measurable_const
  refine Measurable.indicator ?_ hset
  unfold totientKernel
  exact measurable_psiWeight.mul
    (measurable_const.mul
      (measurable_const.mul
        ((measurable_const.sub ((measurable_const.div (measurable_pairU T)).pow_const 2)).sqrt.inv)))

private lemma measurable_mainIntegrand : Measurable mainIntegrand :=
  measurable_psiWeight.mul (measurable_const.div (measurable_fst.mul measurable_snd).sqrt)

private lemma measurable_boundaryDom (T : ℝ) : Measurable (boundaryDom T) := by
  have heq : boundaryDom T = fun p : ℝ × ℝ =>
      (1 / T) * Set.indicator
        {q : ℝ × ℝ | pairU T q ∉ Set.range (Int.cast : ℤ → ℝ)}
        (fun q : ℝ × ℝ =>
          (pairU T q) ^ (1 / 2 : ℝ) /
            Real.sqrt (pairU T q - (Int.floor (pairU T q) : ℝ))) p := by
    ext p
    unfold boundaryDom boundaryRaw pairU
    congr 1
  rw [heq]
  have hU := measurable_pairU T
  have hset : MeasurableSet {q : ℝ × ℝ | pairU T q ∉ Set.range (Int.cast : ℤ → ℝ)} :=
    (hU (Set.countable_range (Int.cast : ℤ → ℝ)).measurableSet).compl
  have hfloor : Measurable (fun q : ℝ × ℝ => (Int.floor (pairU T q) : ℝ)) :=
    measurable_from_top.comp (Int.measurable_floor.comp hU)
  exact measurable_const.mul
    (((hU.pow_const (1 / 2 : ℝ)).div (hU.sub hfloor).sqrt).indicator hset)

private lemma boundaryDom_nonneg {T : ℝ} (hT : 0 ≤ T) (p : ℝ × ℝ) :
    0 ≤ boundaryDom T p := by
  unfold boundaryDom boundaryRaw
  refine mul_nonneg (by positivity) ?_
  refine Set.indicator_apply_nonneg fun _ => ?_
  exact div_nonneg (Real.rpow_nonneg (div_nonneg hT (Real.sqrt_nonneg _)) _)
    (Real.sqrt_nonneg _)

private lemma sqrt_prod_bounds {p : ℝ × ℝ} (hp : p ∈ boxQ) :
    (1 / 2 : ℝ) < Real.sqrt (p.1 * p.2) ∧ Real.sqrt (p.1 * p.2) < 2 := by
  obtain ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩ := hp
  constructor
  · rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
  · rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
    exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)

private lemma pairU_bounds {T : ℝ} (hT : 4 ≤ T) {p : ℝ × ℝ} (hp : p ∈ boxQ) :
    2 ≤ pairU T p ∧ pairU T p < 2 * T := by
  obtain ⟨hs1, hs2⟩ := sqrt_prod_bounds hp
  have hs_pos : 0 < Real.sqrt (p.1 * p.2) := by linarith
  constructor
  · rw [pairU, le_div_iff₀ hs_pos]
    linarith
  · rw [pairU, div_lt_iff₀ hs_pos]
    nlinarith

private lemma psiWeight_bounds {p : ℝ × ℝ} (hp : p ∈ boxQ) :
    0 ≤ psiWeight p ∧ psiWeight p ≤ 8 * (sSup (Set.range psi)) ^ 2 := by
  set Mψ := sSup (Set.range psi)
  have hM_pos : 0 < Mψ := psi_integral_eq.2.2.2.1
  have h1 := psi_integral_eq.2.2.2.2.1 p.1
  have h2 := psi_integral_eq.2.2.2.2.1 p.2
  obtain ⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩ := hp
  have hprod : (1 / 4 : ℝ) ≤ p.1 * p.2 := by nlinarith
  have hpow : (1 / 8 : ℝ) ≤ (p.1 * p.2) ^ (3 / 2 : ℝ) := by
    have h14 : (1 / 4 : ℝ) ^ (3 / 2 : ℝ) = 1 / 8 := by
      have : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [this, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h14]
    exact Real.rpow_le_rpow (by norm_num) hprod (by norm_num)
  constructor
  · exact div_nonneg (mul_nonneg h1.1 h2.1) (by linarith)
  · calc psi p.1 * psi p.2 / (p.1 * p.2) ^ (3 / 2 : ℝ)
        ≤ (Mψ * Mψ) / (1 / 8 : ℝ) :=
          div_le_div₀ (by positivity) (mul_le_mul h1.2 h2.2 h2.1 hM_pos.le) (by norm_num) hpow
      _ = 8 * Mψ ^ 2 := by ring

private lemma termFun_nonneg {T : ℝ} (hT : 0 < T) (s : ℕ) {p : ℝ × ℝ} (hp : p ∈ boxQ) :
    0 ≤ termFun T s p := by
  unfold termFun
  refine Set.indicator_apply_nonneg fun _ => ?_
  have hw := (psiWeight_bounds hp).1
  unfold totientKernel
  positivity

private lemma sum_filter_split_bound {T U : ℝ} (hU2 : 2 ≤ U) (hUT : U < 2 * T) :
    0 ≤ (∑ s ∈ (Finset.Ico 1 ⌈2 * T⌉₊).filter (fun s : ℕ => (s : ℝ) < U), totientKernel U s) -
        (∑ s ∈ Finset.Icc 1 ⌊U - 1⌋₊, totientKernel U s) ∧
      (∑ s ∈ (Finset.Ico 1 ⌈2 * T⌉₊).filter (fun s : ℕ => (s : ℝ) < U), totientKernel U s) -
          (∑ s ∈ Finset.Icc 1 ⌊U - 1⌋₊, totientKernel U s) ≤
        Set.indicator {x : ℝ | x ∉ Set.range (Int.cast : ℤ → ℝ)}
          (fun x : ℝ => x ^ (1 / 2 : ℝ) / Real.sqrt (x - (Int.floor x : ℝ))) U := by
  set S : Finset ℕ := (Finset.Ico 1 ⌈2 * T⌉₊).filter (fun s : ℕ => (s : ℝ) < U)
  set S₁ : Finset ℕ := Finset.Icc 1 ⌊U - 1⌋₊
  have hmemS : ∀ s : ℕ, s ∈ S ↔ 1 ≤ s ∧ (s : ℝ) < U := by
    intro s
    simp only [S, Finset.mem_filter, Finset.mem_Ico, Nat.lt_ceil]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, lt_trans h2 hUT⟩, h2⟩
  have hmemS₁ : ∀ s : ℕ, s ∈ S₁ ↔ 1 ≤ s ∧ (s : ℝ) ≤ U - 1 := by
    intro s
    simp only [S₁, Finset.mem_Icc, Nat.le_floor_iff (by linarith : 0 ≤ U - 1)]
  by_cases h_is_int : U ∈ Set.range (Int.cast : ℤ → ℝ)
  · have hEq : S = S₁ := by
      ext s
      rw [hmemS, hmemS₁]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        obtain ⟨k, rfl⟩ := h_is_int
        have hlt : (s : ℤ) < k := by exact_mod_cast h2
        have hle : (s : ℤ) ≤ k - 1 := by omega
        have hleR : ((s : ℤ) : ℝ) ≤ ((k - 1 : ℤ) : ℝ) := by exact_mod_cast hle
        push_cast at hleR
        exact hleR
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by linarith⟩
    rw [hEq, sub_self, Set.indicator_of_notMem (not_not.mpr h_is_int)]
    exact ⟨le_rfl, le_rfl⟩
  · set n := Nat.floor U
    have hn_ge2 : 2 ≤ n := (Nat.le_floor_iff (by linarith : 0 ≤ U)).mpr (by push_cast; linarith)
    have hn_ge1 : 1 ≤ n := by omega
    have hn_le : (n : ℝ) ≤ U := Nat.floor_le (by linarith)
    have hn_ne : (n : ℝ) ≠ U := fun heq => h_is_int ⟨(n : ℤ), by push_cast; exact heq⟩
    have hn_lt : (n : ℝ) < U := lt_of_le_of_ne hn_le hn_ne
    have hU_lt : U < (n : ℝ) + 1 := Nat.lt_floor_add_one U
    have hn_not_S₁ : n ∉ S₁ := by
      rw [hmemS₁]
      rintro ⟨_, hle⟩
      linarith
    have hEq : S = insert n S₁ := by
      ext s
      rw [hmemS, Finset.mem_insert, hmemS₁]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hle : (s : ℝ) ≤ U - 1
        · exact Or.inr ⟨h1, hle⟩
        · left
          exact ((Nat.floor_eq_iff (by linarith : 0 ≤ U)).mpr ⟨h2.le, by linarith⟩).symm
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨hn_ge1, hn_lt⟩
        · exact ⟨h1, by linarith⟩
    have hdiff : (∑ s ∈ S, totientKernel U s) - (∑ s ∈ S₁, totientKernel U s) =
        totientKernel U n := by
      rw [hEq, Finset.sum_insert hn_not_S₁]
      ring
    rw [hdiff, Set.indicator_of_mem h_is_int]
    constructor
    · unfold totientKernel; positivity
    · have hfl : (Int.floor U : ℝ) = (n : ℝ) := by
        have h : Int.floor U = (n : ℤ) := by
          rw [Int.floor_eq_iff]
          exact ⟨by push_cast; exact hn_le, by push_cast; exact hU_lt⟩
        exact_mod_cast h
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hU_pos : (0 : ℝ) < U := by linarith
      have hsub_pos : 0 < U - (n : ℝ) := by linarith
      have hquot_pos : 0 < (U - (n : ℝ)) / U := by positivity
      have hquot_nonneg : 0 ≤ (n : ℝ) / U := by positivity
      have hfactor : 1 - ((n : ℝ) / U) ^ 2 = ((U - (n : ℝ)) / U) * (1 + (n : ℝ) / U) := by
        field_simp [hU_pos.ne']
        ring
      have hge : (U - (n : ℝ)) / U ≤ 1 - ((n : ℝ) / U) ^ 2 := by
        rw [hfactor]
        nlinarith
      have hinv_le : (Real.sqrt (1 - ((n : ℝ) / U) ^ 2))⁻¹ ≤
          (Real.sqrt ((U - (n : ℝ)) / U))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr hquot_pos) (Real.sqrt_le_sqrt hge)
      have hinv_eq : (Real.sqrt ((U - (n : ℝ)) / U))⁻¹ =
          U ^ (1 / 2 : ℝ) / Real.sqrt (U - (Int.floor U : ℝ)) := by
        rw [hfl, Real.sqrt_div hsub_pos.le, inv_div, Real.sqrt_eq_rpow]
      have hphi_le : (Nat.totient n : ℝ) / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]
        exact_mod_cast Nat.totient_le n
      calc totientKernel U n
          = ((Nat.totient n : ℝ) / (n : ℝ)) * (Real.sqrt (1 - ((n : ℝ) / U) ^ 2))⁻¹ := rfl
        _ ≤ 1 * (Real.sqrt (1 - ((n : ℝ) / U) ^ 2))⁻¹ :=
            mul_le_mul_of_nonneg_right hphi_le (by positivity)
        _ = (Real.sqrt (1 - ((n : ℝ) / U) ^ 2))⁻¹ := one_mul _
        _ ≤ (Real.sqrt ((U - (n : ℝ)) / U))⁻¹ := hinv_le
        _ = U ^ (1 / 2 : ℝ) / Real.sqrt (U - (Int.floor U : ℝ)) := hinv_eq

open scoped MeasureTheory in
private lemma integral_psi_div_sq_boxI :
    (∫ u in boxI, psi u / u ^ 2) = Real.pi / 3 := by
  have hsupp := psi_integral_eq.2.1.1
  have hsub := psi_integral_eq.2.1.2.1
  have h_psi_int := psi_integral_eq.2.2.1
  rw [← h_psi_int, ← MeasureTheory.integral_indicator measurableSet_boxI,
    ← MeasureTheory.integral_indicator measurableSet_Ioi]
  congr 1
  ext u
  by_cases hu : u ∈ boxI
  · have hu0 : u ∈ Set.Ioi (0 : ℝ) := by
      simp only [boxI, Set.mem_Ioo, Set.mem_Ioi] at hu ⊢
      linarith
    simp [hu, hu0]
  · have hpsi0 : psi u = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      exact hu (hsub.subset (hsupp hmem))
    simp [Set.indicator_apply, hu, hpsi0]

open scoped MeasureTheory in
private lemma integral_mainIntegrand_boxQ :
    (∫ p in boxQ, mainIntegrand p) = Real.pi / 3 := by
  let f : ℝ → ℝ := fun u => psi u / u ^ 2
  have hcongr : ∀ p ∈ boxQ, mainIntegrand p = (3 / Real.pi) * (f p.1 * f p.2) := by
    intro p hp
    obtain ⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩ := hp
    have ha_pos : 0 < p.1 := by linarith
    have hb_pos : 0 < p.2 := by linarith
    have hprod_pos : 0 < p.1 * p.2 := mul_pos ha_pos hb_pos
    have hpow : (p.1 * p.2) ^ (3 / 2 : ℝ) * Real.sqrt (p.1 * p.2) = p.1 ^ 2 * p.2 ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hprod_pos,
        show (3 / 2 : ℝ) + (1 / 2 : ℝ) = (2 : ℝ) by norm_num, Real.rpow_two]
      ring
    unfold mainIntegrand psiWeight
    have h1 : (p.1 * p.2) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hprod_pos _).ne'
    have h2 : Real.sqrt (p.1 * p.2) ≠ 0 := (Real.sqrt_pos.mpr hprod_pos).ne'
    calc (psi p.1 * psi p.2 / (p.1 * p.2) ^ (3 / 2 : ℝ)) *
            ((3 / Real.pi) / Real.sqrt (p.1 * p.2))
        = (3 / Real.pi) * (psi p.1 * psi p.2 /
            ((p.1 * p.2) ^ (3 / 2 : ℝ) * Real.sqrt (p.1 * p.2))) := by
          field_simp [h1, h2]
      _ = (3 / Real.pi) * (psi p.1 * psi p.2 / (p.1 ^ 2 * p.2 ^ 2)) := by rw [hpow]
      _ = (3 / Real.pi) * (f p.1 * f p.2) := by simp only [f]; ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_boxQ hcongr,
    MeasureTheory.integral_const_mul, boxQ, MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul]
  change (3 / Real.pi) * ((∫ u in boxI, psi u / u ^ 2) * (∫ u in boxI, psi u / u ^ 2)) =
    Real.pi / 3
  rw [integral_psi_div_sq_boxI]
  field_simp [Real.pi_ne_zero]

private lemma integrableOn_mainIntegrand :
    MeasureTheory.IntegrableOn mainIntegrand boxQ := by
  have := isFiniteMeasure_boxQ
  set Mψ := sSup (Set.range psi)
  have hM_pos : 0 < Mψ := psi_integral_eq.2.2.2.1
  refine (MeasureTheory.integrable_const ((8 * Mψ ^ 2) * (6 / Real.pi))).mono'
    measurable_mainIntegrand.aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_boxQ] with p hp
  have hw := psiWeight_bounds hp
  have hs := (sqrt_prod_bounds hp).1
  have hnonneg : 0 ≤ mainIntegrand p :=
    mul_nonneg hw.1 (div_nonneg (by positivity) (by linarith))
  rw [Real.norm_of_nonneg hnonneg]
  have hdiv : (3 / Real.pi) / Real.sqrt (p.1 * p.2) ≤ 6 / Real.pi := by
    calc (3 / Real.pi) / Real.sqrt (p.1 * p.2)
        ≤ (3 / Real.pi) / (1 / 2 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hs.le
      _ = 6 / Real.pi := by ring
  exact mul_le_mul hw.2 hdiv (div_nonneg (by positivity) (by linarith)) (by positivity)

open scoped MeasureTheory in
private lemma boundaryDom_integrableOn_and_bound
    {C₂ : ℝ}
    (hbnd : ∀ T : ℝ, 4 ≤ T → ∀ b : ℝ, b ∈ boxI →
      MeasureTheory.IntegrableOn (boundaryRaw T b) boxI ∧
        (1 / T) * (∫ a in boxI, boundaryRaw T b a) ≤ C₂ * T ^ (-(1 / 2 : ℝ)))
    {T : ℝ} (hT : 4 ≤ T) :
    MeasureTheory.IntegrableOn (boundaryDom T) boxQ ∧
      (∫ p in boxQ, boundaryDom T p) ≤ (3 / 2) * C₂ / Real.sqrt T := by
  have := isFiniteMeasure_boxI
  have hT_pos : 0 < T := by linarith
  have hmeas_eq : MeasureTheory.volume.restrict boxQ =
      (MeasureTheory.volume.restrict boxI).prod (MeasureTheory.volume.restrict boxI) := by
    rw [boxQ, MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict]
  have hf_asm : MeasureTheory.AEStronglyMeasurable (boundaryDom T)
      ((MeasureTheory.volume.restrict boxI).prod (MeasureTheory.volume.restrict boxI)) :=
    (measurable_boundaryDom T).aestronglyMeasurable
  have hnorm_sm : MeasureTheory.StronglyMeasurable (fun p => ‖boundaryDom T p‖) :=
    (measurable_boundaryDom T).norm.stronglyMeasurable
  have hinner_int : ∀ b ∈ boxI,
      MeasureTheory.Integrable (fun a => boundaryDom T (a, b))
        (MeasureTheory.volume.restrict boxI) := by
    intro b hb
    exact (hbnd T hT b hb).1.const_mul (1 / T)
  have hinner_le : ∀ b ∈ boxI,
      (∫ a in boxI, boundaryDom T (a, b)) ≤ C₂ * T ^ (-(1 / 2 : ℝ)) := by
    intro b hb
    change (∫ a in boxI, (1 / T) * boundaryRaw T b a) ≤ C₂ * T ^ (-(1 / 2 : ℝ))
    rw [MeasureTheory.integral_const_mul]
    exact (hbnd T hT b hb).2
  have houter_int :
      MeasureTheory.Integrable
        (fun b => ∫ a in boxI, ‖boundaryDom T (a, b)‖)
        (MeasureTheory.volume.restrict boxI) := by
    refine (MeasureTheory.integrable_const (C₂ * T ^ (-(1 / 2 : ℝ)))).mono'
      hnorm_sm.integral_prod_left.aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_boxI] with b hb
    rw [Real.norm_of_nonneg (MeasureTheory.integral_nonneg fun _ => norm_nonneg _)]
    have heq : (∫ a in boxI, ‖boundaryDom T (a, b)‖) = ∫ a in boxI, boundaryDom T (a, b) :=
      MeasureTheory.integral_congr_ae
        (Filter.Eventually.of_forall fun a =>
          Real.norm_of_nonneg (boundaryDom_nonneg hT_pos.le (a, b)))
    rw [heq]
    exact hinner_le b hb
  have hprod_int : MeasureTheory.Integrable (boundaryDom T)
      ((MeasureTheory.volume.restrict boxI).prod (MeasureTheory.volume.restrict boxI)) := by
    rw [MeasureTheory.integrable_prod_iff' hf_asm]
    refine ⟨?_, houter_int⟩
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_boxI] with b hb
    exact hinner_int b hb
  refine ⟨by rw [MeasureTheory.IntegrableOn, hmeas_eq]; exact hprod_int, ?_⟩
  rw [hmeas_eq, MeasureTheory.integral_prod_symm _ hprod_int]
  have houter_int' :
      MeasureTheory.Integrable (fun b => ∫ a in boxI, boundaryDom T (a, b))
        (MeasureTheory.volume.restrict boxI) :=
    houter_int.congr (Filter.Eventually.of_forall fun b =>
      MeasureTheory.integral_congr_ae
        (Filter.Eventually.of_forall fun a =>
          Real.norm_of_nonneg (boundaryDom_nonneg hT_pos.le (a, b))))
  have hle :
      (∫ b in boxI, ∫ a in boxI, boundaryDom T (a, b)) ≤
        ∫ _ in boxI, C₂ * T ^ (-(1 / 2 : ℝ)) := by
    refine MeasureTheory.integral_mono_ae houter_int' (MeasureTheory.integrable_const _) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_boxI] with b hb
    exact hinner_le b hb
  calc (∫ b in boxI, ∫ a in boxI, boundaryDom T (a, b))
      ≤ ∫ _ in boxI, C₂ * T ^ (-(1 / 2 : ℝ)) := hle
    _ = (3 / 2 : ℝ) * (C₂ * T ^ (-(1 / 2 : ℝ))) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, volume_real_boxI]
    _ = (3 / 2) * C₂ / Real.sqrt T := by
        rw [Real.rpow_neg hT_pos.le, ← Real.sqrt_eq_rpow]
        ring

private lemma pointwise_diff_bound
    {C₁ : ℝ} (hC₁ : 0 < C₁)
    (htot : ∀ U : ℝ, 2 ≤ U →
      |(∑ s ∈ Finset.Icc 1 ⌊U - 1⌋₊, totientKernel U s) - (3 / Real.pi) * U| ≤
        C₁ * Real.sqrt U * Real.log U)
    {T : ℝ} (hT : 4 ≤ T) {p : ℝ × ℝ} (hp : p ∈ boxQ) :
    |(∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, termFun T s p) - mainIntegrand p| ≤
      (8 * (sSup (Set.range psi)) ^ 2) *
        (4 * C₁ * (Real.log T / Real.sqrt T) + boundaryDom T p) := by
  have hT_pos : 0 < T := by linarith
  have hs_pos : 0 < Real.sqrt (p.1 * p.2) := by linarith [(sqrt_prod_bounds hp).1]
  obtain ⟨hU2, hUT⟩ := pairU_bounds hT hp
  set U := pairU T p
  have hsum_eq :
      (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, termFun T s p) =
        psiWeight p * ((1 / T) *
          ∑ s ∈ (Finset.Ico 1 ⌈2 * T⌉₊).filter (fun s : ℕ => (s : ℝ) < U),
            totientKernel U s) := by
    have hfilt : ∀ s : ℕ, (s : ℝ) * Real.sqrt (p.1 * p.2) < T ↔ (s : ℝ) < U :=
      fun s => (lt_div_iff₀ hs_pos).symm
    calc (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, termFun T s p)
        = ∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
            if (s : ℝ) < U then psiWeight p * ((1 / T) * totientKernel U s) else 0 := by
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [termFun, Set.indicator_apply, Set.mem_ofPred_eq, hfilt, U]
      _ = ∑ s ∈ (Finset.Ico 1 ⌈2 * T⌉₊).filter (fun s : ℕ => (s : ℝ) < U),
            psiWeight p * ((1 / T) * totientKernel U s) := by
          rw [Finset.sum_filter]
      _ = psiWeight p * ((1 / T) *
            ∑ s ∈ (Finset.Ico 1 ⌈2 * T⌉₊).filter (fun s : ℕ => (s : ℝ) < U),
              totientKernel U s) := by
          simp_rw [← Finset.mul_sum]
  set Ssum := ∑ s ∈ (Finset.Ico 1 ⌈2 * T⌉₊).filter (fun s : ℕ => (s : ℝ) < U), totientKernel U s
  set S₁sum := ∑ s ∈ Finset.Icc 1 ⌊U - 1⌋₊, totientKernel U s
  have hsplit := sum_filter_split_bound hU2 hUT
  have hbnd_part : |(1 / T) * (Ssum - S₁sum)| ≤ boundaryDom T p := by
    rw [abs_of_nonneg (mul_nonneg (by positivity) hsplit.1)]
    have hbd_eq : boundaryDom T p = (1 / T) *
        Set.indicator {x : ℝ | x ∉ Set.range (Int.cast : ℤ → ℝ)}
          (fun x : ℝ => x ^ (1 / 2 : ℝ) / Real.sqrt (x - (Int.floor x : ℝ))) U := by
      unfold boundaryDom boundaryRaw
      congr 1
    rw [hbd_eq]
    exact mul_le_mul_of_nonneg_left hsplit.2 (by positivity)
  have hmain_part :
      |(1 / T) * S₁sum - (3 / Real.pi) / Real.sqrt (p.1 * p.2)| ≤
        4 * C₁ * (Real.log T / Real.sqrt T) := by
    have hident : (1 / T) * S₁sum - (3 / Real.pi) / Real.sqrt (p.1 * p.2) =
        (1 / T) * (S₁sum - (3 / Real.pi) * U) := by
      simp only [U, pairU]
      field_simp [hT_pos.ne', hs_pos.ne']
    rw [hident, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / T)]
    have hsqrt_U : Real.sqrt U ≤ 2 * Real.sqrt T := by
      calc Real.sqrt U ≤ Real.sqrt (4 * T) := Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt 4 * Real.sqrt T := Real.sqrt_mul (by norm_num) T
        _ = 2 * Real.sqrt T := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hlog_U_nonneg : 0 ≤ Real.log U := Real.log_nonneg (by linarith)
    have hlog_U : Real.log U ≤ 2 * Real.log T := by
      have hlog2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
      calc Real.log U ≤ Real.log (2 * T) := Real.log_le_log (by linarith) hUT.le
        _ = Real.log 2 + Real.log T := Real.log_mul (by norm_num) hT_pos.ne'
        _ ≤ 2 * Real.log T := by linarith
    have htotU : |S₁sum - (3 / Real.pi) * U| ≤ 4 * C₁ * Real.sqrt T * Real.log T := by
      calc |S₁sum - (3 / Real.pi) * U|
          ≤ C₁ * Real.sqrt U * Real.log U := htot U hU2
        _ ≤ C₁ * (2 * Real.sqrt T) * (2 * Real.log T) := by
            have h1 : C₁ * Real.sqrt U ≤ C₁ * (2 * Real.sqrt T) :=
              mul_le_mul_of_nonneg_left hsqrt_U hC₁.le
            exact mul_le_mul h1 hlog_U hlog_U_nonneg (by positivity)
        _ = 4 * C₁ * Real.sqrt T * Real.log T := by ring
    calc (1 / T) * |S₁sum - (3 / Real.pi) * U|
        ≤ (1 / T) * (4 * C₁ * Real.sqrt T * Real.log T) :=
          mul_le_mul_of_nonneg_left htotU (by positivity)
      _ = 4 * C₁ * (Real.log T / Real.sqrt T) := by
          have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT_pos.le
          have hsq_ne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
          field_simp [hT_pos.ne', hsq_ne]
          nlinarith [hsq]
  have htri :
      |(1 / T) * Ssum - (3 / Real.pi) / Real.sqrt (p.1 * p.2)| ≤
        4 * C₁ * (Real.log T / Real.sqrt T) + boundaryDom T p := by
    have hdecomp : (1 / T) * Ssum - (3 / Real.pi) / Real.sqrt (p.1 * p.2) =
        ((1 / T) * S₁sum - (3 / Real.pi) / Real.sqrt (p.1 * p.2)) + (1 / T) * (Ssum - S₁sum) := by
      ring
    rw [hdecomp]
    exact (abs_add_le _ _).trans (add_le_add hmain_part hbnd_part)
  have hw := psiWeight_bounds hp
  have hfact : (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, termFun T s p) - mainIntegrand p =
      psiWeight p * ((1 / T) * Ssum - (3 / Real.pi) / Real.sqrt (p.1 * p.2)) := by
    rw [hsum_eq, mainIntegrand]
    ring
  rw [hfact, abs_mul, abs_of_nonneg hw.1]
  exact mul_le_mul hw.2 htri (abs_nonneg _) (by positivity)

open scoped MeasureTheory in
private lemma fiberIntegral_term_eq
    (η : ℝ → ℝ) (hη_meas : Measurable η) (hη_nonneg : ∀ u : ℝ, 0 ≤ η u)
    (hη_bdd : ∃ M : ℝ, ∀ u : ℝ, η u ≤ M)
    (hη_supp : ∀ u : ℝ, u ∉ Set.Ioc (0 : ℝ) 2 → η u = 0)
    {X T : ℝ} (hX : 0 < X) (hT : 4 ≤ T)
    {s : ℕ} (hs : s ∈ Finset.Ico 1 ⌈2 * T⌉₊) :
    (1 / 2 : ℝ) * (sigmaGlobal s * fiberIntegral X T s η) =
      ((∫ D in Set.Ioi (0 : ℝ), η D) * X) *
        ((9 / Real.pi ^ 3) * (∫ p in boxQ, termFun T s p)) := by
  obtain ⟨hs1, hs2⟩ := Finset.mem_Ico.mp hs
  have hs_lt : (s : ℝ) < 2 * T := Nat.lt_ceil.mp hs2
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hT_pos : 0 < T := by linarith
  obtain ⟨M, hM⟩ := hη_bdd
  have hη_abs : ∃ C : ℝ, ∀ u, |η u| ≤ C :=
    ⟨M, fun u => by rw [abs_of_nonneg (hη_nonneg u)]; exact hM u⟩
  have hsig : sigmaGlobal s = (36 / Real.pi ^ 4) * ((Nat.totient s : ℝ) / (s : ℝ) ^ 6) :=
    sigmaLocal_eq.2.2.2.2 s hs1
  have hfib := (fiberIntegral_eq η hη_abs hη_nonneg hη_meas hη_supp X T hX hT s hs1 hs_lt).2
  set As : Set (ℝ × ℝ) := {p : ℝ × ℝ | (s : ℝ) * Real.sqrt (p.1 * p.2) < T}
  have hAs_meas : MeasurableSet As :=
    measurableSet_lt (measurable_const.mul (measurable_fst.mul measurable_snd).sqrt)
      measurable_const
  set g : ℝ × ℝ → ℝ := fun p =>
    psi p.1 * psi p.2 /
      ((p.1 * p.2) ^ (3 / 2 : ℝ) *
        Real.sqrt (1 - ((s : ℝ) * Real.sqrt (p.1 * p.2) / T) ^ 2))
  have hset : {p : ℝ × ℝ | p.1 ∈ Set.Ioo (1 / 2 : ℝ) 2 ∧ p.2 ∈ Set.Ioo (1 / 2 : ℝ) 2 ∧
      (s : ℝ) * Real.sqrt (p.1 * p.2) < T} = As ∩ boxQ := by
    ext p
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h3, h1, h2⟩, fun ⟨h3, h1, h2⟩ => ⟨h1, h2, h3⟩⟩
  have h_term_eq :
      ((1 / T) * ((Nat.totient s : ℝ) / (s : ℝ))) * (∫ p in As ∩ boxQ, g p) =
        ∫ p in boxQ, termFun T s p := by
    rw [← MeasureTheory.Measure.restrict_restrict hAs_meas,
      ← MeasureTheory.integral_indicator hAs_meas,
      ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_boxQ fun p hp => ?_
    by_cases hmem : p ∈ As
    · rw [Set.indicator_of_mem hmem, termFun, Set.indicator_of_mem hmem]
      simp only [g, psiWeight, totientKernel, pairU, div_div_eq_mul_div]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    · rw [Set.indicator_of_notMem hmem, termFun, Set.indicator_of_notMem hmem, mul_zero]
  rw [hsig, hfib]
  change (1 / 2 : ℝ) * (((36 / Real.pi ^ 4) * ((Nat.totient s : ℝ) / (s : ℝ) ^ 6)) *
      ((∫ D in Set.Ioi (0 : ℝ), η D) * (Real.pi * (s : ℝ) ^ 5 * X / (2 * T)) *
        (∫ p in {p : ℝ × ℝ | p.1 ∈ Set.Ioo (1 / 2 : ℝ) 2 ∧ p.2 ∈ Set.Ioo (1 / 2 : ℝ) 2 ∧
            (s : ℝ) * Real.sqrt (p.1 * p.2) < T}, g p))) = _
  rw [hset, ← h_term_eq]
  field_simp [Real.pi_ne_zero, hs_pos.ne', hT_pos.ne']
  ring

theorem main_term_sum_asymp :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X T : ℝ), 0 < X → 4 ≤ T →
        ∀ (η : ℝ → ℝ),
          Measurable η →
          (∀ u : ℝ, 0 ≤ η u) →
          (∃ M : ℝ, ∀ u : ℝ, η u ≤ M) →
          (∀ u : ℝ, u ∉ Set.Ioc (0 : ℝ) 2 → η u = 0) →
          |(1 / 2 : ℝ) *
              (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, sigmaGlobal s * fiberIntegral X T s η) -
            (MeasureTheory.integral
              (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ))) η) *
              (3 / Real.pi ^ 2) * X| ≤
            C *
              (MeasureTheory.integral
                (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ))) η) *
              (X * Real.log T / Real.sqrt T) := by
  obtain ⟨C₁, hC₁, htot⟩ := sum_totient_weighted_asymp
  obtain ⟨C₂, hC₂, hbnd⟩ := boundary_frac_part_integral_bound
  set Mψ := sSup (Set.range psi)
  have hM_pos : 0 < Mψ := psi_integral_eq.2.2.2.1
  refine ⟨(9 / Real.pi ^ 3) * (8 * Mψ ^ 2) * (9 * C₁ + (3 / 2) * C₂), by positivity, ?_⟩
  intro X T hX hT η hη_meas hη_nonneg hη_bdd hη_supp
  have := isFiniteMeasure_boxQ
  have hT_pos : 0 < T := by linarith
  set Iη := MeasureTheory.integral
    (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ))) η
  have hIη_nonneg : 0 ≤ Iη := MeasureTheory.integral_nonneg hη_nonneg
  have hsum_rewrite :
      (1 / 2 : ℝ) * (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, sigmaGlobal s * fiberIntegral X T s η) =
        (Iη * X) * ((9 / Real.pi ^ 3) *
          ∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
            MeasureTheory.integral (MeasureTheory.volume.restrict boxQ) (termFun T s)) := by
    rw [Finset.mul_sum]
    have hcongr : ∀ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
        (1 / 2 : ℝ) * (sigmaGlobal s * fiberIntegral X T s η) =
          (Iη * X) * ((9 / Real.pi ^ 3) *
            MeasureTheory.integral (MeasureTheory.volume.restrict boxQ) (termFun T s)) :=
      fun s hs => fiberIntegral_term_eq η hη_meas hη_nonneg hη_bdd hη_supp hX hT hs
    rw [Finset.sum_congr rfl hcongr]
    simp_rw [← Finset.mul_sum]
  obtain ⟨hB_int, hB_le⟩ := boundaryDom_integrableOn_and_bound hbnd hT
  have hpt : ∀ p ∈ boxQ,
      |(∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, termFun T s p) - mainIntegrand p| ≤
        (8 * Mψ ^ 2) * (4 * C₁ * (Real.log T / Real.sqrt T) + boundaryDom T p) :=
    fun p hp => pointwise_diff_bound hC₁ htot hT hp
  set errDom : ℝ × ℝ → ℝ := fun p =>
    (8 * Mψ ^ 2) * (4 * C₁ * (Real.log T / Real.sqrt T) + boundaryDom T p)
  have herrDom_int : MeasureTheory.IntegrableOn errDom boxQ :=
    ((MeasureTheory.integrable_const _).add hB_int).const_mul _
  have hterm_int : ∀ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
      MeasureTheory.IntegrableOn (termFun T s) boxQ := by
    intro s hs
    refine (integrableOn_mainIntegrand.add herrDom_int).mono'
      (measurable_termFun T s).aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_boxQ] with p hp
    rw [Real.norm_of_nonneg (termFun_nonneg hT_pos s hp)]
    have hle_sum : termFun T s p ≤ ∑ t ∈ Finset.Ico 1 ⌈2 * T⌉₊, termFun T t p :=
      Finset.single_le_sum (fun t _ => termFun_nonneg hT_pos t hp) hs
    have habs := le_abs_self ((∑ t ∈ Finset.Ico 1 ⌈2 * T⌉₊, termFun T t p) - mainIntegrand p)
    have hp_err := hpt p hp
    change termFun T s p ≤ mainIntegrand p + errDom p
    linarith
  have hsum_int :
      MeasureTheory.IntegrableOn
        (fun p => ∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, termFun T s p) boxQ :=
    MeasureTheory.integrable_finsetSum _ hterm_int
  have hswap :
      (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
          MeasureTheory.integral (MeasureTheory.volume.restrict boxQ) (termFun T s)) =
        MeasureTheory.integral (MeasureTheory.volume.restrict boxQ)
          (fun p => ∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, termFun T s p) :=
    (MeasureTheory.integral_finsetSum _ hterm_int).symm
  have hmain_const :
      (3 / Real.pi ^ 2 : ℝ) =
        (9 / Real.pi ^ 3) *
          MeasureTheory.integral (MeasureTheory.volume.restrict boxQ) mainIntegrand := by
    rw [integral_mainIntegrand_boxQ]
    field_simp [Real.pi_ne_zero]
    ring
  have hlog_ge_one : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT_pos]
    have := Real.exp_one_lt_d9
    linarith
  have hdiff_le :
      |(9 / Real.pi ^ 3) *
          (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
            MeasureTheory.integral (MeasureTheory.volume.restrict boxQ) (termFun T s)) -
        3 / Real.pi ^ 2| ≤
        (9 / Real.pi ^ 3) * (8 * Mψ ^ 2) * (9 * C₁ + (3 / 2) * C₂) *
          (Real.log T / Real.sqrt T) := by
    rw [hswap, hmain_const, ← mul_sub,
      ← MeasureTheory.integral_sub hsum_int integrableOn_mainIntegrand,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 9 / Real.pi ^ 3)]
    have h1 :
        |MeasureTheory.integral (MeasureTheory.volume.restrict boxQ)
            (fun p => (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, termFun T s p) - mainIntegrand p)| ≤
          MeasureTheory.integral (MeasureTheory.volume.restrict boxQ) errDom := by
      refine (MeasureTheory.abs_integral_le_integral_abs).trans ?_
      refine MeasureTheory.integral_mono_ae (hsum_int.sub integrableOn_mainIntegrand).abs
        herrDom_int ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_boxQ] with p hp
      exact hpt p hp
    have h2 :
        MeasureTheory.integral (MeasureTheory.volume.restrict boxQ) errDom ≤
          (8 * Mψ ^ 2) * (9 * C₁ + (3 / 2) * C₂) * (Real.log T / Real.sqrt T) := by
      have hcalc :
          MeasureTheory.integral (MeasureTheory.volume.restrict boxQ) errDom =
            (8 * Mψ ^ 2) *
              ((9 / 4 : ℝ) * (4 * C₁ * (Real.log T / Real.sqrt T)) +
                MeasureTheory.integral (MeasureTheory.volume.restrict boxQ) (boundaryDom T)) := by
        simp only [errDom]
        rw [MeasureTheory.integral_const_mul,
          MeasureTheory.integral_add (MeasureTheory.integrable_const _) hB_int,
          MeasureTheory.setIntegral_const, smul_eq_mul, volume_real_boxQ]
      rw [hcalc]
      have hB_le' :
          MeasureTheory.integral (MeasureTheory.volume.restrict boxQ) (boundaryDom T) ≤
            (3 / 2) * C₂ * (Real.log T / Real.sqrt T) := by
        calc MeasureTheory.integral (MeasureTheory.volume.restrict boxQ) (boundaryDom T)
            ≤ (3 / 2) * C₂ / Real.sqrt T := hB_le
          _ = (3 / 2) * C₂ * (1 / Real.sqrt T) := by ring
          _ ≤ (3 / 2) * C₂ * (Real.log T / Real.sqrt T) := by
              gcongr
      calc (8 * Mψ ^ 2) *
              ((9 / 4 : ℝ) * (4 * C₁ * (Real.log T / Real.sqrt T)) +
                MeasureTheory.integral (MeasureTheory.volume.restrict boxQ) (boundaryDom T))
          ≤ (8 * Mψ ^ 2) *
              ((9 / 4 : ℝ) * (4 * C₁ * (Real.log T / Real.sqrt T)) +
                (3 / 2) * C₂ * (Real.log T / Real.sqrt T)) := by
            gcongr
        _ = (8 * Mψ ^ 2) * (9 * C₁ + (3 / 2) * C₂) * (Real.log T / Real.sqrt T) := by ring
    calc (9 / Real.pi ^ 3) *
            |MeasureTheory.integral (MeasureTheory.volume.restrict boxQ)
              (fun p => (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, termFun T s p) - mainIntegrand p)|
        ≤ (9 / Real.pi ^ 3) *
            ((8 * Mψ ^ 2) * (9 * C₁ + (3 / 2) * C₂) * (Real.log T / Real.sqrt T)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = (9 / Real.pi ^ 3) * (8 * Mψ ^ 2) * (9 * C₁ + (3 / 2) * C₂) *
            (Real.log T / Real.sqrt T) := by ring
  rw [hsum_rewrite]
  have hLHS :
      (Iη * X) * ((9 / Real.pi ^ 3) *
          ∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
            MeasureTheory.integral (MeasureTheory.volume.restrict boxQ) (termFun T s)) -
        Iη * (3 / Real.pi ^ 2) * X =
      (Iη * X) * ((9 / Real.pi ^ 3) *
          (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
            MeasureTheory.integral (MeasureTheory.volume.restrict boxQ) (termFun T s)) -
        3 / Real.pi ^ 2) := by
    ring
  have hRHS :
      (9 / Real.pi ^ 3) * (8 * Mψ ^ 2) * (9 * C₁ + (3 / 2) * C₂) * Iη *
          (X * Real.log T / Real.sqrt T) =
      (Iη * X) * ((9 / Real.pi ^ 3) * (8 * Mψ ^ 2) * (9 * C₁ + (3 / 2) * C₂) *
          (Real.log T / Real.sqrt T)) := by
    ring
  rw [hLHS, hRHS, abs_mul, abs_of_nonneg (mul_nonneg hIη_nonneg hX.le)]
  exact mul_le_mul_of_nonneg_left hdiff_le (mul_nonneg hIη_nonneg hX.le)

end Cl3DhN2Lattice
end
