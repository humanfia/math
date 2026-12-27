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
import Formal.Cl3DhN2Lattice.D_rescaled
import Formal.Cl3DhN2Lattice.L_psi_props
import Formal.Cl3DhN2Lattice.L_compact_support
import Formal.Cl3DhN2Lattice.L_angular
import Formal.Cl3DhN2Lattice.D_disc
import Formal.Cl3DhN2Lattice.D_quad_field
import Formal.Cl3DhN2Lattice.D_quad_order
import Formal.Cl3DhN2Lattice.D_valid

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

open MeasureTheory in
open scoped MeasureTheory ENNReal in
private lemma lintegral_scale_1d {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x : ℝ, f x = ENNReal.ofReal a * ∫⁻ u : ℝ, f (a * u) := by
  let e : ℝ ≃ᵐ ℝ :=
    { toFun := fun u => a * u
      invFun := fun x => a⁻¹ * x
      left_inv := fun u => by field_simp
      right_inv := fun x => by field_simp
      measurable_toFun := measurable_const.mul measurable_id
      measurable_invFun := measurable_const.mul measurable_id }
  have hmap : Measure.map e (volume : Measure ℝ) = ENNReal.ofReal a⁻¹ • (volume : Measure ℝ) := by
    ext s hs
    rw [Measure.map_apply e.measurable hs, Measure.smul_apply, smul_eq_mul]
    have hpre := Real.volume_preimage_mul_left ha.ne' s
    rw [abs_of_pos (inv_pos.mpr ha)] at hpre
    exact hpre
  have h1 : ∫⁻ u : ℝ, f (a * u) = ENNReal.ofReal a⁻¹ * ∫⁻ x : ℝ, f x := by
    calc
      ∫⁻ u : ℝ, f (a * u) = ∫⁻ x : ℝ, f x ∂(Measure.map e volume) :=
        (lintegral_map_equiv f e).symm
      _ = ENNReal.ofReal a⁻¹ * ∫⁻ x : ℝ, f x := by
        rw [hmap, lintegral_smul_measure, smul_eq_mul]
  rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne',
    ENNReal.ofReal_one, one_mul]

open MeasureTheory in
open scoped MeasureTheory ENNReal in
private lemma lintegral_affine_1d {a : ℝ} (ha : 0 < a) (b : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ t : ℝ, f t = ENNReal.ofReal a⁻¹ * ∫⁻ u : ℝ, f ((u - b) / a) := by
  have hsub : ∫⁻ u : ℝ, f ((u - b) / a) = ∫⁻ u : ℝ, f (u / a) :=
    lintegral_sub_right_eq_self (fun u => f (u / a)) b
  rw [hsub, lintegral_scale_1d ha (fun u => f (u / a)), ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le), inv_mul_cancel₀ ha.ne',
    ENNReal.ofReal_one, one_mul]
  refine lintegral_congr fun u => ?_
  rw [mul_div_cancel_left₀ u ha.ne']

open MeasureTheory in
open scoped MeasureTheory ENNReal in
private lemma lintegral_Ioi_scale_1d {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ≥0∞) :
    ∫⁻ v in Set.Ioi (0 : ℝ), f v =
      ENNReal.ofReal a * ∫⁻ u in Set.Ioi (0 : ℝ), f (a * u) := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
    lintegral_scale_1d ha]
  congr 1
  refine lintegral_congr fun u => ?_
  by_cases hu : 0 < u
  · have hau : 0 < a * u := mul_pos ha hu
    simp [Set.indicator, hu, hau]
  · have hau : ¬ 0 < a * u := fun h => hu (pos_of_mul_pos_right h ha.le)
    simp [Set.indicator, hu, hau]

open MeasureTheory in
open scoped MeasureTheory ENNReal in
private lemma lintegral_eq_two_mul_Ioi_of_even (f : ℝ → ℝ≥0∞) (hf : ∀ x, f (-x) = f x) :
    ∫⁻ x : ℝ, f x = 2 * ∫⁻ x in Set.Ioi (0 : ℝ), f x := by
  have hcompl : (volume : Measure ℝ).restrict ({0} : Set ℝ)ᶜ = volume := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    simp
  have hunion : Set.Iio (0 : ℝ) ∪ Set.Ioi 0 = ({0} : Set ℝ)ᶜ := by
    ext x
    simp
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi 0) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    rw [Set.mem_Iio] at h1
    rw [Set.mem_Ioi] at h2
    linarith
  have hIio : ∫⁻ x in Set.Iio (0 : ℝ), f x = ∫⁻ x in Set.Ioi (0 : ℝ), f x := by
    rw [← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_neg_eq_self]
    refine lintegral_congr fun x => ?_
    by_cases hx : 0 < x
    · have hnx : -x < 0 := neg_lt_zero.mpr hx
      simp [Set.indicator, hx, hnx, hf]
    · have hnx : ¬ -x < 0 := fun h => hx (neg_lt_zero.mp h)
      simp [Set.indicator, hx, hnx]
  calc
    ∫⁻ x : ℝ, f x = ∫⁻ x in ({0} : Set ℝ)ᶜ, f x := by rw [hcompl]
    _ = ∫⁻ x in Set.Iio (0 : ℝ) ∪ Set.Ioi 0, f x := by rw [hunion]
    _ = (∫⁻ x in Set.Iio (0 : ℝ), f x) + (∫⁻ x in Set.Ioi (0 : ℝ), f x) := by
      rw [Measure.restrict_union hdisj measurableSet_Ioi, lintegral_add_measure]
    _ = 2 * ∫⁻ x in Set.Ioi (0 : ℝ), f x := by
      rw [hIio, two_mul]

open MeasureTheory in
open scoped MeasureTheory ENNReal in
private lemma lintegral_scale_fin4 {c : ℝ} (hc : 0 < c) (f : (Fin 4 → ℝ) → ℝ≥0∞) :
    ∫⁻ x : Fin 4 → ℝ, f x = ENNReal.ofReal (c ^ 4) * ∫⁻ V : Fin 4 → ℝ, f (c • V) := by
  let e : (Fin 4 → ℝ) ≃ᵐ (Fin 4 → ℝ) :=
    { toFun := fun V => c • V
      invFun := fun x => c⁻¹ • x
      left_inv := fun V => by simp [smul_smul, hc.ne']
      right_inv := fun x => by simp [smul_smul, hc.ne']
      measurable_toFun := measurable_const_smul c
      measurable_invFun := measurable_const_smul c⁻¹ }
  have hvol :
      ENNReal.ofReal (c ^ 4) • Measure.map e (volume : Measure (Fin 4 → ℝ)) =
        (volume : Measure (Fin 4 → ℝ)) := by
    change ENNReal.ofReal (c ^ 4) • Measure.map e (volume : Measure (Fin 4 → ℝ)) =
      Measure.pi (fun _ : Fin 4 => (volume : Measure ℝ))
    symm
    apply Measure.pi_eq
    intro s hs
    rw [Measure.smul_apply, smul_eq_mul,
      Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e ⁻¹' Set.univ.pi s = Set.univ.pi (fun i => (c * ·) ⁻¹' s i) := by
      ext V
      simp [e, Pi.smul_apply, smul_eq_mul]
    rw [hpre]
    have hpi : (volume : Measure (Fin 4 → ℝ)) (Set.univ.pi fun i => (c * ·) ⁻¹' s i) =
        ∏ i : Fin 4, volume ((c * ·) ⁻¹' s i) :=
      Measure.pi_pi (fun _ : Fin 4 => (volume : Measure ℝ)) _
    rw [hpi]
    have hterm : ∀ i : Fin 4, volume ((c * ·) ⁻¹' s i) = ENNReal.ofReal c⁻¹ * volume (s i) := by
      intro i
      have h := Real.volume_preimage_mul_left hc.ne' (s i)
      rw [abs_of_pos (inv_pos.mpr hc)] at h
      exact h
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← mul_assoc, ← ENNReal.ofReal_pow (inv_nonneg.mpr hc.le),
      ← ENNReal.ofReal_mul (pow_nonneg hc.le 4), inv_pow,
      mul_inv_cancel₀ (pow_ne_zero 4 hc.ne'), ENNReal.ofReal_one, one_mul]
  calc
    ∫⁻ x : Fin 4 → ℝ, f x
        = ∫⁻ x : Fin 4 → ℝ, f x ∂(ENNReal.ofReal (c ^ 4) • Measure.map e volume) := by
      rw [hvol]
    _ = ENNReal.ofReal (c ^ 4) * ∫⁻ x : Fin 4 → ℝ, f x ∂(Measure.map e volume) := by
      rw [lintegral_smul_measure, smul_eq_mul]
    _ = ENNReal.ofReal (c ^ 4) * ∫⁻ V : Fin 4 → ℝ, f (c • V) := by
      rw [lintegral_map_equiv f e]
      rfl

open MeasureTheory in
open scoped MeasureTheory ENNReal in
private def fin4ProdEquiv : (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ (Fin 4 → ℝ) where
  toFun p := ![p.1.1, p.1.2, p.2.1, p.2.2]
  invFun V := ((V 0, V 1), (V 2, V 3))
  left_inv p := by
    rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp
  right_inv V := by
    ext i
    fin_cases i <;> simp
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact measurable_fst.comp measurable_fst
    · exact measurable_snd.comp measurable_fst
    · exact measurable_fst.comp measurable_snd
    · exact measurable_snd.comp measurable_snd
  measurable_invFun :=
    ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).prodMk
      ((measurable_pi_apply 2).prodMk (measurable_pi_apply 3))

open MeasureTheory in
open scoped MeasureTheory ENNReal in
private lemma map_fin4ProdEquiv_volume :
    Measure.map fin4ProdEquiv
      (((volume : Measure ℝ).prod volume).prod ((volume : Measure ℝ).prod volume)) =
      (volume : Measure (Fin 4 → ℝ)) := by
  change Measure.map fin4ProdEquiv
      (((volume : Measure ℝ).prod volume).prod ((volume : Measure ℝ).prod volume)) =
    Measure.pi (fun _ : Fin 4 => (volume : Measure ℝ))
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply fin4ProdEquiv.measurable (MeasurableSet.univ_pi hs)]
  have hpre : fin4ProdEquiv ⁻¹' Set.univ.pi s = (s 0 ×ˢ s 1) ×ˢ (s 2 ×ˢ s 3) := by
    ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp [fin4ProdEquiv]
    constructor
    · intro h
      exact ⟨⟨by simpa using h 0, by simpa using h 1⟩,
        by simpa using h 2, by simpa using h 3⟩
    · rintro ⟨⟨h0, h1⟩, h2, h3⟩ i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
  rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_four]
  ac_rfl

open MeasureTheory in
open scoped MeasureTheory ENNReal in
private lemma lintegral_fin4_eq_iter (g : (Fin 4 → ℝ) → ℝ≥0∞) (hg_meas : Measurable g) :
    ∫⁻ V : Fin 4 → ℝ, g V =
      ∫⁻ v₁ : ℝ, ∫⁻ v₂ : ℝ, ∫⁻ t₁ : ℝ, ∫⁻ t₂ : ℝ, g ![v₁, v₂, t₁, t₂] := by
  let ν : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  have hcomp : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => g (fin4ProdEquiv p)) :=
    hg_meas.comp fin4ProdEquiv.measurable
  calc
    ∫⁻ V : Fin 4 → ℝ, g V
        = ∫⁻ V : Fin 4 → ℝ, g V ∂(Measure.map fin4ProdEquiv (ν.prod ν)) := by
          rw [map_fin4ProdEquiv_volume]
    _ = ∫⁻ p : (ℝ × ℝ) × (ℝ × ℝ), g (fin4ProdEquiv p) ∂(ν.prod ν) :=
          lintegral_map_equiv g fin4ProdEquiv
    _ = ∫⁻ p : ℝ × ℝ, (∫⁻ q : ℝ × ℝ, g (fin4ProdEquiv (p, q)) ∂ν) ∂ν :=
          lintegral_prod _ hcomp.aemeasurable
    _ = ∫⁻ v₁ : ℝ, ∫⁻ v₂ : ℝ, ∫⁻ q : ℝ × ℝ, g (fin4ProdEquiv ((v₁, v₂), q)) ∂ν :=
          lintegral_prod _ hcomp.lintegral_prod_right'.aemeasurable
    _ = ∫⁻ v₁ : ℝ, ∫⁻ v₂ : ℝ, ∫⁻ t₁ : ℝ, ∫⁻ t₂ : ℝ, g ![v₁, v₂, t₁, t₂] := by
          refine lintegral_congr fun v₁ => lintegral_congr fun v₂ => ?_
          have hq : Measurable (fun q : ℝ × ℝ => g (fin4ProdEquiv ((v₁, v₂), q))) :=
            hcomp.comp
              ((measurable_const : Measurable fun _ : ℝ × ℝ => (v₁, v₂)).prodMk measurable_id)
          exact lintegral_prod _ hq.aemeasurable

open MeasureTheory in
open scoped MeasureTheory ENNReal in
private lemma lintegral_quad_swap (μ : Measure ℝ) [SigmaFinite μ]
    (K : ℝ → ℝ → ℝ → ℝ → ℝ≥0∞)
    (hK : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => K p.1.1 p.1.2 p.2.1 p.2.2)) :
    ∫⁻ v₁, (∫⁻ v₂, (∫⁻ y, (∫⁻ z, K v₁ v₂ y z ∂μ) ∂μ) ∂μ) ∂μ =
      ∫⁻ z, (∫⁻ y, (∫⁻ v₁, (∫⁻ v₂, K v₁ v₂ y z ∂μ) ∂μ) ∂μ) ∂μ := by
  calc
    ∫⁻ v₁, (∫⁻ v₂, (∫⁻ y, (∫⁻ z, K v₁ v₂ y z ∂μ) ∂μ) ∂μ) ∂μ
        = ∫⁻ v₁, (∫⁻ v₂, (∫⁻ q : ℝ × ℝ, K v₁ v₂ q.1 q.2 ∂(μ.prod μ)) ∂μ) ∂μ := by
          refine lintegral_congr fun v₁ => lintegral_congr fun v₂ => ?_
          have hq : Measurable (fun q : ℝ × ℝ => K v₁ v₂ q.1 q.2) :=
            hK.comp
              ((measurable_const : Measurable fun _ : ℝ × ℝ => (v₁, v₂)).prodMk measurable_id)
          exact (lintegral_prod _ hq.aemeasurable).symm
    _ = ∫⁻ p : ℝ × ℝ, (∫⁻ q : ℝ × ℝ, K p.1 p.2 q.1 q.2 ∂(μ.prod μ)) ∂(μ.prod μ) :=
          (lintegral_prod _ hK.lintegral_prod_right'.aemeasurable).symm
    _ = ∫⁻ q : ℝ × ℝ, (∫⁻ p : ℝ × ℝ, K p.1 p.2 q.1 q.2 ∂(μ.prod μ)) ∂(μ.prod μ) :=
          lintegral_lintegral_swap hK.aemeasurable
    _ = ∫⁻ z, (∫⁻ y, (∫⁻ p : ℝ × ℝ, K p.1 p.2 y z ∂(μ.prod μ)) ∂μ) ∂μ :=
          lintegral_prod_symm _ hK.lintegral_prod_left'.aemeasurable
    _ = ∫⁻ z, (∫⁻ y, (∫⁻ v₁, (∫⁻ v₂, K v₁ v₂ y z ∂μ) ∂μ) ∂μ) ∂μ := by
          refine lintegral_congr fun z => lintegral_congr fun y => ?_
          have hp : Measurable (fun p : ℝ × ℝ => K p.1 p.2 y z) :=
            hK.comp
              (measurable_id.prodMk (measurable_const : Measurable fun _ : ℝ × ℝ => (y, z)))
          exact lintegral_prod _ hp.aemeasurable

open MeasureTheory in
open scoped MeasureTheory ENNReal in
private lemma measurable_rescaledWeight (R : ℝ) {η : ℝ → ℝ} (hη_meas : Measurable η) :
    Measurable (rescaledWeight R η) := by
  have hY : Measurable tildeY := by
    unfold tildeY
    first
      | exact ((measurable_pi_apply 0).pow_const 2).add ((measurable_pi_apply 1).mul (measurable_pi_apply 2))
      | fun_prop
      | measurability
  have hZ : Measurable tildeZ := by
    unfold tildeZ
    first
      | exact ((measurable_pi_apply 1).pow_const 2).add ((measurable_pi_apply 0).mul (measurable_pi_apply 3))
      | fun_prop
      | measurability
  have hR : Measurable tildeR := by
    unfold tildeR
    first
      | exact ((measurable_pi_apply 2).mul (measurable_pi_apply 3)).sub ((measurable_pi_apply 0).mul (measurable_pi_apply 1))
      | fun_prop
      | measurability
  have hD : Measurable tildeD := by
    unfold tildeD
    first
      | exact ((measurable_const.mul hY).mul hZ).sub (hR.pow_const 2)
      | fun_prop
      | measurability
  have hpsi : Measurable psi := psi_integral_eq.1.1.continuous.measurable
  have hset : MeasurableSet {V : Fin 4 → ℝ | 0 < tildeY V ∧ 0 < tildeZ V ∧ 0 < tildeD V} := by
    simpa only [Set.ofPred_and] using
      (measurableSet_lt measurable_const hY).inter
        ((measurableSet_lt measurable_const hZ).inter (measurableSet_lt measurable_const hD))
  have hnum : Measurable (fun V : Fin 4 → ℝ => R * Real.sqrt (tildeD V)) :=
    measurable_const.mul (Real.continuous_sqrt.measurable.comp hD)
  have hbody : Measurable (fun V : Fin 4 → ℝ =>
      η (tildeD V) * psi (R * Real.sqrt (tildeD V) / (2 * tildeY V)) *
        psi (R * Real.sqrt (tildeD V) / (2 * tildeZ V))) :=
    ((hη_meas.comp hD).mul (hpsi.comp (hnum.div (measurable_const.mul hY)))).mul
      (hpsi.comp (hnum.div (measurable_const.mul hZ)))
  unfold rescaledWeight
  exact Measurable.ite hset hbody measurable_const

private lemma rescaledWeight_neg_v1 (R : ℝ) (η : ℝ → ℝ) (v₁ v₂ t₁ t₂ : ℝ) :
    rescaledWeight R η ![-v₁, v₂, t₁, -t₂] = rescaledWeight R η ![v₁, v₂, t₁, t₂] := by
  have hY : tildeY ![-v₁, v₂, t₁, -t₂] = tildeY ![v₁, v₂, t₁, t₂] := by
    simp [tildeY]
  have hZ : tildeZ ![-v₁, v₂, t₁, -t₂] = tildeZ ![v₁, v₂, t₁, t₂] := by
    simp [tildeZ]
  have hR : tildeR ![-v₁, v₂, t₁, -t₂] = -tildeR ![v₁, v₂, t₁, t₂] := by
    simp [tildeR]; ring
  have hD : tildeD ![-v₁, v₂, t₁, -t₂] = tildeD ![v₁, v₂, t₁, t₂] := by
    simp only [tildeD, hY, hZ, hR, neg_sq]
  simp only [rescaledWeight, hY, hZ, hD]

private lemma rescaledWeight_neg_v2 (R : ℝ) (η : ℝ → ℝ) (v₁ v₂ t₁ t₂ : ℝ) :
    rescaledWeight R η ![v₁, -v₂, -t₁, t₂] = rescaledWeight R η ![v₁, v₂, t₁, t₂] := by
  have hY : tildeY ![v₁, -v₂, -t₁, t₂] = tildeY ![v₁, v₂, t₁, t₂] := by
    simp [tildeY]
  have hZ : tildeZ ![v₁, -v₂, -t₁, t₂] = tildeZ ![v₁, v₂, t₁, t₂] := by
    simp [tildeZ]
  have hR : tildeR ![v₁, -v₂, -t₁, t₂] = -tildeR ![v₁, v₂, t₁, t₂] := by
    simp [tildeR]; ring
  have hD : tildeD ![v₁, -v₂, -t₁, t₂] = tildeD ![v₁, v₂, t₁, t₂] := by
    simp only [tildeD, hY, hZ, hR, neg_sq]
  simp only [rescaledWeight, hY, hZ, hD]

private lemma tildeD_normalized {y z A B : ℝ} (hy : 0 < y) (hz : 0 < z) (hA : 0 < A) (hB : 0 < B) :
    let V : Fin 4 → ℝ :=
      ![Real.sqrt y * A, Real.sqrt z * B,
        (y - (Real.sqrt y * A) ^ 2) / (Real.sqrt z * B),
        (z - (Real.sqrt z * B) ^ 2) / (Real.sqrt y * A)]
    tildeY V = y ∧ tildeZ V = z ∧
      tildeD V = y * z * (4 - (1 - A ^ 2 - B ^ 2) ^ 2 / (A ^ 2 * B ^ 2)) := by
  intro V
  have hsy : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  have hsz : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  have hysq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
  have hzsq : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz.le
  have hY : tildeY V = y := by
    simp only [V, tildeY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [mul_div_cancel₀ _ (mul_ne_zero hsz hB.ne')]
    ring
  have hZ : tildeZ V = z := by
    simp only [V, tildeZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    rw [mul_div_cancel₀ _ (mul_ne_zero hsy hA.ne')]
    ring
  have hR_eq :
      tildeR V = y * z * (1 - A ^ 2 - B ^ 2) / (Real.sqrt y * Real.sqrt z * A * B) := by
    simp only [V, tildeR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have h1 : (Real.sqrt y * A) ^ 2 = y * A ^ 2 := by rw [mul_pow, hysq]
    have h2 : (Real.sqrt z * B) ^ 2 = z * B ^ 2 := by rw [mul_pow, hzsq]
    rw [h1, h2]
    calc
      (y - y * A ^ 2) / (Real.sqrt z * B) * ((z - z * B ^ 2) / (Real.sqrt y * A)) -
          Real.sqrt y * A * (Real.sqrt z * B)
          = ((y - y * A ^ 2) * (z - z * B ^ 2) -
              (Real.sqrt y * A) ^ 2 * (Real.sqrt z * B) ^ 2) /
              (Real.sqrt y * Real.sqrt z * A * B) := by
            field_simp [hsy, hsz, hA.ne', hB.ne']
      _ = y * z * (1 - A ^ 2 - B ^ 2) / (Real.sqrt y * Real.sqrt z * A * B) := by
            rw [h1, h2]
            congr 1
            ring
  have hR_sq : tildeR V ^ 2 = y * z * ((1 - A ^ 2 - B ^ 2) ^ 2 / (A ^ 2 * B ^ 2)) := by
    rw [hR_eq, div_pow]
    have hden : (Real.sqrt y * Real.sqrt z * A * B) ^ 2 = y * z * (A ^ 2 * B ^ 2) := by
      calc
        (Real.sqrt y * Real.sqrt z * A * B) ^ 2
            = Real.sqrt y ^ 2 * Real.sqrt z ^ 2 * (A ^ 2 * B ^ 2) := by ring
        _ = y * z * (A ^ 2 * B ^ 2) := by rw [hysq, hzsq]
    rw [hden]
    field_simp [hy.ne', hz.ne', hA.ne', hB.ne']
  have hD : tildeD V = y * z * (4 - (1 - A ^ 2 - B ^ 2) ^ 2 / (A ^ 2 * B ^ 2)) := by
    rw [tildeD, hY, hZ, hR_sq]
    ring
  exact ⟨hY, hZ, hD⟩

open MeasureTheory in
open scoped MeasureTheory ENNReal in
private lemma inner_fiber_eq_angular
    (R : ℝ) (η : ℝ → ℝ) (hη_meas : Measurable η) (hη_nonneg : ∀ u : ℝ, 0 ≤ η u)
    {y z : ℝ} (hy_pos : 0 < y) (hz_pos : 0 < z) :
    4 * ∫⁻ v₁ in Set.Ioi (0 : ℝ), ∫⁻ v₂ in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (rescaledWeight R η
          ![v₁, v₂, (y - v₁ ^ 2) / v₂, (z - v₂ ^ 2) / v₁]) *
        ENNReal.ofReal (v₁ * v₂)⁻¹ =
      ∫⁻ lam in Set.Ioo (0 : ℝ) 4,
        ENNReal.ofReal
          (η (y * z * lam) *
            psi (R * Real.sqrt (y * z * lam) / (2 * y)) *
            psi (R * Real.sqrt (y * z * lam) / (2 * z)) *
            (2 * Real.pi / Real.sqrt (lam * (4 - lam)))) := by
  have hsy_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
  have hsz_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz_pos
  let f : ℝ → ℝ≥0∞ := fun lam =>
    ENNReal.ofReal
      (η (y * z * lam) *
        psi (R * Real.sqrt (y * z * lam) / (2 * y)) *
        psi (R * Real.sqrt (y * z * lam) / (2 * z)))
  have hpsi_meas : Measurable psi := psi_integral_eq.1.1.continuous.measurable
  have hpsi_nonneg : ∀ u : ℝ, 0 ≤ psi u := psi_integral_eq.1.2
  have hf_meas : Measurable f := by
    have harg : Measurable (fun lam : ℝ => y * z * lam) := measurable_const.mul measurable_id
    have hnum : Measurable (fun lam : ℝ => R * Real.sqrt (y * z * lam)) :=
      measurable_const.mul (Real.continuous_sqrt.measurable.comp harg)
    exact (((hη_meas.comp harg).mul (hpsi_meas.comp (hnum.div_const (2 * y)))).mul
      (hpsi_meas.comp (hnum.div_const (2 * z)))).ennreal_ofReal
  have hAB :
      ∫⁻ v₁ in Set.Ioi (0 : ℝ), ∫⁻ v₂ in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (rescaledWeight R η
            ![v₁, v₂, (y - v₁ ^ 2) / v₂, (z - v₂ ^ 2) / v₁]) *
          ENNReal.ofReal (v₁ * v₂)⁻¹ =
        ∫⁻ A in Set.Ioi (0 : ℝ), ∫⁻ B in Set.Ioi (0 : ℝ),
          Set.indicator (Set.Ioo (0 : ℝ) 4) f
            (4 - (1 - A ^ 2 - B ^ 2) ^ 2 / (A ^ 2 * B ^ 2)) *
          ENNReal.ofReal (1 / (A * B)) := by
    rw [lintegral_Ioi_scale_1d hsy_pos, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with A hA
    have hA_pos : 0 < A := hA
    rw [lintegral_Ioi_scale_1d hsz_pos,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hBne_ae : ∀ᵐ B ∂(volume.restrict (Set.Ioi (0 : ℝ))), B ≠ Real.sqrt (1 - A ^ 2) := by
      rw [ae_iff]
      simp
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hBne_ae] with B hB hBne
    have hB_pos : 0 < B := hB
    obtain ⟨hY, hZ, hD⟩ := tildeD_normalized hy_pos hz_pos hA_pos hB_pos
    have hjac :
        ENNReal.ofReal (Real.sqrt y) *
          (ENNReal.ofReal (Real.sqrt z) *
            ENNReal.ofReal (Real.sqrt y * A * (Real.sqrt z * B))⁻¹) =
          ENNReal.ofReal (1 / (A * B)) := by
      rw [← ENNReal.ofReal_mul hsz_pos.le, ← ENNReal.ofReal_mul hsy_pos.le]
      congr 1
      field_simp [hsy_pos.ne', hsz_pos.ne', hA_pos.ne', hB_pos.ne']
    have hsq_ne : 1 - A ^ 2 - B ^ 2 ≠ 0 := by
      intro h0
      apply hBne
      have hBsq : B ^ 2 = 1 - A ^ 2 := by linarith
      rw [← hBsq, Real.sqrt_sq hB_pos.le]
    set lam : ℝ := 4 - (1 - A ^ 2 - B ^ 2) ^ 2 / (A ^ 2 * B ^ 2)
    have hlt4 : lam < 4 := by
      have hpos : 0 < (1 - A ^ 2 - B ^ 2) ^ 2 / (A ^ 2 * B ^ 2) :=
        div_pos (sq_pos_of_ne_zero hsq_ne)
          (mul_pos (sq_pos_of_pos hA_pos) (sq_pos_of_pos hB_pos))
      linarith
    have hg_eq :
        ENNReal.ofReal (rescaledWeight R η
          ![Real.sqrt y * A, Real.sqrt z * B,
            (y - (Real.sqrt y * A) ^ 2) / (Real.sqrt z * B),
            (z - (Real.sqrt z * B) ^ 2) / (Real.sqrt y * A)]) =
          Set.indicator (Set.Ioo (0 : ℝ) 4) f lam := by
      simp only [rescaledWeight, hY, hZ, hD]
      have hyz_pos : 0 < y * z := mul_pos hy_pos hz_pos
      by_cases hlam : 0 < lam
      · have hDpos : 0 < y * z * lam := mul_pos hyz_pos hlam
        have hmem : lam ∈ Set.Ioo (0 : ℝ) 4 := ⟨hlam, hlt4⟩
        rw [if_pos ⟨hy_pos, hz_pos, hDpos⟩, Set.indicator_of_mem hmem]
      · have hDpos : ¬ 0 < y * z * lam :=
          fun h => hlam (pos_of_mul_pos_right h hyz_pos.le)
        have hnot : ¬ (0 < y ∧ 0 < z ∧ 0 < y * z * lam) := fun h => hDpos h.2.2
        have hnotmem : lam ∉ Set.Ioo (0 : ℝ) 4 := fun h => hlam h.1
        simp [hnot, hnotmem]
    calc
      ENNReal.ofReal (Real.sqrt y) *
          (ENNReal.ofReal (Real.sqrt z) *
            (ENNReal.ofReal (rescaledWeight R η
              ![Real.sqrt y * A, Real.sqrt z * B,
                (y - (Real.sqrt y * A) ^ 2) / (Real.sqrt z * B),
                (z - (Real.sqrt z * B) ^ 2) / (Real.sqrt y * A)]) *
              ENNReal.ofReal (Real.sqrt y * A * (Real.sqrt z * B))⁻¹))
          = ENNReal.ofReal (rescaledWeight R η
              ![Real.sqrt y * A, Real.sqrt z * B,
                (y - (Real.sqrt y * A) ^ 2) / (Real.sqrt z * B),
                (z - (Real.sqrt z * B) ^ 2) / (Real.sqrt y * A)]) *
              (ENNReal.ofReal (Real.sqrt y) *
                (ENNReal.ofReal (Real.sqrt z) *
                  ENNReal.ofReal (Real.sqrt y * A * (Real.sqrt z * B))⁻¹)) := by
            ac_rfl
      _ = Set.indicator (Set.Ioo (0 : ℝ) 4) f lam * ENNReal.ofReal (1 / (A * B)) := by
            rw [hg_eq, hjac]
  rw [hAB, angular_pushforward_integral f hf_meas]
  refine lintegral_congr fun lam => ?_
  dsimp only [f]
  have hnonneg :
      0 ≤ η (y * z * lam) *
        psi (R * Real.sqrt (y * z * lam) / (2 * y)) *
        psi (R * Real.sqrt (y * z * lam) / (2 * z)) :=
    mul_nonneg (mul_nonneg (hη_nonneg _) (hpsi_nonneg _)) (hpsi_nonneg _)
  rw [← ENNReal.ofReal_mul hnonneg]

open MeasureTheory in
open scoped MeasureTheory ENNReal in
private lemma rescaledWeight_quadrant_reduction
    (R : ℝ) (η : ℝ → ℝ) (hη_meas : Measurable η) (hη_nonneg : ∀ u : ℝ, 0 ≤ η u) :
    ∫⁻ V : Fin 4 → ℝ, ENNReal.ofReal (rescaledWeight R η V) =
      ∫⁻ z in Set.Ioi (0 : ℝ),
        ∫⁻ y in Set.Ioi (0 : ℝ),
          ∫⁻ lam in Set.Ioo (0 : ℝ) 4,
            ENNReal.ofReal
              (η (y * z * lam) *
                psi (R * Real.sqrt (y * z * lam) / (2 * y)) *
                psi (R * Real.sqrt (y * z * lam) / (2 * z)) *
                (2 * Real.pi / Real.sqrt (lam * (4 - lam)))) := by
  let g : (Fin 4 → ℝ) → ℝ≥0∞ := fun V => ENNReal.ofReal (rescaledWeight R η V)
  have hg_meas : Measurable g := (measurable_rescaledWeight R hη_meas).ennreal_ofReal
  let h : ℝ → ℝ → ℝ≥0∞ := fun v₁ v₂ => ∫⁻ t₁ : ℝ, ∫⁻ t₂ : ℝ, g ![v₁, v₂, t₁, t₂]
  have h_iter : ∫⁻ V : Fin 4 → ℝ, g V = ∫⁻ v₁ : ℝ, ∫⁻ v₂ : ℝ, h v₁ v₂ :=
    lintegral_fin4_eq_iter g hg_meas
  have h_even_v2 : ∀ v₁ v₂ : ℝ, h v₁ (-v₂) = h v₁ v₂ := by
    intro v₁ v₂
    dsimp only [h]
    rw [← lintegral_neg_eq_self (fun t₁ => ∫⁻ t₂ : ℝ, g ![v₁, -v₂, t₁, t₂])]
    refine lintegral_congr fun t₁ => lintegral_congr fun t₂ => ?_
    simp only [g, rescaledWeight_neg_v2]
  have h_even_v1 : ∀ v₁ v₂ : ℝ, h (-v₁) v₂ = h v₁ v₂ := by
    intro v₁ v₂
    dsimp only [h]
    refine lintegral_congr fun t₁ => ?_
    rw [← lintegral_neg_eq_self (fun t₂ => g ![-v₁, v₂, t₁, t₂])]
    refine lintegral_congr fun t₂ => ?_
    simp only [g, rescaledWeight_neg_v1]
  have h_quad :
      ∫⁻ v₁ : ℝ, ∫⁻ v₂ : ℝ, h v₁ v₂ =
        4 * ∫⁻ v₁ in Set.Ioi (0 : ℝ), ∫⁻ v₂ in Set.Ioi (0 : ℝ), h v₁ v₂ := by
    have hstep1 : ∀ v₁ : ℝ, ∫⁻ v₂ : ℝ, h v₁ v₂ = 2 * ∫⁻ v₂ in Set.Ioi (0 : ℝ), h v₁ v₂ :=
      fun v₁ => lintegral_eq_two_mul_Ioi_of_even (h v₁) (h_even_v2 v₁)
    simp_rw [hstep1]
    rw [lintegral_const_mul' 2 _ (by simp)]
    rw [lintegral_eq_two_mul_Ioi_of_even (fun v₁ => ∫⁻ v₂ in Set.Ioi (0 : ℝ), h v₁ v₂)
      (fun v₁ => lintegral_congr fun v₂ => h_even_v1 v₁ v₂)]
    rw [← mul_assoc, show (2 : ℝ≥0∞) * 2 = 4 by norm_num]
  let K : ℝ → ℝ → ℝ → ℝ → ℝ≥0∞ := fun v₁ v₂ y z =>
    g ![v₁, v₂, (y - v₁ ^ 2) / v₂, (z - v₂ ^ 2) / v₁] * ENNReal.ofReal (v₁ * v₂)⁻¹
  have h_sub :
      ∫⁻ v₁ in Set.Ioi (0 : ℝ), ∫⁻ v₂ in Set.Ioi (0 : ℝ), h v₁ v₂ =
        ∫⁻ v₁ in Set.Ioi (0 : ℝ), ∫⁻ v₂ in Set.Ioi (0 : ℝ),
          ∫⁻ y in Set.Ioi (0 : ℝ), ∫⁻ z in Set.Ioi (0 : ℝ), K v₁ v₂ y z := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v₁ hv₁
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v₂ hv₂
    have hv₁_pos : 0 < v₁ := hv₁
    have hv₂_pos : 0 < v₂ := hv₂
    have h1 : h v₁ v₂ = ∫⁻ y : ℝ, ∫⁻ z : ℝ, K v₁ v₂ y z := by
      calc
        h v₁ v₂
            = ∫⁻ t₁ : ℝ, ENNReal.ofReal v₁⁻¹ *
                ∫⁻ z : ℝ, g ![v₁, v₂, t₁, (z - v₂ ^ 2) / v₁] := by
              refine lintegral_congr fun t₁ => ?_
              exact lintegral_affine_1d hv₁_pos (v₂ ^ 2) (fun t₂ => g ![v₁, v₂, t₁, t₂])
        _ = ENNReal.ofReal v₁⁻¹ *
              ∫⁻ t₁ : ℝ, ∫⁻ z : ℝ, g ![v₁, v₂, t₁, (z - v₂ ^ 2) / v₁] :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal v₁⁻¹ *
              (ENNReal.ofReal v₂⁻¹ *
                ∫⁻ y : ℝ, ∫⁻ z : ℝ, g ![v₁, v₂, (y - v₁ ^ 2) / v₂, (z - v₂ ^ 2) / v₁]) := by
              congr 1
              exact lintegral_affine_1d hv₂_pos (v₁ ^ 2)
                (fun t₁ => ∫⁻ z : ℝ, g ![v₁, v₂, t₁, (z - v₂ ^ 2) / v₁])
        _ = ENNReal.ofReal (v₁ * v₂)⁻¹ *
              ∫⁻ y : ℝ, ∫⁻ z : ℝ, g ![v₁, v₂, (y - v₁ ^ 2) / v₂, (z - v₂ ^ 2) / v₁] := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hv₁_pos.le), ← mul_inv]
        _ = ∫⁻ y : ℝ, ∫⁻ z : ℝ, K v₁ v₂ y z := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine lintegral_congr fun y => ?_
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine lintegral_congr fun z => ?_
              simp only [K, mul_comm]
    rw [h1]
    have hK_zero_z : ∀ y z : ℝ, ¬ 0 < z → K v₁ v₂ y z = 0 := by
      intro y z hz
      have hZ : tildeZ ![v₁, v₂, (y - v₁ ^ 2) / v₂, (z - v₂ ^ 2) / v₁] = z := by
        simp only [tildeZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
        rw [mul_div_cancel₀ _ hv₁_pos.ne']
        ring
      simp [K, g, rescaledWeight, hZ, hz]
    have hK_zero_y : ∀ y z : ℝ, ¬ 0 < y → K v₁ v₂ y z = 0 := by
      intro y z hy
      have hY : tildeY ![v₁, v₂, (y - v₁ ^ 2) / v₂, (z - v₂ ^ 2) / v₁] = y := by
        simp only [tildeY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        rw [mul_div_cancel₀ _ hv₂_pos.ne']
        ring
      simp [K, g, rescaledWeight, hY, hy]
    calc
      ∫⁻ y : ℝ, ∫⁻ z : ℝ, K v₁ v₂ y z
          = ∫⁻ y : ℝ, ∫⁻ z in Set.Ioi (0 : ℝ), K v₁ v₂ y z := by
            refine lintegral_congr fun y => ?_
            rw [← lintegral_indicator measurableSet_Ioi]
            refine lintegral_congr fun z => ?_
            by_cases hz : 0 < z
            · simp [Set.indicator, hz]
            · simp [Set.indicator, hz, hK_zero_z y z hz]
      _ = ∫⁻ y in Set.Ioi (0 : ℝ), ∫⁻ z in Set.Ioi (0 : ℝ), K v₁ v₂ y z := by
            rw [← lintegral_indicator measurableSet_Ioi]
            refine lintegral_congr fun y => ?_
            by_cases hy : 0 < y
            · simp [Set.indicator, hy]
            · have h0 : ∀ z, K v₁ v₂ y z = 0 := fun z => hK_zero_y y z hy
              simp [Set.indicator, hy, h0]
  have hK_meas : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => K p.1.1 p.1.2 p.2.1 p.2.2) := by
    have hmv1 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.1) :=
      measurable_fst.comp measurable_fst
    have hmv2 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.2) :=
      measurable_snd.comp measurable_fst
    have hmy : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.1) :=
      measurable_fst.comp measurable_snd
    have hmz : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.2) :=
      measurable_snd.comp measurable_snd
    have hvec : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        ![p.1.1, p.1.2, (p.2.1 - p.1.1 ^ 2) / p.1.2, (p.2.2 - p.1.2 ^ 2) / p.1.1]) := by
      refine measurable_pi_iff.mpr fun i => ?_
      fin_cases i
      · exact hmv1
      · exact hmv2
      · exact (hmy.sub (hmv1.pow_const 2)).div hmv2
      · exact (hmz.sub (hmv2.pow_const 2)).div hmv1
    exact (hg_meas.comp hvec).mul ((hmv1.mul hmv2).inv.ennreal_ofReal)
  have h_swap := lintegral_quad_swap (volume.restrict (Set.Ioi (0 : ℝ))) K hK_meas
  change ∫⁻ V : Fin 4 → ℝ, g V = _
  rw [h_iter, h_quad, h_sub, h_swap, ← lintegral_const_mul' 4 _ (by simp)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  rw [← lintegral_const_mul' 4 _ (by simp)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact inner_fiber_eq_angular R η hη_meas hη_nonneg hy hz

theorem fiberIntegral_quadrant_reduction
    (η : ℝ → ℝ) (hη_meas : Measurable η) (hη_nonneg : ∀ u : ℝ, 0 ≤ η u)
    (hη_bdd : ∃ C : ℝ, ∀ u : ℝ, η u ≤ C)
    (hη_supp : ∀ u : ℝ, u ∉ Set.Ioc (0 : ℝ) 2 → η u = 0)
    (X T : ℝ) (hX : 0 < X) (hT : 0 < T)
    (s : ℕ) (hs_ge : 1 ≤ s) (hs_lt : (s : ℝ) < 2 * T) :
    MeasureTheory.lintegral (MeasureTheory.volume : MeasureTheory.Measure (Fin 4 → ℝ))
      (fun x => ENNReal.ofReal (archWeight X T s η x)) =
      ENNReal.ofReal ((s : ℝ) ^ 6 * X / T ^ 2) *
        MeasureTheory.lintegral
          (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
          (fun z =>
            MeasureTheory.lintegral
              (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
              (fun y =>
                MeasureTheory.lintegral
                  (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioo (0 : ℝ) 4))
                  (fun lam =>
                    ENNReal.ofReal
                      (η (y * z * lam) *
                        psi ((T / (s : ℝ)) * Real.sqrt (y * z * lam) / (2 * y)) *
                        psi ((T / (s : ℝ)) * Real.sqrt (y * z * lam) / (2 * z)) *
                        (2 * Real.pi / Real.sqrt (lam * (4 - lam))))))) := by
  have _ := hη_bdd
  have _ := hs_lt
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  let c : ℝ := (s : ℝ) ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ)
  have hc_pos : 0 < c := by positivity
  have hc_pow : c ^ 4 = (s : ℝ) ^ 6 * X := by
    dsimp only [c]
    rw [mul_pow, ← Real.rpow_natCast ((s : ℝ) ^ _), ← Real.rpow_natCast (X ^ _),
      ← Real.rpow_mul hs_pos.le, ← Real.rpow_mul hX.le]
    have h1 : (3 / 2 : ℝ) * (4 : ℕ) = (6 : ℕ) := by norm_num
    have h2 : (1 / 4 : ℝ) * (4 : ℕ) = 1 := by norm_num
    rw [h1, h2, Real.rpow_natCast, Real.rpow_one]
  have hrescale : ∀ V : Fin 4 → ℝ,
      archWeight X T s η (c • V) = (T ^ 2)⁻¹ * rescaledWeight (T / (s : ℝ)) η V := by
    intro V
    have h := (rescaledWeight_support_bound X T s η hX hT hs_ge hη_nonneg hη_supp).1 V
    dsimp only [c]
    rw [h, inv_mul_cancel_left₀ (pow_ne_zero 2 hT.ne')]
  rw [lintegral_scale_fin4 hc_pos]
  have hfun :
      (fun V : Fin 4 → ℝ => ENNReal.ofReal (archWeight X T s η (c • V))) =
        fun V : Fin 4 → ℝ =>
          ENNReal.ofReal (T ^ 2)⁻¹ * ENNReal.ofReal (rescaledWeight (T / (s : ℝ)) η V) := by
    funext V
    rw [hrescale V, ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg T))]
  rw [hfun, MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (pow_nonneg hc_pos.le 4), hc_pow, ← div_eq_mul_inv,
    rescaledWeight_quadrant_reduction (T / (s : ℝ)) η hη_meas hη_nonneg]

end Cl3DhN2Lattice
end
