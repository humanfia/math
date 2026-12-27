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
import Formal.Cl3DhN2Lattice.D_syzygy
import Formal.Cl3DhN2Lattice.D_padic_meas
import Formal.Cl3DhN2Lattice.D_local_quad
import Formal.Cl3DhN2Lattice.D_local_U
import Formal.Cl3DhN2Lattice.D_local_Ip
import Formal.Cl3DhN2Lattice.L_syzygy_a
import Formal.Cl3DhN2Lattice.L_padic_linear_measure
import Formal.Cl3DhN2Lattice.L_local_order_membership
import Formal.Cl3DhN2Lattice.L_sigma_fiber_bij
import Formal.Cl3DhN2Lattice.L_sigma_cov_raw

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma padicInt_coe_inj {p : ℕ} [Fact p.Prime] {a b : PadicInt p}
    (h : (a : Padic p) = (b : Padic p)) : a = b :=
  Subtype.ext h

private lemma padicInt_coe_natCast (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ((n : PadicInt p) : Padic p) = (n : Padic p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ, PadicInt.coe_add, PadicInt.coe_one, ih]

private lemma padicInt_coe_two (p : ℕ) [Fact p.Prime] :
    ((2 : PadicInt p) : Padic p) = (2 : Padic p) := by
  rw [show (2 : PadicInt p) = 1 + 1 by norm_num, PadicInt.coe_add, PadicInt.coe_one]
  norm_num

private lemma norm_two_padicInt (p : ℕ) [Fact p.Prime] :
    ‖(2 : PadicInt p)‖ = if p = 2 then (2 : ℝ)⁻¹ else 1 := by
  have hp : p.Prime := Fact.out
  split_ifs with hp2
  · subst hp2
    rw [PadicInt.norm_def, padicInt_coe_two]
    simpa using (Padic.norm_p (p := 2))
  · have hndvd : ¬ p ∣ 2 := fun h => hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) h) hp.two_le)
    have hcop : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr hndvd
    have hle : ∀ n : ℕ, (1 : ℝ) ≤ ((p : ℝ)⁻¹) ^ n + ‖(2 : PadicInt p)‖ := by
      intro n
      have hgcd : (p ^ n).gcd 2 = 1 := hcop.pow_left n
      have hbez : (1 : ℤ) = ((p ^ n : ℕ) : ℤ) * (p ^ n).gcdA 2 + 2 * (p ^ n).gcdB 2 := by
        have h := Nat.gcd_eq_gcd_ab (p ^ n) 2
        rw [hgcd] at h
        simpa using h
      have hbezP : (1 : PadicInt p) =
          (p : PadicInt p) ^ n * ((p ^ n).gcdA 2 : PadicInt p) +
            (2 : PadicInt p) * ((p ^ n).gcdB 2 : PadicInt p) := by
        have h := congrArg (Int.cast : ℤ → PadicInt p) hbez
        simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_pow] using h
      have hnormp : ‖(p : PadicInt p)‖ = (p : ℝ)⁻¹ := by
        rw [PadicInt.norm_def, padicInt_coe_natCast]
        exact Padic.norm_p
      calc (1 : ℝ)
          = ‖(1 : PadicInt p)‖ := norm_one.symm
        _ = ‖(p : PadicInt p) ^ n * ((p ^ n).gcdA 2 : PadicInt p) +
              (2 : PadicInt p) * ((p ^ n).gcdB 2 : PadicInt p)‖ := by rw [← hbezP]
        _ ≤ ‖(p : PadicInt p) ^ n * ((p ^ n).gcdA 2 : PadicInt p)‖ +
              ‖(2 : PadicInt p) * ((p ^ n).gcdB 2 : PadicInt p)‖ := norm_add_le _ _
        _ = ‖(p : PadicInt p)‖ ^ n * ‖((p ^ n).gcdA 2 : PadicInt p)‖ +
              ‖(2 : PadicInt p)‖ * ‖((p ^ n).gcdB 2 : PadicInt p)‖ := by
            rw [norm_mul, norm_mul, norm_pow]
        _ ≤ ((p : ℝ)⁻¹) ^ n * 1 + ‖(2 : PadicInt p)‖ * 1 := by
            rw [hnormp]
            gcongr
            · exact PadicInt.norm_le_one _
            · exact PadicInt.norm_le_one _
        _ = ((p : ℝ)⁻¹) ^ n + ‖(2 : PadicInt p)‖ := by ring
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hlt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
    have htend : Filter.Tendsto (fun n : ℕ => ((p : ℝ)⁻¹) ^ n + ‖(2 : PadicInt p)‖)
        Filter.atTop (nhds (0 + ‖(2 : PadicInt p)‖)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hp_pos.le) hlt1).add
        tendsto_const_nhds
    have hge1 : (1 : ℝ) ≤ ‖(2 : PadicInt p)‖ := by
      simpa only [zero_add] using le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle
    exact le_antisymm (PadicInt.norm_le_one 2) hge1

private lemma norm_two_padic (p : ℕ) [Fact p.Prime] :
    ‖(2 : Padic p)‖ = if p = 2 then (2 : ℝ)⁻¹ else 1 := by
  rw [← padicInt_coe_two p, ← PadicInt.norm_def]
  exact norm_two_padicInt p

private lemma isUnit_two_padicInt (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    IsUnit (2 : PadicInt p) := by
  rw [PadicInt.isUnit_iff, norm_two_padicInt, if_neg hp2]

private lemma padicMeas_pi_one_eq (p : ℕ) [Fact p.Prime] (E : Set (PadicInt p)) :
    padicMeasPi p 1 (Set.univ.pi (fun _ : Fin 1 => E)) = padicMeas p E := by
  unfold padicMeasPi
  rw [MeasureTheory.Measure.pi_pi]
  simp

private lemma padicMeas_mul_image (p : ℕ) [Fact p.Prime] (c : PadicInt p) (hc : c ≠ 0)
    (E : Set (PadicInt p)) (hE : MeasurableSet E) :
    MeasurableSet ((c * ·) '' E) ∧
      padicMeas p ((c * ·) '' E) = ENNReal.ofReal ‖c‖ * padicMeas p E := by
  let A : Matrix (Fin 1) (Fin 1) (PadicInt p) := Matrix.of (fun _ _ => c)
  have hdet : A.det = c := by simp [A]
  have hAdet : A.det ≠ 0 := by rwa [hdet]
  have hE' : MeasurableSet (Set.univ.pi (fun _ : Fin 1 => E)) :=
    MeasurableSet.univ_pi (fun _ => hE)
  have hlin := (padicMeas_linear_image p 1 le_rfl).2.1 A hAdet
    (Set.univ.pi (fun _ : Fin 1 => E)) hE'
  have himg : A.mulVec '' (Set.univ.pi (fun _ : Fin 1 => E)) =
      Set.univ.pi (fun _ : Fin 1 => (c * ·) '' E) := by
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩ i _
      refine ⟨u 0, hu 0 (Set.mem_univ _), ?_⟩
      simp [A, Matrix.mulVec, dotProduct]
    · intro hv
      rcases hv 0 (Set.mem_univ _) with ⟨x, hx, hcx⟩
      refine ⟨fun _ => x, fun _ _ => hx, ?_⟩
      ext i
      fin_cases i
      first
      | simpa [A, Matrix.mulVec, dotProduct] using congrArg (fun z : PadicInt p => (z : Padic p)) hcx
      | simpa [A, Matrix.mulVec, dotProduct] using hcx
  rw [himg, hdet, padicMeas_pi_one_eq, padicMeas_pi_one_eq] at hlin
  refine ⟨?_, hlin.2⟩
  have hpre : (c * ·) '' E =
      (fun x : PadicInt p => (fun _ : Fin 1 => x)) ⁻¹'
        Set.univ.pi (fun _ : Fin 1 => (c * ·) '' E) := by
    ext x
    simp
  rw [hpre]
  refine hlin.1.preimage ?_
  rw [measurable_pi_iff]
  intro i
  exact measurable_id

private lemma padicMeas_singleton (p : ℕ) [Fact p.Prime] (a : PadicInt p) :
    padicMeas p {a} = 0 := by
  have hle : ∀ r : ℕ, padicMeas p {a} ≤ ((p : ENNReal)⁻¹) ^ r := by
    intro r
    let S : Set (PadicInt p) := Set.range (fun x : PadicInt p => a + (p : PadicInt p) ^ r * x)
    have haS : {a} ⊆ S := by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨0, by simp⟩
    have hball := ((padicMeas_linear_image p 1 le_rfl).1.1 (fun _ : Fin 1 => a) r).2.2
    have hseq : Set.univ.pi (fun _ : Fin 1 => S) =
        Set.range (fun x : Fin 1 → PadicInt p =>
          (fun _ : Fin 1 => a) + ((p : PadicInt p) ^ r) • x) := by
      ext v
      constructor
      · intro hv
        rcases hv 0 (Set.mem_univ _) with ⟨x, hx⟩
        refine ⟨fun _ => x, ?_⟩
        ext i
        fin_cases i
        first
        | simpa [Pi.smul_apply, smul_eq_mul] using congrArg (fun z : PadicInt p => (z : Padic p)) hx
        | simpa [Pi.smul_apply, smul_eq_mul] using hx
      · rintro ⟨x, rfl⟩ i _
        fin_cases i
        exact ⟨x 0, by simp [Pi.smul_apply, smul_eq_mul]⟩
    calc padicMeas p {a}
        ≤ padicMeas p S := MeasureTheory.measure_mono haS
      _ = padicMeasPi p 1 (Set.univ.pi (fun _ : Fin 1 => S)) := (padicMeas_pi_one_eq p S).symm
      _ = ((p : ENNReal) ^ (1 * r))⁻¹ := by rw [hseq, hball]
      _ = ((p : ENNReal)⁻¹) ^ r := by rw [one_mul, ENNReal.inv_pow]
  have hp1 : (1 : ENNReal) < (p : ENNReal) := by
    exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlt : (p : ENNReal)⁻¹ < 1 := ENNReal.inv_lt_one.mpr hp1
  have htend : Filter.Tendsto (fun r : ℕ => ((p : ENNReal)⁻¹) ^ r) Filter.atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle) zero_le

private lemma padicMeas_finset (p : ℕ) [Fact p.Prime] (E : Finset (PadicInt p)) :
    padicMeas p (E : Set (PadicInt p)) = 0 := by
  induction E using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.coe_cons, Set.insert_eq]
    exact le_antisymm
      ((MeasureTheory.measure_union_le {a} (s : Set (PadicInt p))).trans
        (by rw [padicMeas_singleton p a, ih, add_zero]))
      zero_le

private lemma padicMeas_restrict_ne_zero (p : ℕ) [Fact p.Prime] :
    (padicMeas p).restrict {x : PadicInt p | x ≠ 0} = padicMeas p := by
  ext s hs
  rw [MeasureTheory.Measure.restrict_apply hs]
  have hdiff : s \ (s ∩ {x : PadicInt p | x ≠ 0}) ⊆ {0} := by
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and, not_not] at hx
    exact hx.2 hx.1
  have hnull : padicMeas p (s \ (s ∩ {x : PadicInt p | x ≠ 0})) = 0 :=
    MeasureTheory.measure_mono_null hdiff (padicMeas_singleton p 0)
  have hle : padicMeas p s ≤ padicMeas p (s ∩ {x : PadicInt p | x ≠ 0}) +
      padicMeas p (s \ (s ∩ {x : PadicInt p | x ≠ 0})) := by
    calc padicMeas p s
        ≤ padicMeas p ((s ∩ {x : PadicInt p | x ≠ 0}) ∪
            (s \ (s ∩ {x : PadicInt p | x ≠ 0}))) :=
          MeasureTheory.measure_mono (fun x hx => by
            by_cases h : x ∈ s ∩ {x : PadicInt p | x ≠ 0}
            · exact Or.inl h
            · exact Or.inr ⟨hx, h⟩)
      _ ≤ _ := MeasureTheory.measure_union_le _ _
  rw [hnull, add_zero] at hle
  exact le_antisymm (MeasureTheory.measure_mono Set.inter_subset_left) hle

private lemma setLIntegral_eq_of_subset_zero {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hts : t ⊆ s)
    (f : α → ENNReal) (hzero : ∀ x ∈ s, x ∉ t → f x = 0) :
    MeasureTheory.lintegral (μ.restrict s) f = MeasureTheory.lintegral (μ.restrict t) f := by
  calc MeasureTheory.lintegral (μ.restrict s) f
      = MeasureTheory.lintegral (μ.restrict s) (Set.indicator t f) := by
        refine MeasureTheory.setLIntegral_congr_fun hs (fun x hx => ?_)
        by_cases hxt : x ∈ t
        · simp [Set.indicator_of_mem hxt]
        · simp [Set.indicator_of_notMem hxt, hzero x hx hxt]
    _ = MeasureTheory.lintegral ((μ.restrict s).restrict t) f :=
        MeasureTheory.lintegral_indicator ht f
    _ = MeasureTheory.lintegral (μ.restrict t) f := by
        rw [MeasureTheory.Measure.restrict_restrict ht, Set.inter_eq_left.mpr hts]

private lemma padicMeas_lintegral_affine (p : ℕ) [Fact p.Prime] (a c : PadicInt p) (hc : c ≠ 0)
    (g : PadicInt p → ENNReal) (hg : Measurable g)
    (hsupp : ∀ r : PadicInt p, r ∉ Set.range (fun x => a + c * x) → g r = 0) :
    MeasureTheory.lintegral (padicMeas p) g =
      ENNReal.ofReal ‖c‖ * MeasureTheory.lintegral (padicMeas p) (fun x => g (a + c * x)) := by
  have hmap : ENNReal.ofReal ‖c‖ • MeasureTheory.Measure.map (c * ·) (padicMeas p) =
      (padicMeas p).restrict (Set.range (c * ·)) := by
    ext s hs
    rw [MeasureTheory.Measure.smul_apply, smul_eq_mul,
      MeasureTheory.Measure.map_apply (continuous_const_mul c).measurable hs,
      MeasureTheory.Measure.restrict_apply hs,
      ← (padicMeas_mul_image p c hc ((c * ·) ⁻¹' s)
        ((continuous_const_mul c).measurable hs)).2,
      Set.image_preimage_eq_inter_range]
  have hrange_meas : MeasurableSet (Set.range (c * ·)) := by
    rw [← Set.image_univ]
    exact (padicMeas_mul_image p c hc Set.univ MeasurableSet.univ).1
  let g' : PadicInt p → ENNReal := fun r => g (a + r)
  have hg' : Measurable g' := hg.comp (continuous_const_add a).measurable
  have htr : MeasureTheory.lintegral (padicMeas p) g = MeasureTheory.lintegral (padicMeas p) g' :=
    (MeasureTheory.lintegral_add_left_eq_self g a).symm
  rw [htr, ← MeasureTheory.Measure.restrict_univ (μ := padicMeas p)]
  rw [setLIntegral_eq_of_subset_zero MeasurableSet.univ hrange_meas (Set.subset_univ _) g'
    (fun r _ hr => hsupp (a + r) (fun ⟨x, hx⟩ => hr ⟨x, add_left_cancel hx⟩))]
  rw [← hmap, MeasureTheory.lintegral_smul_measure,
    MeasureTheory.lintegral_map hg' (continuous_const_mul c).measurable]
  simp only [smul_eq_mul, MeasureTheory.Measure.restrict_univ, g']

private lemma measurableSet_localFundDisc (p : ℕ) [Fact p.Prime] :
    MeasurableSet (localFundDisc p) := by
  rcases (localFundDisc p).eq_empty_or_nonempty with hempty | ⟨D0, hD0⟩
  · rw [hempty]
    exact MeasurableSet.empty
  · rcases (localOrder_mem_iff p D0 hD0).2.2 with ⟨heq, _, _, _, _, hI, _, hS, _, hR, _⟩
    rw [heq]
    exact ((hI.union hS).union hR).measurableSet

private lemma measurableSet_dvd_padicInt (p : ℕ) [Fact p.Prime] (m : PadicInt p) (hm : m ≠ 0) :
    MeasurableSet {y : PadicInt p | y ≠ 0 ∧ y ∣ m} := by
  have heq : {y : PadicInt p | y ≠ 0 ∧ y ∣ m} = {y : PadicInt p | ‖m‖ ≤ ‖y‖} := by
    ext y
    constructor
    · rintro ⟨_, z, rfl⟩
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg y) (PadicInt.norm_le_one z)
    · intro hle
      have hmpos : 0 < ‖m‖ := norm_pos_iff.mpr hm
      have hypos : 0 < ‖y‖ := lt_of_lt_of_le hmpos hle
      have hy : y ≠ 0 := norm_pos_iff.mp hypos
      refine ⟨hy, ?_⟩
      have hqnorm : ‖(m : Padic p) / (y : Padic p)‖ ≤ 1 := by
        rw [norm_div, ← PadicInt.norm_def, ← PadicInt.norm_def]
        exact (div_le_one hypos).mpr hle
      refine ⟨⟨(m : Padic p) / (y : Padic p), hqnorm⟩, ?_⟩
      apply padicInt_coe_inj
      change (m : Padic p) = (y : Padic p) * ((m : Padic p) / (y : Padic p))
      have hyQ : (y : Padic p) ≠ 0 :=
        fun h0 => hy (padicInt_coe_inj (h0.trans PadicInt.coe_zero.symm))
      exact (mul_div_cancel₀ (m : Padic p) hyQ).symm
  rw [heq]
  exact isClosed_le continuous_const continuous_norm |>.measurableSet

private lemma localOrderToAlg_re_im (p : ℕ) [Fact p.Prime] (D x₀ y₀ : PadicInt p) :
    (localOrderToAlg p D ⟨x₀, y₀⟩).re =
      (x₀ : Padic p) + (y₀ : Padic p) * (localOmega p D).re ∧
    (localOrderToAlg p D ⟨x₀, y₀⟩).im =
      (y₀ : Padic p) * (localOmega p D).im := by
  constructor <;> simp [localOrderToAlg, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

private lemma localOrderToAlg_localGamma (p k : ℕ) [Fact p.Prime] (D x₀ : PadicInt p) :
    localOrderToAlg p D (localGamma p k D x₀) =
      ⟨(localR p k D x₀ : Padic p) / 2, ((p ^ k : ℕ) : Padic p) / 2⟩ := by
  classical
  have ⟨hre, him⟩ := localOrderToAlg_re_im p D x₀ (localY0 p k)
  ext
  · rw [localGamma, hre]
    unfold localOmega localY0 localR
    split_ifs with hp2 h3
    · push_cast
      rw [padicInt_coe_two]
      ring
    · push_cast
      rw [padicInt_coe_two]
      ring
    · push_cast
      rw [padicInt_coe_two]
      ring
  · rw [localGamma, him]
    unfold localOmega localY0
    split_ifs with hp2 h3
    · subst hp2
      push_cast
      rw [padicInt_coe_two]
      ring
    · subst hp2
      push_cast
      rw [padicInt_coe_two]
      ring
    · have hinv : (2 : PadicInt p) * Ring.inverse (2 : PadicInt p) = 1 :=
        Ring.mul_inverse_cancel (2 : PadicInt p) (isUnit_two_padicInt p hp2)
      have hinvQ : (2 : Padic p) * ((Ring.inverse (2 : PadicInt p) : PadicInt p) : Padic p) = 1 := by
        have h := congrArg (fun x : PadicInt p => (x : Padic p)) hinv
        rwa [PadicInt.coe_mul, padicInt_coe_two, PadicInt.coe_one] at h
      have hinv_eq : ((Ring.inverse (2 : PadicInt p) : PadicInt p) : Padic p) = (2 : Padic p)⁻¹ :=
        eq_inv_of_mul_eq_one_right hinvQ
      simp only [PadicInt.coe_mul, PadicInt.coe_pow, padicInt_coe_natCast,
        Nat.cast_pow, hinv_eq, mul_one]
      ring

private lemma exists_localR_of_mem_localMaxOrderSet (p k : ℕ) [Fact p.Prime]
    (D r : PadicInt p)
    (hγ : (⟨(r : Padic p) / 2, ((p ^ k : ℕ) : Padic p) / 2⟩ : localQuadAlg p D) ∈
      localMaxOrderSet p D) :
    r ∈ Set.range (localR p k D) := by
  classical
  rcases hγ with ⟨⟨x₀, y₀⟩, heq⟩
  refine ⟨x₀, ?_⟩
  have ⟨hre, him⟩ := localOrderToAlg_re_im p D x₀ y₀
  have hre' : (x₀ : Padic p) + (y₀ : Padic p) * (localOmega p D).re = (r : Padic p) / 2 := by
    rw [← hre, heq]
  have him' : (y₀ : Padic p) * (localOmega p D).im = ((p ^ k : ℕ) : Padic p) / 2 := by
    rw [← him, heq]
  by_cases hp2 : p = 2
  · subst hp2
    by_cases h3 : ∃ m : PadicInt 2, D = 3 + 4 * m
    · have hR : localR 2 k D x₀ = 2 * x₀ + (2 : PadicInt 2) ^ k := by
        simp [localR, h3]
      have hOm : localOmega 2 D = ⟨1 / 2, 1 / 2⟩ := by
        simp [localOmega, h3]
      rw [hOm] at hre' him'
      rw [hR]
      apply padicInt_coe_inj
      change (x₀ : Padic 2) + (y₀ : Padic 2) * (1 / 2) = (r : Padic 2) / 2 at hre'
      change (y₀ : Padic 2) * (1 / 2) = ((2 ^ k : ℕ) : Padic 2) / 2 at him'
      rw [Nat.cast_pow, Nat.cast_ofNat] at him'
      rw [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow, padicInt_coe_two]
      linear_combination 2 * hre' - 2 * him'
    · have hR : localR 2 k D x₀ = 2 * x₀ := by simp [localR, h3]
      have hOm : localOmega 2 D = ⟨0, 1 / 2⟩ := by simp [localOmega, h3]
      rw [hOm] at hre'
      rw [hR]
      apply padicInt_coe_inj
      change (x₀ : Padic 2) + (y₀ : Padic 2) * 0 = (r : Padic 2) / 2 at hre'
      rw [PadicInt.coe_mul, padicInt_coe_two]
      linear_combination 2 * hre'
  · have hR : localR p k D x₀ = 2 * x₀ := by simp [localR, hp2]
    have hOm : localOmega p D = ⟨0, 1⟩ := by simp [localOmega, hp2]
    rw [hOm] at hre'
    rw [hR]
    apply padicInt_coe_inj
    change (x₀ : Padic p) + (y₀ : Padic p) * 0 = (r : Padic p) / 2 at hre'
    rw [PadicInt.coe_mul, padicInt_coe_two]
    linear_combination 2 * hre'

private lemma localR_eq_affine (p k : ℕ) [Fact p.Prime] (D : PadicInt p) :
    ∃ c₀ : PadicInt p, ∀ x₀ : PadicInt p, localR p k D x₀ = c₀ + 2 * x₀ := by
  classical
  by_cases hp2 : p = 2
  · by_cases h3 : ∃ m : PadicInt p, D = 3 + 4 * m
    · refine ⟨(2 : PadicInt p) ^ k, fun x₀ => ?_⟩
      simp [localR, hp2, h3, add_comm]
    · refine ⟨0, fun x₀ => ?_⟩
      simp [localR, hp2, h3]
  · refine ⟨0, fun x₀ => ?_⟩
    simp [localR, hp2]

private lemma tsum_indicator_eq_of_bijOn {α β : Type*} {f : α → β} {s : Set α} {t : Set β}
    (hf : Set.BijOn f s t) {a : α → ENNReal} {b : β → ENNReal}
    (hval : ∀ x ∈ s, a x = b (f x)) :
    tsum (Set.indicator s a) = tsum (Set.indicator t b) := by
  calc tsum (Set.indicator s a)
      = ∑' x : s, a x := (tsum_subtype s a).symm
    _ = ∑' x : s, b (hf.equiv f x) := by
        congr 1
        ext ⟨x, hx⟩
        exact hval x hx
    _ = ∑' y : t, b y := Equiv.tsum_eq (hf.equiv f) (fun y : t => b y)
    _ = tsum (Set.indicator t b) := tsum_subtype t b

private lemma local_const_mul_norm_two (p : ℕ) [Fact p.Prime] :
    ENNReal.ofReal (1 / ‖(4 : Padic p)‖) * ENNReal.ofReal ‖(2 : PadicInt p)‖ = localCpENN p := by
  have h4 : ‖(4 : Padic p)‖ = ‖(2 : Padic p)‖ ^ 2 := by
    have : (4 : Padic p) = (2 : Padic p) ^ 2 := by norm_num
    rw [this, norm_pow]
  rw [h4, norm_two_padic, norm_two_padicInt, localCpENN]
  split_ifs
  · rw [← ENNReal.ofReal_mul (by positivity)]
    norm_num
  · norm_num

private lemma fiber_nonempty_props (p k : ℕ) [Fact p.Prime]
    (D r y v₁ : PadicInt p) (hD : D ∈ localFundDisc p)
    (x : Fin 4 → PadicInt p)
    (hx_open : x ∈ localValidOpen p k)
    (hphi : syzygyPhi ((p ^ k : ℕ) : Padic p) (fun i : Fin 4 => (x i : Padic p)) =
      (fun i : Fin 4 => (![D, r, y, v₁] i : Padic p))) :
    r ∈ Set.range (localR p k D) ∧
      ∀ x₀ : PadicInt p, localR p k D x₀ = r →
        localOrderNorm p D (localGamma p k D x₀) ≠ 0 ∧
        y ∣ localOrderNorm p D (localGamma p k D x₀) := by
  set xQ : Fin 4 → Padic p := fun i => (x i : Padic p)
  set sQ : Padic p := ((p ^ k : ℕ) : Padic p)
  have hD_eq : syzygyD xQ sQ = (D : Padic p) := by
    simpa [syzygyPhi] using congr_fun hphi 0
  have hr_eq : syzygyR xQ sQ = (r : Padic p) := by
    simpa [syzygyPhi] using congr_fun hphi 1
  have hy_eq : syzygyY xQ sQ = (y : Padic p) := by
    simpa [syzygyPhi] using congr_fun hphi 2
  have hsQ : sQ ≠ 0 := by
    dsimp [sQ]
    exact_mod_cast pow_ne_zero k (Fact.out : p.Prime).ne_zero
  rcases hx_open with ⟨hx_val, hne⟩
  have hne4 : xQ 0 * xQ 1 * syzygyY xQ sQ * syzygyZ xQ sQ ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul hne)
  have hzQ_ne : syzygyZ xQ sQ ≠ 0 := right_ne_zero_of_mul hne4
  have hyQ_ne : syzygyY xQ sQ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hne4)
  rcases hx_val with ⟨y', z', r', D', u₁', u₂', w₁', w₂',
    hy', hz', hr', hD', _, _, _, _, _, _, _, hγ', _, _, _⟩
  have hDD' : D' = D := padicInt_coe_inj (hD'.trans hD_eq)
  subst D'
  have hγ_mem : (⟨(r : Padic p) / 2, sQ / 2⟩ : localQuadAlg p D) ∈ localMaxOrderSet p D := by
    change (⟨syzygyR xQ sQ / 2, sQ / 2⟩ : localQuadAlg p D) ∈ localMaxOrderSet p D at hγ'
    rwa [hr_eq] at hγ'
  refine ⟨exists_localR_of_mem_localMaxOrderSet p k D r hγ_mem, ?_⟩
  intro x₀ hx₀
  rcases syzygy_forward xQ sQ hsQ with ⟨_, _, _, _, _, _, _, _, _, _, _, hNγ, _, _, _, _⟩
  have hquad : localQuadNorm (localOrderToAlg p D (localGamma p k D x₀)) =
      syzygyNorm (syzygyGamma xQ sQ) := by
    rw [localOrderToAlg_localGamma, hx₀]
    simp only [localQuadNorm, syzygyNorm, syzygyConj, syzygyGamma,
      QuadraticAlgebra.re_mul, hD_eq, hr_eq, sQ]
    ring
  have hord : localQuadNorm (localOrderToAlg p D (localGamma p k D x₀)) =
      (localOrderNorm p D (localGamma p k D x₀) : Padic p) :=
    (localOrder_mem_iff p D hD).1.2.2.2.2.2.1 x₀ (localY0 p k)
  have hnorm_eq : localOrderNorm p D (localGamma p k D x₀) = y * z' := by
    apply padicInt_coe_inj
    rw [← hord, hquad, hNγ, hy_eq, ← hz', PadicInt.coe_mul]
  have hy_ne : y ≠ 0 := by
    intro h0
    apply hyQ_ne
    rw [hy_eq, h0, PadicInt.coe_zero]
  have hz'_ne : z' ≠ 0 := by
    intro h0
    apply hzQ_ne
    rw [← hz', h0, PadicInt.coe_zero]
  exact ⟨by rw [hnorm_eq]; exact mul_ne_zero hy_ne hz'_ne, ⟨z', hnorm_eq⟩⟩

private lemma sigmaLocal_inner_v1_eq (p k : ℕ) [Fact p.Prime]
    (F : (Fin 4 → PadicInt p) → ENNReal)
    (hF : ∀ w : Fin 4 → PadicInt p,
      F w = tsum (Set.indicator
        {x : Fin 4 → PadicInt p |
          x ∈ localValidOpen p k ∧
          syzygyPhi ((p ^ k : ℕ) : Padic p) (fun i : Fin 4 => (x i : Padic p)) =
            (fun i : Fin 4 => (w i : Padic p))}
        (fun x : Fin 4 → PadicInt p =>
          ENNReal.ofReal
            (1 / ‖syzygyU1 (fun i : Fin 4 => (x i : Padic p)) ((p ^ k : ℕ) : Padic p)‖))))
    (hF_meas : Measurable F)
    (D : PadicInt p) (hD : D ∈ localFundDisc p)
    (x₀ y z : PadicInt p) (hy_ne : y ≠ 0) (hz_ne : z ≠ 0)
    (hz_eq : localOrderNorm p D (localGamma p k D x₀) = y * z) :
    MeasureTheory.lintegral ((padicMeas p).restrict {v₁ : PadicInt p | v₁ ≠ 0})
        (fun v₁ : PadicInt p => F ![D, localR p k D x₀, y, v₁]) =
      normFiberMeas p D (y ^ 2 * z) (localFiberSet p k D (localGamma p k D x₀) y z) := by
  classical
  set r : PadicInt p := localR p k D x₀
  set γ : localMaxOrder p D := localGamma p k D x₀
  let φ : PadicInt p → PadicInt p := fun y₁ => if p = 2 then y₁ else 2 * y₁
  have hFv_meas : Measurable (fun v₁ : PadicInt p => F ![D, r, y, v₁]) := by
    refine hF_meas.comp ?_
    rw [measurable_pi_iff]
    intro i
    fin_cases i
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const
    · exact measurable_id
  have h2ne : (2 : PadicInt p) ≠ 0 := by norm_num
  have hsub : MeasureTheory.lintegral ((padicMeas p).restrict {v₁ : PadicInt p | v₁ ≠ 0})
        (fun v₁ : PadicInt p => F ![D, r, y, v₁]) =
      MeasureTheory.lintegral (padicMeas p) (fun y₁ : PadicInt p => F ![D, r, y, φ y₁]) := by
    rw [padicMeas_restrict_ne_zero p]
    by_cases hp2 : p = 2
    · simp only [φ, if_pos hp2]
    · have hunit := isUnit_two_padicInt p hp2
      have haff := padicMeas_lintegral_affine p 0 2 h2ne
        (fun v₁ => F ![D, r, y, v₁]) hFv_meas (fun v hv => by
          exfalso
          apply hv
          refine ⟨Ring.inverse (2 : PadicInt p) * v, ?_⟩
          show (0 : PadicInt p) + 2 * (Ring.inverse (2 : PadicInt p) * v) = v
          rw [zero_add, ← mul_assoc, Ring.mul_inverse_cancel (2 : PadicInt p) hunit, one_mul])
      rw [norm_two_padicInt, if_neg hp2, ENNReal.ofReal_one, one_mul] at haff
      simpa only [φ, if_neg hp2, zero_add] using haff
  rw [hsub]
  rcases (localValidSet_fiber_bijection p k D hD x₀ y z hy_ne hz_ne hz_eq).2 with
    ⟨E, _, hE⟩
  unfold normFiberMeas
  refine MeasureTheory.lintegral_congr_ae ?_
  have hae : ∀ᵐ y₁ ∂(padicMeas p), y₁ ∉ (E : Set (PadicInt p)) := by
    rw [MeasureTheory.ae_iff]
    have hset : {y₁ : PadicInt p | ¬ y₁ ∉ (E : Set (PadicInt p))} = (E : Set (PadicInt p)) := by
      ext y₁
      simp
    rw [hset]
    exact padicMeas_finset p E
  filter_upwards [hae] with y₁ hy₁
  rcases hE y₁ hy₁ with ⟨f, hf_eq, hf_bij⟩
  have hvec : (fun i : Fin 4 => (![D, r, y, φ y₁] i : Padic p)) =
      ![(D : Padic p), (r : Padic p), (y : Padic p), (φ y₁ : Padic p)] := by
    ext i
    fin_cases i <;> rfl
  have hfib_eq : {x : Fin 4 → PadicInt p |
      x ∈ localValidOpen p k ∧
      syzygyPhi ((p ^ k : ℕ) : Padic p) (fun i : Fin 4 => (x i : Padic p)) =
        (fun i : Fin 4 => (![D, r, y, φ y₁] i : Padic p))} =
      {x ∈ localValidOpen p k |
        syzygyPhi ((p ^ k : ℕ) : Padic p) (fun i => (x i : Padic p)) =
          ![(D : Padic p), (r : Padic p), (y : Padic p), (φ y₁ : Padic p)]} := by
    ext x
    simp [hvec]
  let target : Set (PadicInt p) := {x₁ : PadicInt p |
    localQuadTrace (localOrderToAlg p D ⟨x₁, y₁⟩) ≠ 0 ∧
    (⟨x₁, y₁⟩ : localMaxOrder p D) ∈ localFiberSet p k D γ y z ∧
    localQuadNorm (localOrderToAlg p D ⟨x₁, y₁⟩) = ((y ^ 2 * z : PadicInt p) : Padic p)}
  have htsum_eq := tsum_indicator_eq_of_bijOn hf_bij
    (a := fun x : Fin 4 → PadicInt p =>
      ENNReal.ofReal
        (1 / ‖syzygyU1 (fun i : Fin 4 => (x i : Padic p)) ((p ^ k : ℕ) : Padic p)‖))
    (b := fun x₁ : PadicInt p =>
      ENNReal.ofReal (1 / ‖localQuadTrace (localOrderToAlg p D ⟨x₁, y₁⟩)‖))
    (fun x hx => by
      have htr : localQuadTrace (localOrderToAlg p D ⟨f x, y₁⟩) =
          syzygyU1 (fun i : Fin 4 => (x i : Padic p)) ((p ^ k : ℕ) : Padic p) := by
        unfold localQuadTrace
        rw [hf_eq x hx]
        change 2 * (syzygyU1 (fun i : Fin 4 => (x i : Padic p)) ((p ^ k : ℕ) : Padic p) / 2) = _
        ring
      rw [htr])
  rw [hF ![D, r, y, φ y₁], hfib_eq, htsum_eq]
  congr 1
  ext x₁
  by_cases hx₁ : x₁ ∈ target
  · rw [Set.indicator_of_mem hx₁]
    exact (if_pos hx₁).symm
  · rw [Set.indicator_of_notMem hx₁]
    exact (if_neg hx₁).symm

private lemma sigmaLocal_H_eq (p k : ℕ) [Fact p.Prime]
    (F : (Fin 4 → PadicInt p) → ENNReal)
    (hF : ∀ w : Fin 4 → PadicInt p,
      F w = tsum (Set.indicator
        {x : Fin 4 → PadicInt p |
          x ∈ localValidOpen p k ∧
          syzygyPhi ((p ^ k : ℕ) : Padic p) (fun i : Fin 4 => (x i : Padic p)) =
            (fun i : Fin 4 => (w i : Padic p))}
        (fun x : Fin 4 → PadicInt p =>
          ENNReal.ofReal
            (1 / ‖syzygyU1 (fun i : Fin 4 => (x i : Padic p)) ((p ^ k : ℕ) : Padic p)‖))))
    (hF_meas : Measurable F)
    (D : PadicInt p) (hD : D ∈ localFundDisc p) :
    MeasureTheory.lintegral (padicMeas p) (fun r : PadicInt p =>
        MeasureTheory.lintegral ((padicMeas p).restrict {y : PadicInt p | y ≠ 0})
          (fun y : PadicInt p =>
            ENNReal.ofReal (1 / ‖y‖) *
              MeasureTheory.lintegral ((padicMeas p).restrict {v₁ : PadicInt p | v₁ ≠ 0})
                (fun v₁ : PadicInt p => F ![D, r, y, v₁]))) =
      ENNReal.ofReal ‖(2 : PadicInt p)‖ * localIpENN p k D := by
  classical
  have hF_eq_zero : ∀ r y v₁ : PadicInt p,
      (¬ ∃ x : Fin 4 → PadicInt p, x ∈ localValidOpen p k ∧
        syzygyPhi ((p ^ k : ℕ) : Padic p) (fun i : Fin 4 => (x i : Padic p)) =
          (fun i : Fin 4 => (![D, r, y, v₁] i : Padic p))) →
      F ![D, r, y, v₁] = 0 := by
    intro r y v₁ hne
    have hempty : {x : Fin 4 → PadicInt p |
        x ∈ localValidOpen p k ∧
        syzygyPhi ((p ^ k : ℕ) : Padic p) (fun i : Fin 4 => (x i : Padic p)) =
          (fun i : Fin 4 => (![D, r, y, v₁] i : Padic p))} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hx => hne ⟨x, hx⟩
    rw [hF ![D, r, y, v₁], hempty, Set.indicator_empty, tsum_zero]
  let hDfn : PadicInt p → ENNReal := fun r =>
    MeasureTheory.lintegral ((padicMeas p).restrict {y : PadicInt p | y ≠ 0})
      (fun y : PadicInt p =>
        ENNReal.ofReal (1 / ‖y‖) *
          MeasureTheory.lintegral ((padicMeas p).restrict {v₁ : PadicInt p | v₁ ≠ 0})
            (fun v₁ : PadicInt p => F ![D, r, y, v₁]))
  have hhD_meas : Measurable hDfn := by
    have h1 : Measurable (fun w : (PadicInt p × PadicInt p) × PadicInt p =>
        F ![D, w.1.1, w.1.2, w.2]) := by
      refine hF_meas.comp ?_
      rw [measurable_pi_iff]
      intro i
      fin_cases i
      · exact measurable_const
      · exact measurable_fst.comp measurable_fst
      · exact measurable_snd.comp measurable_fst
      · exact measurable_snd
    have h2 : Measurable (fun w : PadicInt p × PadicInt p =>
        MeasureTheory.lintegral ((padicMeas p).restrict {v₁ : PadicInt p | v₁ ≠ 0})
          (fun v₁ : PadicInt p => F ![D, w.1, w.2, v₁])) :=
      h1.lintegral_prod_right'
    have h3 : Measurable (fun y : PadicInt p => ENNReal.ofReal (1 / ‖y‖)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.div continuous_norm.measurable)
    exact ((h3.comp measurable_snd).mul h2).lintegral_prod_right'
  have h2ne : (2 : PadicInt p) ≠ 0 := by norm_num
  rcases localR_eq_affine p k D with ⟨c₀, hc₀⟩
  have hhD_supp : ∀ r : PadicInt p,
      r ∉ Set.range (fun x₀ : PadicInt p => c₀ + 2 * x₀) → hDfn r = 0 := by
    intro r hr
    have hr' : r ∉ Set.range (localR p k D) := by
      rintro ⟨x₀, hx₀⟩
      exact hr ⟨x₀, (hc₀ x₀).symm.trans hx₀⟩
    have hFv : ∀ y v₁ : PadicInt p, F ![D, r, y, v₁] = 0 := fun y v₁ =>
      hF_eq_zero r y v₁ (fun ⟨x, hxo, hxp⟩ =>
        hr' (fiber_nonempty_props p k D r y v₁ hD x hxo hxp).1)
    show MeasureTheory.lintegral ((padicMeas p).restrict {y : PadicInt p | y ≠ 0})
      (fun y : PadicInt p => ENNReal.ofReal (1 / ‖y‖) *
        MeasureTheory.lintegral ((padicMeas p).restrict {v₁ : PadicInt p | v₁ ≠ 0})
          (fun v₁ : PadicInt p => F ![D, r, y, v₁])) = 0
    simp only [hFv, MeasureTheory.lintegral_zero, mul_zero]
  have hstep1 : MeasureTheory.lintegral (padicMeas p) hDfn =
      ENNReal.ofReal ‖(2 : PadicInt p)‖ *
        MeasureTheory.lintegral (padicMeas p) (fun x₀ : PadicInt p => hDfn (localR p k D x₀)) := by
    have haff := padicMeas_lintegral_affine p c₀ 2 h2ne hDfn hhD_meas hhD_supp
    simpa only [hc₀] using haff
  change MeasureTheory.lintegral (padicMeas p) hDfn = _
  rw [hstep1]
  congr 1
  -- Restrict x₀ to {x₀ | N(γ) ≠ 0}
  let Sx : Set (PadicInt p) :=
    {x₀ : PadicInt p | localOrderNorm p D (localGamma p k D x₀) ≠ 0}
  have hcont_norm : Continuous (fun x₀ : PadicInt p =>
      localOrderNorm p D (localGamma p k D x₀)) := by
    unfold localOrderNorm localGamma
    fun_prop
  have hSx_meas : MeasurableSet Sx :=
    (isOpen_ne_fun hcont_norm continuous_const).measurableSet
  rw [← MeasureTheory.Measure.restrict_univ (μ := padicMeas p)]
  rw [setLIntegral_eq_of_subset_zero MeasurableSet.univ hSx_meas (Set.subset_univ _)
    (fun x₀ => hDfn (localR p k D x₀)) (by
      intro x₀ _ hx₀
      have hzero : localOrderNorm p D (localGamma p k D x₀) = 0 := not_not.mp hx₀
      have hFv : ∀ y v₁ : PadicInt p, F ![D, localR p k D x₀, y, v₁] = 0 := fun y v₁ =>
        hF_eq_zero (localR p k D x₀) y v₁ (fun ⟨x, hxo, hxp⟩ =>
          ((fiber_nonempty_props p k D (localR p k D x₀) y v₁ hD x hxo hxp).2 x₀ rfl).1 hzero)
      show MeasureTheory.lintegral ((padicMeas p).restrict {y : PadicInt p | y ≠ 0})
        (fun y : PadicInt p => ENNReal.ofReal (1 / ‖y‖) *
          MeasureTheory.lintegral ((padicMeas p).restrict {v₁ : PadicInt p | v₁ ≠ 0})
            (fun v₁ : PadicInt p => F ![D, localR p k D x₀, y, v₁])) = 0
      simp only [hFv, MeasureTheory.lintegral_zero, mul_zero])]
  unfold localIpENN
  refine MeasureTheory.setLIntegral_congr_fun hSx_meas (fun x₀ hx₀ => ?_)
  set Nγ : PadicInt p := localOrderNorm p D (localGamma p k D x₀)
  have hNγ_ne : Nγ ≠ 0 := hx₀
  have hy0_meas : MeasurableSet {y : PadicInt p | y ≠ 0} :=
    (isOpen_ne_fun continuous_id continuous_const).measurableSet
  have hSy_meas : MeasurableSet {y : PadicInt p | y ≠ 0 ∧ y ∣ Nγ} :=
    measurableSet_dvd_padicInt p Nγ hNγ_ne
  dsimp only [hDfn]
  rw [setLIntegral_eq_of_subset_zero hy0_meas hSy_meas (fun _ hy => hy.1)
    (fun y => ENNReal.ofReal (1 / ‖y‖) *
      MeasureTheory.lintegral ((padicMeas p).restrict {v₁ : PadicInt p | v₁ ≠ 0})
        (fun v₁ : PadicInt p => F ![D, localR p k D x₀, y, v₁]))
    (by
      intro y hy hnot
      have hndvd : ¬ (y ∣ Nγ) := fun hd => hnot ⟨hy, hd⟩
      have hFv : ∀ v₁ : PadicInt p, F ![D, localR p k D x₀, y, v₁] = 0 := fun v₁ =>
        hF_eq_zero (localR p k D x₀) y v₁ (fun ⟨x, hxo, hxp⟩ =>
          hndvd ((fiber_nonempty_props p k D (localR p k D x₀) y v₁ hD x hxo hxp).2 x₀ rfl).2)
      simp only [hFv, MeasureTheory.lintegral_zero, mul_zero])]
  refine MeasureTheory.setLIntegral_congr_fun hSy_meas (fun y ⟨hy_ne, hdiv⟩ => ?_)
  have hex : ∃ z : PadicInt p, localOrderNorm p D (localGamma p k D x₀) = y * z := hdiv
  rw [dif_pos hex]
  congr 1
  set z : PadicInt p := Classical.choose hex
  have hz_eq : localOrderNorm p D (localGamma p k D x₀) = y * z := Classical.choose_spec hex
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hz_eq
    exact hNγ_ne hz_eq
  exact sigmaLocal_inner_v1_eq p k F hF hF_meas D hD x₀ y z hy_ne hz_ne hz_eq

theorem sigmaLocal_eq_integral_Ip (p k : ℕ) [Fact p.Prime] :
    padicMeasPi p 4 (localValidSetPow p k) =
      ((p : ENNReal) ^ (5 * k))⁻¹ * localCpENN p *
        MeasureTheory.lintegral ((padicMeas p).restrict (localFundDisc p))
          (fun D : PadicInt p => localIpENN p k D) ∧
    sigmaLocal p k =
      (p : ℝ) ^ (-(5 * (k : ℤ))) * localCp p *
        MeasureTheory.integral ((padicMeas p).restrict (localFundDisc p))
          (fun D : PadicInt p => localIp p k D) ∧
    MeasureTheory.IntegrableOn (localIp p k) (localFundDisc p) (padicMeas p) := by
  obtain ⟨F, hF⟩ : ∃ F : (Fin 4 → PadicInt p) → ENNReal,
      ∀ w : Fin 4 → PadicInt p,
        F w = tsum (Set.indicator
          {x : Fin 4 → PadicInt p |
            x ∈ localValidOpen p k ∧
            syzygyPhi ((p ^ k : ℕ) : Padic p) (fun i : Fin 4 => (x i : Padic p)) =
              (fun i : Fin 4 => (w i : Padic p))}
          (fun x : Fin 4 → PadicInt p =>
            ENNReal.ofReal
              (1 / ‖syzygyU1 (fun i : Fin 4 => (x i : Padic p)) ((p ^ k : ℕ) : Padic p)‖))) :=
    ⟨_, fun _ => rfl⟩
  rcases localValidSet_measure_eq_raw_integral p k F hF with
    ⟨hF_meas, _, hU_eq, hraw⟩
  let H : PadicInt p → ENNReal := fun D =>
    MeasureTheory.lintegral (padicMeas p) (fun r : PadicInt p =>
      MeasureTheory.lintegral ((padicMeas p).restrict {y : PadicInt p | y ≠ 0})
        (fun y : PadicInt p =>
          ENNReal.ofReal (1 / ‖y‖) *
            MeasureTheory.lintegral ((padicMeas p).restrict {v₁ : PadicInt p | v₁ ≠ 0})
              (fun v₁ : PadicInt p => F ![D, r, y, v₁])))
  have hH_meas : Measurable H := by
    have h1 : Measurable
        (fun w : ((PadicInt p × PadicInt p) × PadicInt p) × PadicInt p =>
          F ![w.1.1.1, w.1.1.2, w.1.2, w.2]) := by
      refine hF_meas.comp ?_
      rw [measurable_pi_iff]
      intro i
      fin_cases i
      · exact measurable_fst.comp (measurable_fst.comp measurable_fst)
      · exact measurable_snd.comp (measurable_fst.comp measurable_fst)
      · exact measurable_snd.comp measurable_fst
      · exact measurable_snd
    have h2 : Measurable (fun w : (PadicInt p × PadicInt p) × PadicInt p =>
        MeasureTheory.lintegral ((padicMeas p).restrict {v₁ : PadicInt p | v₁ ≠ 0})
          (fun v₁ : PadicInt p => F ![w.1.1, w.1.2, w.2, v₁])) :=
      h1.lintegral_prod_right'
    have hnorm : Measurable (fun y : PadicInt p => ENNReal.ofReal (1 / ‖y‖)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.div continuous_norm.measurable)
    have h3 : Measurable (fun w : PadicInt p × PadicInt p =>
        MeasureTheory.lintegral ((padicMeas p).restrict {y : PadicInt p | y ≠ 0})
          (fun y : PadicInt p =>
            ENNReal.ofReal (1 / ‖y‖) *
              MeasureTheory.lintegral ((padicMeas p).restrict {v₁ : PadicInt p | v₁ ≠ 0})
                (fun v₁ : PadicInt p => F ![w.1, w.2, y, v₁]))) :=
      ((hnorm.comp measurable_snd).mul h2).lintegral_prod_right'
    exact h3.lintegral_prod_right'
  have hH_eq : ∀ D ∈ localFundDisc p,
      H D = ENNReal.ofReal ‖(2 : PadicInt p)‖ * localIpENN p k D :=
    fun D hD => sigmaLocal_H_eq p k F hF hF_meas D hD
  -- Conjunct 1: ENNReal lintegral identity
  have hDp_meas : MeasurableSet (localFundDisc p) := measurableSet_localFundDisc p
  have hconj1 : padicMeasPi p 4 (localValidSetPow p k) =
      ((p : ENNReal) ^ (5 * k))⁻¹ * localCpENN p *
        MeasureTheory.lintegral ((padicMeas p).restrict (localFundDisc p))
          (fun D : PadicInt p => localIpENN p k D) := by
    rw [hU_eq, hraw]
    have hint_eq : MeasureTheory.lintegral ((padicMeas p).restrict (localFundDisc p)) H =
        ENNReal.ofReal ‖(2 : PadicInt p)‖ *
          MeasureTheory.lintegral ((padicMeas p).restrict (localFundDisc p))
            (fun D : PadicInt p => localIpENN p k D) := by
      rw [MeasureTheory.setLIntegral_congr_fun hDp_meas hH_eq,
        MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    change ((p : ENNReal) ^ (5 * k))⁻¹ * ENNReal.ofReal (1 / ‖(4 : Padic p)‖) *
        MeasureTheory.lintegral ((padicMeas p).restrict (localFundDisc p)) H = _
    rw [hint_eq, ← mul_assoc, mul_assoc ((p : ENNReal) ^ (5 * k))⁻¹, local_const_mul_norm_two]
  -- AEMeasurability and finiteness of localIpENN on localFundDisc p
  let μD : MeasureTheory.Measure (PadicInt p) := (padicMeas p).restrict (localFundDisc p)
  have hc2_pos : 0 < ‖(2 : PadicInt p)‖ := by
    rw [norm_two_padicInt]
    split_ifs <;> norm_num
  have hc2_ne0 : ENNReal.ofReal ‖(2 : PadicInt p)‖ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hc2_pos).ne'
  have hc2_netop : ENNReal.ofReal ‖(2 : PadicInt p)‖ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hIp_aemeas : AEMeasurable (localIpENN p k) μD := by
    have hae : (fun D => (ENNReal.ofReal ‖(2 : PadicInt p)‖)⁻¹ * H D) =ᵐ[μD]
        localIpENN p k := by
      filter_upwards [MeasureTheory.ae_restrict_mem hDp_meas] with D hD
      rw [hH_eq D hD, ← mul_assoc, ENNReal.inv_mul_cancel hc2_ne0 hc2_netop, one_mul]
    exact (hH_meas.const_mul _).aemeasurable.congr hae
  have hC_ne0 : ((p : ENNReal) ^ (5 * k))⁻¹ * localCpENN p ≠ 0 := by
    apply mul_ne_zero
    · exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top p))
    · unfold localCpENN
      split_ifs <;> norm_num
  have hI_ne_top : MeasureTheory.lintegral μD (fun D => localIpENN p k D) ≠ ⊤ := by
    intro htop
    have hmeas_top : padicMeasPi p 4 (localValidSetPow p k) = ⊤ := by
      rw [hconj1]
      change ((p : ENNReal) ^ (5 * k))⁻¹ * localCpENN p *
        MeasureTheory.lintegral μD (fun D => localIpENN p k D) = ⊤
      rw [htop, ENNReal.mul_top hC_ne0]
    exact MeasureTheory.measure_ne_top (padicMeasPi p 4) (localValidSetPow p k) hmeas_top
  -- Conjunct 2: real Bochner integral identity
  have hconj2 : sigmaLocal p k =
      (p : ℝ) ^ (-(5 * (k : ℤ))) * localCp p *
        MeasureTheory.integral ((padicMeas p).restrict (localFundDisc p))
          (fun D : PadicInt p => localIp p k D) := by
    unfold sigmaLocal
    rw [hconj1, ENNReal.toReal_mul, ENNReal.toReal_mul]
    have hpk : (((p : ENNReal) ^ (5 * k))⁻¹).toReal = (p : ℝ) ^ (-(5 * (k : ℤ))) := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, zpow_neg]
      norm_cast
    have hcp : (localCpENN p).toReal = localCp p := by
      unfold localCpENN localCp
      split_ifs <;> simp
    have hint_real : (MeasureTheory.lintegral μD (fun D => localIpENN p k D)).toReal =
        MeasureTheory.integral μD (fun D => localIp p k D) := by
      unfold localIp
      exact (MeasureTheory.integral_toReal hIp_aemeas
        (MeasureTheory.ae_lt_top' hIp_aemeas hI_ne_top)).symm
    rw [hpk, hcp]
    exact congrArg (((p : ℝ) ^ (-(5 * (k : ℤ))) * localCp p) * ·) hint_real
  -- Conjunct 3: IntegrableOn
  have hconj3 : MeasureTheory.IntegrableOn (localIp p k) (localFundDisc p) (padicMeas p) :=
    MeasureTheory.integrable_toReal_of_lintegral_ne_top hIp_aemeas hI_ne_top
  exact ⟨hconj1, hconj2, hconj3⟩

end Cl3DhN2Lattice
end
