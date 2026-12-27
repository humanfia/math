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
import Formal.Cl3DhN2Lattice.D_padic_meas
import Formal.Cl3DhN2Lattice.L_padic_smith_normal

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma continuous_mulVec_padicInt {p d : ℕ} [Fact p.Prime]
    (A : Matrix (Fin d) (Fin d) (PadicInt p)) :
    Continuous (A.mulVec : (Fin d → PadicInt p) → (Fin d → PadicInt p)) := by
  refine continuous_pi fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

private lemma prod_inv_pow_ennreal {ι : Type*} (s : Finset ι) (p : ℕ) (hp : p ≠ 0) (k : ι → ℕ) :
    ∏ i ∈ s, ((p : ENNReal) ^ k i)⁻¹ = ((p : ENNReal) ^ (∑ i ∈ s, k i))⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_add,
      ENNReal.mul_inv (Or.inl (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp)))
        (Or.inl (ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)))]

private lemma padicMeas_pow_ideal (p r : ℕ) [Fact p.Prime] :
    IsCompact (Set.range (fun x : PadicInt p => (p : PadicInt p) ^ r * x)) ∧
    IsOpen (Set.range (fun x : PadicInt p => (p : PadicInt p) ^ r * x)) ∧
    padicMeas p (Set.range (fun x : PadicInt p => (p : PadicInt p) ^ r * x)) =
      ((p : ENNReal) ^ r)⁻¹ := by
  have hp : p.Prime := Fact.out
  have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
  have : NeZero (p ^ r) := ⟨hpr_pos.ne'⟩
  let S : Set (PadicInt p) := Set.range (fun x : PadicInt p => (p : PadicInt p) ^ r * x)
  let C : Fin (p ^ r) → Set (PadicInt p) :=
    fun c => Set.range (fun x : PadicInt p => (c.val : PadicInt p) + (p : PadicInt p) ^ r * x)
  have hC_compact : ∀ c, IsCompact (C c) := fun c =>
    isCompact_range (continuous_const.add (continuous_const.mul continuous_id))
  have hC_closed : ∀ c, IsClosed (C c) := fun c => (hC_compact c).isClosed
  have hC_zero : C ⟨0, hpr_pos⟩ = S := by
    ext y
    simp [C, S]
  have hC_disj : Pairwise (fun c₁ c₂ => Disjoint (C c₁) (C c₂)) := by
    intro c₁ c₂ hne
    rw [Set.disjoint_left]
    rintro y ⟨x₁, rfl⟩ ⟨x₂, hx₂⟩
    apply hne
    have hmod := congr_arg (PadicInt.toZModPow r) hx₂
    simp only [map_add, map_mul, map_pow, map_natCast] at hmod
    have hzero : ((p : ZMod (p ^ r)) ^ r) = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [hzero, zero_mul, add_zero, zero_mul, add_zero] at hmod
    ext
    have hval := congr_arg ZMod.val hmod
    rw [ZMod.val_natCast_of_lt c₂.isLt, ZMod.val_natCast_of_lt c₁.isLt] at hval
    exact hval.symm
  have hC_union : (⋃ c : Fin (p ^ r), C c) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let c : Fin (p ^ r) := ⟨(PadicInt.toZModPow r y).val, ZMod.val_lt _⟩
    refine ⟨c, ?_⟩
    have hker : y - (c.val : PadicInt p) ∈ RingHom.ker (PadicInt.toZModPow r) := by
      rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hker
    rcases hker with ⟨x, hx⟩
    exact ⟨x, by dsimp only; rw [← hx, add_sub_cancel]⟩
  have hS_compact : IsCompact S := hC_zero ▸ hC_compact ⟨0, hpr_pos⟩
  have hS_open : IsOpen S := by
    rw [← isClosed_compl_iff]
    have hcompl : Sᶜ = ⋃ (c : Fin (p ^ r)) (_ : c ≠ ⟨0, hpr_pos⟩), C c := by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop]
      constructor
      · intro hy
        have hmem : y ∈ ⋃ c : Fin (p ^ r), C c := by rw [hC_union]; trivial
        rcases Set.mem_iUnion.mp hmem with ⟨c, hc⟩
        refine ⟨c, ?_, hc⟩
        rintro rfl
        exact hy (hC_zero ▸ hc)
      · rintro ⟨c, hne, hc⟩ hy
        exact Set.disjoint_left.mp (hC_disj hne) hc (hC_zero.symm ▸ hy)
    rw [hcompl]
    exact isClosed_iUnion_of_finite fun c => isClosed_iUnion_of_finite fun _ => hC_closed c
  have hC_meas : ∀ c : Fin (p ^ r), padicMeas p (C c) = padicMeas p S := by
    intro c
    have heq : C c = (fun y => -(c.val : PadicInt p) + y) ⁻¹' S := by
      ext y
      simp only [C, S, Set.mem_range, Set.mem_preimage]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x, by ring⟩
      · rintro ⟨x, hx⟩
        exact ⟨x, by rw [hx]; ring⟩
    rw [heq]
    exact MeasureTheory.measure_preimage_add (padicMeas p) (-(c.val : PadicInt p)) S
  have hsum : (p : ENNReal) ^ r * padicMeas p S = 1 := by
    have h1 : padicMeas p (⋃ c : Fin (p ^ r), C c) = ∑' c : Fin (p ^ r), padicMeas p (C c) :=
      MeasureTheory.measure_iUnion hC_disj (fun c => (hC_closed c).measurableSet)
    rw [hC_union, MeasureTheory.measure_univ, tsum_fintype] at h1
    simp_rw [hC_meas] at h1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at h1
    exact h1.symm
  have hpr_ne_zero : (p : ENNReal) ^ r ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hpr_ne_top : (p : ENNReal) ^ r ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
  have hS_meas : padicMeas p S = ((p : ENNReal) ^ r)⁻¹ := by
    calc padicMeas p S
        = ((p : ENNReal) ^ r)⁻¹ * ((p : ENNReal) ^ r * padicMeas p S) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hpr_ne_zero hpr_ne_top, one_mul]
      _ = ((p : ENNReal) ^ r)⁻¹ := by rw [hsum, mul_one]
  exact ⟨hS_compact, hS_open, hS_meas⟩

private lemma padicMeas_coset (p : ℕ) [Fact p.Prime] (a : PadicInt p) (r : ℕ) :
    IsCompact (Set.range (fun x : PadicInt p => a + (p : PadicInt p) ^ r * x)) ∧
    IsOpen (Set.range (fun x : PadicInt p => a + (p : PadicInt p) ^ r * x)) ∧
    padicMeas p (Set.range (fun x : PadicInt p => a + (p : PadicInt p) ^ r * x)) =
      ((p : ENNReal) ^ r)⁻¹ := by
  obtain ⟨_, hopen, hmeas⟩ := padicMeas_pow_ideal p r
  have heq : Set.range (fun x : PadicInt p => a + (p : PadicInt p) ^ r * x) =
      (fun y => -a + y) ⁻¹' Set.range (fun x : PadicInt p => (p : PadicInt p) ^ r * x) := by
    ext y
    simp only [Set.mem_range, Set.mem_preimage]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, by ring⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, by rw [hx]; ring⟩
  refine ⟨isCompact_range (continuous_const.add (continuous_const.mul continuous_id)), ?_, ?_⟩
  · rw [heq]
    exact hopen.preimage (continuous_const_add (-a))
  · rw [heq, MeasureTheory.measure_preimage_add, hmeas]

private lemma padicMeas_unit_shell (p r : ℕ) [Fact p.Prime] :
    padicMeas p (Set.range (fun u : (PadicInt p)ˣ => (p : PadicInt p) ^ r * (u : PadicInt p))) =
      ((p : ENNReal) ^ r)⁻¹ * (1 - (p : ENNReal)⁻¹) := by
  have hp : p.Prime := Fact.out
  have hp_ne : (p : PadicInt p) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let S : ℕ → Set (PadicInt p) := fun k => Set.range (fun x : PadicInt p => (p : PadicInt p) ^ k * x)
  have hshell : Set.range (fun u : (PadicInt p)ˣ => (p : PadicInt p) ^ r * (u : PadicInt p)) =
      S r \ S (r + 1) := by
    ext y
    simp only [S, Set.mem_sdiff, Set.mem_range]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨⟨(u : PadicInt p), rfl⟩, ?_⟩
      rintro ⟨x, hx⟩
      have hxu : (p : PadicInt p) * x = (u : PadicInt p) := by
        apply mul_left_cancel₀ (pow_ne_zero r hp_ne)
        rw [← mul_assoc, ← pow_succ]
        exact hx
      have hp_unit : IsUnit (p : PadicInt p) :=
        isUnit_of_mul_isUnit_left (hxu.symm ▸ u.isUnit)
      have hnorm := PadicInt.isUnit_iff.mp hp_unit
      rw [PadicInt.norm_p] at hnorm
      have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      have hlt : ((p : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt
      linarith
    · rintro ⟨⟨x, rfl⟩, hnot⟩
      have hndvd : ¬ ((p : PadicInt p) ∣ x) := by
        rintro ⟨z, rfl⟩
        exact hnot ⟨z, by rw [pow_succ, mul_assoc]⟩
      have hx_ne : x ≠ 0 := fun h => hndvd (h ▸ dvd_zero _)
      obtain ⟨_, _, k, _, _, hnorm⟩ :=
        padicInt_matrix_smith_normal (Matrix.diagonal (fun _ : Fin 1 => x))
          (by simpa [Matrix.det_diagonal] using hx_ne)
      simp only [Matrix.det_diagonal, Fin.prod_univ_one, Fin.sum_univ_one] at hnorm
      rcases Nat.eq_zero_or_pos (k 0) with hk0 | hkpos
      · have hx_unit : IsUnit x := by
          rw [PadicInt.isUnit_iff, hnorm, hk0]
          simp
        rcases hx_unit with ⟨u, rfl⟩
        exact ⟨u, rfl⟩
      · exfalso
        have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
        have hnorm_le : ‖x‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) := by
          rw [hnorm]
          exact zpow_le_zpow_right₀ hp_gt.le (by omega)
        have hmem := (PadicInt.norm_le_pow_iff_mem_span_pow x 1).mp hnorm_le
        rw [pow_one, Ideal.mem_span_singleton] at hmem
        exact hndvd hmem
  have hsub : S (r + 1) ⊆ S r := by
    rintro y ⟨x, rfl⟩
    exact ⟨(p : PadicInt p) * x, by dsimp only; rw [pow_succ, mul_assoc]⟩
  have hmeas_succ : MeasurableSet (S (r + 1)) := (padicMeas_pow_ideal p (r + 1)).2.1.measurableSet
  rw [hshell, MeasureTheory.measure_sdiff hsub hmeas_succ.nullMeasurableSet
      (MeasureTheory.measure_ne_top _ _)]
  rw [(padicMeas_pow_ideal p r).2.2, (padicMeas_pow_ideal p (r + 1)).2.2]
  have hp_ne_zero : (p : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp_ne_top : (p : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top p
  have hpr_ne_zero : (p : ENNReal) ^ r ≠ 0 := pow_ne_zero r hp_ne_zero
  have hpr_ne_top : (p : ENNReal) ^ r ≠ ⊤ := ENNReal.pow_ne_top hp_ne_top
  rw [pow_succ, ENNReal.mul_inv (Or.inl hpr_ne_zero) (Or.inl hpr_ne_top)]
  have hinv_le : (p : ENNReal)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (by exact_mod_cast hp.one_le)
  have hterm_ne_top : ((p : ENNReal) ^ r)⁻¹ * (p : ENNReal)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hpr_ne_zero) (ENNReal.inv_ne_top.mpr hp_ne_zero)
  refine (ENNReal.eq_sub_of_add_eq hterm_ne_top ?_).symm
  rw [← mul_add, tsub_add_cancel_of_le hinv_le, mul_one]

private lemma map_add_left_padicMeasPi (p d : ℕ) [Fact p.Prime] (a : Fin d → PadicInt p) :
    MeasureTheory.Measure.map (a + ·) (padicMeasPi p d) = padicMeasPi p d := by
  unfold padicMeasPi
  have h : ∀ (s : Fin d → Set (PadicInt p)), (∀ i, MeasurableSet (s i)) →
      (MeasureTheory.Measure.map (a + ·) (MeasureTheory.Measure.pi fun _ : Fin d => padicMeas p))
        (Set.univ.pi s) = ∏ i : Fin d, padicMeas p (s i) := by
    intro s hs
    rw [MeasureTheory.Measure.map_apply (continuous_const_add a).measurable
        (MeasurableSet.univ_pi hs)]
    have hpre : (a + ·) ⁻¹' Set.univ.pi s = Set.univ.pi (fun i => (a i + ·) ⁻¹' s i) := by
      ext x
      simp
    rw [hpre, MeasureTheory.Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact MeasureTheory.measure_preimage_add (padicMeas p) (a i) (s i)
  exact (MeasureTheory.Measure.pi_eq h).symm

private lemma isAddLeftInvariant_padicMeasPi (p d : ℕ) [Fact p.Prime] :
    MeasureTheory.Measure.IsAddLeftInvariant (padicMeasPi p d) :=
  ⟨map_add_left_padicMeasPi p d⟩

private lemma eq_of_isAddLeftInvariant_isProbabilityMeasure {G : Type*}
    [AddCommGroup G] [TopologicalSpace G] [ContinuousAdd G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ ν : MeasureTheory.Measure G)
    [MeasureTheory.Measure.IsAddLeftInvariant μ]
    [MeasureTheory.Measure.IsAddLeftInvariant ν]
    [MeasureTheory.IsProbabilityMeasure μ]
    [MeasureTheory.IsProbabilityMeasure ν] :
    ν = μ := by
  ext E hE
  let f : G → G → ENNReal := fun x y => E.indicator (1 : G → ENNReal) (x + y)
  have hf : Measurable (Function.uncurry f) :=
    (measurable_const.indicator hE).comp continuous_add.measurable
  have hswap := MeasureTheory.lintegral_lintegral_swap (μ := μ) (ν := ν) hf.aemeasurable
  have hlhs : (MeasureTheory.lintegral μ fun x => MeasureTheory.lintegral ν fun y => f x y) =
      ν E := by
    have hinner : ∀ x : G, (MeasureTheory.lintegral ν fun y => f x y) = ν E := by
      intro x
      have hsub : (fun y => f x y) = ((x + ·) ⁻¹' E).indicator (1 : G → ENNReal) := by
        ext y
        by_cases h : x + y ∈ E <;> simp [f, h]
      rw [hsub, MeasureTheory.lintegral_indicator_one
          (hE.preimage (continuous_const_add x).measurable)]
      exact MeasureTheory.measure_preimage_add ν x E
    simp_rw [hinner]
    rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
  have hrhs : (MeasureTheory.lintegral ν fun y => MeasureTheory.lintegral μ fun x => f x y) =
      μ E := by
    have hinner : ∀ y : G, (MeasureTheory.lintegral μ fun x => f x y) = μ E := by
      intro y
      have hsub : (fun x => f x y) = ((y + ·) ⁻¹' E).indicator (1 : G → ENNReal) := by
        ext x
        by_cases h : y + x ∈ E <;> simp [f, add_comm x y, h]
      rw [hsub, MeasureTheory.lintegral_indicator_one
          (hE.preimage (continuous_const_add y).measurable)]
      exact MeasureTheory.measure_preimage_add μ y E
    simp_rw [hinner]
    rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
  exact hlhs.symm.trans (hswap.trans hrhs)

private lemma padicMeasPi_gl_measurePreserving {p d : ℕ} [Fact p.Prime]
    (U : Matrix.GeneralLinearGroup (Fin d) (PadicInt p)) :
    MeasureTheory.MeasurePreserving
      (Matrix.mulVec (U : Matrix (Fin d) (Fin d) (PadicInt p)))
      (padicMeasPi p d) (padicMeasPi p d) := by
  let Uₘ : Matrix (Fin d) (Fin d) (PadicInt p) := U
  let Uᵢ : Matrix (Fin d) (Fin d) (PadicInt p) :=
    (U⁻¹ : Matrix.GeneralLinearGroup (Fin d) (PadicInt p))
  have hf_meas : Measurable Uₘ.mulVec := (continuous_mulVec_padicInt Uₘ).measurable
  have hfg : ∀ x, Uₘ.mulVec (Uᵢ.mulVec x) = x := by
    intro x
    rw [Matrix.mulVec_mulVec]
    have : Uₘ * Uᵢ = 1 := by
      change (U : Matrix (Fin d) (Fin d) (PadicInt p)) *
          ((U⁻¹ : Matrix.GeneralLinearGroup (Fin d) (PadicInt p)) :
            Matrix (Fin d) (Fin d) (PadicInt p)) = 1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [this, Matrix.one_mulVec]
  let ν := (padicMeasPi p d).map Uₘ.mulVec
  have : MeasureTheory.Measure.IsAddLeftInvariant (padicMeasPi p d) :=
    isAddLeftInvariant_padicMeasPi p d
  have : MeasureTheory.IsProbabilityMeasure ν := ⟨by
    dsimp only [ν]
    rw [MeasureTheory.Measure.map_apply hf_meas MeasurableSet.univ, Set.preimage_univ,
      MeasureTheory.measure_univ]⟩
  have : MeasureTheory.Measure.IsAddLeftInvariant ν := by
    refine ⟨fun a => ?_⟩
    dsimp only [ν]
    rw [MeasureTheory.Measure.map_map (continuous_const_add a).measurable hf_meas]
    have hcomp : (a + ·) ∘ Uₘ.mulVec = Uₘ.mulVec ∘ (Uᵢ.mulVec a + ·) := by
      funext x
      simp only [Function.comp_apply, Matrix.mulVec_add, hfg a]
    rw [hcomp, ← MeasureTheory.Measure.map_map hf_meas
        (continuous_const_add (Uᵢ.mulVec a)).measurable,
      map_add_left_padicMeasPi p d (Uᵢ.mulVec a)]
  exact ⟨hf_meas, eq_of_isAddLeftInvariant_isProbabilityMeasure (padicMeasPi p d) ν⟩

private lemma padicMeasPi_gl_image {p d : ℕ} [Fact p.Prime]
    (U : Matrix.GeneralLinearGroup (Fin d) (PadicInt p))
    {E : Set (Fin d → PadicInt p)} (hE : MeasurableSet E) :
    MeasurableSet ((U : Matrix (Fin d) (Fin d) (PadicInt p)).mulVec '' E) ∧
    padicMeasPi p d ((U : Matrix (Fin d) (Fin d) (PadicInt p)).mulVec '' E) =
      padicMeasPi p d E := by
  let Uₘ : Matrix (Fin d) (Fin d) (PadicInt p) := U
  let Uᵢ : Matrix (Fin d) (Fin d) (PadicInt p) :=
    (U⁻¹ : Matrix.GeneralLinearGroup (Fin d) (PadicInt p))
  have hfg : ∀ x, Uₘ.mulVec (Uᵢ.mulVec x) = x := by
    intro x
    rw [Matrix.mulVec_mulVec]
    have : Uₘ * Uᵢ = 1 := by
      change (U : Matrix (Fin d) (Fin d) (PadicInt p)) *
          ((U⁻¹ : Matrix.GeneralLinearGroup (Fin d) (PadicInt p)) :
            Matrix (Fin d) (Fin d) (PadicInt p)) = 1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [this, Matrix.one_mulVec]
  have hgf : ∀ x, Uᵢ.mulVec (Uₘ.mulVec x) = x := by
    intro x
    rw [Matrix.mulVec_mulVec]
    have : Uᵢ * Uₘ = 1 := by
      change ((U⁻¹ : Matrix.GeneralLinearGroup (Fin d) (PadicInt p)) :
            Matrix (Fin d) (Fin d) (PadicInt p)) *
          (U : Matrix (Fin d) (Fin d) (PadicInt p)) = 1
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [this, Matrix.one_mulVec]
  have himg : Uₘ.mulVec '' E = Uᵢ.mulVec ⁻¹' E := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [hgf x] using hx
    · intro hy
      exact ⟨Uᵢ.mulVec y, hy, hfg y⟩
  change MeasurableSet (Uₘ.mulVec '' E) ∧ padicMeasPi p d (Uₘ.mulVec '' E) = padicMeasPi p d E
  rw [himg]
  exact ⟨hE.preimage (continuous_mulVec_padicInt Uᵢ).measurable,
    (padicMeasPi_gl_measurePreserving U⁻¹).measure_preimage hE.nullMeasurableSet⟩

private lemma padicMeasPi_diagonal_image {p d : ℕ} [Fact p.Prime] (k : Fin d → ℕ)
    {E : Set (Fin d → PadicInt p)} (hE : MeasurableSet E) :
    MeasurableSet ((Matrix.diagonal (fun i => (p : PadicInt p) ^ k i)).mulVec '' E) ∧
    padicMeasPi p d ((Matrix.diagonal (fun i => (p : PadicInt p) ^ k i)).mulVec '' E) =
      ((p : ENNReal) ^ (∑ i : Fin d, k i))⁻¹ * padicMeasPi p d E := by
  have hp : p.Prime := Fact.out
  have hp_ne : (p : PadicInt p) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let D : Matrix (Fin d) (Fin d) (PadicInt p) := Matrix.diagonal (fun i => (p : PadicInt p) ^ k i)
  let f : (Fin d → PadicInt p) → (Fin d → PadicInt p) := D.mulVec
  have hf_apply : ∀ x i, f x i = (p : PadicInt p) ^ k i * x i := fun x i => by
    simp [f, D, Matrix.mulVec_diagonal]
  have hf_cont : Continuous f := continuous_mulVec_padicInt D
  have hf_inj : Function.Injective f := by
    intro x y hxy
    funext i
    have hi := congr_fun hxy i
    simp only [hf_apply] at hi
    exact mul_left_cancel₀ (pow_ne_zero (k i) hp_ne) hi
  have hf_emb : MeasurableEmbedding f := (hf_cont.isClosedEmbedding hf_inj).measurableEmbedding
  have hf_meas_img : ∀ s, MeasurableSet s → MeasurableSet (f '' s) :=
    fun s hs => hf_emb.measurableSet_image.mpr hs
  have hf_range : Set.range f =
      Set.univ.pi (fun i => Set.range (fun y : PadicInt p => (p : PadicInt p) ^ k i * y)) := by
    ext y
    simp only [Set.mem_range, Set.mem_univ_pi]
    constructor
    · rintro ⟨x, rfl⟩ i
      exact ⟨x i, (hf_apply x i).symm⟩
    · intro h
      choose x hx using h
      exact ⟨x, funext fun i => (hf_apply x i).trans (hx i)⟩
  let c : ENNReal := (p : ENNReal) ^ (∑ i : Fin d, k i)
  have hc_ne_zero : c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hc_ne_top : c ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
  have hrange_meas : padicMeasPi p d (Set.range f) = c⁻¹ := by
    rw [hf_range, padicMeasPi, MeasureTheory.Measure.pi_pi]
    have h1 : ∀ i : Fin d,
        padicMeas p (Set.range (fun y : PadicInt p => (p : PadicInt p) ^ k i * y)) =
          ((p : ENNReal) ^ k i)⁻¹ := fun i => (padicMeas_pow_ideal p (k i)).2.2
    simp_rw [h1]
    exact prod_inv_pow_ennreal Finset.univ p hp.ne_zero k
  let ν : MeasureTheory.Measure (Fin d → PadicInt p) :=
    c • MeasureTheory.Measure.comap f (padicMeasPi p d)
  have : MeasureTheory.Measure.IsAddLeftInvariant (padicMeasPi p d) :=
    isAddLeftInvariant_padicMeasPi p d
  have hν_univ : ν Set.univ = 1 := by
    simp only [ν, MeasureTheory.Measure.smul_apply, smul_eq_mul]
    rw [MeasureTheory.Measure.comap_apply f hf_inj hf_meas_img _ MeasurableSet.univ,
      Set.image_univ, hrange_meas, ENNReal.mul_inv_cancel hc_ne_zero hc_ne_top]
  have : MeasureTheory.IsProbabilityMeasure ν := ⟨hν_univ⟩
  have : MeasureTheory.Measure.IsAddLeftInvariant ν := by
    refine ⟨fun a => ?_⟩
    ext s hs
    rw [MeasureTheory.Measure.map_apply (continuous_const_add a).measurable hs]
    have hs' : MeasurableSet ((a + ·) ⁻¹' s) :=
      hs.preimage (continuous_const_add a).measurable
    simp only [ν, MeasureTheory.Measure.smul_apply, smul_eq_mul]
    rw [MeasureTheory.Measure.comap_apply f hf_inj hf_meas_img _ hs',
      MeasureTheory.Measure.comap_apply f hf_inj hf_meas_img _ hs]
    have himg : f '' ((a + ·) ⁻¹' s) = (f a + ·) ⁻¹' (f '' s) := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨a + x, hx, by simp [f, Matrix.mulVec_add]⟩
      · rintro ⟨z, hz, hfz⟩
        refine ⟨z - a, by simpa [add_sub_cancel] using hz, ?_⟩
        have hadd : f a + f (z - a) = f a + y := by
          calc f a + f (z - a)
              = f (a + (z - a)) := (Matrix.mulVec_add D a (z - a)).symm
            _ = f z := by rw [add_sub_cancel]
            _ = f a + y := hfz
        exact add_left_cancel hadd
    rw [himg, MeasureTheory.measure_preimage_add]
  have hν_eq : ν = padicMeasPi p d :=
    eq_of_isAddLeftInvariant_isProbabilityMeasure (padicMeasPi p d) ν
  have hEq : c * padicMeasPi p d (f '' E) = padicMeasPi p d E := by
    have h := congr_arg (fun m => m E) hν_eq
    simp only [ν, MeasureTheory.Measure.smul_apply, smul_eq_mul] at h
    rw [MeasureTheory.Measure.comap_apply f hf_inj hf_meas_img _ hE] at h
    exact h
  refine ⟨hf_meas_img E hE, ?_⟩
  calc padicMeasPi p d (f '' E)
      = (c⁻¹ * c) * padicMeasPi p d (f '' E) := by
        rw [ENNReal.inv_mul_cancel hc_ne_zero hc_ne_top, one_mul]
    _ = c⁻¹ * (c * padicMeasPi p d (f '' E)) := by rw [mul_assoc]
    _ = c⁻¹ * padicMeasPi p d E := by rw [hEq]

theorem padicMeas_linear_image (p d : ℕ) [Fact p.Prime] (hd : 1 ≤ d) :
    ((∀ (a : Fin d → PadicInt p) (r : ℕ),
        IsCompact (Set.range (fun x : Fin d → PadicInt p => a + ((p : PadicInt p) ^ r) • x)) ∧
        IsOpen (Set.range (fun x : Fin d → PadicInt p => a + ((p : PadicInt p) ^ r) • x)) ∧
        padicMeasPi p d
            (Set.range (fun x : Fin d → PadicInt p => a + ((p : PadicInt p) ^ r) • x)) =
          ((p : ENNReal) ^ (d * r))⁻¹) ∧
      (∀ r : ℕ,
        padicMeas p
            (Set.range (fun u : (PadicInt p)ˣ => (p : PadicInt p) ^ r * (u : PadicInt p))) =
          ((p : ENNReal) ^ r)⁻¹ * (1 - (p : ENNReal)⁻¹))) ∧
    ((∀ (A : Matrix (Fin d) (Fin d) (PadicInt p)), A.det ≠ 0 →
        ∀ E : Set (Fin d → PadicInt p), MeasurableSet E →
          MeasurableSet (A.mulVec '' E) ∧
          padicMeasPi p d (A.mulVec '' E) = ENNReal.ofReal ‖A.det‖ * padicMeasPi p d E) ∧
      (∀ U : Matrix.GeneralLinearGroup (Fin d) (PadicInt p),
        MeasureTheory.MeasurePreserving
          (Matrix.mulVec (U : Matrix (Fin d) (Fin d) (PadicInt p)))
          (padicMeasPi p d) (padicMeasPi p d)) ∧
      (∀ (A : Matrix (Fin d) (Fin d) (PadicInt p)), A.det ≠ 0 →
        ∀ r : ℕ,
          IsCompact
            (A.mulVec '' Set.range (fun x : Fin d → PadicInt p => ((p : PadicInt p) ^ r) • x)) ∧
          IsOpen
            (A.mulVec '' Set.range (fun x : Fin d → PadicInt p => ((p : PadicInt p) ^ r) • x)))) := by
  have _ := hd
  have hp : p.Prime := Fact.out
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · -- Part (1a): compact, open, and measure of coset a + p^r Z_p^d
    intro a r
    have hprod : Set.range (fun x : Fin d → PadicInt p => a + ((p : PadicInt p) ^ r) • x) =
        Set.univ.pi (fun i : Fin d =>
          Set.range (fun y : PadicInt p => a i + (p : PadicInt p) ^ r * y)) := by
      ext y
      simp only [Set.mem_range, Set.mem_univ_pi]
      constructor
      · rintro ⟨x, rfl⟩ i
        exact ⟨x i, rfl⟩
      · intro h
        choose x hx using h
        exact ⟨x, funext hx⟩
    rw [hprod]
    refine ⟨isCompact_univ_pi fun i => (padicMeas_coset p (a i) r).1,
      isOpen_set_pi Set.finite_univ fun i _ => (padicMeas_coset p (a i) r).2.1, ?_⟩
    rw [padicMeasPi, MeasureTheory.Measure.pi_pi]
    simp_rw [(padicMeas_coset p _ r).2.2]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow, ← pow_mul,
      mul_comm r d, ← ENNReal.inv_pow]
  · -- Part (1b): measure of unit shell p^r Z_p^×
    intro r
    exact padicMeas_unit_shell p r
  · -- Part (2a): measurability and scaling for general A with det A ≠ 0
    intro A hA E hE
    obtain ⟨U, V, k, hUAV, _, hnorm⟩ := padicInt_matrix_smith_normal A hA
    let D : Matrix (Fin d) (Fin d) (PadicInt p) :=
      Matrix.diagonal (fun i => (p : PadicInt p) ^ k i)
    let Uᵢ : Matrix (Fin d) (Fin d) (PadicInt p) :=
      (U⁻¹ : Matrix.GeneralLinearGroup (Fin d) (PadicInt p))
    let Vᵢ : Matrix (Fin d) (Fin d) (PadicInt p) :=
      (V⁻¹ : Matrix.GeneralLinearGroup (Fin d) (PadicInt p))
    have hA_eq : A = Uᵢ * D * Vᵢ := by
      have hU : Uᵢ * (U : Matrix (Fin d) (Fin d) (PadicInt p)) = 1 := by
        change ((U⁻¹ : Matrix.GeneralLinearGroup (Fin d) (PadicInt p)) :
            Matrix (Fin d) (Fin d) (PadicInt p)) *
          (U : Matrix (Fin d) (Fin d) (PadicInt p)) = 1
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hV : (V : Matrix (Fin d) (Fin d) (PadicInt p)) * Vᵢ = 1 := by
        change (V : Matrix (Fin d) (Fin d) (PadicInt p)) *
          ((V⁻¹ : Matrix.GeneralLinearGroup (Fin d) (PadicInt p)) :
            Matrix (Fin d) (Fin d) (PadicInt p)) = 1
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc A = 1 * A * 1 := by simp
        _ = (Uᵢ * (U : Matrix (Fin d) (Fin d) (PadicInt p))) * A *
            ((V : Matrix (Fin d) (Fin d) (PadicInt p)) * Vᵢ) := by rw [hU, hV]
        _ = Uᵢ * ((U : Matrix (Fin d) (Fin d) (PadicInt p)) * A *
            (V : Matrix (Fin d) (Fin d) (PadicInt p))) * Vᵢ := by simp only [Matrix.mul_assoc]
        _ = Uᵢ * D * Vᵢ := by rw [hUAV]
    have himg : A.mulVec '' E = Uᵢ.mulVec '' (D.mulVec '' (Vᵢ.mulVec '' E)) := by
      rw [hA_eq, Set.image_image, Set.image_image]
      congr 1
      funext x
      simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    obtain ⟨hEV_meas, hEV_eq⟩ := padicMeasPi_gl_image V⁻¹ hE
    obtain ⟨hED_meas, hED_eq⟩ := padicMeasPi_diagonal_image k hEV_meas
    obtain ⟨hEU_meas, hEU_eq⟩ := padicMeasPi_gl_image U⁻¹ hED_meas
    rw [himg]
    refine ⟨hEU_meas, ?_⟩
    rw [hEU_eq, hED_eq, hEV_eq]
    congr 1
    rw [hnorm, zpow_neg, zpow_natCast,
      ENNReal.ofReal_inv_of_pos (pow_pos (Nat.cast_pos.mpr hp.pos) _),
      ENNReal.ofReal_pow (Nat.cast_nonneg p), ENNReal.ofReal_natCast]
  · -- Part (2b): GL_d(Z_p) preserves padicMeasPi
    intro U
    exact padicMeasPi_gl_measurePreserving U
  · -- Part (2c): A(p^r Z_p^d) is compact and open
    intro A hA r
    obtain ⟨U, V, k, hUAV, _, _⟩ := padicInt_matrix_smith_normal A hA
    let D : Matrix (Fin d) (Fin d) (PadicInt p) :=
      Matrix.diagonal (fun i => (p : PadicInt p) ^ k i)
    let Uₘ : Matrix (Fin d) (Fin d) (PadicInt p) := U
    let Uᵢ : Matrix (Fin d) (Fin d) (PadicInt p) :=
      (U⁻¹ : Matrix.GeneralLinearGroup (Fin d) (PadicInt p))
    let Vₘ : Matrix (Fin d) (Fin d) (PadicInt p) := V
    let Vᵢ : Matrix (Fin d) (Fin d) (PadicInt p) :=
      (V⁻¹ : Matrix.GeneralLinearGroup (Fin d) (PadicInt p))
    have hU_left : Uᵢ * Uₘ = 1 := by
      change ((U⁻¹ : Matrix.GeneralLinearGroup (Fin d) (PadicInt p)) :
          Matrix (Fin d) (Fin d) (PadicInt p)) *
        (U : Matrix (Fin d) (Fin d) (PadicInt p)) = 1
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hU_right : Uₘ * Uᵢ = 1 := by
      change (U : Matrix (Fin d) (Fin d) (PadicInt p)) *
        ((U⁻¹ : Matrix.GeneralLinearGroup (Fin d) (PadicInt p)) :
          Matrix (Fin d) (Fin d) (PadicInt p)) = 1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hV_left : Vᵢ * Vₘ = 1 := by
      change ((V⁻¹ : Matrix.GeneralLinearGroup (Fin d) (PadicInt p)) :
          Matrix (Fin d) (Fin d) (PadicInt p)) *
        (V : Matrix (Fin d) (Fin d) (PadicInt p)) = 1
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hV_right : Vₘ * Vᵢ = 1 := by
      change (V : Matrix (Fin d) (Fin d) (PadicInt p)) *
        ((V⁻¹ : Matrix.GeneralLinearGroup (Fin d) (PadicInt p)) :
          Matrix (Fin d) (Fin d) (PadicInt p)) = 1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hA_eq : A = Uᵢ * D * Vᵢ := by
      calc A = 1 * A * 1 := by simp
        _ = (Uᵢ * Uₘ) * A * (Vₘ * Vᵢ) := by rw [hU_left, hV_right]
        _ = Uᵢ * (Uₘ * A * Vₘ) * Vᵢ := by simp only [Matrix.mul_assoc]
        _ = Uᵢ * D * Vᵢ := by rw [hUAV]
    let B : Set (Fin d → PadicInt p) :=
      Set.range (fun x : Fin d → PadicInt p => ((p : PadicInt p) ^ r) • x)
    have hVB : Vᵢ.mulVec '' B = B := by
      ext y
      simp only [B, Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨Vᵢ.mulVec x, (Matrix.mulVec_smul Vᵢ _ x).symm⟩
      · rintro ⟨x, rfl⟩
        refine ⟨((p : PadicInt p) ^ r) • Vₘ.mulVec x, ⟨Vₘ.mulVec x, rfl⟩, ?_⟩
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hV_left, Matrix.one_mulVec]
    let P : Set (Fin d → PadicInt p) :=
      Set.univ.pi (fun i : Fin d =>
        Set.range (fun y : PadicInt p => (p : PadicInt p) ^ (k i + r) * y))
    have hDB : D.mulVec '' B = P := by
      ext y
      simp only [B, P, Set.mem_image, Set.mem_range, Set.mem_univ_pi]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩ i
        refine ⟨x i, ?_⟩
        simp [D, Matrix.mulVec_diagonal, pow_add, mul_assoc]
      · intro h
        choose x hx using h
        refine ⟨((p : PadicInt p) ^ r) • x, ⟨x, rfl⟩, ?_⟩
        funext i
        simpa [D, Matrix.mulVec_diagonal, pow_add, mul_assoc] using hx i
    have hAB : A.mulVec '' B = Uᵢ.mulVec '' P := by
      have himg : A.mulVec '' B = Uᵢ.mulVec '' (D.mulVec '' (Vᵢ.mulVec '' B)) := by
        rw [hA_eq, Set.image_image, Set.image_image]
        congr 1
        funext x
        simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [himg, hVB, hDB]
    have hP_compact : IsCompact P :=
      isCompact_univ_pi fun i => (padicMeas_pow_ideal p (k i + r)).1
    have hP_open : IsOpen P :=
      isOpen_set_pi Set.finite_univ fun i _ => (padicMeas_pow_ideal p (k i + r)).2.1
    change IsCompact (A.mulVec '' B) ∧ IsOpen (A.mulVec '' B)
    rw [hAB]
    refine ⟨hP_compact.image (continuous_mulVec_padicInt Uᵢ), ?_⟩
    have hpre : Uᵢ.mulVec '' P = Uₘ.mulVec ⁻¹' P := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa [Matrix.mulVec_mulVec, hU_right] using hx
      · intro hy
        exact ⟨Uₘ.mulVec y, hy, by rw [Matrix.mulVec_mulVec, hU_left, Matrix.one_mulVec]⟩
    rw [hpre]
    exact hP_open.preimage (continuous_mulVec_padicInt Uₘ)

end Cl3DhN2Lattice
end
