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
import Formal.Cl3DhN2Lattice.L_jacobian
import Formal.Cl3DhN2Lattice.L_padic_linear_measure
import Formal.Cl3DhN2Lattice.L_padic_poly_cov
import Formal.Cl3DhN2Lattice.L_local_order_membership
import Formal.Cl3DhN2Lattice.L_local_struct_1

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma forall_fin_four {P : Fin 4 → Prop} :
    (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i => by fin_cases i <;> assumption⟩

private lemma three_mem_localFundDisc (p : ℕ) [Fact p.Prime] :
    (3 : PadicInt p) ∈ localFundDisc p := by
  have hp : p.Prime := Fact.out
  unfold localFundDisc
  split_ifs with h2
  · left
    exact ⟨0, by ring⟩
  · rintro ⟨q, hq⟩
    have hmod := congrArg (PadicInt.toZModPow 2) hq
    simp only [map_ofNat, map_mul, map_pow, map_natCast] at hmod
    have hp2_zero : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by
      norm_cast
      exact ZMod.natCast_self (p ^ 2)
    rw [hp2_zero, zero_mul] at hmod
    have hdvd : p ^ 2 ∣ 3 := (ZMod.natCast_eq_zero_iff 3 (p ^ 2)).mp hmod
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have hle : p ^ 2 ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    nlinarith

private lemma isOpen_localFundDisc (p : ℕ) [Fact p.Prime] :
    IsOpen (localFundDisc p) := by
  have h := (localOrder_mem_iff p (3 : PadicInt p) (three_mem_localFundDisc p)).2.2
  rw [h.1]
  exact (h.2.2.2.2.2.1.union h.2.2.2.2.2.2.2.1).union h.2.2.2.2.2.2.2.2.2.1

private lemma padicInt_norm_eq_coe (p : ℕ) [Fact p.Prime] (x : PadicInt p) :
    ‖x‖ = ‖(x : Padic p)‖ := rfl

private lemma ofReal_norm_p_pow (p m : ℕ) [Fact p.Prime] :
    ENNReal.ofReal ‖((p : Padic p) ^ m)‖ = ((p : ENNReal) ^ m)⁻¹ := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  rw [norm_pow, Padic.norm_p, inv_pow,
    ENNReal.ofReal_inv_of_pos (pow_pos hp_pos m),
    ENNReal.ofReal_pow hp_pos.le, ENNReal.ofReal_natCast]

private lemma lintegral_padicMeasPi_four_restrict
    (p : ℕ) [Fact p.Prime]
    (s0 s2 s3 : Set (PadicInt p))
    (H : (Fin 4 → PadicInt p) → ENNReal) (hH : Measurable H) :
    MeasureTheory.lintegral
      ((padicMeasPi p 4).restrict (Set.pi Set.univ ![s0, Set.univ, s2, s3])) H =
    MeasureTheory.lintegral ((padicMeas p).restrict s0) (fun D =>
      MeasureTheory.lintegral (padicMeas p) (fun r =>
        MeasureTheory.lintegral ((padicMeas p).restrict s2) (fun y =>
          MeasureTheory.lintegral ((padicMeas p).restrict s3) (fun v₁ =>
            H ![D, r, y, v₁])))) := by
  let μ := padicMeas p
  let μ0 := μ.restrict s0
  let μ2 := μ.restrict s2
  let μ3 := μ.restrict s3
  let ν : Fin 4 → MeasureTheory.Measure (PadicInt p) := ![μ0, μ, μ2, μ3]
  let t : Fin 4 → Set (PadicInt p) := ![s0, Set.univ, s2, s3]
  have hν_eq : ∀ i : Fin 4, ν i = μ.restrict (t i) := by
    intro i
    fin_cases i <;> simp [ν, t, μ0, μ2, μ3]
  have : ∀ i : Fin 4, MeasureTheory.SigmaFinite (ν i) := fun i => by
    rw [hν_eq i]
    infer_instance
  have hrest_eq : (padicMeasPi p 4).restrict (Set.pi Set.univ t) = MeasureTheory.Measure.pi ν := by
    symm
    refine MeasureTheory.Measure.pi_eq (fun u hu => ?_)
    rw [MeasureTheory.Measure.restrict_apply (MeasurableSet.univ_pi hu)]
    have hinter : Set.pi Set.univ u ∩ Set.pi Set.univ t = Set.pi Set.univ (fun i => u i ∩ t i) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, true_implies]
      exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
    rw [hinter, padicMeasPi, MeasureTheory.Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hν_eq i, MeasureTheory.Measure.restrict_apply (hu i)]
  let e : PadicInt p × PadicInt p × PadicInt p × PadicInt p → (Fin 4 → PadicInt p) :=
    fun q => ![q.1, q.2.1, q.2.2.1, q.2.2.2]
  have he_meas : Measurable e := by
    rw [measurable_pi_iff]
    intro i
    fin_cases i
    · exact measurable_fst
    · exact measurable_fst.comp measurable_snd
    · exact measurable_fst.comp (measurable_snd.comp measurable_snd)
    · exact measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hmap_eq :
      MeasureTheory.Measure.map e (μ0.prod (μ.prod (μ2.prod μ3))) = MeasureTheory.Measure.pi ν := by
    symm
    refine MeasureTheory.Measure.pi_eq (fun u hu => ?_)
    rw [MeasureTheory.Measure.map_apply he_meas (MeasurableSet.univ_pi hu)]
    have hpre : e ⁻¹' Set.pi Set.univ u = u 0 ×ˢ (u 1 ×ˢ (u 2 ×ˢ u 3)) := by
      ext ⟨D, r, y, v₁⟩
      simp [e, forall_fin_four]
    rw [hpre, MeasureTheory.Measure.prod_prod, MeasureTheory.Measure.prod_prod,
      MeasureTheory.Measure.prod_prod, Fin.prod_univ_four]
    change μ0 (u 0) * (μ (u 1) * (μ2 (u 2) * μ3 (u 3))) =
      μ0 (u 0) * μ (u 1) * μ2 (u 2) * μ3 (u 3)
    ring
  rw [hrest_eq, ← hmap_eq, MeasureTheory.lintegral_map hH he_meas]
  have h1 : Measurable (fun q : PadicInt p × PadicInt p × PadicInt p × PadicInt p => H (e q)) :=
    hH.comp he_meas
  rw [MeasureTheory.lintegral_prod _ h1.aemeasurable]
  refine MeasureTheory.lintegral_congr fun D => ?_
  have h2 : Measurable (fun q : PadicInt p × PadicInt p × PadicInt p => H ![D, q.1, q.2.1, q.2.2]) := by
    have hmap2 : Measurable (fun q : PadicInt p × PadicInt p × PadicInt p =>
        (![D, q.1, q.2.1, q.2.2] : Fin 4 → PadicInt p)) := by
      rw [measurable_pi_iff]
      intro i
      fin_cases i
      · exact measurable_const
      · exact measurable_fst
      · exact measurable_fst.comp measurable_snd
      · exact measurable_snd.comp measurable_snd
    exact hH.comp hmap2
  rw [MeasureTheory.lintegral_prod _ h2.aemeasurable]
  refine MeasureTheory.lintegral_congr fun r => ?_
  have h3 : Measurable (fun q : PadicInt p × PadicInt p => H ![D, r, q.1, q.2]) := by
    have hmap3 : Measurable (fun q : PadicInt p × PadicInt p =>
        (![D, r, q.1, q.2] : Fin 4 → PadicInt p)) := by
      rw [measurable_pi_iff]
      intro i
      fin_cases i
      · exact measurable_const
      · exact measurable_const
      · exact measurable_fst
      · exact measurable_snd
    exact hH.comp hmap3
  rw [MeasureTheory.lintegral_prod _ h3.aemeasurable]

theorem localValidSet_measure_eq_raw_integral (p k : ℕ) [Fact p.Prime]
    (F : (Fin 4 → PadicInt p) → ENNReal)
    (hF : ∀ w : Fin 4 → PadicInt p,
      F w = tsum (Set.indicator
        {x : Fin 4 → PadicInt p |
          x ∈ localValidOpen p k ∧
          syzygyPhi ((p ^ k : ℕ) : Padic p) (fun i : Fin 4 => (x i : Padic p)) =
            (fun i : Fin 4 => (w i : Padic p))}
        (fun x : Fin 4 → PadicInt p =>
          ENNReal.ofReal
            (1 / ‖syzygyU1 (fun i : Fin 4 => (x i : Padic p)) ((p ^ k : ℕ) : Padic p)‖)))) :
    Measurable F ∧
    (∀ w : Fin 4 → PadicInt p,
      ¬ (w 0 ∈ localFundDisc p ∧ w 2 ≠ 0 ∧ w 3 ≠ 0) → F w = 0) ∧
    padicMeasPi p 4 (localValidSetPow p k) = padicMeasPi p 4 (localValidOpen p k) ∧
    padicMeasPi p 4 (localValidOpen p k) =
      ((p : ENNReal) ^ (5 * k))⁻¹ * ENNReal.ofReal (1 / ‖(4 : Padic p)‖) *
        MeasureTheory.lintegral ((padicMeas p).restrict (localFundDisc p))
          (fun D : PadicInt p =>
            MeasureTheory.lintegral (padicMeas p)
              (fun r : PadicInt p =>
                MeasureTheory.lintegral ((padicMeas p).restrict {y : PadicInt p | y ≠ 0})
                  (fun y : PadicInt p =>
                    ENNReal.ofReal (1 / ‖y‖) *
                      MeasureTheory.lintegral ((padicMeas p).restrict {v₁ : PadicInt p | v₁ ≠ 0})
                        (fun v₁ : PadicInt p => F ![D, r, y, v₁])))) := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp_pos
  set sQ : Padic p := ((p ^ k : ℕ) : Padic p) with hsQ_def
  have hsQ_pow : sQ = (p : Padic p) ^ k := by
    simp [hsQ_def]
  have hpQ_ne : (p : Padic p) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hsQ_ne : sQ ≠ 0 := by
    rw [hsQ_pow]
    exact pow_ne_zero k hpQ_ne
  have h4Q_ne : (4 : Padic p) ≠ 0 := by norm_num
  have hpZ_ne : (p : PadicInt p) ≠ 0 := by
    intro h
    apply hpQ_ne
    have := congrArg (fun z : PadicInt p => (z : Padic p)) h
    simpa using this

  have hopen_ne : ∀ x ∈ localValidOpen p k,
      (x 0 : Padic p) ≠ 0 ∧
      syzygyY (fun i => (x i : Padic p)) sQ ≠ 0 ∧
      syzygyU1 (fun i => (x i : Padic p)) sQ ≠ 0 := by
    intro x hx
    have hprod : (x 0 : Padic p) * (x 1 : Padic p) *
        syzygyY (fun i => (x i : Padic p)) sQ *
        syzygyZ (fun i => (x i : Padic p)) sQ *
        syzygyD (fun i => (x i : Padic p)) sQ *
        syzygyU1 (fun i => (x i : Padic p)) sQ ≠ 0 := hx.2
    refine ⟨?_, ?_, ?_⟩
    · intro h; apply hprod; rw [h]; ring
    · intro h; apply hprod; rw [h]; ring
    · intro h; apply hprod; rw [h]; ring

  -- Step 1: Openness of localValidOpen and equality of measures
  have hU_open : IsOpen (localValidSetPow p k) :=
    (localValidSet_mod_pow p (p ^ k) hpk_pos).2.2.1
  let fPoly : MvPolynomial (Fin 4) (Padic p) :=
    MvPolynomial.X 0 * MvPolynomial.X 1 *
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 * MvPolynomial.X 2) *
      (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 3) *
      DnumPoly (Padic p) *
      (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
        2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 +
        MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 3)
  have hfPoly_eval : ∀ x : Fin 4 → Padic p,
      MvPolynomial.eval x fPoly =
        (x 0 * x 1 * syzygyY x sQ * syzygyZ x sQ * syzygyD x sQ * syzygyU1 x sQ) * sQ ^ 13 := by
    intro x
    have hfwd := syzygy_forward x sQ hsQ_ne
    have hY : syzygyY x sQ * sQ ^ 2 = x 0 ^ 2 + x 1 * x 2 := by
      unfold syzygyY
      exact div_mul_cancel₀ _ (pow_ne_zero 2 hsQ_ne)
    have hZ : syzygyZ x sQ * sQ ^ 2 = x 1 ^ 2 + x 0 * x 3 := by
      unfold syzygyZ
      exact div_mul_cancel₀ _ (pow_ne_zero 2 hsQ_ne)
    have hD : syzygyD x sQ * sQ ^ 6 = Dnum x := hfwd.2.2.1
    have hU1 : syzygyU1 x sQ * sQ ^ 3 =
        x 0 ^ 2 * x 1 + 2 * x 1 ^ 2 * x 2 + x 0 * x 2 * x 3 := by
      rw [hfwd.1]
      exact div_mul_cancel₀ _ (pow_ne_zero 3 hsQ_ne)
    have hev : MvPolynomial.eval x fPoly =
        x 0 * x 1 * (x 0 ^ 2 + x 1 * x 2) * (x 1 ^ 2 + x 0 * x 3) * Dnum x *
          (x 0 ^ 2 * x 1 + 2 * x 1 ^ 2 * x 2 + x 0 * x 2 * x 3) := by
      simp [fPoly, DnumPoly, Dnum]
    rw [hev, ← hY, ← hZ, ← hD, ← hU1]
    ring
  have hfPoly_ne : fPoly ≠ 0 := by
    intro h0
    have hev0 : MvPolynomial.eval ![(1 : Padic p), 1, 1, 2] fPoly = 0 := by
      rw [h0, map_zero]
    have hev690 : MvPolynomial.eval ![(1 : Padic p), 1, 1, 2] fPoly = 690 := by
      simp [fPoly, DnumPoly, Dnum]
      norm_num
    rw [hev690] at hev0
    norm_num at hev0
  let Z : Set (Fin 4 → PadicInt p) :=
    {x : Fin 4 → PadicInt p | MvPolynomial.eval (fun i : Fin 4 => (x i : Padic p)) fPoly = 0}
  have hZ_meas : padicMeasPi p 4 Z = 0 :=
    (padic_poly_global_cov p 4 (by omega)).2 fPoly hfPoly_ne
  have hZ_closed : IsClosed Z := by
    have hcont : Continuous (fun x : Fin 4 → PadicInt p =>
        MvPolynomial.eval (fun i : Fin 4 => (x i : Padic p)) fPoly) := by
      have heq : (fun x : Fin 4 → PadicInt p =>
          MvPolynomial.eval (fun i : Fin 4 => (x i : Padic p)) fPoly) =
          (fun x : Fin 4 → PadicInt p =>
            (x 0 : Padic p) * (x 1 : Padic p) *
              ((x 0 : Padic p) ^ 2 + (x 1 : Padic p) * (x 2 : Padic p)) *
              ((x 1 : Padic p) ^ 2 + (x 0 : Padic p) * (x 3 : Padic p)) *
              Dnum (fun i : Fin 4 => (x i : Padic p)) *
              ((x 0 : Padic p) ^ 2 * (x 1 : Padic p) +
                2 * (x 1 : Padic p) ^ 2 * (x 2 : Padic p) +
                (x 0 : Padic p) * (x 2 : Padic p) * (x 3 : Padic p))) := by
        ext x
        simp [fPoly, DnumPoly, Dnum]
      rw [heq]
      unfold Dnum
      fun_prop
    exact isClosed_singleton.preimage hcont
  have hUopen_eq : localValidOpen p k = localValidSetPow p k \ Z := by
    ext x
    simp only [localValidOpen, Set.mem_ofPred_eq, Set.mem_sdiff, Z]
    constructor
    · rintro ⟨hx, hne⟩
      refine ⟨hx, ?_⟩
      rw [hfPoly_eval]
      exact mul_ne_zero hne (pow_ne_zero 13 hsQ_ne)
    · rintro ⟨hx, hne⟩
      refine ⟨hx, ?_⟩
      intro h0
      apply hne
      rw [hfPoly_eval, h0, zero_mul]
  have hUopen_open : IsOpen (localValidOpen p k) := by
    rw [hUopen_eq]
    exact hU_open.sdiff hZ_closed
  have hmeas_eq : padicMeasPi p 4 (localValidSetPow p k) = padicMeasPi p 4 (localValidOpen p k) := by
    rw [hUopen_eq, MeasureTheory.measure_sdiff_null hZ_meas]

  -- Step 2: Apply padic_poly_global_cov to syzygyPhiTildePoly on localValidOpen p k
  let P : Fin 4 → MvPolynomial (Fin 4) (PadicInt p) := syzygyPhiTildePoly (PadicInt p)
  have hP_eval : ∀ x : Fin 4 → PadicInt p,
      (fun i : Fin 4 => MvPolynomial.eval x (P i)) = syzygyPhiTilde x := by
    intro x
    ext i
    fin_cases i <;> simp [P, syzygyPhiTildePoly, syzygyPhiTilde, Dnum]
  let J : (Fin 4 → PadicInt p) → PadicInt p := fun x =>
    Matrix.det (Matrix.of (fun i j : Fin 4 => MvPolynomial.eval x (MvPolynomial.pderiv j (P i))))
  have hJ_eq : ∀ x : Fin 4 → PadicInt p,
      J x = 4 * (x 0 ^ 2 + x 1 * x 2) *
        (x 0 ^ 2 * x 1 + 2 * x 1 ^ 2 * x 2 + x 0 * x 2 * x 3) := by
    intro x
    have hmap : J x = MvPolynomial.eval x
        (Matrix.det (Matrix.of fun i j : Fin 4 => MvPolynomial.pderiv j (P i))) := by
      have h := RingHom.map_det (MvPolynomial.eval x)
        (Matrix.of fun i j : Fin 4 => MvPolynomial.pderiv j (P i))
      rw [h]
      congr 1
    rw [hmap, (syzygy_jacobian_det (PadicInt p)).2]
    simp
  have hJ_coe : ∀ x : Fin 4 → PadicInt p,
      (J x : Padic p) = 4 * sQ ^ 5 *
        syzygyY (fun i => (x i : Padic p)) sQ *
        syzygyU1 (fun i => (x i : Padic p)) sQ := by
    intro x
    let xQ : Fin 4 → Padic p := fun i => (x i : Padic p)
    have hfwd := syzygy_forward xQ sQ hsQ_ne
    have hY : syzygyY xQ sQ * sQ ^ 2 = xQ 0 ^ 2 + xQ 1 * xQ 2 := by
      unfold syzygyY
      exact div_mul_cancel₀ _ (pow_ne_zero 2 hsQ_ne)
    have hU1 : syzygyU1 xQ sQ * sQ ^ 3 =
        xQ 0 ^ 2 * xQ 1 + 2 * xQ 1 ^ 2 * xQ 2 + xQ 0 * xQ 2 * xQ 3 := by
      rw [hfwd.1]
      exact div_mul_cancel₀ _ (pow_ne_zero 3 hsQ_ne)
    rw [hJ_eq]
    push_cast
    change 4 * (xQ 0 ^ 2 + xQ 1 * xQ 2) *
      (xQ 0 ^ 2 * xQ 1 + 2 * xQ 1 ^ 2 * xQ 2 + xQ 0 * xQ 2 * xQ 3) = _
    rw [← hY, ← hU1]
    ring
  have hJ_ne : ∀ x ∈ localValidOpen p k, J x ≠ 0 := by
    intro x hx h0
    have ⟨_, hY_ne, hU1_ne⟩ := hopen_ne x hx
    have hcoe0 : (J x : Padic p) = 0 := by simp [h0]
    rw [hJ_coe] at hcoe0
    have hne : 4 * sQ ^ 5 * syzygyY (fun i => (x i : Padic p)) sQ *
        syzygyU1 (fun i => (x i : Padic p)) sQ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero h4Q_ne (pow_ne_zero 5 hsQ_ne)) hY_ne) hU1_ne
    exact hne hcoe0

  have hcov := ((padic_poly_global_cov p 4 (by omega)).1 P (localValidOpen p k) hUopen_open hJ_ne).2
    (fun _ => (1 : ENNReal)) measurable_const
  let Gtilde : (Fin 4 → PadicInt p) → ENNReal := fun y =>
    ∑' x : Fin 4 → PadicInt p,
      Set.indicator
        {z : Fin 4 → PadicInt p | z ∈ localValidOpen p k ∧ syzygyPhiTilde z = y}
        (fun z => (1 : ENNReal) / ENNReal.ofReal ‖J z‖)
        x
  have hG_eq : Gtilde = (fun y : Fin 4 → PadicInt p =>
      ∑' x : Fin 4 → PadicInt p,
        Set.indicator
          {z : Fin 4 → PadicInt p |
            z ∈ localValidOpen p k ∧ (fun i : Fin 4 => MvPolynomial.eval z (P i)) = y}
          (fun z => (1 : ENNReal) / ENNReal.ofReal ‖J z‖)
          x) := by
    ext y
    simp_rw [hP_eval]
    rfl
  have hG_meas : Measurable Gtilde := by
    rw [hG_eq]
    exact hcov.1
  have hG_int : padicMeasPi p 4 (localValidOpen p k) =
      MeasureTheory.lintegral (padicMeasPi p 4) Gtilde := by
    rw [hG_eq, ← hcov.2]
    simp

  -- Step 3: Diagonal linear map L and fiber equivalence
  let dvec : Fin 4 → PadicInt p :=
    ![(p : PadicInt p) ^ (6 * k), (p : PadicInt p) ^ (2 * k), (p : PadicInt p) ^ (2 * k), 1]
  let A : Matrix (Fin 4) (Fin 4) (PadicInt p) := Matrix.diagonal dvec
  let L : (Fin 4 → PadicInt p) → (Fin 4 → PadicInt p) := A.mulVec
  have hL_apply : ∀ w : Fin 4 → PadicInt p,
      L w 0 = (p : PadicInt p) ^ (6 * k) * w 0 ∧
      L w 1 = (p : PadicInt p) ^ (2 * k) * w 1 ∧
      L w 2 = (p : PadicInt p) ^ (2 * k) * w 2 ∧
      L w 3 = w 3 := by
    intro w
    simp [L, A, dvec, Matrix.mulVec_diagonal]
  have hAdet : A.det = (p : PadicInt p) ^ (10 * k) := by
    simp only [A, Matrix.det_diagonal, Fin.prod_univ_four, dvec, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_one]
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hAdet_ne : A.det ≠ 0 := by
    rw [hAdet]
    exact pow_ne_zero (10 * k) hpZ_ne
  have hAdet_norm : ENNReal.ofReal ‖A.det‖ = ((p : ENNReal) ^ (10 * k))⁻¹ := by
    rw [hAdet, padicInt_norm_eq_coe]
    push_cast
    exact ofReal_norm_p_pow p (10 * k)
  have hL_meas : Measurable L := by
    rw [measurable_pi_iff]
    intro i
    have hdi : (fun w : Fin 4 → PadicInt p => L w i) = (fun w => dvec i * w i) := by
      ext w
      simp [L, A, Matrix.mulVec_diagonal]
    rw [hdi]
    exact measurable_const.mul (measurable_pi_apply i)

  have hfiber_iff : ∀ x w : Fin 4 → PadicInt p,
      syzygyPhiTilde x = L w ↔
        syzygyPhi sQ (fun i : Fin 4 => (x i : Padic p)) = (fun i : Fin 4 => (w i : Padic p)) := by
    intro x w
    let xQ : Fin 4 → Padic p := fun i => (x i : Padic p)
    let wQ : Fin 4 → Padic p := fun i => (w i : Padic p)
    have hfwd := syzygy_forward xQ sQ hsQ_ne
    have hD : syzygyD xQ sQ * sQ ^ 6 = Dnum xQ := hfwd.2.2.1
    have hR : syzygyR xQ sQ * sQ ^ 2 = xQ 2 * xQ 3 - xQ 0 * xQ 1 := by
      unfold syzygyR
      exact div_mul_cancel₀ _ (pow_ne_zero 2 hsQ_ne)
    have hY : syzygyY xQ sQ * sQ ^ 2 = xQ 0 ^ 2 + xQ 1 * xQ 2 := by
      unfold syzygyY
      exact div_mul_cancel₀ _ (pow_ne_zero 2 hsQ_ne)
    have hL := hL_apply w
    have hs6 : ((p : Padic p) ^ (6 * k)) = sQ ^ 6 := by
      rw [hsQ_pow, ← pow_mul, mul_comm]
    have hs2 : ((p : Padic p) ^ (2 * k)) = sQ ^ 2 := by
      rw [hsQ_pow, ← pow_mul, mul_comm]
    have hDnum_coe : ((Dnum x : PadicInt p) : Padic p) = Dnum xQ := by
      unfold Dnum
      push_cast
      rfl
    rw [funext_iff, funext_iff, forall_fin_four, forall_fin_four]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h0' : Dnum x = (p : PadicInt p) ^ (6 * k) * w 0 := h0.trans hL.1
        have h0'' : Dnum xQ = sQ ^ 6 * wQ 0 := by
          have := congrArg (fun z : PadicInt p => (z : Padic p)) h0'
          rw [hDnum_coe] at this
          push_cast at this
          rw [← hs6]
          exact this
        change syzygyD xQ sQ = wQ 0
        exact mul_right_cancel₀ (pow_ne_zero 6 hsQ_ne) (by rw [hD, h0'', mul_comm])
      · have h1' : x 2 * x 3 - x 0 * x 1 = (p : PadicInt p) ^ (2 * k) * w 1 := h1.trans hL.2.1
        have h1'' : xQ 2 * xQ 3 - xQ 0 * xQ 1 = sQ ^ 2 * wQ 1 := by
          have := congrArg (fun z : PadicInt p => (z : Padic p)) h1'
          push_cast at this
          rw [← hs2]
          exact this
        change syzygyR xQ sQ = wQ 1
        exact mul_right_cancel₀ (pow_ne_zero 2 hsQ_ne) (by rw [hR, h1'', mul_comm])
      · have h2' : x 0 ^ 2 + x 1 * x 2 = (p : PadicInt p) ^ (2 * k) * w 2 := h2.trans hL.2.2.1
        have h2'' : xQ 0 ^ 2 + xQ 1 * xQ 2 = sQ ^ 2 * wQ 2 := by
          have := congrArg (fun z : PadicInt p => (z : Padic p)) h2'
          push_cast at this
          rw [← hs2]
          exact this
        change syzygyY xQ sQ = wQ 2
        exact mul_right_cancel₀ (pow_ne_zero 2 hsQ_ne) (by rw [hY, h2'', mul_comm])
      · have h3' : x 0 = w 3 := h3.trans hL.2.2.2
        change (x 0 : Padic p) = (w 3 : Padic p)
        exact congrArg (fun z : PadicInt p => (z : Padic p)) h3'
    · rintro ⟨h0, h1, h2, h3⟩
      change syzygyD xQ sQ = wQ 0 at h0
      change syzygyR xQ sQ = wQ 1 at h1
      change syzygyY xQ sQ = wQ 2 at h2
      change (x 0 : Padic p) = (w 3 : Padic p) at h3
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hL.1]
        apply Subtype.ext
        change ((Dnum x : PadicInt p) : Padic p) =
          (((p : PadicInt p) ^ (6 * k) * w 0 : PadicInt p) : Padic p)
        rw [hDnum_coe]
        push_cast
        change Dnum xQ = (p : Padic p) ^ (6 * k) * wQ 0
        rw [hs6, ← hD, h0, mul_comm]
      · rw [hL.2.1]
        apply Subtype.ext
        change ((x 2 * x 3 - x 0 * x 1 : PadicInt p) : Padic p) =
          (((p : PadicInt p) ^ (2 * k) * w 1 : PadicInt p) : Padic p)
        push_cast
        change xQ 2 * xQ 3 - xQ 0 * xQ 1 = (p : Padic p) ^ (2 * k) * wQ 1
        rw [hs2, ← hR, h1, mul_comm]
      · rw [hL.2.2.1]
        apply Subtype.ext
        change ((x 0 ^ 2 + x 1 * x 2 : PadicInt p) : Padic p) =
          (((p : PadicInt p) ^ (2 * k) * w 2 : PadicInt p) : Padic p)
        push_cast
        change xQ 0 ^ 2 + xQ 1 * xQ 2 = (p : Padic p) ^ (2 * k) * wQ 2
        rw [hs2, ← hY, h2, mul_comm]
      · rw [hL.2.2.2]
        exact Subtype.ext h3

  have hmem_image : ∀ x ∈ localValidOpen p k,
      ∃ w : Fin 4 → PadicInt p,
        (w 0 ∈ localFundDisc p ∧ w 2 ≠ 0 ∧ w 3 ≠ 0) ∧
        syzygyPhi sQ (fun i => (x i : Padic p)) = (fun i => (w i : Padic p)) ∧
        syzygyPhiTilde x = L w := by
    intro x hx
    rcases hx.1 with ⟨y, z, r, D, u₁, u₂, w₁, w₂, hy, hz, hr, hD, _, _, _, _, hD_mem, _⟩
    let w : Fin 4 → PadicInt p := ![D, r, y, x 0]
    have hphi : syzygyPhi sQ (fun i => (x i : Padic p)) = (fun i => (w i : Padic p)) := by
      ext i
      fin_cases i
      · exact hD.symm
      · exact hr.symm
      · exact hy.symm
      · rfl
    have ⟨hx0Q_ne, hYQ_ne, _⟩ := hopen_ne x hx
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply hYQ_ne
      rw [← hy, hy0]
      rfl
    have hx0_ne : x 0 ≠ 0 := by
      intro hx0
      apply hx0Q_ne
      rw [hx0]
      rfl
    refine ⟨w, ⟨hD_mem, hy_ne, hx0_ne⟩, hphi, (hfiber_iff x w).mpr hphi⟩

  -- Conjunct 2: Vanishing of F outside 𝒟_p × ℤ_p × (ℤ_p \ {0}) × (ℤ_p \ {0})
  have hF_vanish : ∀ w : Fin 4 → PadicInt p,
      ¬ (w 0 ∈ localFundDisc p ∧ w 2 ≠ 0 ∧ w 3 ≠ 0) → F w = 0 := by
    intro w hw
    rw [hF w]
    have hempty : {x : Fin 4 → PadicInt p |
        x ∈ localValidOpen p k ∧
        syzygyPhi sQ (fun i : Fin 4 => (x i : Padic p)) =
          (fun i : Fin 4 => (w i : Padic p))} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hx hphi
      rcases hmem_image x hx with ⟨w', hw', hphi', _⟩
      have hww' : w = w' := by
        funext i
        exact Subtype.ext (congrFun (hphi.symm.trans hphi') i)
      exact hw (hww' ▸ hw')
    rw [hempty, Set.indicator_empty]
    simp

  have hG_vanish_range : ∀ u : Fin 4 → PadicInt p, u ∉ Set.range L → Gtilde u = 0 := by
    intro u hu
    simp only [Gtilde]
    have hempty : {z : Fin 4 → PadicInt p | z ∈ localValidOpen p k ∧ syzygyPhiTilde z = u} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hz hphi
      rcases hmem_image z hz with ⟨w', _, _, hLw'⟩
      exact hu ⟨w', hLw'.symm.trans hphi⟩
    rw [hempty, Set.indicator_empty]
    simp

  have hG_vanish_L : ∀ w : Fin 4 → PadicInt p,
      ¬ (w 0 ∈ localFundDisc p ∧ w 2 ≠ 0 ∧ w 3 ≠ 0) → Gtilde (L w) = 0 := by
    intro w hw
    simp only [Gtilde]
    have hempty : {z : Fin 4 → PadicInt p |
        z ∈ localValidOpen p k ∧ syzygyPhiTilde z = L w} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hz hLw
      have hphi := (hfiber_iff z w).mp hLw
      rcases hmem_image z hz with ⟨w', hw', hphi', _⟩
      have hww' : w = w' := by
        funext i
        exact Subtype.ext (congrFun (hphi.symm.trans hphi') i)
      exact hw (hww' ▸ hw')
    rw [hempty, Set.indicator_empty]
    simp

  -- Step 4: Pointwise identity between F and Gtilde ∘ L
  let c : ENNReal := ((p : ENNReal) ^ (5 * k))⁻¹ * ENNReal.ofReal ‖(4 : Padic p)‖
  have hp5_ne0 : ((p : ENNReal) ^ (5 * k)) ≠ 0 :=
    pow_ne_zero (5 * k) (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hp5_ne_top : ((p : ENNReal) ^ (5 * k)) ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
  have h4_norm_pos : 0 < ‖(4 : Padic p)‖ := norm_pos_iff.mpr h4Q_ne
  have hc_ne0 : c ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · exact ENNReal.inv_ne_zero.mpr hp5_ne_top
    · exact (ENNReal.ofReal_pos.mpr h4_norm_pos).ne'
  have hc_ne_top : c ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hp5_ne0) ENNReal.ofReal_ne_top

  have hJ_norm : ∀ x : Fin 4 → PadicInt p,
      ENNReal.ofReal ‖J x‖ =
        c * ENNReal.ofReal ‖syzygyY (fun i => (x i : Padic p)) sQ‖ *
          ENNReal.ofReal ‖syzygyU1 (fun i => (x i : Padic p)) sQ‖ := by
    intro x
    rw [padicInt_norm_eq_coe, hJ_coe, norm_mul, norm_mul, norm_mul,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity)]
    have hs5 : ENNReal.ofReal ‖sQ ^ 5‖ = ((p : ENNReal) ^ (5 * k))⁻¹ := by
      rw [hsQ_pow, ← pow_mul, mul_comm]
      exact ofReal_norm_p_pow p (5 * k)
    rw [hs5]
    simp only [c]
    ring

  have hFG_pt : ∀ w : Fin 4 → PadicInt p,
      F w = c * ENNReal.ofReal ‖w 2‖ * Gtilde (L w) := by
    intro w
    by_cases hw2 : w 2 = 0
    · have hFw : F w = 0 := hF_vanish w (fun h => h.2.1 hw2)
      simp [hFw, hw2]
    · rw [hF w]
      simp only [Gtilde]
      rw [← ENNReal.tsum_mul_left]
      congr 1
      ext x
      have hset : {z : Fin 4 → PadicInt p |
          z ∈ localValidOpen p k ∧
            syzygyPhi sQ (fun i => (z i : Padic p)) = (fun i => (w i : Padic p))} =
          {z : Fin 4 → PadicInt p | z ∈ localValidOpen p k ∧ syzygyPhiTilde z = L w} := by
        ext z
        simp only [Set.mem_ofPred_eq, hfiber_iff]
      rw [hset]
      by_cases hx : x ∈ {z : Fin 4 → PadicInt p | z ∈ localValidOpen p k ∧ syzygyPhiTilde z = L w}
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        have hphi := (hfiber_iff x w).mp hx.2
        have hy_eq : syzygyY (fun i => (x i : Padic p)) sQ = (w 2 : Padic p) := by
          have := congrFun hphi 2
          simpa [syzygyPhi] using this
        have hU1_ne : syzygyU1 (fun i => (x i : Padic p)) sQ ≠ 0 := (hopen_ne x hx.1).2.2
        have hU1_pos : 0 < ‖syzygyU1 (fun i => (x i : Padic p)) sQ‖ := norm_pos_iff.mpr hU1_ne
        have hw2_pos : 0 < ‖w 2‖ := norm_pos_iff.mpr hw2
        have hcw_ne0 : c * ENNReal.ofReal ‖w 2‖ ≠ 0 :=
          mul_ne_zero hc_ne0 (ENNReal.ofReal_pos.mpr hw2_pos).ne'
        have hcw_ne_top : c * ENNReal.ofReal ‖w 2‖ ≠ ⊤ :=
          ENNReal.mul_ne_top hc_ne_top ENNReal.ofReal_ne_top
        rw [hJ_norm x, hy_eq, ← padicInt_norm_eq_coe p (w 2), one_div,
          ENNReal.ofReal_inv_of_pos hU1_pos, one_div,
          ENNReal.mul_inv (Or.inl hcw_ne0) (Or.inl hcw_ne_top),
          ← mul_assoc, ENNReal.mul_inv_cancel hcw_ne0 hcw_ne_top, one_mul]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]

  -- Conjunct 1: Measurability of F
  have hF_meas : Measurable F := by
    have heq : F = fun w : Fin 4 → PadicInt p => c * ENNReal.ofReal ‖w 2‖ * Gtilde (L w) :=
      funext hFG_pt
    rw [heq]
    exact (measurable_const.mul
      (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp (measurable_pi_apply 2)))).mul
      (hG_meas.comp hL_meas)

  -- Inverse pointwise identity on w 2 ≠ 0
  have hGF_pt : ∀ w : Fin 4 → PadicInt p, w 2 ≠ 0 →
      ((p : ENNReal) ^ (10 * k))⁻¹ * Gtilde (L w) =
        ((p : ENNReal) ^ (5 * k))⁻¹ * ENNReal.ofReal (1 / ‖(4 : Padic p)‖) *
          (ENNReal.ofReal (1 / ‖w 2‖) * F w) := by
    intro w hw2
    rw [hFG_pt w]
    have hw2_pos : 0 < ‖w 2‖ := norm_pos_iff.mpr hw2
    have h4_cancel : ENNReal.ofReal (1 / ‖(4 : Padic p)‖) * ENNReal.ofReal ‖(4 : Padic p)‖ = 1 := by
      rw [one_div, ENNReal.ofReal_inv_of_pos h4_norm_pos]
      exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h4_norm_pos).ne' ENNReal.ofReal_ne_top
    have hw2_cancel : ENNReal.ofReal (1 / ‖w 2‖) * ENNReal.ofReal ‖w 2‖ = 1 := by
      rw [one_div, ENNReal.ofReal_inv_of_pos hw2_pos]
      exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hw2_pos).ne' ENNReal.ofReal_ne_top
    have hp10 : ((p : ENNReal) ^ (5 * k))⁻¹ * ((p : ENNReal) ^ (5 * k))⁻¹ =
        ((p : ENNReal) ^ (10 * k))⁻¹ := by
      rw [← ENNReal.mul_inv (Or.inl hp5_ne0) (Or.inl hp5_ne_top), ← pow_add]
      congr 2
      omega
    calc ((p : ENNReal) ^ (10 * k))⁻¹ * Gtilde (L w)
        = (((p : ENNReal) ^ (5 * k))⁻¹ * ((p : ENNReal) ^ (5 * k))⁻¹) *
            (ENNReal.ofReal (1 / ‖(4 : Padic p)‖) * ENNReal.ofReal ‖(4 : Padic p)‖) *
            (ENNReal.ofReal (1 / ‖w 2‖) * ENNReal.ofReal ‖w 2‖) * Gtilde (L w) := by
          rw [hp10, h4_cancel, hw2_cancel, mul_one, mul_one]
      _ = ((p : ENNReal) ^ (5 * k))⁻¹ * ENNReal.ofReal (1 / ‖(4 : Padic p)‖) *
            (ENNReal.ofReal (1 / ‖w 2‖) * (c * ENNReal.ofReal ‖w 2‖ * Gtilde (L w))) := by
          simp only [c]
          ring

  -- Step 5: Change of variables along L
  have hrange_meas : MeasurableSet (Set.range L) := by
    rw [← Set.image_univ]
    exact ((padicMeas_linear_image p 4 (by omega)).2.1 A hAdet_ne Set.univ MeasurableSet.univ).1
  have hrestrict_L :
      (padicMeasPi p 4).restrict (Set.range L) =
        ((p : ENNReal) ^ (10 * k))⁻¹ • MeasureTheory.Measure.map L (padicMeasPi p 4) := by
    refine MeasureTheory.Measure.ext fun B hB => ?_
    rw [MeasureTheory.Measure.restrict_apply hB, MeasureTheory.Measure.smul_apply,
      smul_eq_mul, MeasureTheory.Measure.map_apply hL_meas hB,
      ← Set.image_preimage_eq_inter_range]
    have himg := ((padicMeas_linear_image p 4 (by omega)).2.1 A hAdet_ne (L ⁻¹' B) (hL_meas hB)).2
    rw [← hAdet_norm]
    exact himg

  let S : Set (Fin 4 → PadicInt p) :=
    Set.pi Set.univ ![localFundDisc p, Set.univ, {y : PadicInt p | y ≠ 0}, {v₁ : PadicInt p | v₁ ≠ 0}]
  have hS_iff : ∀ w : Fin 4 → PadicInt p,
      w ∈ S ↔ w 0 ∈ localFundDisc p ∧ w 2 ≠ 0 ∧ w 3 ≠ 0 := by
    intro w
    simp [S, forall_fin_four]
  have hS_meas : MeasurableSet S := by
    refine MeasurableSet.univ_pi fun i => ?_
    fin_cases i
    · exact (isOpen_localFundDisc p).measurableSet
    · exact MeasurableSet.univ
    · exact isClosed_singleton.isOpen_compl.measurableSet
    · exact isClosed_singleton.isOpen_compl.measurableSet

  have hH_meas : Measurable (fun w : Fin 4 → PadicInt p =>
      ENNReal.ofReal (1 / ‖w 2‖) * F w) :=
    (ENNReal.measurable_ofReal.comp
      (measurable_const.div (continuous_norm.measurable.comp (measurable_pi_apply 2)))).mul hF_meas

  -- Conjunct 4: Iterated lintegral formula
  have hint_eq : padicMeasPi p 4 (localValidOpen p k) =
      ((p : ENNReal) ^ (5 * k))⁻¹ * ENNReal.ofReal (1 / ‖(4 : Padic p)‖) *
        MeasureTheory.lintegral ((padicMeas p).restrict (localFundDisc p))
          (fun D : PadicInt p =>
            MeasureTheory.lintegral (padicMeas p)
              (fun r : PadicInt p =>
                MeasureTheory.lintegral ((padicMeas p).restrict {y : PadicInt p | y ≠ 0})
                  (fun y : PadicInt p =>
                    ENNReal.ofReal (1 / ‖y‖) *
                      MeasureTheory.lintegral ((padicMeas p).restrict {v₁ : PadicInt p | v₁ ≠ 0})
                        (fun v₁ : PadicInt p => F ![D, r, y, v₁])))) := by
    rw [hG_int]
    have h1 : MeasureTheory.lintegral (padicMeasPi p 4) Gtilde =
        MeasureTheory.lintegral ((padicMeasPi p 4).restrict (Set.range L)) Gtilde := by
      rw [← MeasureTheory.lintegral_indicator hrange_meas]
      refine MeasureTheory.lintegral_congr fun u => ?_
      by_cases hu : u ∈ Set.range L
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu]
        exact hG_vanish_range u hu
    have hGL_meas : Measurable (fun w : Fin 4 → PadicInt p => Gtilde (L w)) :=
      hG_meas.comp hL_meas
    rw [h1, hrestrict_L, MeasureTheory.lintegral_smul_measure, smul_eq_mul,
      MeasureTheory.lintegral_map hG_meas hL_meas,
      ← MeasureTheory.lintegral_const_mul _ hGL_meas]
    have h2 : MeasureTheory.lintegral (padicMeasPi p 4)
          (fun w => ((p : ENNReal) ^ (10 * k))⁻¹ * Gtilde (L w)) =
        MeasureTheory.lintegral ((padicMeasPi p 4).restrict S)
          (fun w => ((p : ENNReal) ^ (5 * k))⁻¹ * ENNReal.ofReal (1 / ‖(4 : Padic p)‖) *
            (ENNReal.ofReal (1 / ‖w 2‖) * F w)) := by
      rw [← MeasureTheory.lintegral_indicator hS_meas]
      refine MeasureTheory.lintegral_congr fun w => ?_
      by_cases hw : w ∈ S
      · rw [Set.indicator_of_mem hw]
        exact hGF_pt w ((hS_iff w).mp hw).2.1
      · rw [Set.indicator_of_notMem hw, hG_vanish_L w (mt (hS_iff w).mpr hw), mul_zero]
    rw [h2, MeasureTheory.lintegral_const_mul _ hH_meas]
    congr 1
    rw [lintegral_padicMeasPi_four_restrict p (localFundDisc p) {y | y ≠ 0} {v₁ | v₁ ≠ 0} _ hH_meas]
    refine MeasureTheory.lintegral_congr fun D => ?_
    refine MeasureTheory.lintegral_congr fun r => ?_
    refine MeasureTheory.lintegral_congr fun y => ?_
    have hFv : Measurable (fun v₁ : PadicInt p => F ![D, r, y, v₁]) := by
      have hmapFv : Measurable (fun v₁ : PadicInt p =>
          (![D, r, y, v₁] : Fin 4 → PadicInt p)) := by
        rw [measurable_pi_iff]
        intro i
        fin_cases i
        · exact measurable_const
        · exact measurable_const
        · exact measurable_const
        · exact measurable_id
      exact hF_meas.comp hmapFv
    have h2val : ∀ v₁ : PadicInt p, (![D, r, y, v₁] : Fin 4 → PadicInt p) 2 = y := fun _ => by simp
    simp_rw [h2val]
    exact MeasureTheory.lintegral_const_mul _ hFv

  exact ⟨hF_meas, hF_vanish, hmeas_eq, hint_eq⟩

end Cl3DhN2Lattice
end
