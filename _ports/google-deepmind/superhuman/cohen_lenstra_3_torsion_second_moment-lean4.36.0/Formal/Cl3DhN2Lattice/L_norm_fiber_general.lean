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
import Formal.Cl3DhN2Lattice.L_padic_linear_measure
import Formal.Cl3DhN2Lattice.L_padic_poly_cov
import Formal.Cl3DhN2Lattice.L_local_order_membership
import Formal.Cl3DhN2Lattice.L_padic_hensel_sq

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma my_ite_congr {α : Type*} {p q : Prop} {dp : Decidable p} {dq : Decidable q}
    {a b c d : α} (hpq : p ↔ q) (hab : p → a = b) (hcd : ¬ p → c = d) :
    @ite α p dp a c = @ite α q dq b d := by
  cases dp with
  | isTrue hp =>
    cases dq with
    | isTrue _ => exact hab hp
    | isFalse hq => exact absurd (hpq.mp hp) hq
  | isFalse hp =>
    cases dq with
    | isTrue hq => exact absurd (hpq.mpr hq) hp
    | isFalse _ => exact hcd hp

private def localOrderMeasEquiv (p : ℕ) [Fact p.Prime] (D : PadicInt p) :
    (Fin 2 → PadicInt p) ≃ᵐ localMaxOrder p D where
  toEquiv := (localOrderEquiv p D).toEquiv
  measurable_toFun := by
    rintro _ ⟨t, ht, rfl⟩
    have hpre : (localOrderEquiv p D) ⁻¹'
        ((fun z : localMaxOrder p D => ![z.re, z.im]) ⁻¹' t) = t := by
      ext v
      change (localOrderEquiv p D).symm (localOrderEquiv p D v) ∈ t ↔ v ∈ t
      rw [LinearEquiv.symm_apply_apply]
    change MeasurableSet ((localOrderEquiv p D) ⁻¹'
      ((fun z : localMaxOrder p D => ![z.re, z.im]) ⁻¹' t))
    rwa [hpre]
  measurable_invFun := comap_measurable _

private lemma localOrderMeas_apply_eq (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (T : Set (localMaxOrder p D)) :
    localOrderMeas p D T = padicMeasPi p 2 (localOrderEquiv p D ⁻¹' T) := by
  change MeasureTheory.Measure.map (localOrderMeasEquiv p D) (padicMeasPi p 2) T = _
  rw [MeasurableEquiv.map_apply]
  rfl

private lemma localOrder_norm_formula (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (α : localMaxOrder p D) :
    QuadraticAlgebra.norm α =
      α.re ^ 2 + localOrderTraceCoeff p D * α.re * α.im +
        localOrderNormCoeff p D * α.im ^ 2 := by
  simp [QuadraticAlgebra.norm]
  ring

private lemma localQuadNorm_eq_coe_norm (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : D ∈ localFundDisc p) (α : localMaxOrder p D) :
    localQuadNorm (localOrderToAlg p D α) = ((QuadraticAlgebra.norm α : PadicInt p) : Padic p) := by
  rcases (localOrder_mem_iff p D hD).1 with ⟨_, _, _, _, _, hnorm, _⟩
  rw [localOrder_norm_formula]
  exact hnorm α.re α.im

private lemma localQuadTrace_eq_coe (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : D ∈ localFundDisc p) (x₁ y₁ : PadicInt p) :
    localQuadTrace (localOrderToAlg p D ⟨x₁, y₁⟩) =
      ((2 * x₁ + localOrderTraceCoeff p D * y₁ : PadicInt p) : Padic p) := by
  rcases (localOrder_mem_iff p D hD).1 with ⟨_, _, _, _, _, _, htrace⟩
  exact (htrace x₁ y₁).1

private def normFiberIntegrand (p : ℕ) [Fact p.Prime] (D M : PadicInt p)
    (T : Set (localMaxOrder p D)) (y₁ : PadicInt p) : ENNReal :=
  open Classical in
  ∑' x₁ : PadicInt p,
    if localQuadTrace (localOrderToAlg p D ⟨x₁, y₁⟩) ≠ 0 ∧
        (⟨x₁, y₁⟩ : localMaxOrder p D) ∈ T ∧
        localQuadNorm (localOrderToAlg p D ⟨x₁, y₁⟩) = (M : Padic p) then
      ENNReal.ofReal (1 / ‖localQuadTrace (localOrderToAlg p D ⟨x₁, y₁⟩)‖)
    else
      0

private lemma normFiberMeas_eq_lintegral (p : ℕ) [Fact p.Prime] (D M : PadicInt p)
    (T : Set (localMaxOrder p D)) :
    normFiberMeas p D M T =
      MeasureTheory.lintegral (padicMeas p) (normFiberIntegrand p D M T) := rfl

private lemma normFiberPoly_cov (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : D ∈ localFundDisc p) (T : Set (localMaxOrder p D)) (hT : MeasurableSet T) :
    (∀ M : PadicInt p, Measurable (normFiberIntegrand p D M T)) ∧
    localOrderMeas p D T =
      MeasureTheory.lintegral (padicMeas p) (fun M : PadicInt p => normFiberMeas p D M T) := by
  set τ : PadicInt p := localOrderTraceCoeff p D
  set ν : PadicInt p := localOrderNormCoeff p D
  let P : Fin 2 → MvPolynomial (Fin 2) (PadicInt p) :=
    ![MvPolynomial.X 0 ^ 2 + MvPolynomial.C τ * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C ν * MvPolynomial.X 1 ^ 2,
      MvPolynomial.X 1]
  have hP0_eval : ∀ x : Fin 2 → PadicInt p,
      MvPolynomial.eval x (P 0) = x 0 ^ 2 + τ * x 0 * x 1 + ν * x 1 ^ 2 := by
    intro x; simp [P]
  have hP1_eval : ∀ x : Fin 2 → PadicInt p, MvPolynomial.eval x (P 1) = x 1 := by
    intro x; simp [P]
  have hdet : ∀ x : Fin 2 → PadicInt p,
      Matrix.det (Matrix.of (fun i j : Fin 2 =>
        MvPolynomial.eval x (MvPolynomial.pderiv j (P i)))) = 2 * x 0 + τ * x 1 := by
    intro x
    rw [Matrix.det_fin_two]
    have h00 : MvPolynomial.eval x (MvPolynomial.pderiv 0 (P 0)) = 2 * x 0 + τ * x 1 := by
      simp [P, MvPolynomial.pderiv_X, Derivation.leibniz_pow]
      ring
    have h10 : MvPolynomial.eval x (MvPolynomial.pderiv 0 (P 1)) = 0 := by
      simp [P, MvPolynomial.pderiv_X]
    have h11 : MvPolynomial.eval x (MvPolynomial.pderiv 1 (P 1)) = 1 := by
      simp [P, MvPolynomial.pderiv_X]
    simp [Matrix.of_apply, h00, h10, h11]
  let U : Set (Fin 2 → PadicInt p) := {x | 2 * x 0 + τ * x 1 ≠ 0}
  have hU_open : IsOpen U := by
    have hcont : Continuous (fun x : Fin 2 → PadicInt p => 2 * x 0 + τ * x 1) :=
      (continuous_const.mul (continuous_apply 0)).add (continuous_const.mul (continuous_apply 1))
    exact isOpen_ne_fun hcont continuous_const
  have hU_det : ∀ x ∈ U,
      Matrix.det (Matrix.of (fun i j : Fin 2 =>
        MvPolynomial.eval x (MvPolynomial.pderiv j (P i)))) ≠ 0 := by
    intro x hx
    rw [hdet x]
    exact hx
  rcases padic_poly_global_cov p 2 (by omega) with ⟨hcov, hzero⟩
  have hT_pre : MeasurableSet (localOrderEquiv p D ⁻¹' T) :=
    (localOrderMeasEquiv p D).measurable hT
  let h : (Fin 2 → PadicInt p) → ENNReal := Set.indicator (localOrderEquiv p D ⁻¹' T) 1
  have hh_meas : Measurable h := measurable_const.indicator hT_pre
  obtain ⟨_, hg_all⟩ := hcov P U hU_open hU_det
  obtain ⟨hg_meas, hg_int⟩ := hg_all h hh_meas
  let g : (Fin 2 → PadicInt p) → ENNReal := fun y =>
    ∑' x : Fin 2 → PadicInt p,
      Set.indicator
        {z : Fin 2 → PadicInt p | z ∈ U ∧ (fun i : Fin 2 => MvPolynomial.eval z (P i)) = y}
        (fun z =>
          h z / ENNReal.ofReal
            ‖Matrix.det
              (Matrix.of (fun i j : Fin 2 =>
                MvPolynomial.eval z (MvPolynomial.pderiv j (P i))))‖)
        x
  have hg_eq : ∀ M y₁ : PadicInt p, g ![M, y₁] = normFiberIntegrand p D M T y₁ := by
    intro M y₁
    let e2 : (Fin 2 → PadicInt p) ≃ PadicInt p × PadicInt p :=
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => PadicInt p)).toEquiv
    let F : (Fin 2 → PadicInt p) → ENNReal :=
      Set.indicator
        {z : Fin 2 → PadicInt p |
          z ∈ U ∧ (fun i : Fin 2 => MvPolynomial.eval z (P i)) = ![M, y₁]}
        (fun z =>
          h z / ENNReal.ofReal
            ‖Matrix.det
              (Matrix.of (fun i j : Fin 2 =>
                MvPolynomial.eval z (MvPolynomial.pderiv j (P i))))‖)
    have htsum : g ![M, y₁] = ∑' x₁ : PadicInt p, F ![x₁, y₁] := by
      have h1 : g ![M, y₁] = ∑' q : PadicInt p × PadicInt p, F ![q.1, q.2] := by
        change ∑' x, F x = _
        rw [← Equiv.tsum_eq e2.symm]
        congr 1
      rw [h1, ENNReal.tsum_prod (f := fun a b => F ![a, b])]
      congr 1; ext x₁
      rw [tsum_eq_single y₁]
      intro y' hy'
      apply Set.indicator_of_notMem
      rintro ⟨_, hPz⟩
      have h1' := congrFun hPz 1
      rw [hP1_eval] at h1'
      exact hy' h1'
    rw [htsum]
    dsimp only [F]
    unfold normFiberIntegrand
    congr 1; ext x₁
    have htr : localQuadTrace (localOrderToAlg p D ⟨x₁, y₁⟩) =
        ((2 * x₁ + τ * y₁ : PadicInt p) : Padic p) :=
      localQuadTrace_eq_coe p D hD x₁ y₁
    have hnm : localQuadNorm (localOrderToAlg p D ⟨x₁, y₁⟩) =
        ((x₁ ^ 2 + τ * x₁ * y₁ + ν * y₁ ^ 2 : PadicInt p) : Padic p) := by
      rw [localQuadNorm_eq_coe_norm p D hD, localOrder_norm_formula]
    have hcond : (![x₁, y₁] ∈ U ∧ (fun i : Fin 2 => MvPolynomial.eval ![x₁, y₁] (P i)) = ![M, y₁]) ↔
        (2 * x₁ + τ * y₁ ≠ 0 ∧ x₁ ^ 2 + τ * x₁ * y₁ + ν * y₁ ^ 2 = M) := by
      constructor
      · rintro ⟨hu, hP⟩
        refine ⟨by simpa [U] using hu, ?_⟩
        have h0 := congrFun hP 0
        simpa [hP0_eval] using h0
      · rintro ⟨hu, hM⟩
        refine ⟨by simpa [U] using hu, ?_⟩
        funext i; fin_cases i
        · simpa [hP0_eval] using hM
        · simp [hP1_eval]
    have hmem_T : ![x₁, y₁] ∈ localOrderEquiv p D ⁻¹' T ↔ (⟨x₁, y₁⟩ : localMaxOrder p D) ∈ T := by
      rfl
    have htr_ne : localQuadTrace (localOrderToAlg p D ⟨x₁, y₁⟩) ≠ 0 ↔ 2 * x₁ + τ * y₁ ≠ 0 := by
      rw [htr, ne_eq, PadicInt.coe_eq_zero]
    have hnm_eq : localQuadNorm (localOrderToAlg p D ⟨x₁, y₁⟩) = (M : Padic p) ↔
        x₁ ^ 2 + τ * x₁ * y₁ + ν * y₁ ^ 2 = M := by
      rw [hnm]
      exact ⟨fun h => PadicInt.ext h, fun h => congrArg _ h⟩
    by_cases hc : 2 * x₁ + τ * y₁ ≠ 0 ∧ (⟨x₁, y₁⟩ : localMaxOrder p D) ∈ T ∧
        x₁ ^ 2 + τ * x₁ * y₁ + ν * y₁ ^ 2 = M
    · rcases hc with ⟨hu, hxT, hMeq⟩
      have hset : ![x₁, y₁] ∈ {z : Fin 2 → PadicInt p |
          z ∈ U ∧ (fun i : Fin 2 => MvPolynomial.eval z (P i)) = ![M, y₁]} :=
        hcond.mpr ⟨hu, hMeq⟩
      rw [Set.indicator_of_mem hset, hdet]
      have hif : localQuadTrace (localOrderToAlg p D ⟨x₁, y₁⟩) ≠ 0 ∧
          (⟨x₁, y₁⟩ : localMaxOrder p D) ∈ T ∧
          localQuadNorm (localOrderToAlg p D ⟨x₁, y₁⟩) = (M : Padic p) :=
        ⟨htr_ne.mpr hu, hxT, hnm_eq.mpr hMeq⟩
      rw [if_pos hif]
      have hh1 : h ![x₁, y₁] = 1 := Set.indicator_of_mem (hmem_T.mpr hxT) _
      rw [hh1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, htr]
      have hpos : (0 : ℝ) < ‖((2 * x₁ + τ * y₁ : PadicInt p) : Padic p)‖ := by
        rw [norm_pos_iff]
        exact fun hz => hu (PadicInt.coe_eq_zero.mp hz)
      have hnorm_eq : ‖2 * x₁ + τ * y₁‖ = ‖((2 * x₁ + τ * y₁ : PadicInt p) : Padic p)‖ := rfl
      rw [hnorm_eq, one_div, one_div, ENNReal.ofReal_inv_of_pos hpos]
    · have hif : ¬ (localQuadTrace (localOrderToAlg p D ⟨x₁, y₁⟩) ≠ 0 ∧
          (⟨x₁, y₁⟩ : localMaxOrder p D) ∈ T ∧
          localQuadNorm (localOrderToAlg p D ⟨x₁, y₁⟩) = (M : Padic p)) := by
        rintro ⟨a, b, c⟩
        exact hc ⟨htr_ne.mp a, b, hnm_eq.mp c⟩
      rw [if_neg hif]
      by_cases hset : ![x₁, y₁] ∈ {z : Fin 2 → PadicInt p |
          z ∈ U ∧ (fun i : Fin 2 => MvPolynomial.eval z (P i)) = ![M, y₁]}
      · obtain ⟨hu, hMeq⟩ := hcond.mp hset
        have hnotT : ¬ (⟨x₁, y₁⟩ : localMaxOrder p D) ∈ T := fun hxT => hc ⟨hu, hxT, hMeq⟩
        rw [Set.indicator_of_mem hset]
        have hh0 : h ![x₁, y₁] = 0 := Set.indicator_of_notMem (by rwa [hmem_T]) _
        simp [hh0]
      · exact Set.indicator_of_notMem hset _
  constructor
  · intro M
    have hcomp : normFiberIntegrand p D M T = fun y₁ => g ![M, y₁] :=
      funext fun y₁ => (hg_eq M y₁).symm
    rw [hcomp]
    refine hg_meas.comp ?_
    rw [measurable_pi_iff]
    intro i; fin_cases i
    · simp
    · exact measurable_id
  · have hUc_zero : padicMeasPi p 2 Uᶜ = 0 := by
      let f : MvPolynomial (Fin 2) (Padic p) :=
        2 * MvPolynomial.X 0 + MvPolynomial.C (τ : Padic p) * MvPolynomial.X 1
      have hf_ne : f ≠ 0 := by
        intro hf
        have h := congrArg (MvPolynomial.eval ![1, 0]) hf
        simp only [f, map_add, map_mul, map_ofNat, map_zero,
          MvPolynomial.eval_X, MvPolynomial.eval_C] at h
        change (2 : Padic p) * 1 + (τ : Padic p) * 0 = 0 at h
        simp only [mul_one, mul_zero, add_zero] at h
        exact two_ne_zero h
      have hset_eq : Uᶜ = {x : Fin 2 → PadicInt p |
          MvPolynomial.eval (fun i : Fin 2 => (x i : Padic p)) f = 0} := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, U, not_not, f,
          map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, map_ofNat]
        have : (2 : Padic p) * (x 0 : Padic p) + (τ : Padic p) * (x 1 : Padic p) =
            ((2 * x 0 + τ * x 1 : PadicInt p) : Padic p) := by
          push_cast; rfl
        rw [this, PadicInt.coe_eq_zero]
      rw [hset_eq]
      exact hzero f hf_ne
    have hU_meas : MeasurableSet U := hU_open.measurableSet
    have hlhs : localOrderMeas p D T =
        MeasureTheory.lintegral ((padicMeasPi p 2).restrict U) h := by
      rw [localOrderMeas_apply_eq]
      simp only [h]
      rw [MeasureTheory.lintegral_indicator_one hT_pre, MeasureTheory.Measure.restrict_apply hT_pre]
      have hdisj : padicMeasPi p 2 (localOrderEquiv p D ⁻¹' T) =
          padicMeasPi p 2 (localOrderEquiv p D ⁻¹' T ∩ U) +
          padicMeasPi p 2 (localOrderEquiv p D ⁻¹' T \ U) :=
        (MeasureTheory.measure_inter_add_sdiff _ hU_meas).symm
      have hdiff : padicMeasPi p 2 (localOrderEquiv p D ⁻¹' T \ U) = 0 :=
        MeasureTheory.measure_mono_null (Set.sdiff_subset_compl _ _) hUc_zero
      rw [hdisj, hdiff, add_zero]
    rw [hlhs, hg_int]
    let e2 : (Fin 2 → PadicInt p) ≃ᵐ PadicInt p × PadicInt p :=
      MeasurableEquiv.piFinTwo (fun _ => PadicInt p)
    have hmp2 : MeasureTheory.MeasurePreserving e2 (padicMeasPi p 2)
        ((padicMeas p).prod (padicMeas p)) :=
      MeasureTheory.measurePreserving_piFinTwo (fun _ => padicMeas p)
    have hmp2_symm : MeasureTheory.MeasurePreserving e2.symm
        ((padicMeas p).prod (padicMeas p)) (padicMeasPi p 2) :=
      hmp2.symm e2
    rw [← hmp2_symm.lintegral_comp_emb e2.symm.measurableEmbedding]
    have hg_prod_meas : Measurable (fun q : PadicInt p × PadicInt p => g (e2.symm q)) :=
      hg_meas.comp e2.symm.measurable
    rw [MeasureTheory.lintegral_prod _ hg_prod_meas.aemeasurable]
    congr 1; ext M
    rw [normFiberMeas_eq_lintegral]
    congr 1; ext y₁
    have he2 : e2.symm (M, y₁) = ![M, y₁] := by
      ext i; fin_cases i <;> simp [e2]
    rw [he2, hg_eq]

private lemma padicMeas_mp_funUnique (p : ℕ) [Fact p.Prime] :
    MeasureTheory.MeasurePreserving
      (MeasurableEquiv.funUnique (Fin 1) (PadicInt p))
      (padicMeasPi p 1) (padicMeas p) := by
  let e1 := MeasurableEquiv.funUnique (Fin 1) (PadicInt p)
  refine ⟨e1.measurable, ?_⟩
  ext s hs
  rw [MeasureTheory.Measure.map_apply e1.measurable hs]
  have hpre : e1 ⁻¹' s = Set.univ.pi (fun _ : Fin 1 => s) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_univ_pi, e1, MeasurableEquiv.funUnique_apply]
    exact ⟨fun hf i => by rwa [Subsingleton.elim i default], fun hf => hf default⟩
  rw [hpre, padicMeasPi, MeasureTheory.Measure.pi_pi]
  simp

private lemma padicMeas_mul_unit_mp (p : ℕ) [Fact p.Prime] (u : (PadicInt p)ˣ) :
    MeasureTheory.MeasurePreserving (fun y : PadicInt p => u.val * y)
      (padicMeas p) (padicMeas p) := by
  let U : Matrix.GeneralLinearGroup (Fin 1) (PadicInt p) :=
    { val := Matrix.of (fun _ _ => u.val)
      inv := Matrix.of (fun _ _ => (u⁻¹).val)
      val_inv := by
        ext i j; fin_cases i; fin_cases j
        simp [Matrix.mul_apply]
      inv_val := by
        ext i j; fin_cases i; fin_cases j
        simp [Matrix.mul_apply] }
  have hmpU := (padicMeas_linear_image p 1 le_rfl).2.2.1 U
  let e1 : (Fin 1 → PadicInt p) ≃ᵐ PadicInt p :=
    MeasurableEquiv.funUnique (Fin 1) (PadicInt p)
  have hmpe1 : MeasureTheory.MeasurePreserving e1 (padicMeasPi p 1) (padicMeas p) :=
    padicMeas_mp_funUnique p
  have hcomp := (hmpe1.comp hmpU).comp (hmpe1.symm e1)
  have hfun : ((e1 ∘ Matrix.mulVec U.val) ∘ e1.symm) = (fun y : PadicInt p => u.val * y) := by
    ext y
    simp [e1, U, Matrix.mulVec, dotProduct]
  rwa [hfun] at hcomp

private lemma padicInt_unit_norm_eq_one (p : ℕ) [Fact p.Prime] (u : (PadicInt p)ˣ) :
    ‖u.val‖ = 1 := by
  have h1 : ‖u.val‖ ≤ 1 := PadicInt.norm_le_one u.val
  have h2 : ‖u.inv‖ ≤ 1 := PadicInt.norm_le_one u.inv
  have hprod : ‖u.val‖ * ‖u.inv‖ = 1 := by
    rw [← norm_mul, u.val_inv, norm_one]
  nlinarith [norm_nonneg u.val]

private lemma padicInt_ball_open_and_meas (p : ℕ) [Fact p.Prime] (M : PadicInt p) (n : ℕ) :
    IsOpen {M' : PadicInt p | (p : PadicInt p) ^ n ∣ M' - M} ∧
    padicMeas p {M' : PadicInt p | (p : PadicInt p) ^ n ∣ M' - M} = ((p : ENNReal) ^ n)⁻¹ := by
  set E : Set (PadicInt p) := {M' : PadicInt p | (p : PadicInt p) ^ n ∣ M' - M}
  set B : Set (Fin 1 → PadicInt p) :=
    Set.range (fun x : Fin 1 → PadicInt p => (fun _ : Fin 1 => M) + ((p : PadicInt p) ^ n) • x)
  obtain ⟨_, hB_open, hB_meas⟩ := (padicMeas_linear_image p 1 le_rfl).1.1 (fun _ => M) n
  let e1 : (Fin 1 → PadicInt p) ≃ᵐ PadicInt p :=
    MeasurableEquiv.funUnique (Fin 1) (PadicInt p)
  have hBE : e1 ⁻¹' E = B := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_range, E, B, e1,
      MeasurableEquiv.funUnique_apply]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨fun _ => k, ?_⟩
      funext i
      rw [Subsingleton.elim i default]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -hk
    · rintro ⟨x, hx⟩
      refine ⟨x default, ?_⟩
      have h0 := congrFun hx default
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
      linear_combination -h0
  have hE_open : IsOpen E := by
    have hcont : Continuous (fun y : PadicInt p => (fun _ : Fin 1 => y)) :=
      continuous_pi fun _ => continuous_id
    have hpre : (fun y : PadicInt p => (fun _ : Fin 1 => y)) ⁻¹' B = E := by
      ext y
      rw [← hBE]
      simp [e1]
    rw [← hpre]
    exact hB_open.preimage hcont
  refine ⟨hE_open, ?_⟩
  have hmpe1 : MeasureTheory.MeasurePreserving e1 (padicMeasPi p 1) (padicMeas p) :=
    padicMeas_mp_funUnique p
  rw [← hmpe1.measure_preimage hE_open.measurableSet.nullMeasurableSet, hBE, hB_meas, one_mul]

private lemma padicInt_dvd_of_norm_le (p : ℕ) [Fact p.Prime] {a b : PadicInt p}
    (hb : b ≠ 0) (hle : ‖a‖ ≤ ‖b‖) : b ∣ a := by
  have hb_coe : (b : Padic p) ≠ 0 := fun h => hb (PadicInt.coe_eq_zero.mp h)
  have hq_norm : ‖(a : Padic p) / (b : Padic p)‖ ≤ 1 := by
    rw [norm_div]
    exact div_le_one_of_le₀ hle (norm_nonneg _)
  refine ⟨⟨(a : Padic p) / (b : Padic p), hq_norm⟩, ?_⟩
  apply PadicInt.ext
  change (a : Padic p) = (b : Padic p) * ((a : Padic p) / (b : Padic p))
  exact (mul_div_cancel₀ _ hb_coe).symm

theorem normFiberMeas_eq_congruence
    (p : ℕ) [Fact p.Prime] (D : PadicInt p) (hD : D ∈ localFundDisc p)
    (S : Set (localMaxOrder p D))
    (hS_compact : IsCompact ((localOrderEquiv p D) ⁻¹' S))
    (hS_open : IsOpen ((localOrderEquiv p D) ⁻¹' S))
    (hS_unit : ∀ u : (PadicInt p)ˣ,
      (fun α : localMaxOrder p D => (u : PadicInt p) • α) '' S = S) :
    (∀ (E : Set (PadicInt p)), MeasurableSet E → (0 : PadicInt p) ∉ E →
      localOrderMeas p D {α₁ ∈ S | QuadraticAlgebra.norm α₁ ∈ E} =
        MeasureTheory.lintegral ((padicMeas p).restrict E)
          (fun M : PadicInt p => normFiberMeas p D M S)) ∧
    (∀ (M : PadicInt p), M ≠ 0 →
      ∀ (n : ℕ), ‖(p : PadicInt p) ^ n‖ ≤ ‖(p : PadicInt p) ^ 3 * M‖ →
        normFiberMeas p D M S ≠ ⊤ ∧
        normFiberMeas p D M S = (p : ENNReal) ^ n *
          localOrderMeas p D
            {α₁ ∈ S | (p : PadicInt p) ^ n ∣ QuadraticAlgebra.norm α₁ - M}) ∧
    (∀ (ζ : (localMaxOrder p D)ˣ),
      (fun α : localMaxOrder p D => (ζ : localMaxOrder p D) * α) '' S = S →
      ∀ (M : PadicInt p), M ≠ 0 →
        normFiberMeas p D (QuadraticAlgebra.norm (ζ : localMaxOrder p D) * M) S =
          normFiberMeas p D M S) ∧
    (∀ (M : PadicInt p) (S₁ S₂ : Set (localMaxOrder p D)),
      {α₁ ∈ S₁ | QuadraticAlgebra.norm α₁ = M} =
        {α₁ ∈ S₂ | QuadraticAlgebra.norm α₁ = M} →
      normFiberMeas p D M S₁ = normFiberMeas p D M S₂) ∧
    (∀ (M : PadicInt p) (k : ℕ) (T : Fin k → Set (localMaxOrder p D)),
      (∀ i : Fin k, MeasurableSet (T i)) →
      Pairwise (fun i j : Fin k => Disjoint (T i) (T j)) →
      normFiberMeas p D M (⋃ i : Fin k, T i) =
        ∑ i : Fin k, normFiberMeas p D M (T i)) := by
  have _ := hS_compact
  have hS_meas : MeasurableSet S :=
    (localOrderMeasEquiv p D).measurableSet_preimage.mp hS_open.measurableSet
  have hnorm_meas : Measurable (fun α : localMaxOrder p D => QuadraticAlgebra.norm α) := by
    have hcomp : Continuous (fun v : Fin 2 → PadicInt p =>
        v 0 ^ 2 + localOrderTraceCoeff p D * v 0 * v 1 + localOrderNormCoeff p D * v 1 ^ 2) := by
      fun_prop
    have heq : (fun α : localMaxOrder p D => QuadraticAlgebra.norm α) =
        (fun v : Fin 2 → PadicInt p =>
          v 0 ^ 2 + localOrderTraceCoeff p D * v 0 * v 1 + localOrderNormCoeff p D * v 1 ^ 2) ∘
        (localOrderMeasEquiv p D).symm := by
      ext α
      simp [localOrder_norm_formula, localOrderMeasEquiv, localOrderEquiv]
    rw [heq]
    exact hcomp.measurable.comp (localOrderMeasEquiv p D).symm.measurable
  -- Part (1)
  have hpart1 : ∀ (E : Set (PadicInt p)), MeasurableSet E → (0 : PadicInt p) ∉ E →
      localOrderMeas p D {α₁ ∈ S | QuadraticAlgebra.norm α₁ ∈ E} =
        MeasureTheory.lintegral ((padicMeas p).restrict E)
          (fun M : PadicInt p => normFiberMeas p D M S) := by
    intro E hE _
    set T : Set (localMaxOrder p D) := {α₁ ∈ S | QuadraticAlgebra.norm α₁ ∈ E}
    have hT_meas : MeasurableSet T := hS_meas.inter (hnorm_meas hE)
    rw [(normFiberPoly_cov p D hD T hT_meas).2, ← MeasureTheory.lintegral_indicator hE]
    congr 1; ext M
    by_cases hM : M ∈ E
    · rw [Set.indicator_of_mem hM, normFiberMeas_eq_lintegral, normFiberMeas_eq_lintegral]
      congr 1; ext y₁
      unfold normFiberIntegrand
      congr 1; ext x₁
      have hiff : (⟨x₁, y₁⟩ : localMaxOrder p D) ∈ T ∧
          localQuadNorm (localOrderToAlg p D ⟨x₁, y₁⟩) = (M : Padic p) ↔
          (⟨x₁, y₁⟩ : localMaxOrder p D) ∈ S ∧
          localQuadNorm (localOrderToAlg p D ⟨x₁, y₁⟩) = (M : Padic p) := by
        constructor
        · rintro ⟨⟨hxS, _⟩, hn⟩; exact ⟨hxS, hn⟩
        · rintro ⟨hxS, hn⟩
          refine ⟨⟨hxS, ?_⟩, hn⟩
          rw [localQuadNorm_eq_coe_norm p D hD] at hn
          rwa [PadicInt.ext hn]
      exact my_ite_congr (and_congr_right fun _ => hiff) (fun _ => rfl) (fun _ => rfl)
    · rw [Set.indicator_of_notMem hM, normFiberMeas_eq_lintegral]
      have hzero_fn : normFiberIntegrand p D M T = fun _ => 0 := by
        ext y₁
        unfold normFiberIntegrand
        simp only [ENNReal.tsum_eq_zero]
        intro x₁
        rw [if_neg]
        rintro ⟨_, ⟨_, hxE⟩, hn⟩
        rw [localQuadNorm_eq_coe_norm p D hD] at hn
        exact hM (PadicInt.ext hn ▸ hxE)
      rw [hzero_fn, MeasureTheory.lintegral_zero]
  -- Unit-square invariance for Part (2)
  have hsq_inv : ∀ (u : (PadicInt p)ˣ) (M : PadicInt p),
      normFiberMeas p D (u.val ^ 2 * M) S = normFiberMeas p D M S := by
    intro u M
    rw [normFiberMeas_eq_lintegral, normFiberMeas_eq_lintegral]
    let mulU : PadicInt p ≃ᵐ PadicInt p :=
      { toFun := fun y => u.val * y
        invFun := fun y => u.inv * y
        left_inv := fun y => by dsimp only; rw [← mul_assoc, u.inv_val, one_mul]
        right_inv := fun y => by dsimp only; rw [← mul_assoc, u.val_inv, one_mul]
        measurable_toFun := measurable_const.mul measurable_id
        measurable_invFun := measurable_const.mul measurable_id }
    have hmp := padicMeas_mul_unit_mp p u
    rw [← hmp.lintegral_comp_emb mulU.measurableEmbedding]
    congr 1; ext y₁'
    change normFiberIntegrand p D (u.val ^ 2 * M) S (u.val * y₁') =
      normFiberIntegrand p D M S y₁'
    unfold normFiberIntegrand
    rw [← Equiv.tsum_eq mulU.toEquiv]
    congr 1; ext x₁'
    have hmul_app : mulU.toEquiv x₁' = u.val * x₁' := rfl
    rw [hmul_app]
    have hsmul : (⟨u.val * x₁', u.val * y₁'⟩ : localMaxOrder p D) = u.val • ⟨x₁', y₁'⟩ := by
      ext <;> simp
    have hmem : (⟨u.val * x₁', u.val * y₁'⟩ : localMaxOrder p D) ∈ S ↔
        (⟨x₁', y₁'⟩ : localMaxOrder p D) ∈ S := by
      rw [hsmul]
      constructor
      · intro hx
        rw [← hS_unit u⁻¹]
        refine ⟨u.val • ⟨x₁', y₁'⟩, hx, ?_⟩
        dsimp only
        rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      · intro hx
        rw [← hS_unit u]
        exact ⟨⟨x₁', y₁'⟩, hx, rfl⟩
    have htr : localQuadTrace (localOrderToAlg p D ⟨u.val * x₁', u.val * y₁'⟩) =
        (u.val : Padic p) * localQuadTrace (localOrderToAlg p D ⟨x₁', y₁'⟩) := by
      rw [localQuadTrace_eq_coe p D hD, localQuadTrace_eq_coe p D hD]
      have : 2 * (u.val * x₁') + localOrderTraceCoeff p D * (u.val * y₁') =
          u.val * (2 * x₁' + localOrderTraceCoeff p D * y₁') := by ring
      rw [this]; push_cast; rfl
    have hu_norm : ‖(u.val : Padic p)‖ = 1 := padicInt_unit_norm_eq_one p u
    have hu_ne : (u.val : Padic p) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hu_norm
      norm_num at hu_norm
    have htr_norm : ‖localQuadTrace (localOrderToAlg p D ⟨u.val * x₁', u.val * y₁'⟩)‖ =
        ‖localQuadTrace (localOrderToAlg p D ⟨x₁', y₁'⟩)‖ := by
      rw [htr, norm_mul, hu_norm, one_mul]
    have htr_ne : localQuadTrace (localOrderToAlg p D ⟨u.val * x₁', u.val * y₁'⟩) ≠ 0 ↔
        localQuadTrace (localOrderToAlg p D ⟨x₁', y₁'⟩) ≠ 0 := by
      rw [htr, mul_ne_zero_iff, and_iff_right hu_ne]
    have hnm_eq : localQuadNorm (localOrderToAlg p D ⟨u.val * x₁', u.val * y₁'⟩) =
        ((u.val ^ 2 * M : PadicInt p) : Padic p) ↔
        localQuadNorm (localOrderToAlg p D ⟨x₁', y₁'⟩) = (M : Padic p) := by
      rw [localQuadNorm_eq_coe_norm p D hD, localQuadNorm_eq_coe_norm p D hD]
      have hsq : QuadraticAlgebra.norm (⟨u.val * x₁', u.val * y₁'⟩ : localMaxOrder p D) =
          u.val ^ 2 * QuadraticAlgebra.norm (⟨x₁', y₁'⟩ : localMaxOrder p D) := by
        simp only [localOrder_norm_formula]; ring
      rw [hsq]
      constructor
      · intro h
        have h' := PadicInt.ext h
        have hcancel : QuadraticAlgebra.norm (⟨x₁', y₁'⟩ : localMaxOrder p D) = M := by
          calc QuadraticAlgebra.norm (⟨x₁', y₁'⟩ : localMaxOrder p D)
              = (u.inv * u.val) ^ 2 * QuadraticAlgebra.norm ⟨x₁', y₁'⟩ := by
                rw [u.inv_val, one_pow, one_mul]
            _ = u.inv ^ 2 * (u.val ^ 2 * QuadraticAlgebra.norm ⟨x₁', y₁'⟩) := by ring
            _ = u.inv ^ 2 * (u.val ^ 2 * M) := by rw [h']
            _ = (u.inv * u.val) ^ 2 * M := by ring
            _ = M := by rw [u.inv_val, one_pow, one_mul]
        rw [hcancel]
      · intro h
        rw [PadicInt.ext h]
    exact my_ite_congr (and_congr htr_ne (and_congr hmem hnm_eq))
      (fun _ => by rw [htr_norm]) (fun _ => rfl)
  -- Part (2)
  have hpart2 : ∀ (M : PadicInt p), M ≠ 0 →
      ∀ (n : ℕ), ‖(p : PadicInt p) ^ n‖ ≤ ‖(p : PadicInt p) ^ 3 * M‖ →
        normFiberMeas p D M S ≠ ⊤ ∧
        normFiberMeas p D M S = (p : ENNReal) ^ n *
          localOrderMeas p D
            {α₁ ∈ S | (p : PadicInt p) ^ n ∣ QuadraticAlgebra.norm α₁ - M} := by
    intro M hM n hn
    have hp_ne : (p : PadicInt p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hp3M_ne : (p : PadicInt p) ^ 3 * M ≠ 0 := mul_ne_zero (pow_ne_zero 3 hp_ne) hM
    obtain ⟨c, hc⟩ := padicInt_dvd_of_norm_le p hp3M_ne hn
    set E : Set (PadicInt p) := {M' : PadicInt p | (p : PadicInt p) ^ n ∣ M' - M}
    obtain ⟨hE_open, hE_meas⟩ := padicInt_ball_open_and_meas p M n
    have hE_sq : ∀ M' ∈ E, ∃ u : (PadicInt p)ˣ, M' = u.val ^ 2 * M := by
      rintro M' ⟨k, hk⟩
      obtain ⟨u, hu⟩ := (padicInt_one_add_pow_three_isSquare p).1
        (1 + (p : PadicInt p) ^ 3 * (c * k)) ⟨c * k, rfl⟩
      refine ⟨u, ?_⟩
      rw [hu]
      linear_combination hk + k * hc
    have h0_notMem : (0 : PadicInt p) ∉ E := by
      intro h0
      obtain ⟨u, hu⟩ := hE_sq 0 h0
      apply hM
      calc M = (u.inv * u.val) ^ 2 * M := by rw [u.inv_val, one_pow, one_mul]
          _ = u.inv ^ 2 * (u.val ^ 2 * M) := by ring
          _ = u.inv ^ 2 * 0 := by rw [← hu]
          _ = 0 := mul_zero _
    have h1 := hpart1 E hE_open.measurableSet h0_notMem
    have hfun_eq : ∀ M' ∈ E, normFiberMeas p D M' S = normFiberMeas p D M S := by
      intro M' hM'
      obtain ⟨u, rfl⟩ := hE_sq M' hM'
      exact hsq_inv u M
    have hconst : MeasureTheory.lintegral ((padicMeas p).restrict E)
        (fun M' : PadicInt p => normFiberMeas p D M' S) =
        normFiberMeas p D M S * ((p : ENNReal) ^ n)⁻¹ := by
      rw [MeasureTheory.setLIntegral_congr_fun hE_open.measurableSet hfun_eq,
        MeasureTheory.setLIntegral_const, hE_meas]
    have hp_enn_ne0 : (p : ENNReal) ^ n ≠ 0 :=
      pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have hp_enn_top : (p : ENNReal) ^ n ≠ ⊤ :=
      ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
    have heq : normFiberMeas p D M S = (p : ENNReal) ^ n *
        localOrderMeas p D {α₁ ∈ S | (p : PadicInt p) ^ n ∣ QuadraticAlgebra.norm α₁ - M} := by
      change normFiberMeas p D M S = (p : ENNReal) ^ n *
        localOrderMeas p D {α₁ ∈ S | QuadraticAlgebra.norm α₁ ∈ E}
      rw [h1, hconst, mul_left_comm, ENNReal.mul_inv_cancel hp_enn_ne0 hp_enn_top, mul_one]
    exact ⟨by rw [heq]; exact ENNReal.mul_ne_top hp_enn_top (MeasureTheory.measure_ne_top _ _), heq⟩
  -- Part (3)
  have hpart3 : ∀ (ζ : (localMaxOrder p D)ˣ),
      (fun α : localMaxOrder p D => (ζ : localMaxOrder p D) * α) '' S = S →
      ∀ (M : PadicInt p), M ≠ 0 →
        normFiberMeas p D (QuadraticAlgebra.norm (ζ : localMaxOrder p D) * M) S =
          normFiberMeas p D M S := by
    intro ζ hζS M hM
    set Nζ : PadicInt p := QuadraticAlgebra.norm ζ.val
    let uN : (PadicInt p)ˣ := Units.map QuadraticAlgebra.norm ζ
    have hNζ_norm : ‖Nζ‖ = 1 := padicInt_unit_norm_eq_one p uN
    have hNζ_ne : Nζ ≠ 0 := uN.ne_zero
    have hNζM_ne : Nζ * M ≠ 0 := mul_ne_zero hNζ_ne hM
    have hp_ne : (p : PadicInt p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hpos : (0 : ℝ) < ‖(p : PadicInt p) ^ 3 * M‖ :=
      norm_pos_iff.mpr (mul_ne_zero (pow_ne_zero 3 hp_ne) hM)
    have hp_lt_one : ‖(p : PadicInt p)‖ < 1 := by
      rw [PadicInt.norm_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    obtain ⟨n, hn_lt⟩ := exists_pow_lt_of_lt_one hpos hp_lt_one
    have hn : ‖(p : PadicInt p) ^ n‖ ≤ ‖(p : PadicInt p) ^ 3 * M‖ := by
      rw [norm_pow]; exact hn_lt.le
    have hn' : ‖(p : PadicInt p) ^ n‖ ≤ ‖(p : PadicInt p) ^ 3 * (Nζ * M)‖ := by
      calc ‖(p : PadicInt p) ^ n‖ ≤ ‖(p : PadicInt p) ^ 3 * M‖ := hn
        _ = ‖(p : PadicInt p) ^ 3 * (Nζ * M)‖ := by
          rw [norm_mul, norm_mul, norm_mul, hNζ_norm, one_mul]
    rw [(hpart2 (Nζ * M) hNζM_ne n hn').2, (hpart2 M hM n hn).2]
    congr 1
    let mat : localMaxOrder p D → Matrix (Fin 2) (Fin 2) (PadicInt p) := fun z =>
      Matrix.of fun i j : Fin 2 =>
        match i, j with
        | 0, 0 => z.re
        | 0, 1 => -(localOrderNormCoeff p D) * z.im
        | 1, 0 => z.im
        | 1, 1 => z.re + localOrderTraceCoeff p D * z.im
    have hmat_mulVec : ∀ (z : localMaxOrder p D) (v : Fin 2 → PadicInt p),
        localOrderEquiv p D ((mat z).mulVec v) = z * localOrderEquiv p D v := by
      intro z v
      ext
      · simp [localOrderEquiv, mat]
      · simp [localOrderEquiv, mat]
        ring
    have hmat_mul_one : ∀ (z₁ z₂ : localMaxOrder p D), z₁ * z₂ = 1 → mat z₁ * mat z₂ = 1 := by
      intro z₁ z₂ hz
      ext i j
      have hvec : (mat z₁ * mat z₂).mulVec (Pi.single j 1) =
          (1 : Matrix (Fin 2) (Fin 2) (PadicInt p)).mulVec (Pi.single j 1) := by
        apply (localOrderEquiv p D).injective
        rw [← Matrix.mulVec_mulVec, hmat_mulVec, hmat_mulVec, ← mul_assoc, hz, one_mul,
          Matrix.one_mulVec]
      have hi := congrFun hvec i
      have hi' : (mat z₁ * mat z₂) i j =
          (1 : Matrix (Fin 2) (Fin 2) (PadicInt p)) i j := by
        simpa [Matrix.mulVec_single] using hi
      exact congrArg (fun x : PadicInt p => (x : Padic p)) hi'
    let U : Matrix.GeneralLinearGroup (Fin 2) (PadicInt p) :=
      { val := mat ζ.val
        inv := mat ζ.inv
        val_inv := hmat_mul_one ζ.val ζ.inv ζ.val_inv
        inv_val := hmat_mul_one ζ.inv ζ.val ζ.inv_val }
    have hmpU := (padicMeas_linear_image p 2 (by omega)).2.2.1 U
    set T₁ : Set (localMaxOrder p D) :=
      {α₁ ∈ S | (p : PadicInt p) ^ n ∣ QuadraticAlgebra.norm α₁ - M}
    set T₂ : Set (localMaxOrder p D) :=
      {α₁ ∈ S | (p : PadicInt p) ^ n ∣ QuadraticAlgebra.norm α₁ - Nζ * M}
    rw [localOrderMeas_apply_eq, localOrderMeas_apply_eq]
    have hT₂_meas : MeasurableSet (localOrderEquiv p D ⁻¹' T₂) := by
      apply (localOrderMeasEquiv p D).measurable
      exact hS_meas.inter (hnorm_meas (padicInt_ball_open_and_meas p (Nζ * M) n).1.measurableSet)
    have hpre_eq : U.val.mulVec ⁻¹' (localOrderEquiv p D ⁻¹' T₂) = localOrderEquiv p D ⁻¹' T₁ := by
      ext v
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, T₁, T₂, U]
      rw [hmat_mulVec]
      set α := localOrderEquiv p D v
      have hmem : ζ.val * α ∈ S ↔ α ∈ S := by
        constructor
        · intro h
          rw [← hζS] at h
          rcases h with ⟨α', hα', heq⟩
          dsimp only at heq
          have : α' = α := by
            calc α' = ζ.inv * (ζ.val * α') := by rw [← mul_assoc, ζ.inv_val, one_mul]
              _ = ζ.inv * (ζ.val * α) := by rw [heq]
              _ = α := by rw [← mul_assoc, ζ.inv_val, one_mul]
          rwa [← this]
        · intro h
          rw [← hζS]
          exact ⟨α, h, rfl⟩
      have hdvd : (p : PadicInt p) ^ n ∣ QuadraticAlgebra.norm (ζ.val * α) - Nζ * M ↔
          (p : PadicInt p) ^ n ∣ QuadraticAlgebra.norm α - M := by
        rw [map_mul, show QuadraticAlgebra.norm ζ.val * QuadraticAlgebra.norm α - Nζ * M =
            Nζ * (QuadraticAlgebra.norm α - M) by dsimp [Nζ]; ring]
        constructor
        · rintro ⟨k, hk⟩
          refine ⟨uN.inv * k, ?_⟩
          have hinv : uN.inv * Nζ = 1 := uN.inv_val
          calc QuadraticAlgebra.norm α - M
              = uN.inv * (Nζ * (QuadraticAlgebra.norm α - M)) := by
                rw [← mul_assoc, hinv, one_mul]
            _ = uN.inv * ((p : PadicInt p) ^ n * k) := by rw [hk]
            _ = (p : PadicInt p) ^ n * (uN.inv * k) := by ring
        · rintro ⟨k, hk⟩
          exact ⟨Nζ * k, by rw [hk]; ring⟩
      exact and_congr hmem hdvd
    rw [← hmpU.measure_preimage hT₂_meas.nullMeasurableSet, hpre_eq]
  -- Part (4a)
  have hpart4a : ∀ (M : PadicInt p) (S₁ S₂ : Set (localMaxOrder p D)),
      {α₁ ∈ S₁ | QuadraticAlgebra.norm α₁ = M} =
        {α₁ ∈ S₂ | QuadraticAlgebra.norm α₁ = M} →
      normFiberMeas p D M S₁ = normFiberMeas p D M S₂ := by
    intro M S₁ S₂ heq
    rw [normFiberMeas_eq_lintegral, normFiberMeas_eq_lintegral]
    congr 1; ext y₁
    unfold normFiberIntegrand
    congr 1; ext x₁
    have hiff : (⟨x₁, y₁⟩ : localMaxOrder p D) ∈ S₁ ∧
        localQuadNorm (localOrderToAlg p D ⟨x₁, y₁⟩) = (M : Padic p) ↔
        (⟨x₁, y₁⟩ : localMaxOrder p D) ∈ S₂ ∧
        localQuadNorm (localOrderToAlg p D ⟨x₁, y₁⟩) = (M : Padic p) := by
      rw [localQuadNorm_eq_coe_norm p D hD]
      have h1 : ∀ S' : Set (localMaxOrder p D),
          ((⟨x₁, y₁⟩ : localMaxOrder p D) ∈ S' ∧
            ((QuadraticAlgebra.norm (⟨x₁, y₁⟩ : localMaxOrder p D) : PadicInt p) : Padic p) =
              (M : Padic p)) ↔
          (⟨x₁, y₁⟩ : localMaxOrder p D) ∈ {α₁ ∈ S' | QuadraticAlgebra.norm α₁ = M} := by
        intro S'
        simp only [Set.mem_ofPred_eq]
        exact and_congr_right fun _ => ⟨fun h => PadicInt.ext h, fun h => congrArg _ h⟩
      rw [h1 S₁, h1 S₂, heq]
    exact my_ite_congr (and_congr_right fun _ => hiff) (fun _ => rfl) (fun _ => rfl)
  -- Part (4b)
  have hpart4b : ∀ (M : PadicInt p) (k : ℕ) (T : Fin k → Set (localMaxOrder p D)),
      (∀ i : Fin k, MeasurableSet (T i)) →
      Pairwise (fun i j : Fin k => Disjoint (T i) (T j)) →
      normFiberMeas p D M (⋃ i : Fin k, T i) =
        ∑ i : Fin k, normFiberMeas p D M (T i) := by
    intro M k T hTm hdisj
    rw [normFiberMeas_eq_lintegral]
    have htsum_sum : ∀ (s : Finset (Fin k)) (F : Fin k → PadicInt p → ENNReal),
        (∑' x₁ : PadicInt p, ∑ i ∈ s, F i x₁) = ∑ i ∈ s, ∑' x₁ : PadicInt p, F i x₁ := by
      intro s F
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha, ENNReal.tsum_add, ih]
    have hsum_eq : normFiberIntegrand p D M (⋃ i : Fin k, T i) =
        fun y₁ => ∑ i : Fin k, normFiberIntegrand p D M (T i) y₁ := by
      ext y₁
      unfold normFiberIntegrand
      rw [← htsum_sum]
      congr 1; ext x₁
      by_cases hmem : ∃ i : Fin k, (⟨x₁, y₁⟩ : localMaxOrder p D) ∈ T i
      · rcases hmem with ⟨i₀, hi₀⟩
        rw [Finset.sum_eq_single i₀]
        · refine my_ite_congr ?_ (fun _ => rfl) (fun _ => rfl)
          have hu : (⟨x₁, y₁⟩ : localMaxOrder p D) ∈ ⋃ i : Fin k, T i :=
            Set.mem_iUnion.mpr ⟨i₀, hi₀⟩
          simp [hu, hi₀]
        · intro j _ hj
          rw [if_neg]
          rintro ⟨_, hjT, _⟩
          exact Set.disjoint_left.mp (hdisj hj) hjT hi₀
        · intro h; exact absurd (Finset.mem_univ i₀) h
      · have hnotu : (⟨x₁, y₁⟩ : localMaxOrder p D) ∉ ⋃ i : Fin k, T i := by
          simpa [Set.mem_iUnion] using hmem
        rw [if_neg (fun h => hnotu h.2.1)]
        symm
        apply Finset.sum_eq_zero
        intro i _
        rw [if_neg (fun h => hmem ⟨i, h.2.1⟩)]
    rw [hsum_eq, MeasureTheory.lintegral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      exact (normFiberMeas_eq_lintegral p D M (T i)).symm
    · intro i _
      exact (normFiberPoly_cov p D hD (T i) (hTm i)).1 M
  exact ⟨hpart1, hpart2, hpart3, hpart4a, hpart4b⟩

end Cl3DhN2Lattice
end
