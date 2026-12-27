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
import Formal.Cl3DhN2Lattice.D_rescaled
import Formal.Cl3DhN2Lattice.L_1d_ibp_fourier
import Formal.Cl3DhN2Lattice.L_FR_smooth_deriv
import Formal.Cl3DhN2Lattice.D_W_Sfund
import Formal.Cl3DhN2Lattice.D_disc
import Formal.Cl3DhN2Lattice.D_quad_field
import Formal.Cl3DhN2Lattice.D_quad_order
import Formal.Cl3DhN2Lattice.D_valid

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma deriv_ofReal_comp (g : ℝ → ℝ) (u : ℝ) :
    deriv (fun t : ℝ => (g t : ℂ)) u = ((deriv g u : ℝ) : ℂ) := by
  by_cases h : DifferentiableAt ℝ g u
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u h.hasDerivAt).deriv
  · have hc : ¬ DifferentiableAt ℝ (fun t : ℝ => (g t : ℂ)) u := fun hc =>
      h (Complex.reCLM.differentiableAt.comp u hc)
    rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt hc,
      Complex.ofReal_zero]

private lemma iteratedDeriv_ofReal_comp (n : ℕ) (g : ℝ → ℝ) :
    iteratedDeriv n (fun t : ℝ => (g t : ℂ)) = fun u => ((iteratedDeriv n g u : ℝ) : ℂ) := by
  induction n with
  | zero =>
    ext u
    simp
  | succ n ih =>
    ext u
    rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]
    exact deriv_ofReal_comp (iteratedDeriv n g) u

private lemma insertNth_add_eq (j : Fin 4) (u t : ℝ) (W : Fin 3 → ℝ) :
    j.insertNth (u + t) W =
      j.insertNth u W + t • (Pi.single j (1 : ℝ) : Fin 4 → ℝ) := by
  ext i
  refine j.succAboveCases ?_ ?_ i
  · simp
  · intro k
    simp

private lemma fourier_eq_integral_exp_mul (f : ℝ → ℂ) (w : ℝ) :
    FourierTransform.fourier f w =
      ∫ t : ℝ, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((t * w : ℝ) : ℂ)) * f t := by
  rw [Real.fourier_real_eq]
  congr 1
  ext t
  change (Real.fourierChar (-(t * w)) : ℂ) * f t = _
  congr 1
  simp [Real.fourierChar_apply]
  congr 1
  ring

private def infNormNat (k : Fin 4 → ℤ) : ℕ :=
  Finset.univ.sup (fun i : Fin 4 => (k i).natAbs)

private lemma norm_int_pi_eq_infNormNat (k : Fin 4 → ℤ) :
    ‖(fun i : Fin 4 => (k i : ℝ))‖ = (infNormNat k : ℝ) := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
    intro i
    rw [Real.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast Finset.le_sup (f := fun i : Fin 4 => (k i).natAbs) (Finset.mem_univ i)
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Fin 4)))
      Finset.univ_nonempty (fun i => (k i).natAbs)
    rw [infNormNat, hi]
    have h := norm_le_pi_norm (fun j : Fin 4 => (k j : ℝ)) i
    rwa [Real.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at h

private def intBox (K : ℕ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-(K : ℤ)) (K : ℤ))

private lemma mem_intBox_iff (K : ℕ) (k : Fin 4 → ℤ) :
    k ∈ intBox K ↔ infNormNat k ≤ K := by
  rw [intBox, Fintype.mem_piFinset, infNormNat, Finset.sup_le_iff]
  constructor
  · intro h i _
    have hi := Finset.mem_Icc.mp (h i)
    omega
  · intro h i
    have hi := h i (Finset.mem_univ i)
    rw [Finset.mem_Icc]
    omega

private lemma card_intBox (K : ℕ) : (intBox K).card = (2 * K + 1) ^ 4 := by
  rw [intBox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Int.card_Icc]
  omega

private lemma card_intShell_le (K : ℕ) (hK : 1 ≤ K) :
    (intBox K \ intBox (K - 1)).card ≤ 80 * K ^ 3 := by
  have hsub : intBox (K - 1) ⊆ intBox K := by
    intro k hk
    rw [mem_intBox_iff] at hk ⊢
    omega
  have hadd : (intBox K \ intBox (K - 1)).card + (intBox (K - 1)).card = (intBox K).card :=
    Finset.card_sdiff_add_card_eq_card hsub
  rw [card_intBox K, card_intBox (K - 1)] at hadd
  set n := K - 1
  have hKeq : K = n + 1 := by omega
  have hdiff : (2 * (n + 1) + 1) ^ 4 = (2 * n + 1) ^ 4 + (64 * (n + 1) ^ 3 + 16 * (n + 1)) := by
    ring
  have hpow : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by decide) (n + 1)
  rw [hKeq] at hadd ⊢
  omega

theorem rescaledWeight_fourier_decay :
    (∀ (B : ℕ → ℝ), (∀ j : ℕ, 0 ≤ B j) → ∀ (m : ℕ),
      ∃ K' : ℝ, 0 < K' ∧
        ∀ (ε₀ : ℝ), 0 < ε₀ → ε₀ ≤ 1 / 4 →
        ∀ (η : ℝ → ℝ), (∀ u : ℝ, 0 ≤ η u) →
          ContDiff ℝ (⊤ : ℕ∞) η →
          tsupport η ⊆ Set.Icc (1 / 4 : ℝ) 2 →
          (∀ (j : ℕ) (u : ℝ), |iteratedDeriv j η u| ≤ B j * ε₀ ^ (-(j : ℤ))) →
        ∀ (R : ℝ), 1 / 2 < R →
        ∀ (ξ : Fin 4 → ℝ), ξ ≠ 0 →
          ‖∫ V : Fin 4 → ℝ,
              (rescaledWeight R η V : ℂ) *
                Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
                  ((∑ i : Fin 4, V i * ξ i : ℝ) : ℂ))‖ ≤
            K' * R ^ 6 * (ε₀⁻¹ * R ^ (9 / 2 : ℝ) / ‖ξ‖) ^ m) ∧
    (∀ m : ℕ, 5 ≤ m →
      Summable (fun k : {k : Fin 4 → ℤ // k ≠ 0} =>
        ‖(fun i : Fin 4 => (k.val i : ℝ))‖ ^ (-(m : ℤ)))) := by
  constructor
  · intro B hB m
    obtain ⟨K, hK_pos, hK⟩ := rescaledWeight_slice_deriv_bound B hB m
    refine ⟨(6 : ℝ) ^ 4 / (2 * Real.pi) ^ m * K, by positivity, ?_⟩
    intro ε₀ hε₀_pos hε₀_le η hη_nonneg hη_smooth hη_supp hη_deriv R hR ξ hξ
    obtain ⟨hF_smooth, hF_supp, _, hF_deriv⟩ :=
      hK ε₀ hε₀_pos hε₀_le η hη_smooth hη_nonneg hη_supp hη_deriv R hR
    have hR_pos : 0 < R := by linarith
    set L : ℝ := 3 * R ^ (3 / 2 : ℝ) with hL_def
    have hL_pos : 0 < L := by positivity
    -- Pick coordinate j attaining the sup norm of ξ
    obtain ⟨j, -, hj_sup⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Fin 4)))
      Finset.univ_nonempty (fun i => ‖ξ i‖₊)
    have hξj_abs : |ξ j| = ‖ξ‖ := by
      rw [Pi.norm_def, hj_sup, coe_nnnorm, Real.norm_eq_abs]
    have hξ_norm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hξj_ne : ξ j ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hξj_abs
      linarith
    -- Define the 4D integrand G and verify integrability via continuity + compact support
    let G : (Fin 4 → ℝ) → ℂ := fun V =>
      (rescaledWeight R η V : ℂ) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((∑ i : Fin 4, V i * ξ i : ℝ) : ℂ))
    let box4 : Set (Fin 4 → ℝ) := Set.pi Set.univ (fun _ : Fin 4 => Set.Icc (-L) L)
    let box3 : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (-L) L)
    have hG_cont : Continuous G := by
      apply Continuous.mul
      · exact Complex.continuous_ofReal.comp hF_smooth.continuous
      · apply Complex.continuous_exp.comp
        apply continuous_const.mul
        apply Complex.continuous_ofReal.comp
        apply continuous_finsetSum
        intro i _
        exact (continuous_apply i).mul continuous_const
    have hG_csupp : HasCompactSupport G := by
      refine HasCompactSupport.of_support_subset_isCompact (K := box4)
        (isCompact_univ_pi (fun _ => isCompact_Icc)) ?_
      intro V hV
      by_contra hnot
      exact hV (by simp [G, hF_supp V hnot])
    have hG_int : MeasureTheory.Integrable G :=
      hG_cont.integrable_of_hasCompactSupport hG_csupp
    -- Apply Fubini after splitting off the j-th coordinate
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) j).symm
    have he_mp : MeasureTheory.MeasurePreserving e :=
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) j).symm
    have hG_comp_int :
        MeasureTheory.Integrable (fun p : ℝ × (Fin 3 → ℝ) => G (j.insertNth p.1 p.2)) :=
      (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hG_int
    have hfubini :
        (∫ V : Fin 4 → ℝ, G V) =
          ∫ W : Fin 3 → ℝ, ∫ t : ℝ, G (j.insertNth t W) := by
      rw [← he_mp.integral_comp' G]
      exact MeasureTheory.integral_prod_symm
        (fun p : ℝ × (Fin 3 → ℝ) => G (j.insertNth p.1 p.2)) hG_comp_int
    change ‖∫ V : Fin 4 → ℝ, G V‖ ≤ _
    rw [hfubini]
    -- Restrict the outer integral to box3
    have houter_eq :
        (∫ W : Fin 3 → ℝ, ∫ t : ℝ, G (j.insertNth t W)) =
          ∫ W in box3, ∫ t : ℝ, G (j.insertNth t W) := by
      symm
      apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      intro W hW
      have hzero : ∀ t : ℝ, G (j.insertNth t W) = 0 := by
        intro t
        have hnot4 : j.insertNth t W ∉ box4 := by
          intro h4
          apply hW
          intro k _
          simpa using h4 (j.succAbove k) (Set.mem_univ _)
        simp [G, hF_supp _ hnot4]
      simp [hzero]
    rw [houter_eq]
    -- Uniform bound on each 1D inner integral via fourierIntegral_1d_decay
    let D_bound : ℝ := K * ε₀ ^ (-(m : ℤ)) * R ^ (9 * (m : ℝ) / 2)
    let M : ℝ := ((L - -L) / (2 * Real.pi * |ξ j|) ^ m) * D_bound
    have hinner_bound : ∀ W : Fin 3 → ℝ, ‖∫ t : ℝ, G (j.insertNth t W)‖ ≤ M := by
      intro W
      let gW : ℝ → ℝ := fun t => rescaledWeight R η (j.insertNth t W)
      let fW : ℝ → ℂ := fun t => (gW t : ℂ)
      have hphase_eq : ∀ t : ℝ,
          G (j.insertNth t W) =
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
              ((∑ k : Fin 3, W k * ξ (j.succAbove k) : ℝ) : ℂ)) *
            (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((t * ξ j : ℝ) : ℂ)) * fW t) := by
        intro t
        dsimp only [G, fW, gW]
        rw [Fin.sum_univ_succAbove _ j]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Complex.ofReal_add]
        have harg : -2 * (Real.pi : ℂ) * Complex.I *
            (((t * ξ j : ℝ) : ℂ) + ((∑ k : Fin 3, W k * ξ (j.succAbove k) : ℝ) : ℂ)) =
          (-2 * (Real.pi : ℂ) * Complex.I *
            ((∑ k : Fin 3, W k * ξ (j.succAbove k) : ℝ) : ℂ)) +
          (-2 * (Real.pi : ℂ) * Complex.I * ((t * ξ j : ℝ) : ℂ)) := by ring
        rw [harg, Complex.exp_add]
        ring
      have hinner_eq :
          (∫ t : ℝ, G (j.insertNth t W)) =
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
              ((∑ k : Fin 3, W k * ξ (j.succAbove k) : ℝ) : ℂ)) *
            FourierTransform.fourier fW (ξ j) := by
        simp_rw [hphase_eq]
        rw [MeasureTheory.integral_const_mul, ← fourier_eq_integral_exp_mul]
      rw [hinner_eq, norm_mul]
      have hphase_norm :
          ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
            ((∑ k : Fin 3, W k * ξ (j.succAbove k) : ℝ) : ℂ))‖ = 1 := by
        have hrew : -2 * (Real.pi : ℂ) * Complex.I *
            ((∑ k : Fin 3, W k * ξ (j.succAbove k) : ℝ) : ℂ) =
            (((-2 * Real.pi * ∑ k : Fin 3, W k * ξ (j.succAbove k) : ℝ) : ℂ) * Complex.I) := by
          push_cast
          ring
        rw [hrew, Complex.norm_exp_ofReal_mul_I]
      rw [hphase_norm, one_mul]
      -- Verify hypotheses of fourierIntegral_1d_decay for fW
      have hslice_smooth :
          ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (j.insertNth t W : Fin 4 → ℝ)) := by
        have heq : (fun t : ℝ => (j.insertNth t W : Fin 4 → ℝ)) =
            fun t : ℝ => j.insertNth 0 W + t • (Pi.single j (1 : ℝ) : Fin 4 → ℝ) := by
          ext t i
          have := insertNth_add_eq j 0 t W
          rw [zero_add] at this
          exact congrFun this i
        rw [heq]
        exact contDiff_const.add (contDiff_id.smul contDiff_const)
      have hfW_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fW :=
        Complex.ofRealCLM.contDiff.comp (hF_smooth.comp hslice_smooth)
      have hfW_supp : tsupport fW ⊆ Set.Icc (-L) L := by
        refine closure_minimal ?_ isClosed_Icc
        intro t ht
        by_contra hnot
        have hnot4 : j.insertNth t W ∉ box4 := fun h4 =>
          hnot (by simpa using h4 j (Set.mem_univ j))
        exact ht (by simp [fW, gW, hF_supp _ hnot4])
      have hfW_csupp : HasCompactSupport fW :=
        isCompact_Icc.of_isClosed_subset (isClosed_tsupport fW) hfW_supp
      have h1d := (fourierIntegral_1d_decay fW hfW_smooth hfW_csupp).2.1
        m (-L) L (by linarith) hfW_supp (ξ j) hξj_ne
      refine h1d.trans ?_
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (by linarith) (by positivity))
      apply csSup_le
      · refine ⟨_, 0, ⟨by linarith, by linarith⟩, rfl⟩
      · rintro _ ⟨u, -, rfl⟩
        dsimp only
        rw [show iteratedDeriv m fW u = ((iteratedDeriv m gW u : ℝ) : ℂ) from
          congrFun (iteratedDeriv_ofReal_comp m gW) u, Complex.norm_real, Real.norm_eq_abs]
        have htrans : iteratedDeriv m gW u =
            iteratedDeriv m
              (fun t : ℝ => rescaledWeight R η
                (j.insertNth u W + t • (Pi.single j (1 : ℝ) : Fin 4 → ℝ))) 0 := by
          have h1 : iteratedDeriv m (fun t : ℝ => gW (u + t)) 0 = iteratedDeriv m gW u := by
            rw [iteratedDeriv_comp_const_add]
            dsimp only
            rw [add_zero]
          rw [← h1]
          congr 1
          ext t
          exact congrArg (rescaledWeight R η) (insertNth_add_eq j u t W)
        rw [htrans]
        exact hF_deriv j (j.insertNth u W)
    -- Bound the outer integral over box3
    have hvol_box3 : MeasureTheory.volume box3 = (ENNReal.ofReal (2 * L)) ^ 3 := by
      dsimp only [box3]
      rw [MeasureTheory.volume_pi_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Real.volume_Icc]
      congr 2
      ring
    have hvol_lt_top : MeasureTheory.volume box3 < ⊤ := by
      rw [hvol_box3]
      exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
    have hbox_le :
        ‖∫ W in box3, ∫ t : ℝ, G (j.insertNth t W)‖ ≤
          M * (MeasureTheory.volume box3).toReal := by
      simpa [MeasureTheory.Measure.real_def] using
        MeasureTheory.norm_setIntegral_le_of_norm_le_const hvol_lt_top
          (fun W _ => hinner_bound W)
    refine hbox_le.trans_eq ?_
    rw [hvol_box3, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
    dsimp only [M, D_bound]
    rw [hξj_abs, show L - -L = 2 * L by ring, hL_def]
    have hR6 : (R ^ (3 / 2 : ℝ)) ^ (4 : ℕ) = R ^ (6 : ℕ) := by
      rw [← Real.rpow_natCast (R ^ (3 / 2 : ℝ)) 4, ← Real.rpow_mul hR_pos.le,
        ← Real.rpow_natCast R 6]
      congr 1
      norm_num
    have hRm : R ^ (9 * (m : ℝ) / 2) = (R ^ (9 / 2 : ℝ)) ^ m := by
      rw [← Real.rpow_natCast (R ^ (9 / 2 : ℝ)) m, ← Real.rpow_mul hR_pos.le]
      congr 1
      ring
    have hεm : ε₀ ^ (-(m : ℤ)) = (ε₀⁻¹) ^ m := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [hRm, hεm, mul_pow (2 * Real.pi) ‖ξ‖ m, div_pow, mul_pow ε₀⁻¹ (R ^ (9 / 2 : ℝ)) m, ← hR6]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · intro m hm
    have hsum2 : Summable (fun K : ℕ => (80 : ℝ) * ((K : ℝ) ^ 2)⁻¹) :=
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left 80
    refine summable_of_sum_le (c := ∑' K : ℕ, (80 : ℝ) * ((K : ℝ) ^ 2)⁻¹)
      (fun k => by positivity) ?_
    intro s
    let s' : Finset (Fin 4 → ℤ) := s.map ⟨Subtype.val, Subtype.val_injective⟩
    let N : ℕ := s'.sup infNormNat
    have hsum_eq :
        (∑ k ∈ s, ‖(fun i : Fin 4 => (k.val i : ℝ))‖ ^ (-(m : ℤ))) =
          ∑ k ∈ s', (infNormNat k : ℝ) ^ (-(m : ℤ)) := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [norm_int_pi_eq_infNormNat]
    rw [hsum_eq]
    have hs'_sub : s' ⊆ (Finset.Icc 1 N).biUnion (fun K => intBox K \ intBox (K - 1)) := by
      intro k hk
      obtain ⟨⟨k', hk'_ne⟩, _, rfl⟩ := Finset.mem_map.mp hk
      have hpos : 1 ≤ infNormNat k' := by
        have hex : ∃ i : Fin 4, k' i ≠ 0 := by
          by_contra h
          push Not at h
          exact hk'_ne (funext h)
        obtain ⟨i, hi⟩ := hex
        exact Nat.le_trans (Int.natAbs_pos.mpr hi)
          (Finset.le_sup (f := fun j : Fin 4 => (k' j).natAbs) (Finset.mem_univ i))
      rw [Finset.mem_biUnion]
      refine ⟨infNormNat k', ?_, ?_⟩
      · exact Finset.mem_Icc.mpr ⟨hpos, Finset.le_sup (f := infNormNat) hk⟩
      · rw [Finset.mem_sdiff, mem_intBox_iff, mem_intBox_iff]
        change infNormNat k' ≤ infNormNat k' ∧ ¬ infNormNat k' ≤ infNormNat k' - 1
        omega
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 N) : Set ℕ)
        (fun K => intBox K \ intBox (K - 1)) := by
      intro K₁ _ K₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro k hk₁ hk₂
      rw [Finset.mem_sdiff, mem_intBox_iff, mem_intBox_iff] at hk₁ hk₂
      omega
    calc ∑ k ∈ s', (infNormNat k : ℝ) ^ (-(m : ℤ))
        ≤ ∑ k ∈ (Finset.Icc 1 N).biUnion (fun K => intBox K \ intBox (K - 1)),
            (infNormNat k : ℝ) ^ (-(m : ℤ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hs'_sub (fun _ _ _ => by positivity)
      _ = ∑ K ∈ Finset.Icc 1 N,
            ∑ k ∈ intBox K \ intBox (K - 1), (infNormNat k : ℝ) ^ (-(m : ℤ)) :=
          Finset.sum_biUnion hdisj
      _ ≤ ∑ K ∈ Finset.Icc 1 N, (80 : ℝ) * ((K : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum fun K hK => ?_
          have hK1 : 1 ≤ K := (Finset.mem_Icc.mp hK).1
          have hK_ge : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
          have hK_ne : (K : ℝ) ≠ 0 := by linarith
          have hshell_eq :
              (∑ k ∈ intBox K \ intBox (K - 1), (infNormNat k : ℝ) ^ (-(m : ℤ))) =
                ((intBox K \ intBox (K - 1)).card : ℝ) * (K : ℝ) ^ (-(m : ℤ)) := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [Finset.mem_sdiff, mem_intBox_iff, mem_intBox_iff] at hk
            have heq : infNormNat k = K := by omega
            rw [heq]
          rw [hshell_eq]
          have hcard : ((intBox K \ intBox (K - 1)).card : ℝ) ≤ 80 * (K : ℝ) ^ 3 := by
            exact_mod_cast card_intShell_le K hK1
          calc ((intBox K \ intBox (K - 1)).card : ℝ) * (K : ℝ) ^ (-(m : ℤ))
              ≤ (80 * (K : ℝ) ^ 3) * (K : ℝ) ^ (-(m : ℤ)) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = 80 * (K : ℝ) ^ ((3 : ℤ) + -(m : ℤ)) := by
                rw [mul_assoc, ← zpow_natCast (K : ℝ) 3, ← zpow_add₀ hK_ne]
                rfl
            _ ≤ 80 * (K : ℝ) ^ (-2 : ℤ) :=
                mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hK_ge (by omega)) (by norm_num)
            _ = 80 * ((K : ℝ) ^ 2)⁻¹ := by
                rw [zpow_neg, zpow_ofNat]
      _ ≤ ∑' K : ℕ, (80 : ℝ) * ((K : ℝ) ^ 2)⁻¹ :=
          hsum2.sum_le_tsum (Finset.Icc 1 N) (fun _ _ => by positivity)

end Cl3DhN2Lattice
end
