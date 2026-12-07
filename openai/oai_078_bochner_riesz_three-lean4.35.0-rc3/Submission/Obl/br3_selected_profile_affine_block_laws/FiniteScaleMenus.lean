/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/FiniteScaleMenus.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/FiniteScaleMenus.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 1b85da7461792b52846f51f5ea9054f641124932.
Source: Submission/Obl/br3_transport_of_cap_bounds/FiniteScaleMenus.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteCoreMass
import Submission.Obl.br3_selected_profile_affine_block_laws.LineGrid

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset
open Submission.Lib.BR3FiniteCore
open scoped Classical

/-- A fixed finite rational list of depths, chosen before precision. -/
noncomputable def blockPrefixDepth (N : ℕ) (k : Fin (N + 1)) : ℝ := (k : ℕ) / (N : ℝ)

noncomputable def blockPrefixRadius (ρ : ℝ) (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  ρ ^ blockPrefixDepth N k

lemma blockPrefixDepth_bounds {N : ℕ} (hN : 0 < N) (k : Fin (N + 1)) :
    blockPrefixDepth N k ∈ Set.Icc (0 : ℝ) 1 := by
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨div_nonneg (Nat.cast_nonneg _) hNr.le, (div_le_one hNr).mpr ?_⟩
  exact_mod_cast (show (k : ℕ) ≤ N by omega)

/-- A fixed number of rational depth probes covers EVERY interval scale,
with loss `rho^(-1/N)`, which can be absorbed into an arbitrarily small
power by increasing N before the inner precision is chosen. -/
theorem blockPrefixRadius_cover {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    {N : ℕ} (hN : 0 < N) {ℓ : ℝ} (hρℓ : ρ ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    ∃ k : Fin (N + 1), ℓ ≤ blockPrefixRadius ρ N k ∧
      blockPrefixRadius ρ N k ≤ ρ ^ (-(1 / (N : ℝ))) * ℓ := by
  have hℓ : 0 < ℓ := hρ.trans_le hρℓ
  have hlog : Real.log ρ < 0 := Real.log_neg hρ hρ1
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  let q := Real.log ℓ / Real.log ρ
  have hq0 : 0 ≤ q := by
    dsimp only [q]
    rw [div_nonneg_iff]
    exact Or.inr ⟨Real.log_nonpos hℓ.le hℓ1, hlog.le⟩
  have hq1 : q ≤ 1 := by
    apply (div_le_iff_of_neg hlog).mpr
    simpa only [one_mul] using Real.log_le_log hρ hρℓ
  let k := ⌊(N : ℝ) * q⌋₊
  have hkN : k ≤ N := Nat.floor_le_of_le (by nlinarith only [hNr, hq1])
  have hklo : (k : ℝ) ≤ (N : ℝ) * q := Nat.floor_le (mul_nonneg hNr.le hq0)
  have hkhi : (N : ℝ) * q < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdepth : (k : ℝ) / N ≤ q := (div_le_iff₀ hNr).mpr (by nlinarith only [hklo])
  have hdepth' : q - 1 / N ≤ (k : ℝ) / N := by
    apply (le_div_iff₀ hNr).mpr
    have hcancel : (1 / (N : ℝ)) * N = 1 := by field_simp
    nlinarith only [hkhi.le, hcancel]
  have hpow : ρ ^ q = ℓ := by
    rw [Real.rpow_def_of_pos hρ]
    have heq : Real.log ρ * q = Real.log ℓ := by dsimp only [q]; field_simp [hlog.ne]
    rw [heq, Real.exp_log hℓ]
  refine ⟨⟨k, by omega⟩, ?_, ?_⟩
  · change ℓ ≤ ρ ^ ((k : ℝ) / N)
    rw [← hpow]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le hdepth
  · change ρ ^ ((k : ℝ) / N) ≤ _
    calc
      _ ≤ ρ ^ (q - 1 / N) := Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le hdepth'
      _ = ρ ^ (-(1 / (N : ℝ))) * ℓ := by
        rw [sub_eq_add_neg, Real.rpow_add hρ, hpow, mul_comm]

/-- Uniform bounds on a finite family of prefix cells imply bounds at
all interval radii. The finite menu is allowed a multiplicative stretch C. -/
theorem interval_mass_le_of_prefix_bounds
    {Ω I : Type*} [Fintype Ω] [Fintype I]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (x : Ω → ℝ) (radius : I → ℝ)
    {ρ C A a M : ℝ} (hρ : 0 < ρ) (hC : 1 ≤ C) (hA : 0 ≤ A) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hM : 0 ≤ M)
    (hcover : ∀ ℓ : ℝ, ρ ≤ ℓ → ℓ ≤ 1 → ∃ k, ℓ ≤ radius k ∧ radius k ≤ C * ℓ)
    (hprefix : ∀ k b, fiberIn p univ (fun ω => ⌊x ω / radius k⌋) b ≤ A * (radius k) ^ a * M)
    (z ℓ : ℝ) (hρℓ : ρ ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    setMass p (univ.filter (fun ω => |x ω - z| ≤ ℓ)) ≤ 3 * A * C * ℓ ^ a * M := by
  obtain ⟨k, hklo, hkhi⟩ := hcover ℓ hρℓ hℓ1
  have hℓ : 0 < ℓ := hρ.trans_le hρℓ
  have hr : 0 < radius k := hℓ.trans_le hklo
  let B := Icc (⌊z / radius k⌋ - 1) (⌊z / radius k⌋ + 1)
  have hBcard : B.card = 3 := by simp only [B, Int.card_Icc]; omega
  have hbin (ω : Ω) (hω : |x ω - z| ≤ ℓ) : ⌊x ω / radius k⌋ ∈ B := by
    apply floor_mem_integer_neighbors 1
    rw [← sub_div, abs_div, abs_of_pos hr]
    apply (div_le_iff₀ hr).mpr
    simpa only [Nat.cast_one, one_mul] using hω.trans hklo
  have hmass : setMass p (univ.filter (fun ω => |x ω - z| ≤ ℓ)) ≤
      ∑ b ∈ B, fiberIn p univ (fun ω => ⌊x ω / radius k⌋) b := by
    rw [← finiteCore_pullback_mass]
    unfold setMass
    apply sum_le_sum_of_subset_of_nonneg _ (fun ω _ _ => hp ω)
    intro ω hω
    exact mem_filter.mpr ⟨mem_univ _, hbin ω (mem_filter.mp hω).2⟩
  have hpow : (radius k) ^ a ≤ C * ℓ ^ a := by
    calc
      _ ≤ (C * ℓ) ^ a := Real.rpow_le_rpow hr.le hkhi ha
      _ = C ^ a * ℓ ^ a := Real.mul_rpow (by linarith only [hC]) hℓ.le
      _ ≤ C * ℓ ^ a := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hℓ.le _)
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hC ha1
  calc
    _ ≤ ∑ b ∈ B, A * (radius k) ^ a * M := hmass.trans (sum_le_sum (fun b _ => hprefix k b))
    _ = 3 * A * (radius k) ^ a * M := by rw [sum_const, hBcard]; ring
    _ ≤ 3 * A * (C * ℓ ^ a) * M := by
      apply mul_le_mul_of_nonneg_right _ hM
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
