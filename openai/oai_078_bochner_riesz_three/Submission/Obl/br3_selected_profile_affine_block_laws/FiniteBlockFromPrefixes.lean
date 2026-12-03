/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/FiniteBlockFromPrefixes.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/FiniteBlockFromPrefixes.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 1b85da7461792b52846f51f5ea9054f641124932.
Source: Submission/Obl/br3_transport_of_cap_bounds/FiniteBlockFromPrefixes.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteBlockPrefixCaps

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile.FiniteBlocks

open Finset
open Submission.Lib.BR3FiniteCore
open scoped Classical

/-- Pointwise ORIGINAL prefix masses on a common allowed event. These
are the finite surprise bands supplied by homogeneous affine traces.
No product, Frostman interval, or retained-law premise occurs here. -/
structure OriginalBlockPrefixBands {np nl : ℕ}
    (p : Fin np → Fin nl → ℝ) (ρ : ℝ) (Q : Fin np → Fin nl → Fin 4 → ℝ)
    (H : Finset (Fin np × Fin nl)) (rate : Fin 4 → ℝ)
    (parameter : Fin 2 → Fin nl → ℝ) (dimension : Fin 2 → ℝ) (N : ℕ) (A κ : ℝ) where
  coordinate_upper : ∀ j k ω, ω ∈ H → 0 < p ω.1 ω.2 →
    colMass p ω.2 (fun P => bin (blockPrefixRadius ρ N k) (Q P ω.2 j))
        (bin (blockPrefixRadius ρ N k) (Q ω.1 ω.2 j)) ≤
      A * (blockPrefixRadius ρ N k) ^ rate j * labelMarginal p ω.2
  parameter_upper : ∀ j k ω, ω ∈ H → 0 < p ω.1 ω.2 →
    fiberIn (labelMarginal p) univ (fun θ => bin (blockPrefixRadius ρ N k) (parameter j θ))
        (bin (blockPrefixRadius ρ N k) (parameter j ω.2)) ≤
      A * (blockPrefixRadius ρ N k) ^ dimension j
  coordinate_lower : ∀ j ω, ω ∈ H → 0 < p ω.1 ω.2 →
    ρ ^ (rate j + κ) * labelMarginal p ω.2 ≤
      colMass p ω.2 (fun P => bin ρ (Q P ω.2 j)) (bin ρ (Q ω.1 ω.2 j))

/-- A probability upper bound covers radii larger than one for free. -/
lemma interval_bound_extend {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (x : Ω → ℝ) {M L a ρ : ℝ}
    (hM : 0 ≤ M) (htotal : ∑ ω, p ω ≤ M) (hL : 1 ≤ L) (ha : 0 ≤ a)
    (hlocal : ∀ z ℓ, ρ ≤ ℓ → ℓ ≤ 1 → setMass p (univ.filter (fun ω => |x ω - z| ≤ ℓ)) ≤ L * ℓ ^ a * M)
    (z ℓ : ℝ) (hρℓ : ρ ≤ ℓ) :
    setMass p (univ.filter (fun ω => |x ω - z| ≤ ℓ)) ≤ L * ℓ ^ a * M := by
  by_cases hℓ : ℓ ≤ 1
  · exact hlocal z ℓ hρℓ hℓ
  · have hℓ1 : 1 ≤ ℓ := (lt_of_not_ge hℓ).le
    have hpow : 1 ≤ ℓ ^ a := Real.one_le_rpow hℓ1 ha
    have hfactor : 1 ≤ L * ℓ ^ a := by
      calc
        _ ≤ L * 1 := by simpa only [mul_one, setMass] using hL
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by linarith only [hL])
    calc
      _ ≤ ∑ ω, p ω := sum_le_univ_sum_of_nonneg hp
      _ ≤ M := htotal
      _ = 1 * M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hfactor hM

/-- Construct the complete finite BlockLaw from one ORIGINAL pair law,
its common surprise event and the two actual divergence budgets. All
products, interval caps and support counts are proved on the SAME
normalized core. Only finitely many depth probes are used. -/
theorem exists_blockLaw_of_original_prefix_bands {np nl : ℕ}
    (p : Fin np → Fin nl → ℝ) (hp : ∀ P θ, 0 ≤ p P θ) (hp1 : ∑ P, ∑ θ, p P θ = 1)
    {ρ κ v δ ζ A : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hκ : 0 ≤ κ)
    (hv : 0 < v) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hA : 0 ≤ A) {N : ℕ} (hN : 0 < N)
    (rate : Fin 4 → ℝ) (hrate : ∀ j, rate j ∈ Set.Icc (0 : ℝ) 1)
    {s σ : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hσ : σ ∈ Set.Icc (0 : ℝ) 1)
    (X Y W Z : Fin np → ℝ) (c r : Fin nl → ℝ)
    (hdata : ∀ P, |X P| ≤ 1 / 4 ∧ |Y P| ≤ 1 / 4 ∧ |W P| ≤ 1 / 4 ∧ |Z P| ≤ 1 / 4)
    (hlabel : ∀ θ, |c θ| ≤ 1 / 4 ∧ |r θ| ≤ 1 / 4)
    (H : Finset (Fin np × Fin nl)) (hH : 1 - ζ ≤ setMass (Function.uncurry p) H)
    (hbands : OriginalBlockPrefixBands p ρ (fun P θ => shear (X P) (Y P) (W P) (Z P) (c θ) (r θ))
      H rate ![c, r] ![s, σ] N A κ)
    (hbudget : 1 / 2 ≤ blockCoreMassLower p ρ
      (fun P θ => shear (X P) (Y P) (W P) (Z P) (c θ) (r θ)) ζ v δ)
    (hK : blockCoreConstant v δ ≤ ρ ^ (-κ))
    (hcoordloss : 3 * (A / δ) * ρ ^ (-(1 / (N : ℝ))) ≤ ρ ^ (-κ))
    (hparamloss : 6 * A * ρ ^ (-(1 / (N : ℝ))) ≤ ρ ^ (-κ)) :
    Nonempty (BlockLaw ρ κ rate s σ) := by
  classical
  let Q : Fin np → Fin nl → Fin 4 → ℝ := fun P θ => shear (X P) (Y P) (W P) (Z P) (c θ) (r θ)
  obtain ⟨R⟩ := exists_finiteBlockCore p hp hp1 ρ Q H hH hv hδ hδ1 hbudget
  let stretch := ρ ^ (-(1 / (N : ℝ)))
  have hstretch : 1 ≤ stretch := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1.le
    (neg_nonpos.mpr (one_div_nonneg.mpr (Nat.cast_nonneg N)))
  have hcover : ∀ ℓ : ℝ, ρ ≤ ℓ → ℓ ≤ 1 → ∃ k,
      ℓ ≤ blockPrefixRadius ρ N k ∧ blockPrefixRadius ρ N k ≤ stretch * ℓ :=
    fun ℓ hρℓ hℓ1 => blockPrefixRadius_cover hρ hρ1 hN hρℓ hℓ1
  have hradius : ∀ k, 0 < blockPrefixRadius ρ N k := fun _ => Real.rpow_pos_of_pos hρ _
  have hfactor : 1 ≤ ρ ^ (-κ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1.le (neg_nonpos.mpr hκ)
  have hparameter (j : Fin 2) (hd : ![s, σ] j ∈ Set.Icc (0 : ℝ) 1) (z ℓ : ℝ) (hρℓ : ρ ≤ ℓ) :
      (∑ θ ∈ univ.filter (fun θ => |(![c, r] j) θ - z| ≤ ℓ), labelMarginal R.law θ) ≤
        ρ ^ (-κ) * ℓ ^ (![s, σ] j) := by
    have hlocal (z' ℓ' : ℝ) (hρℓ' : ρ ≤ ℓ') (hℓ'1 : ℓ' ≤ 1) :
        setMass (labelMarginal R.law) (univ.filter (fun θ => |(![c, r] j) θ - z'| ≤ ℓ')) ≤
          ρ ^ (-κ) * ℓ' ^ (![s, σ] j) * 1 := by
      have h := R.parameter_interval_upper hp hρ (blockPrefixRadius ρ N) hradius hA hstretch hd.1 hd.2
        (![c, r] j) hcover (hbands.parameter_upper j) z' ℓ' hρℓ' hℓ'1
      apply h.trans
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right hparamloss (Real.rpow_nonneg (hρ.le.trans hρℓ') _)
    have h := interval_bound_extend (labelMarginal R.law) (labelMarginal_nonneg (R.law_nonneg hp))
      (![c, r] j) (by norm_num : (0 : ℝ) ≤ 1) (sum_labelMarginal R.law_total).le hfactor hd.1 hlocal z ℓ hρℓ
    simpa only [mul_one, setMass] using h
  refine ⟨{
    np := np
    nl := nl
    π := R.law
    nonneg := R.law_nonneg hp
    total := R.law_total
    K := blockCoreConstant v δ
    K_pos := div_pos (Real.exp_pos v) (pow_pos hδ 4)
    K_le := hK
    pair := R.pair
    X := X
    Y := Y
    W := W
    Z := Z
    c := c
    r := r
    data_le := hdata
    label_le := hlabel
    product := fun θ _ q => R.product θ q
    caps := ?_
    c_caps := ?_
    r_caps := ?_
    support := ?_ }⟩
  · intro θ _ j z ℓ hρℓ
    have hlocal (z' ℓ' : ℝ) (hρℓ' : ρ ≤ ℓ') (hℓ'1 : ℓ' ≤ 1) :
        setMass (fun P => R.law P θ) (univ.filter (fun P => |Q P θ j - z'| ≤ ℓ')) ≤
          ρ ^ (-κ) * ℓ' ^ rate j * labelMarginal R.law θ := by
      have h := R.coordinate_interval_upper hp hδ hρ (blockPrefixRadius ρ N) hradius hA hstretch
        (hrate j).1 (hrate j).2 j hcover (hbands.coordinate_upper j) θ z' ℓ' hρℓ' hℓ'1
      apply h.trans
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoordloss (Real.rpow_nonneg (hρ.le.trans hρℓ') _))
        (labelMarginal_nonneg (R.law_nonneg hp) θ)
    exact interval_bound_extend (fun P => R.law P θ) (fun P => R.law_nonneg hp P θ) (fun P => Q P θ j)
      (labelMarginal_nonneg (R.law_nonneg hp) θ) le_rfl hfactor (hrate j).1 hlocal z ℓ hρℓ
  · intro z ℓ hρℓ
    exact hparameter 0 hs z ℓ hρℓ
  · intro z ℓ hρℓ
    exact hparameter 1 hσ z ℓ hρℓ
  · intro θ hθ j
    exact R.support_bound hp hρ j (hbands.coordinate_lower j) θ hθ

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile.FiniteBlocks
