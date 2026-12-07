/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ScalarPrefixPrediction.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ScalarPrefixPrediction.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CoherenceEntropy
import Submission.Obl.br3_selected_profile_affine_block_laws.GridAlphabetCapacity
import Submission.Obl.br3_selected_profile_affine_block_laws.ComplexGrid
import Submission.Lib.BR3DepthProfiles.PrecisionDiagonal
import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsCongruence

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical

noncomputable abbrev ScalarPrefixAlphabet {Ω : Type*} [Fintype Ω]
    (ρ d : ℝ) (f : Ω → ℝ) := ↥(univ.image (fun ω => scalarDepthBin ρ d (f ω)))

noncomputable def scalarPrefixValue {Ω : Type*} [Fintype Ω]
    (ρ d : ℝ) (f : Ω → ℝ) (ω : Ω) : ScalarPrefixAlphabet ρ d f :=
  ⟨scalarDepthBin ρ d (f ω), mem_image_of_mem _ (mem_univ _)⟩

theorem scalarPrefixAlphabet_log_card {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {ρ d : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hd : 0 ≤ d)
    (f : Ω → ℝ) (hf : ∀ ω, |f ω| ≤ 1) :
    Real.log (Fintype.card (ScalarPrefixAlphabet ρ d f) : ℝ) ≤
      d * Real.log (1 / ρ) + Real.log 2 + Real.log 3 := by
  let grid := dataDepthGrid ρ (fun _ : Fin 1 => d) (fun ω _ => f ω)
  have hinj : Function.Injective (fun z : Fin 1 → ℤ => z 0) := by
    intro a b hab
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    simpa only [hj] using hab
  have himage : (univ.image grid).image (fun z => z 0) =
      univ.image (fun ω => scalarDepthBin ρ d (f ω)) := by
    rw [image_image]
    rfl
  have hcard : Fintype.card (ScalarPrefixAlphabet ρ d f) = (univ.image grid).card := by
    rw [Fintype.card_coe, ← himage, card_image_of_injective _ hinj]
  rw [hcard]
  have hh := PhysicalProfile.dataDepthGrid_log_card_bound hρ hρ1 hd
    (fun _ : Fin 1 => d) (fun _ => le_rfl) (fun ω _ => f ω) 1
    (fun ω _ => by simpa only [Nat.cast_one] using hf ω)
  norm_num only [Nat.cast_one, one_mul, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat] at hh
  exact hh

theorem scalarDepthBin_near_prediction {ρ d x y : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hd : 0 ≤ d) (hxy : |x - y| ≤ 8 * ρ ^ d) :
    scalarDepthBin ρ d x ∈ Icc (scalarDepthBin ρ d y - 16) (scalarDepthBin ρ d y + 16) := by
  have hpow := (parameterDepthLevel_precision_comparison hρ hρ1 hd).2
  have hscale : (2 : ℝ) ^ parameterDepthLevel ρ d * ρ ^ d ≤ 2 := by
    have hh := mul_le_mul_of_nonneg_right hpow (Real.rpow_pos_of_pos hρ d).le
    simpa only [Real.rpow_neg hρ.le, mul_assoc,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hρ d).ne', mul_one] using hh
  have hscaled : |(2 : ℝ) ^ parameterDepthLevel ρ d * x -
      (2 : ℝ) ^ parameterDepthLevel ρ d * y| ≤ (16 : ℝ) := by
    calc
      _ = (2 : ℝ) ^ parameterDepthLevel ρ d * |x - y| := by
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
      _ ≤ (2 : ℝ) ^ parameterDepthLevel ρ d * (8 * ρ ^ d) :=
        mul_le_mul_of_nonneg_left hxy (by positivity)
      _ = 8 * ((2 : ℝ) ^ parameterDepthLevel ρ d * ρ ^ d) := by ring
      _ ≤ (16 : ℝ) := by nlinarith only [hscale]
  apply floor_mem_integer_neighbors 16
  simpa only [Nat.cast_ofNat] using hscaled

/-- A bounded scalar that is predicted within a fixed multiple of its
prefix scale has vanishing normalized conditional prefix entropy.
The exceptional event pays only the scalar grid's alphabet, regardless
of the cardinality of the predictor's raw label. -/
theorem scalar_prefix_recovery_of_prediction
    {Ω J : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, DecidableEq (J n)]
    (p : ∀ n, Ω n → ℝ) (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (base : ∀ n, Ω n → J n) (f : ∀ n, Ω n → ℝ) (predict : ∀ n, J n → ℝ)
    (hf : ∀ n ω, |f n ω| ≤ 1) (ρ d : ℕ → ℝ) {K : ℝ}
    (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n < 1) (hρlim : Tendsto ρ atTop (𝓝 0))
    (hd : ∀ n, 0 ≤ d n) (hdK : ∀ n, d n ≤ K)
    (bad : ∀ n, Ω n → Bool)
    (hnear : ∀ n ω, 0 < p n ω → bad n ω = false →
      |f n ω - predict n (base n ω)| ≤ 8 * (ρ n) ^ (d n))
    (hbad : Tendsto (fun n => ∑ ω, if bad n ω then p n ω else 0) atTop (𝓝 0)) :
    Tendsto (fun n => Obs.condEnt (p n) (fun ω => scalarDepthBin (ρ n) (d n) (f n ω)) (base n) /
      Real.log (1 / ρ n)) atTop (𝓝 0) := by
  letI : ∀ n, Nonempty (Ω n) := fun n => by
    have hpos : 0 < ∑ ω, p n ω := by rw [hp1 n]; norm_num
    obtain ⟨ω, _, _⟩ := (sum_pos_iff_of_nonneg (fun ω _ => hp n ω)).mp hpos
    exact ⟨ω⟩
  let child := fun n => scalarPrefixValue (ρ n) (d n) (f n)
  let list := fun n j => (univ : Finset (ScalarPrefixAlphabet (ρ n) (d n) (f n))).filter
    (fun z => z.val ∈ Icc (scalarDepthBin (ρ n) (d n) (predict n j) - 16)
      (scalarDepthBin (ρ n) (d n) (predict n j) + 16))
  have hcard (n : ℕ) (j : J n) : (list n j).card ≤ 33 := by
    rw [← card_image_of_injective (list n j) (Subtype.val_injective :
      Function.Injective (Subtype.val : ScalarPrefixAlphabet (ρ n) (d n) (f n) → ℤ))]
    calc
      _ ≤ (Icc (scalarDepthBin (ρ n) (d n) (predict n j) - 16)
          (scalarDepthBin (ρ n) (d n) (predict n j) + 16)).card := card_le_card (by
        intro z hz
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
        exact (mem_filter.mp hv).2)
      _ = 33 := by simp only [Int.card_Icc]; omega
  have hlist (n : ℕ) (ω : Ω n) (hω : 0 < p n ω) (hb : bad n ω = false) :
      child n ω ∈ list n (base n ω) := by
    apply mem_filter.mpr
    exact ⟨mem_univ _, scalarDepthBin_near_prediction (hρ n) (hρ1 n).le (hd n) (hnear n ω hω hb)⟩
  have heq (n : ℕ) : Obs.condEnt (p n) (child n) (base n) =
      Obs.condEnt (p n) (fun ω => scalarDepthBin (ρ n) (d n) (f n ω)) (base n) := by
    apply Obs.condEnt_congr
    · intro ω ω'
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    · intro _ _
      rfl
  let ell := fun n => Real.log (1 / ρ n)
  let mass := fun n => ∑ ω, if bad n ω then p n ω else 0
  have hell (n : ℕ) : 0 < ell n := Real.log_pos ((one_lt_div (hρ n)).mpr (hρ1 n))
  have helllim := Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hρlim
  have hmass (n : ℕ) : 0 ≤ mass n := sum_nonneg (fun ω _ => ite_nonneg (hp n ω) le_rfl)
  have hcapacity (n : ℕ) : Real.log (Fintype.card (ScalarPrefixAlphabet (ρ n) (d n) (f n)) : ℝ) /
      ell n ≤ K + (Real.log 2 + Real.log 3) / ell n := by
    apply (div_le_iff₀ (hell n)).mpr
    have hh := scalarPrefixAlphabet_log_card (hρ n) (hρ1 n).le (hd n) (f n) (hf n)
    have hhK := mul_le_mul_of_nonneg_right (hdK n) (hell n).le
    rw [add_mul, div_mul_cancel₀ _ (hell n).ne']
    linarith only [hh, hhK]
  have hupper (n : ℕ) : Obs.condEnt (p n) (child n) (base n) / ell n ≤
      (Real.log 2 + Real.log 33) / ell n + mass n * (K + (Real.log 2 + Real.log 3) / ell n) := by
    have hh := conditional_entropy_le_list_error (p n) (hp n) (hp1 n)
      (child n) (base n) (bad n) (list n) 33 (by norm_num) (hcard n) (hlist n)
    have hdv := div_le_div_of_nonneg_right hh (hell n).le
    have hmul := mul_le_mul_of_nonneg_left (hcapacity n) (hmass n)
    have halg : (Real.log 2 + Real.log 33 + mass n *
        Real.log (Fintype.card (ScalarPrefixAlphabet (ρ n) (d n) (f n)) : ℝ)) / ell n =
        (Real.log 2 + Real.log 33) / ell n + mass n *
          (Real.log (Fintype.card (ScalarPrefixAlphabet (ρ n) (d n) (f n)) : ℝ) / ell n) := by ring
    norm_num only [Nat.cast_ofNat] at hdv
    change Obs.condEnt (p n) (child n) (base n) / ell n ≤
      (Real.log 2 + Real.log 33 + mass n *
        Real.log (Fintype.card (ScalarPrefixAlphabet (ρ n) (d n) (f n)) : ℝ)) / ell n at hdv
    rw [halg] at hdv
    exact hdv.trans (add_le_add le_rfl hmul)
  have hcost := helllim.const_div_atTop (Real.log 2 + Real.log 33)
  have hcaplim : Tendsto (fun n => K + (Real.log 2 + Real.log 3) / ell n) atTop (𝓝 K) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := K)).add (helllim.const_div_atTop (Real.log 2 + Real.log 3))
  have hlim : Tendsto (fun n => Obs.condEnt (p n) (child n) (base n) / ell n) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n =>
      div_nonneg (Obs.condEnt_nonneg (hp n) _ _) (hell n).le)
      (Eventually.of_forall hupper)
    simpa only [zero_mul, add_zero] using hcost.add (hbad.mul hcaplim)
  exact hlim.congr' (Eventually.of_forall fun n => congrArg (fun x => x / ell n) (heq n))

end Submission.Obl.br3_selected_profile_affine_block_laws
