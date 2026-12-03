module

public import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ProgressionCyclic
public import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.PhaseEquidistribution
import Mathlib.Order.Interval.Finset.Fin

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/Fourier/ProgressionSpectra.lean`. -/

public section

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open Finset
open scoped BigOperators

namespace ZMod

open _root_.ZMod

theorem le_rankedDftFrequency_of_le_norm_normalizedDft {modulus : ℕ} [NeZero modulus]
    {weight : ZMod modulus → ℂ} (hweight : ∀ entry, ‖weight entry‖ ≤ 1)
    {rank : Fin modulus} {threshold : ℝ} (hthreshold : 0 ≤ threshold)
    (hcoeff : threshold ≤ ‖normalizedDft weight (rankedDftFrequency weight rank)‖) :
    ((rank.val : ℝ) + 1) * threshold ^ 2 ≤ 1 := by
  let order := rankedDftFrequency weight
  have hsubset : (Iic rank).map order.toEmbedding ⊆
      univ.filter (fun frequency ↦ threshold ≤ ‖normalizedDft weight frequency‖) := by
    intro frequency hfrequency
    obtain ⟨prior, hprior, rfl⟩ := mem_map.mp hfrequency
    exact mem_filter.mpr ⟨mem_univ _, hcoeff.trans
      (antitone_norm_normalizedDft_rankedDftFrequency weight (mem_Iic.mp hprior))⟩
  have hcard := card_le_card hsubset
  rw [card_map, Fin.card_Iic] at hcard
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg threshold)).trans
    (card_filter_le_of_norm_normalizedDft_ge hweight hthreshold)

end ZMod

namespace Erdos197

theorem phaseSample_progressionReflection (scale : ℝ) (frequency : PhaseProduct)
    (first middle : ℤ) :
    phaseSample scale frequency (progressionReflection first middle) =
      progressionReflection (phaseSample scale frequency first)
        (phaseSample scale frequency middle) := by
  apply Prod.ext
  · simp only [phaseSample, progressionReflection, Int.cast_sub, Int.cast_add, add_div, sub_div,
      Prod.fst_add, Prod.fst_sub]
  · change (middle + middle - first) • frequency =
      middle • frequency + middle • frequency - first • frequency
    simp only [sub_eq_add_neg, add_zsmul, neg_zsmul]

@[expose]
noncomputable def phaseFourierTest (character : ℕ →₀ ℤ) (drift : ℝ)
    (point : ℝ × PhaseProduct) : ℂ :=
  ((-(phaseCharacter character point.2 +
    ((drift * point.1 : ℝ) : AddCircle (1 : ℝ)))).toCircle : ℂ)

theorem continuous_phaseFourierTest (character : ℕ →₀ ℤ) (drift : ℝ) :
    Continuous (phaseFourierTest character drift) := by
  unfold phaseFourierTest
  exact continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
    ((((continuous_phaseCharacter character).comp continuous_snd).add
      ((AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_fst))).neg))

theorem stdAddChar_eq_phaseFourierTest {modulus : ℕ} [NeZero modulus]
    {scale drift : ℝ} {frequency : PhaseProduct} {character : ℕ →₀ ℤ}
    {mode : ZMod modulus} (hmode : ZMod.toAddCircle mode = phaseCharacter character frequency +
      ((drift / scale : ℝ) : AddCircle (1 : ℝ))) (entry : ℤ) :
    ZMod.stdAddChar (-((entry : ZMod modulus) * mode)) =
      phaseFourierTest character drift (phaseSample scale frequency entry) := by
  have hcast : (entry : ZMod modulus) * mode = entry • mode := by
    rw [← zsmul_eq_mul]
  rw [ZMod.stdAddChar_apply, phaseFourierTest, phaseSample, hcast]
  change (AddCircle.toCircle (ZMod.toAddCircle (-(entry • mode))) : ℂ) = _
  rw [map_neg, map_zsmul, hmode, zsmul_add, phaseCharacter_zsmul, ← AddCircle.coe_zsmul,
    zsmul_eq_mul]
  rw [show (entry : ℝ) * (drift / scale) = drift * ((entry : ℝ) / scale) by ring]

end Erdos197

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
