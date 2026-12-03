/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedObservationRecoveryLimit.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MatchedObservationRecoveryLimit.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedObservationRecoveryLimit.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedObservationRecovery
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedGridAlphabetCapacity

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory Filter Topology
open Submission.Lib.BR3Transport
open Submission.Lib.BR3PacketFinite.Information
  (tableMeasure tableMeasure_probability conditional conditional_nonneg)

variable {Ω G : ℕ → Type*} [∀ l, Fintype (Ω l)] [∀ l, Nonempty (Ω l)]
  [∀ l, Fintype (G l)]
  [∀ l, MeasurableSpace (Ω l)] [∀ l, MeasurableSingletonClass (Ω l)]
  [∀ l, MeasurableSpace (G l)] [∀ l, MeasurableSingletonClass (G l)] {n : ℕ → ℕ}

/-- Actual aperture geometry recovers the canonical physical observation
with vanishing normalized entropy. Both the sample spaces and the grid
alphabets may grow. Every exceptional event is measured on the original
probability law. -/
theorem matchedGridObservation_recovery_tendsto_zero
    {ρ i v b a d D : ℕ → ℝ} {m I U : ℝ}
    (hρ : ∀ l, 0 < ρ l) (hρ1 : ∀ l, ρ l < 1)
    (hlim : Tendsto ρ atTop (𝓝 0)) (hell : ∀ l, 1 ≤ Real.log (1 / ρ l))
    (hm : 0 ≤ m) (hi : ∀ l, 0 ≤ i l) (hv : ∀ l, 0 ≤ v l)
    (hiI : ∀ l, i l ≤ I) (hvU : ∀ l, v l ≤ U)
    (hd : ∀ l, 0 ≤ d l) (hda : ∀ l, b l + d l ≤ a l)
    (hD : ∀ l, 0 ≤ D l) (hDlim : Tendsto D atTop (𝓝 0))
    (htangent : ∀ l, i l - b l ≤ D l)
    (hnarrow : ∀ l, i l + m * v l - (b l + d l) ≤ D l)
    (p : ∀ l, Ω l → ℝ) (particle : ∀ l, Ω l → Fin (n l)) (old : ∀ l, Ω l → G l)
    (V A : ∀ l, Fin (n l) → ℂ) (time normal : ∀ l, Ω l → ℝ)
    (c : ∀ l, G l → ℝ) (r z w : ∀ l, G l → ℂ)
    (hp : ∀ l ω, 0 ≤ p l ω) (hp1 : ∀ l, ∑ ω, p l ω = 1)
    (hnorm : ∀ l j, ‖V l j‖ ≤ 2 ∧ ‖A l j‖ ≤ 2)
    (htime : ∀ l ω, |time l ω| ≤ 1) (hnormal : ∀ l ω, |normal l ω| ≤ 1)
    (hr : ∀ l g, ‖r l g‖ = 1)
    (hclock : ∀ l ω, 0 < p l ω → c l (old l ω) = scalarDepthRepresentative (ρ l) (v l) (time l ω))
    (hcompat : ∀ l ω, 0 < p l ω →
      InRectangle (V l (particle l ω)) (z l (old l ω)) (r l (old l ω)) ((ρ l) ^ b l) ((ρ l) ^ a l) ∧
      InRectangle (A l (particle l ω) + c l (old l ω) • V l (particle l ω))
        (w l (old l ω)) (r l (old l ω)) ((ρ l) ^ (b l + v l)) ((ρ l) ^ (a l + v l)))
    (good : ∀ l, Ω l → Prop) [∀ l, DecidablePred (good l)]
    (hangle : ∀ l ω, 0 < p l ω → good l ω →
      |(r l (old l ω) * star (slopeFrame (scalarDepthRepresentative (ρ l) (m * v l) (normal l ω)))).im| ≤
        48 * (ρ l) ^ d l)
    (hbad : Tendsto (fun l => ∑ ω, if good l ω then 0 else p l ω) atTop (𝓝 0))
    (hprefix : Tendsto (fun l => conditional (tableMeasure (p l))
      (finiteGridTag (matchedLabelGrid (ρ l) m (v l) (time l) (normal l))) (old l) /
        Real.log (1 / ρ l)) atTop (𝓝 0)) :
    Tendsto (fun l => conditional (tableMeasure (p l))
      (matchedGridObservation (ρ l) m (i l) (v l) (time l) (normal l) (particle l) (V l) (A l)) (old l) /
        Real.log (1 / ρ l)) atTop (𝓝 0) := by
  let C := 6 * (I + (1 + m) * U) + 6 * Real.log 2 + 4 * Real.log 17 + 2 * Real.log 3
  let bad (l : ℕ) := ∑ ω, if good l ω then 0 else p l ω
  have he (l : ℕ) : 0 < Real.log (1 / ρ l) := by linarith only [hell l]
  have hbadnn (l : ℕ) : 0 ≤ bad l := sum_nonneg (fun ω _ => ite_nonneg le_rfl (hp l ω))
  have hcap (l : ℕ) :
      Real.log (Fintype.card (MatchedGridAlphabet (ρ l) m (i l) (v l) (time l) (normal l)
        (particle l) (V l) (A l))) / Real.log (1 / ρ l) ≤ C := by
    have h := matchedGridAlphabet_normalized_card_bound (hρ l) (hρ1 l) hm (hi l) (hv l)
      (hell l) (time l) (normal l) (particle l) (V l) (A l) (hnorm l) (htime l) (hnormal l)
    have hvv := mul_le_mul_of_nonneg_left (hvU l) (by linarith only [hm] : 0 ≤ 1 + m)
    dsimp only [C]
    linarith only [h, hiI l, hvv]
  have hupper (l : ℕ) :
      conditional (tableMeasure (p l))
          (matchedGridObservation (ρ l) m (i l) (v l) (time l) (normal l) (particle l) (V l) (A l)) (old l) /
        Real.log (1 / ρ l) ≤
      conditional (tableMeasure (p l))
          (finiteGridTag (matchedLabelGrid (ρ l) m (v l) (time l) (normal l))) (old l) / Real.log (1 / ρ l) +
        4 * D l + (Real.log 2 + 4 * Real.log 1029) / Real.log (1 / ρ l) + bad l * C := by
    have hrec := matchedGridObservation_recovery_entropy (hρ l) (hρ1 l) hm (hi l) (hv l)
      (hd l) (hda l) (htangent l) (hnarrow l) (p l) (particle l) (old l) (V l) (A l)
      (time l) (normal l) (c l) (r l) (z l) (w l) (hp l) (hp1 l) (hnormal l) (hr l)
      (hclock l) (hcompat l) (good l) (hangle l)
    have hgrid := gridRecoveryRadius_log_bound (hρ l) (hρ1 l) (by norm_num : (0 : ℝ) ≤ 256) (hD l) 4
    norm_num only [Nat.cast_ofNat, show (4 : ℝ) * 256 + 5 = 1029 by norm_num] at hgrid
    have hgrid' : Real.log (((2 * gridRecoveryRadius (ρ l) 256 (D l) + 1) ^ 4 : ℕ) : ℝ) /
        Real.log (1 / ρ l) ≤ 4 * D l + 4 * Real.log 1029 / Real.log (1 / ρ l) := by
      apply (div_le_iff₀ (he l)).mpr
      have heq : (4 * D l + 4 * Real.log 1029 / Real.log (1 / ρ l)) * Real.log (1 / ρ l) =
          4 * (D l * Real.log (1 / ρ l) + Real.log 1029) := by
        rw [add_mul, div_mul_cancel₀ _ (he l).ne']
        ring
      rw [heq]
      exact hgrid
    have hprod := mul_le_mul_of_nonneg_left (hcap l) (hbadnn l)
    have hdiv := div_le_div_of_nonneg_right hrec (he l).le
    have halgebra :
        (conditional (tableMeasure (p l))
            (finiteGridTag (matchedLabelGrid (ρ l) m (v l) (time l) (normal l))) (old l) +
          Real.log 2 + Real.log (((2 * gridRecoveryRadius (ρ l) 256 (D l) + 1) ^ 4 : ℕ) : ℝ) +
          bad l * Real.log (Fintype.card (MatchedGridAlphabet (ρ l) m (i l) (v l) (time l) (normal l)
            (particle l) (V l) (A l)))) / Real.log (1 / ρ l) =
        conditional (tableMeasure (p l))
            (finiteGridTag (matchedLabelGrid (ρ l) m (v l) (time l) (normal l))) (old l) / Real.log (1 / ρ l) +
          Real.log 2 / Real.log (1 / ρ l) +
          Real.log (((2 * gridRecoveryRadius (ρ l) 256 (D l) + 1) ^ 4 : ℕ) : ℝ) / Real.log (1 / ρ l) +
          bad l * (Real.log (Fintype.card (MatchedGridAlphabet (ρ l) m (i l) (v l) (time l) (normal l)
            (particle l) (V l) (A l))) / Real.log (1 / ρ l)) := by ring
    change _ ≤ _ at hdiv
    rw [halgebra] at hdiv
    rw [add_div]
    linarith only [hdiv, hgrid', hprod]
  have herror : Tendsto (fun l => (Real.log 2 + 4 * Real.log 1029) / Real.log (1 / ρ l)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hlim)
  have hupperlim := ((hprefix.add (hDlim.const_mul 4)).add herror).add (hbad.mul_const C)
  simp only [add_zero, zero_mul, mul_zero] at hupperlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupperlim
  · intro l
    haveI := tableMeasure_probability (p l) (hp l) (hp1 l)
    exact div_nonneg (conditional_nonneg (tableMeasure (p l)) Measurable.of_discrete Measurable.of_discrete) (he l).le
  · exact hupper

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
