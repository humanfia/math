-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/TransportedLocalizers.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/TransportedLocalizers.lean.
Earlier source attributions are preserved below; the packet model is imported
from accepted o110 through aliases, without copying its structures.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GroupedAnchors
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.LocalizerColors

/-! The full union remains naturally separated after moving every occupied
time box to its own reference anchor. The palette is uniform over all time
boxes, localizers, packets, and later restrictions of those populations. -/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

theorem color_transported_localizer_union {n l Jloc Jatom : ℕ}
    (loc : Fin n → Fin l) (time : Fin l → ℤ) (d : ℤ → ℝ)
    (lcol : Fin l → Fin Jloc) (acol : Fin n → Fin Jatom)
    (V X : Fin n → E2) (VC XC : Fin l → E2)
    {ρ σ sv sx D : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hsv : 0 < sv) (hsx : 0 < sx)
    (hρsv : ρ ≤ sv) (hσsx : σ ≤ sx) (hD : 0 ≤ D)
    (hd : ∀ τ, (∃ j, time j = τ) → |d τ| * ρ ≤ σ ∧ |d τ| * sv ≤ sx)
    (hlsep : ∀ j j', j ≠ j' → time j = time j' → lcol j = lcol j' →
      sv ≤ ‖VC j - VC j'‖ ∨ sx ≤ ‖XC j - XC j'‖)
    (hasep : ∀ i i', i ≠ i' → loc i = loc i' → acol i = acol i' →
      ρ ≤ ‖V i - V i'‖ ∨ σ ≤ ‖X i - X i'‖)
    (hcenters : ∀ i, ‖V i - VC (loc i)‖ ≤ D * sv ∧ ‖X i - XC (loc i)‖ ≤ D * sx) :
    ∃ f : Fin n → Fin
      (⌈(((Jloc * 104976 + 1 : ℕ) : ℝ) * (8 * (2 * D + 1) + 2) ^ 4) *
        (((Jatom * 104976 + 1 : ℕ) : ℝ) * 10000)⌉₊ + 1),
      ∀ i j, i ≠ j → time (loc i) = time (loc j) → f i = f j →
        ρ ≤ ‖V i - V j‖ ∨
          σ ≤ ‖(X i + d (time (loc i)) • V i) - (X j + d (time (loc j)) • V j)‖ := by
  obtain ⟨lcol', hlcol'⟩ := recolor_grouped_anchor time d lcol VC XC hsv hsx
    (fun τ hτ => (hd τ hτ).2) hlsep
  obtain ⟨acol', hacol'⟩ := recolor_grouped_anchor loc (fun j => d (time j)) acol V X hρ hσ
    (fun j _ => (hd (time j) ⟨j, rfl⟩).1) hasep
  have hcenters' (i : Fin n) :
      ‖V i - VC (loc i)‖ ≤ (2 * D) * sv ∧
      ‖(X i + d (time (loc i)) • V i) -
        (XC (loc i) + d (time (loc i)) • VC (loc i))‖ ≤ (2 * D) * sx := by
    have hc := hcenters i
    have hshift := (hd (time (loc i)) ⟨loc i, rfl⟩).2
    have hproduct : |d (time (loc i))| * ‖V i - VC (loc i)‖ ≤ D * sx := by
      calc
        _ ≤ |d (time (loc i))| * (D * sv) :=
          mul_le_mul_of_nonneg_left hc.1 (abs_nonneg _)
        _ = D * (|d (time (loc i))| * sv) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hshift hD
    constructor
    · nlinarith [mul_nonneg hD hsv.le]
    · have heq : (X i + d (time (loc i)) • V i) -
          (XC (loc i) + d (time (loc i)) • VC (loc i)) =
          (X i - XC (loc i)) + d (time (loc i)) • (V i - VC (loc i)) := by module
      rw [heq]
      have hn := norm_add_le (X i - XC (loc i))
        (d (time (loc i)) • (V i - VC (loc i)))
      rw [norm_smul, Real.norm_eq_abs] at hn
      nlinarith
  exact color_localizer_union loc time lcol' acol' V
    (fun i => X i + d (time (loc i)) • V i) VC (fun j => XC j + d (time j) • VC j)
    hρ hσ hsv hsx hρsv hσsx (by positivity : 0 ≤ 2 * D) hlcol' hacol' hcenters'

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
