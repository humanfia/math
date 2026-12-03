/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ApertureMinimality.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0448, commit 46fd597623c5.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ApertureMinimality.lean.
The source includes the work of x0291 and the attributed x0237 standardization adapters.
Relocated to o134 by x0483; the imports and namespace now belong to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ApertureBound

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Filter Topology
open Submission.Lib.BR3RateModel

/-- A saturated family of actual aperture tests cannot have limiting
aspect smaller than `m` times its duration. The common depth and the
normal depth may vary with precision. -/
theorem saturated_aperture_aspect_ge {γ β m t L b a : ℝ} (ht : 0 < t)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m →
      ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E)
    (e B A : ℕ → ℝ) (he : ∀ n, 0 < e n)
    (helim : Tendsto e atTop (𝓝 0))
    (hB : Tendsto B atTop (𝓝 b)) (hA : Tendsto A atTop (𝓝 a))
    (hshape : ∀ n, 0 ≤ B n ∧ B n ≤ A n ∧ A n + t ≤ L)
    (F : ∀ n, ApertureTable γ (e n) t L (B n) (A n))
    (hsat : Tendsto (fun n => (F n).score - (F n).level)
      atTop (𝓝 (β * t))) : m * t ≤ a - b := by
  have hba : b ≤ a := le_of_tendsto_of_tendsto hB hA
    (Eventually.of_forall fun n => (hshape n).2.1)
  have htL : t ≤ L := by
    have h := hshape 0
    linarith
  by_contra! hsmall
  have hratio : (a - b) / t < m := (div_lt_iff₀ ht).mpr hsmall
  let E : ℝ := ((a - b) / t + m) / 2
  have hratioE : (a - b) / t < E := by dsimp [E]; linarith
  have hE : 0 ≤ E := (div_nonneg (sub_nonneg.mpr hba) ht.le).trans hratioE.le
  have hEm : E < m := by dsimp [E]; linarith
  obtain ⟨δ, hδ, Hδ⟩ := Hbelow E hE hEm
  let κ : ℝ := δ * t / 2
  have hκ : 0 < κ := div_pos (mul_pos hδ ht) (by norm_num)
  obtain ⟨e₀, he₀, H₀⟩ := aperture_bound_on_aspect
    (K := L) (τ := t) hκ ht htL Hδ
  have hsmallE : ∀ᶠ n in atTop, (A n - B n) / t ≤ E := by
    have hlim : Tendsto (fun n => (A n - B n) / t) atTop (𝓝 ((a - b) / t)) :=
      (hA.sub hB).div_const t
    exact (hlim.eventually (gt_mem_nhds hratioE)).mono fun _ h => h.le
  have he₀small : ∀ᶠ n in atTop, e n < min e₀ 1 :=
    helim.eventually (gt_mem_nhds (lt_min he₀ zero_lt_one))
  have hbound : ∀ᶠ n in atTop,
      (F n).score - (F n).level ≤ (β - δ) * t + κ := by
    filter_upwards [hsmallE, he₀small] with n hn hen
    have hh := H₀ (e n) (he n) hen t L (B n) (A n) le_rfl htL le_rfl
      (hshape n).1 (hshape n).2.1 (hshape n).2.2 hn (F n)
    linarith only [hh]
  have hh := le_of_tendsto hsat hbound
  dsimp [κ] at hh
  nlinarith [mul_pos hδ ht]

end Submission.Obl.br3_selected_profile_affine_block_laws
