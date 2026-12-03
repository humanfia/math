/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/RootAdapters.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0448, commit 46fd597623c5.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/RootAdapters.lean.
The source includes the work of x0291 and the attributed x0237 standardization adapters.
Relocated to o134 by x0483; the imports and namespace now belong to this obligation.
-/

import Submission.Lib.BR3RootSupremum
import Submission.Obl.br3_fixed_shape_cap_standardization.Localization

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport Submission.Lib.BR3RateModel
open Submission.Lib.BR3CapRoot Submission.Lib.BR3RootSupremum
open Submission.Obl.br3_fixed_shape_cap_standardization

/-- Supply the physical pullback interface from the accepted scalar rescaling API. -/
theorem scalarRectanglePullback : ScalarRectanglePullback := by
  intro s B A v o z R hs h
  apply (rectangle_rescale_iff hs o v (o + s • z) R B A).mp
  rwa [rescale_center hs.ne']

/-- A normalized particle law has a finite root upper bound even when some
zero-mass coordinates lie outside the bounded physical domain. -/
theorem rootBound_twice_horizon {n : ℕ} {ρ γ L : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (μ : Fin n → ℝ) (V A : Fin n → ℂ)
    (hμ : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1) :
    RootBound ρ γ L μ V A (2 * L) := by
  apply rootBound_of_capMassBound hρ hρ1 μ V A hμ1
  intro B F R Z W hB hBF hFL hR
  have hw : (1 + γ) * B + (1 - γ) * F ≤ 2 * L := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + γ) (sub_nonneg.mpr hBF)]
  have hmass : (∑ i ∈ univ.filter (fun i =>
      |((V i - Z) * R).re| ≤ ρ ^ B ∧ |((V i - Z) * R).im| ≤ ρ ^ F ∧
      |((A i - W) * R).re| ≤ ρ ^ B ∧ |((A i - W) * R).im| ≤ ρ ^ F), μ i) ≤ 1 := by
    rw [← hμ1]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hμ i)
  exact hmass.trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1.le (by linarith))

/-- Coordinates at zero particle mass do not affect a compatible root test. -/
def rootObservation_recoordinate {n : ℕ} {ρ γ L : ℝ} {μ : Fin n → ℝ}
    {V A V' A' : Fin n → ℂ} (O : RootObservation ρ γ L μ V A)
    (hV : ∀ i, 0 < μ i → V' i = V i) (hA : ∀ i, 0 < μ i → A' i = A i) :
    RootObservation ρ γ L μ V' A' where
  k := O.k
  q := O.q
  b := O.b
  a := O.a
  r := O.r
  z := O.z
  w := O.w
  nonneg := O.nonneg
  row := O.row
  shape := O.shape
  compat := by
    intro i j hij
    have hi : 0 < μ i := hij.trans_le
      ((single_le_sum (fun k _ => O.nonneg i k) (mem_univ j)).trans_eq (O.row i))
    rw [hV i hi, hA i hi]
    exact O.compat i j hij

/-- A stochastic root upper bound transfers through zero-mass coordinate edits. -/
theorem rootBound_of_coordinate_agreement {n : ℕ} {ρ γ L h : ℝ}
    {μ : Fin n → ℝ} {V A V' A' : Fin n → ℂ}
    (hV : ∀ i, 0 < μ i → V' i = V i) (hA : ∀ i, 0 < μ i → A' i = A i)
    (Hroot : RootBound ρ γ L μ V A h) : RootBound ρ γ L μ V' A' h := by
  intro k q b a r z w hq hrow hshape hcompat
  let O : RootObservation ρ γ L μ V' A' :=
    ⟨k, q, b, a, r, z, w, hq, hrow, hshape, hcompat⟩
  exact (rootObservation_recoordinate O
    (fun i hi => (hV i hi).symm) (fun i hi => (hA i hi).symm)).score_le Hroot

/-- The same statement holds for the exact finite root supremum. -/
theorem rootSupremum_of_coordinate_agreement {n : ℕ} {ρ γ L h : ℝ}
    {μ : Fin n → ℝ} {V A V' A' : Fin n → ℂ}
    (hμ : ∀ i, 0 ≤ μ i) (hL : 0 ≤ L)
    (hV : ∀ i, 0 < μ i → V' i = V i) (hA : ∀ i, 0 < μ i → A' i = A i)
    (Hroot : RootBound ρ γ L μ V A h) :
    rootSupremum ρ γ L μ V' A' = rootSupremum ρ γ L μ V A := by
  have Hnew := rootBound_of_coordinate_agreement hV hA Hroot
  apply le_antisymm
  · exact rootSupremum_le hμ hL
      (rootBound_of_coordinate_agreement hV hA (rootBound_rootSupremum Hroot))
  · exact rootSupremum_le hμ hL
      (rootBound_of_coordinate_agreement
        (fun i hi => (hV i hi).symm) (fun i hi => (hA i hi).symm)
        (rootBound_rootSupremum Hnew))

end Submission.Obl.br3_selected_profile_affine_block_laws
