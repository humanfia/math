import Submission.Obl.br3_bourgain_subset_projection.Glue
import Submission.Obl.br3_bourgain_subset_projection.SumProduct05
import Submission.Lib.BR3ScalarExpansion

/-!
Nonconcentration inherited from a small rectangular projection. The coordinate
set need not initially satisfy a Frostman condition.
-/

namespace Submission.Obl.br3_abc_own_frostman

open Submission.Obl.br3_bourgain_subset_projection
open Submission.Obl.br3_bourgain_subset_projection.SP
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

/-- Contracting a coordinate set changes its normalized Frostman constant by
the expected power of the contraction. -/
theorem frostman_scalar_image {δ K b t : ℝ} {B : Finset ℝ}
    (hδ : 0 < δ) (ht : 0 < t) (ht1 : t ≤ 1)
    (hB : RealFiniteFrostman δ K b B) :
    RealFiniteFrostman δ (K * t ^ (-b)) b (realScalarImage t B) := by
  classical
  intro z r hδr
  have hr : 0 < r := hδ.trans_le hδr
  have hinj : Function.Injective (fun y : ℝ => t * y) := mul_right_injective₀ ht.ne'
  have hδrt : δ ≤ r / t := hδr.trans ((le_div_iff₀ ht).mpr (by nlinarith))
  have hfilter : B.filter (fun y => dist (t * y) z ≤ r) =
      B.filter (fun y => dist y (z / t) ≤ r / t) := by
    apply Finset.filter_congr
    intro y hy
    have hid : dist (t * y) z = t * dist y (z / t) := by
      rw [Real.dist_eq, Real.dist_eq]
      calc
        |t * y - z| = |t * (y - z / t)| := by congr 1; field_simp
        _ = t * |y - z / t| := by rw [abs_mul, abs_of_pos ht]
    rw [hid, le_div_iff₀ ht]
    exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  dsimp only [realScalarImage]
  rw [Finset.filter_image, Finset.card_image_of_injective _ hinj,
    Finset.card_image_of_injective _ hinj, hfilter]
  have h := hB (z / t) (r / t) hδrt
  convert h using 1
  rw [Real.div_rpow hr.le ht.le, Real.rpow_neg ht.le]
  ring

/-- A small projection at a nonzero slope transfers the second coordinate's
Frostman bound to the first coordinate, without a cardinality ratio loss. -/
theorem frostman_of_small_projection {δ K L b t : ℝ} {A B : Finset ℝ}
    (hδ : 0 < δ) (hK : 0 < K) (hL : 0 ≤ L) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (ht : 0 < t) (ht1 : t ≤ 1) (hBne : B.Nonempty)
    (hBF : RealFiniteFrostman δ K b B)
    (hAsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ dist x y)
    (hsmall : RealCoverBound (2 * δ) (A + realScalarImage t B) (L * A.card)) :
    RealFiniteFrostman δ (144 * (K * t ^ (-b)) * L) b A := by
  exact frostman_of_small_sum A (realScalarImage t B) hδ (by positivity) hb hb1 hL
    (hBne.image _) (frostman_scalar_image hδ ht ht1 hBF) hAsep hsmall

/-- The interval hypotheses of the obligation give the all-radius Frostman
form used by the covering lemmas. -/
theorem frostman_of_interval_bound {δ h b : ℝ} (B : Finset ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hh : 0 ≤ h) (hb : 0 ≤ b)
    (hB : ∀ z r : ℝ, δ ≤ r → r ≤ 1 →
      ((B.filter (fun y => |y - z| ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ b * B.card) :
    RealFiniteFrostman δ (δ ^ (-h)) b B :=
  all_radius_bound hδ hδ1 hh hb B hB

end Submission.Obl.br3_abc_own_frostman
