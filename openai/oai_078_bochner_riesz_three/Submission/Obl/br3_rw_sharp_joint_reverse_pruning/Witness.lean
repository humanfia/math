/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/Witness.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_multiscale_of_expansion.Profiles
import Submission.Obl.br3_weighted_projection_of_ren_wang.Grid

/-!
# The location and commonality of a fibre excess

An excess witness cannot lie at either end of the scale interval.  The
estimates below retain the finite grid constant, rather than discarding it
when passing to logarithms.
-/

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

open Finset
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (card_eq_cells_mul_population cell cells)

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Equal cardinalities and a common occupied-cell population give equal
numbers of occupied cells, without identifying the occupied cell sets. -/
theorem image_card_eq_of_common_population {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {S T : Finset X} {q : X → Y} (hS : S.Nonempty) (hT : T.Nonempty)
    (hcard : S.card = T.card)
    (hSS : ∀ x ∈ S, ∀ y ∈ S,
      (S.filter (fun z => q z = q x)).card = (S.filter (fun z => q z = q y)).card)
    (hTT : ∀ x ∈ T, ∀ y ∈ T,
      (T.filter (fun z => q z = q x)).card = (T.filter (fun z => q z = q y)).card)
    (hST : ∀ x ∈ S, ∀ y ∈ T,
      (S.filter (fun z => q z = q x)).card = (T.filter (fun z => q z = q y)).card) :
    (S.image q).card = (T.image q).card := by
  obtain ⟨x, hx⟩ := hS
  obtain ⟨y, hy⟩ := hT
  have hleft := card_eq_cells_mul_population S q x hx (fun z hz => hSS z hz x hx)
  have hright := card_eq_cells_mul_population T q y hy (fun z hz => hTT z hz y hy)
  have hpos : 0 < (S.filter (fun z => q z = q x)).card :=
    card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
  have hpop := hST x hx y hy
  change S.card = (S.image q).card * (S.filter (fun z => q z = q x)).card at hleft
  change T.card = (T.image q).card * (T.filter (fun z => q z = q y)).card at hright
  rw [← hpop, ← hcard] at hright
  exact Nat.eq_of_mul_eq_mul_right hpos (hleft.symm.trans hright)

/-- The uniformity premise of the frozen statement propagates a fibre's
occupied count to every attached family. -/
theorem fibre_image_card_eq {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {P : Finset X} {T : X → Finset X} {m : ℕ} {q : X → Y}
    (hm : 0 < m) (hcard : ∀ x ∈ P, (T x).card = m)
    (hreg : ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
      ((T x).filter (fun z => q z = q l)).card =
        ((T y).filter (fun z => q z = q l')).card)
    {x y : X} (hx : x ∈ P) (hy : y ∈ P) :
    ((T x).image q).card = ((T y).image q).card := by
  have hnon z (hz : z ∈ P) : (T z).Nonempty :=
    card_pos.mp (by rw [hcard z hz]; exact hm)
  exact image_card_eq_of_common_population (hnon x hx) (hnon y hy)
    ((hcard x hx).trans (hcard y hy).symm)
    (hreg x hx x hx) (hreg y hy y hy) (hreg x hx y hy)

/-- A bounded planar set occupies at most sixteen times the square of the
reciprocal mesh.  This is the accepted arbitrary-mesh grid estimate. -/
theorem blockGrid_image_card_le (N k : ℕ) (S : Finset Plane)
    (hbox : ∀ x ∈ S, |x 0| ≤ 1 ∧ |x 1| ≤ 1) :
    ((S.image (blockGrid N k)).card : ℝ) ≤ 16 * ((2 : ℝ) ^ (N * k)) ^ 2 := by
  have ha : 0 < (2 : ℝ) ^ (N * k) := by positivity
  have ha1 : (1 : ℝ) ≤ 2 ^ (N * k) := one_le_pow₀ (by norm_num)
  have h := Submission.Obl.br3_weighted_projection_of_ren_wang.pointCell_card
    (one_div_pos.mpr ha) ((div_le_iff₀ ha).mpr (by simpa using ha1)) S hbox
  have heq : Submission.Obl.br3_weighted_projection_of_ren_wang.pointCell
      (1 / (2 : ℝ) ^ (N * k)) = blockGrid N k := by
    funext x i
    simp [Submission.Obl.br3_weighted_projection_of_ren_wang.pointCell,
      Submission.Obl.br3_weighted_projection_of_ren_wang.scalarCell, blockGrid,
      one_div, div_inv_eq_mul, mul_comm]
  rw [heq] at h
  convert h using 1; field_simp

/-- An occupied-count excess, together with its two elementary upper bounds,
charges positive logarithmic length on both sides of the witness scale. -/
theorem excess_log_bounds {ρ a s η θ H : ℝ} (hρ : 0 < ρ) (ha : 0 < a)
    (hlo : ρ ^ (-θ) * a ^ s < H)
    (hgrid : H ≤ 16 * a ^ 2) (hcard : H ≤ ρ ^ (-s - η)) :
    θ * Real.log (1 / ρ) - Real.log 16 < (2 - s) * Real.log a ∧
      (θ - η) * Real.log (1 / ρ) < s * (Real.log (1 / ρ) - Real.log a) := by
  have hp : 0 < ρ ^ (-θ) * a ^ s := by positivity
  have hH : 0 < H := hp.trans hlo
  have hl := Real.log_lt_log hp hlo
  have hg := Real.log_le_log hH hgrid
  have hc := Real.log_le_log hH hcard
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hρ,
    Real.log_rpow ha] at hl
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hg
  rw [Real.log_rpow hρ] at hc
  norm_num at hg
  simp only [one_div, Real.log_inv]
  constructor <;> nlinarith

/-- This is the logarithmic interval forced by an actual grid-count witness.
No regularity or incidence conclusion has been assumed in deriving it. -/
theorem fibre_excess_log_bounds (N k : ℕ) {ρ s η θ : ℝ} (hρ : 0 < ρ)
    (S : Finset Plane) (hbox : ∀ x ∈ S, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hcard : (S.card : ℝ) ≤ ρ ^ (-s - η))
    (hexcess : ρ ^ (-θ) * ((2 : ℝ) ^ (N * k)) ^ s <
      ((S.image (blockGrid N k)).card : ℝ)) :
    θ * Real.log (1 / ρ) - Real.log 16 <
        (2 - s) * ((N : ℝ) * k * Real.log 2) ∧
      (θ - η) * Real.log (1 / ρ) <
        s * (Real.log (1 / ρ) - (N : ℝ) * k * Real.log 2) := by
  have hh := excess_log_bounds hρ (by positivity : 0 < (2 : ℝ) ^ (N * k))
    hexcess (blockGrid_image_card_le N k S hbox)
    ((Nat.cast_le.mpr (card_image_le : (S.image (blockGrid N k)).card ≤ S.card)).trans hcard)
  simpa only [Real.log_pow, Nat.cast_mul, mul_assoc] using hh

/-- The first and last macroscopic pieces of the logarithmic scale interval
are nonempty at an excess witness.  The input loss is fixed before `N`.
The explicit logarithmic threshold pays for all sixteen root cells. -/
theorem fibre_excess_interior (N n k : ℕ) {ρ s η θ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hs : 0 < s) (hs1 : s ≤ 1)
    (hθ : 0 < θ) (hη : η ≤ θ / 2)
    (hsmall : Real.log 16 < θ / 2 * Real.log (1 / ρ))
    (hkn : k ≤ n) (hscale : 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4)
    (S : Finset Plane) (hbox : ∀ x ∈ S, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hcard : (S.card : ℝ) ≤ ρ ^ (-s - η))
    (hexcess : ρ ^ (-θ) * ((2 : ℝ) ^ (N * k)) ^ s <
      ((S.image (blockGrid N k)).card : ℝ)) :
    θ / 4 * Real.log (1 / ρ) < (N : ℝ) * k * Real.log 2 ∧
      θ / 4 * Real.log (1 / ρ) < (N : ℝ) * (n - k : ℕ) * Real.log 2 := by
  obtain ⟨hleft, hright⟩ := fibre_excess_log_bounds N k hρ S hbox hcard hexcess
  have hL : 0 < Real.log (1 / ρ) :=
    Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hH : 0 ≤ (N : ℝ) * k * Real.log 2 := by positivity
  have hnlog : Real.log (1 / ρ) ≤ (N : ℝ) * n * Real.log 2 := by
    have hscale' : 1 / (2 : ℝ) ^ (N * n) ≤ ρ := by linarith
    have hh := Real.log_le_log (by positivity : 0 < 1 / (2 : ℝ) ^ (N * n)) hscale'
    rw [one_div, Real.log_inv, Real.log_pow] at hh
    simp only [one_div, Real.log_inv]
    push_cast at hh
    nlinarith
  have htail : (N : ℝ) * (n - k : ℕ) * Real.log 2 =
      (N : ℝ) * n * Real.log 2 - (N : ℝ) * k * Real.log 2 := by
    rw [Nat.cast_sub hkn]
    ring
  have hleft' : θ / 2 * Real.log (1 / ρ) < (2 - s) * ((N : ℝ) * k * Real.log 2) := by
    linarith
  have hleft'' : (2 - s) * ((N : ℝ) * k * Real.log 2) ≤
      2 * ((N : ℝ) * k * Real.log 2) := by nlinarith
  have hright' : θ / 2 * Real.log (1 / ρ) <
      s * (Real.log (1 / ρ) - (N : ℝ) * k * Real.log 2) := by
    nlinarith
  have hdiff : 0 < Real.log (1 / ρ) - (N : ℝ) * k * Real.log 2 := by
    have hmul : 0 < s * (Real.log (1 / ρ) - (N : ℝ) * k * Real.log 2) :=
      (mul_pos (by positivity : 0 < θ / 2) hL).trans hright'
    exact (mul_pos_iff_of_pos_left hs).mp hmul
  have hright'' : s * (Real.log (1 / ρ) - (N : ℝ) * k * Real.log 2) ≤
      Real.log (1 / ρ) - (N : ℝ) * k * Real.log 2 := by nlinarith
  rw [htail]
  constructor <;> nlinarith

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
