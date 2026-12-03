/-
Adapted from: here:o044
Source: Submission/Obl/br3_endpoint_packet_moment_of_positive_transport/IntersectionEntropy.lean
o044 branch x0225, revision 8e910c9. Earlier attributions are retained below.
-/

/-
Adapted from LOT tree here, obligation o033, session x0111, revision 938a8994b5f9f2d38d6f7a00d92314f439d3bd76.
Source: Submission/Obl/br3_restricted_of_positive_transport/Intersections.lean.
This same-tree helper is not yet in an accepted importable module.
-/

import Submission.Lib.BR3PacketFinite.Prediction
import Submission.Lib.BR3Transport

/-!
Transverse aperture intersections and their finite coarse-cell entropy cost.
The rectangle intersection itself is imported from the accepted transport API.
-/

open MeasureTheory ProbabilityTheory
open Submission.Lib.BR3PacketFinite

namespace Submission.Lib.BR3PacketCut

/-- A transverse intersection has isotropic diameter at its intersection
depth, with a fixed constant independent of its tangent width. -/
theorem rectangle_intersection_norm_le
    {u v z₁ z₂ r₁ r₂ : ℂ} {e b eccentricity d : ℝ}
    (he : 0 < e) (he1 : e ≤ 1) (hd : 0 ≤ d)
    (hr₁ : ‖r₁‖ = 1) (hr₂ : ‖r₂‖ = 1)
    (hangle : e ^ d ≤ |(r₂ / r₁).im|)
    (hu₁ : Submission.Lib.BR3Transport.InRectangle u z₁ r₁ (e ^ b) (e ^ (b + eccentricity)))
    (hv₁ : Submission.Lib.BR3Transport.InRectangle v z₁ r₁ (e ^ b) (e ^ (b + eccentricity)))
    (hu₂ : Submission.Lib.BR3Transport.InRectangle u z₂ r₂ (e ^ b) (e ^ (b + eccentricity)))
    (hv₂ : Submission.Lib.BR3Transport.InRectangle v z₂ r₂ (e ^ b) (e ^ (b + eccentricity))) :
    ‖u - v‖ ≤ 6 * e ^ (b + eccentricity - d) := by
  have hrect := Submission.Lib.BR3Transport.rectangle_intersection_depths
    he hr₁ hr₂ hangle hu₁ hv₁ hu₂ hv₂
  have hscale : e ^ (b + eccentricity) ≤ e ^ (b + eccentricity - d) :=
    Real.rpow_le_rpow_of_exponent_ge he he1 (by linarith)
  calc
    _ = ‖(u - v) * r₁‖ := by rw [norm_mul, hr₁, mul_one]
    _ ≤ |((u - v) * r₁).re| + |((u - v) * r₁).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 4 * e ^ (b + eccentricity - d) + 2 * e ^ (b + eccentricity) :=
      add_le_add hrect.1 hrect.2
    _ ≤ _ := by linarith

namespace Information

open Submission.Lib.BR3PacketFinite.Information

variable {Ω S T ι : Type*}
  [Fintype Ω] [Fintype S] [Fintype T] [Fintype ι]
  [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass S]
  [MeasurableSingletonClass T] [Nonempty S]

open scoped Classical

/-- A vector predictor only has to distinguish labels after their already
known part is fixed. This covers queries containing time and coarse cells. -/
theorem conditional_vector_entropy_of_known_label {A : Type*}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → S) (Y : Ω → T) (index : S → ι → ℤ)
    (known : S → A) (recover : T → A)
    (hinj : Function.Injective (fun s => (known s, index s)))
    (hknown : ∀ᵐ ω ∂μ, known (X ω) = recover (Y ω))
    (predict : T → ι → ℤ) (N : ℕ)
    (herror : ∀ᵐ ω ∂μ, ∀ j, |index (X ω) j - predict (Y ω) j| ≤ (N : ℤ)) :
    conditional μ X Y ≤ (Fintype.card ι : ℝ) * Real.log (2 * N + 1 : ℕ) := by
  let list (y : T) := Finset.univ.filter
    (fun x : S => known x = recover y ∧ ∀ j, |index x j - predict y j| ≤ (N : ℤ))
  have hcard (y : T) : (list y).card ≤ (2 * N + 1) ^ Fintype.card ι := by
    have hi : Set.InjOn index (list y) := by
      intro a ha b hb hab
      exact hinj (Prod.ext (((Finset.mem_filter.mp ha).2.1).trans
        ((Finset.mem_filter.mp hb).2.1).symm) hab)
    calc
      (list y).card = ((list y).image index).card :=
        (Finset.card_image_iff.mpr hi).symm
      _ ≤ (Fintype.piFinset (fun j : ι =>
          Finset.Icc (predict y j - N) (predict y j + N))).card := by
        apply Finset.card_le_card
        intro f hf
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hf
        apply Fintype.mem_piFinset.mpr
        intro j
        have hb := abs_le.mp ((Finset.mem_filter.mp hx).2.2 j)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      _ = _ := by
        rw [Fintype.card_piFinset]
        have heq (j : ι) : (Finset.Icc (predict y j - N) (predict y j + N)).card =
            2 * N + 1 := by rw [Int.card_Icc]; omega
        simp only [heq, Finset.prod_const, Finset.card_univ]
  have h := conditional_le_log_of_ae_lists μ X Y list
    (pow_pos (by omega : 0 < 2 * N + 1) _) ?_ hcard
  · simpa only [Nat.cast_pow, Real.log_pow] using h
  · filter_upwards [hknown, herror] with ω hk hω
    simpa only [list, Finset.mem_filter, Finset.mem_univ, true_and] using And.intro hk hω

/-- A coordinatewise integer predictor costs one `log (2N+1)` per coordinate.
In the normal-intersection application there are four coordinates. -/
theorem conditional_le_log_of_vector_prediction (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → S) (Y : Ω → T) (index : S → ι → ℤ) (hinj : Function.Injective index)
    (predict : T → ι → ℤ) (N : ℕ)
    (herror : ∀ᵐ ω ∂μ, ∀ j, |index (X ω) j - predict (Y ω) j| ≤ (N : ℤ)) :
    conditional μ X Y ≤ (Fintype.card ι : ℝ) * Real.log (2 * N + 1 : ℕ) :=
  conditional_vector_entropy_of_known_label μ X Y index (fun _ => ()) (fun _ => ())
    (fun _ _ h => hinj (Prod.mk.inj h).2) (Filter.Eventually.of_forall (fun _ => rfl))
      predict N herror

/-- The rounded number of bins in an `e^(-d)`-sized coordinate interval has
the required depth `d`, with an explicit fixed logarithmic error. -/
theorem rounded_grid_log_bound {e d C : ℝ}
    (he : 0 < e) (he1 : e ≤ 1) (hd : 0 ≤ d) (hC : 0 ≤ C) :
    Real.log (2 * (Nat.ceil (C * e ^ (-d)) + 1) + 1 : ℕ) ≤
      d * Real.log (1 / e) + Real.log (2 * C + 5) := by
  have hscale : 1 ≤ e ^ (-d) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge he he1 (show -d ≤ 0 by linarith)
  have hceil : (Nat.ceil (C * e ^ (-d)) : ℝ) < C * e ^ (-d) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hC (Real.rpow_pos_of_pos he _).le)
  have hcount : ((2 * (Nat.ceil (C * e ^ (-d)) + 1) + 1 : ℕ) : ℝ) ≤
      (2 * C + 5) * e ^ (-d) := by
    push_cast
    nlinarith
  have hlog := Real.log_le_log (by positivity :
    (0 : ℝ) < (2 * (Nat.ceil (C * e ^ (-d)) + 1) + 1 : ℕ)) hcount
  rw [Real.log_mul (by positivity : 2 * C + 5 ≠ 0)
    (Real.rpow_pos_of_pos he _).ne', Real.log_rpow he] at hlog
  rw [one_div, Real.log_inv]
  linarith

/-- A coarse label is encoded by isotropic grid coordinates. Geometric
diameter `C*e^(a-d)` in each coordinate costs `d` per coordinate at mesh `e^a`,
plus the explicit fixed logarithmic error. -/
theorem conditional_grid_entropy_of_known_label {A : Type*}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → S) (Y : Ω → T) (index : S → ι → ℤ)
    (known : S → A) (recover : T → A)
    (hinj : Function.Injective (fun s => (known s, index s)))
    (hknown : ∀ᵐ ω ∂μ, known (X ω) = recover (Y ω))
    (coordinate : Ω → ι → ℝ) (reference : T → ι → ℝ)
    {e a d C : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hd : 0 ≤ d) (hC : 0 ≤ C)
    (hindex : ∀ ω j, index (X ω) j = ⌊coordinate ω j / e ^ a⌋)
    (hgeometry : ∀ᵐ ω ∂μ, ∀ j,
      |coordinate ω j - reference (Y ω) j| ≤ C * e ^ (a - d)) :
    conditional μ X Y ≤ (Fintype.card ι : ℝ) *
      (d * Real.log (1 / e) + Real.log (2 * C + 5)) := by
  let N := Nat.ceil (C * e ^ (-d))
  have hround : C * e ^ (-d) ≤ (N : ℝ) := Nat.le_ceil _
  have hpow : e ^ (a - d) = e ^ (-d) * e ^ a := by
    rw [← Real.rpow_add he]
    congr 1
    ring
  have herror : ∀ᵐ ω ∂μ, ∀ j, |index (X ω) j -
      ⌊reference (Y ω) j / e ^ a⌋| ≤ ((N + 1 : ℕ) : ℤ) := by
    filter_upwards [hgeometry] with ω hω
    intro j
    rw [hindex]
    have hb : |coordinate ω j - reference (Y ω) j| ≤ (N : ℝ) * e ^ a := by
      calc
        _ ≤ C * e ^ (a - d) := hω j
        _ = (C * e ^ (-d)) * e ^ a := by rw [hpow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hround (Real.rpow_pos_of_pos he a).le
    simpa only [Nat.cast_add, Nat.cast_one] using
      scaled_floor_prediction_error (Real.rpow_pos_of_pos he a) hb
  have h := conditional_vector_entropy_of_known_label μ X Y index known recover hinj hknown
    (fun y j => ⌊reference y j / e ^ a⌋) (N + 1) herror
  exact h.trans (mul_le_mul_of_nonneg_left
    (rounded_grid_log_bound he he1 hd hC) (Nat.cast_nonneg _))

/-- The geometric grid cost when the coordinates encode the whole label. -/
theorem conditional_grid_entropy_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → S) (Y : Ω → T) (index : S → ι → ℤ) (hinj : Function.Injective index)
    (coordinate : Ω → ι → ℝ) (reference : T → ι → ℝ)
    {e a d C : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hd : 0 ≤ d) (hC : 0 ≤ C)
    (hindex : ∀ ω j, index (X ω) j = ⌊coordinate ω j / e ^ a⌋)
    (hgeometry : ∀ᵐ ω ∂μ, ∀ j,
      |coordinate ω j - reference (Y ω) j| ≤ C * e ^ (a - d)) :
    conditional μ X Y ≤ (Fintype.card ι : ℝ) *
      (d * Real.log (1 / e) + Real.log (2 * C + 5)) :=
  conditional_grid_entropy_of_known_label μ X Y index (fun _ => ()) (fun _ => ())
    (fun _ _ h => hinj (Prod.mk.inj h).2) (Filter.Eventually.of_forall (fun _ => rfl))
      coordinate reference he he1 hd hC hindex hgeometry

end Information

end Submission.Lib.BR3PacketCut
