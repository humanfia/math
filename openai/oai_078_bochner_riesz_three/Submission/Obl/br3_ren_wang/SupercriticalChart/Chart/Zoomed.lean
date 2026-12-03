-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Chart/Zoomed.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.CanonicalAssembly

/-!
# The chart of a zoomed tube

Own code of session x0827, adapting x0781's global tube chart (`P157.ChartRectangle`,
`P157.CanonicalAssembly`, ported from o157) to a tube that lives inside one spatial cell.

A zoomed tube in a cell of side `r₀` with origin `q₀` has slope width `R` and local
intercept width `δ₀ = R * r₀`; it is a canonical cell `canonicalCell δ₀ R q₀`. Its chart is
`zpt r₀ δ₀ q₀ anchor x = ((x₀ - q₀₀)/(4 r₀), residual x anchor/(4 δ₀))`, which maps the cell
and the tube to a unit square. A chart ball of radius `u` is a parallelogram of length
`O(r₀ u)` and width `4 δ₀ u = R * (4 r₀ u)`, so it is a chart rectangle of x0781 at a
spatial level of mesh comparable to `r₀ u`. The population bound only needs the SLOPE cell
of the anchor: every line of the zoomed tube has the same slope cell.
-/

namespace Submission.Obl.br3_ren_wang.SupercriticalChart.Chart

open scoped BigOperators
open Finset
open Submission.Lib.BR3Incidence (residual)
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
open Submission.Obl.br3_ren_wang.SupercriticalChart.P157
open Submission.Obl.br3_ren_wang.SupercriticalChart.P157.CanonicalPencils

/-- x0781's canonical rectangle support bound, with the tube condition weakened to the slope
cell of the anchor (its proof uses only that). -/
theorem rectangle_support_of_slope {δ R r H v : ℝ} {q anchor : Plane}
    (hδ : 0 < δ) (hR : 0 < R) (hr : 0 ≤ r) (hscale : R * r = δ) (hH : 0 ≤ H)
    (P : Finset Plane) (W : Plane → Finset Plane)
    (hbox : ∀ x ∈ P, |x 0 - q 0| ≤ r)
    (hinc : ∀ x ∈ P, ∀ l ∈ W x, |residual x l| ≤ δ)
    (hdegree : ∀ j : ℤ × ℤ,
      ((P.filter (fun x => j ∈ (W x).image (canonicalCell δ R q))).card : ℝ) ≤ H) :
    ((P.filter (fun x => |residual x anchor - v| ≤ δ ∧
      ∃ l ∈ W x, ⌊l 0 / R⌋ = ⌊anchor 0 / R⌋)).card : ℝ) ≤ 9 * H := by
  classical
  let j₀ : ℤ := ⌊(localIntercept q anchor + v) / δ⌋
  let tags : Finset (ℤ × ℤ) := {⌊anchor 0 / R⌋} ×ˢ Icc (j₀ - 4) (j₀ + 4)
  let users := fun j => P.filter (fun x => j ∈ (W x).image (canonicalCell δ R q))
  have htags : tags.card = 9 := by
    dsimp only [tags]
    rw [card_product, card_singleton, one_mul, Int.card_Icc]
    omega
  have hcover : P.filter (fun x => |residual x anchor - v| ≤ δ ∧
      ∃ l ∈ W x, ⌊l 0 / R⌋ = ⌊anchor 0 / R⌋) ⊆ tags.biUnion users := by
    intro x hx
    obtain ⟨hxP, hrect, l, hlW, hslope⟩ := mem_filter.mp hx
    have hc := localIntercept_cluster_of_rectangle hR hr hscale (hbox x hxP) hrect
      (hinc x hxP l hlW) hslope
    have hj : |(canonicalCell δ R q l).2 - j₀| ≤ 4 :=
      Submission.Lib.BR3PacketFinite.scaled_floor_prediction_error (N := 3) hδ hc
    obtain ⟨hjL, hjU⟩ := abs_le.mp hj
    refine mem_biUnion.mpr ⟨canonicalCell δ R q l, ?_, mem_filter.mpr ⟨hxP, mem_image_of_mem _ hlW⟩⟩
    rw [mem_product, mem_singleton, mem_Icc]
    exact ⟨hslope, by omega, by omega⟩
  calc
    _ ≤ ((tags.biUnion users).card : ℝ) := Nat.cast_le.mpr (card_le_card hcover)
    _ ≤ ∑ j ∈ tags, ((users j).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _j ∈ tags, H := sum_le_sum (fun j _ => hdegree j)
    _ = _ := by rw [sum_const, nsmul_eq_mul, htags]; ring

/-- x0781's `chart_rectangle_population`, with the slope cell of the anchor in place of its
full original parameter cell. -/
theorem slope_rectangle_population {δ R r M H : ℝ} {P : Finset Plane}
    {W : Plane → Finset Plane} {g : Plane → Fin 2 → ℤ}
    (hδ : 0 < δ) (hR : 0 < R) (hM : 0 < M) (hscale : R * (1 / M) = δ)
    (hMr : M * r ≤ 1) (hH : 0 ≤ H)
    (hg : ∀ x i, g x i = ⌊M * x i⌋)
    (hinc : ∀ x ∈ P, ∀ l ∈ W x, |residual x l| ≤ δ)
    (hdegree : ∀ c ∈ P.image g, ∀ j : ℤ × ℤ,
      ((P.filter (fun x => g x = c ∧ j ∈ (W x).image
        (canonicalCell δ R (Coarse.rep P g c)))).card : ℝ) ≤ H)
    (z anchor : Plane) (v : ℝ) :
    ((P.filter (fun x => dist x z ≤ r ∧ |residual x anchor - v| ≤ δ ∧
      ∃ l ∈ W x, ⌊l 0 / R⌋ = ⌊anchor 0 / R⌋)).card : ℝ) ≤ 81 * H := by
  classical
  let S := P.filter (fun x => dist x z ≤ r ∧ |residual x anchor - v| ≤ δ ∧
      ∃ l ∈ W x, ⌊l 0 / R⌋ = ⌊anchor 0 / R⌋)
  have hmaps : ∀ x ∈ S, g x ∈ Coarse.box9 M z := by
    intro x hx
    exact Coarse.mem_box9 hM hMr hg (mem_filter.mp hx).2.1
  have hlocal (c : Fin 2 → ℤ) : ((S.filter (fun x => g x = c)).card : ℝ) ≤ 9 * H := by
    by_cases hc : c ∈ P.image g
    · let A := P.filter (fun x => g x = c)
      have hrep := Coarse.rep_spec hc
      have hbox : ∀ x ∈ A, |x 0 - Coarse.rep P g c 0| ≤ 1 / M := by
        intro x hx
        exact (Coarse.coord_close_of_floor_eq hM hg
          ((mem_filter.mp hx).2.trans hrep.2.symm) 0).le
      have hdeg : ∀ j : ℤ × ℤ,
          ((A.filter (fun x => j ∈ (W x).image (canonicalCell δ R (Coarse.rep P g c)))).card
            : ℝ) ≤ H := by
        intro j
        simpa only [A, filter_filter, and_assoc] using hdegree c hc j
      have hh := rectangle_support_of_slope hδ hR (by positivity : (0 : ℝ) ≤ 1 / M)
        hscale hH A W hbox (fun x hx => hinc x (mem_filter.mp hx).1) hdeg (anchor := anchor)
        (v := v)
      refine (Nat.cast_le.mpr (card_le_card ?_)).trans hh
      intro x hx
      obtain ⟨hxS, hxc⟩ := mem_filter.mp hx
      obtain ⟨hxP, _, hrect, htube⟩ := mem_filter.mp hxS
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hxP, hxc⟩, hrect, htube⟩
    · have heq : S.filter (fun x => g x = c) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro x hx hxc
        exact hc (hxc ▸ mem_image_of_mem g (mem_filter.mp hx).1)
      rw [heq, card_empty, Nat.cast_zero]
      positivity
  calc
    _ = ∑ c ∈ Coarse.box9 M z, ((S.filter (fun x => g x = c)).card : ℝ) := by
      exact_mod_cast card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _c ∈ Coarse.box9 M z, (9 : ℝ) * H := sum_le_sum (fun c _ => hlocal c)
    _ = _ := by rw [sum_const, nsmul_eq_mul, Coarse.card_box9]; norm_num; ring

/-- The chart point of the zoomed tube: the longitudinal coordinate rescaled to the cell and
the transverse residual to the anchor rescaled to the tube width. -/
noncomputable def zpt (r₀ δ₀ : ℝ) (q₀ anchor x : Plane) : Plane :=
  WithLp.toLp 2 ![(x 0 - q₀ 0) / (4 * r₀), residual x anchor / (4 * δ₀)]

@[simp] theorem zpt_zero (r₀ δ₀ : ℝ) (q₀ anchor x : Plane) :
    zpt r₀ δ₀ q₀ anchor x 0 = (x 0 - q₀ 0) / (4 * r₀) := rfl

@[simp] theorem zpt_one (r₀ δ₀ : ℝ) (q₀ anchor x : Plane) :
    zpt r₀ δ₀ q₀ anchor x 1 = residual x anchor / (4 * δ₀) := rfl

/-- The physical point of a chart point. -/
noncomputable def unzpt (r₀ δ₀ : ℝ) (q₀ anchor ζ : Plane) : Plane :=
  WithLp.toLp 2 ![q₀ 0 + 4 * r₀ * ζ 0,
    4 * δ₀ * ζ 1 + anchor 0 * (q₀ 0 + 4 * r₀ * ζ 0) + anchor 1]

theorem zpt_injective {r₀ δ₀ : ℝ} (hr : 0 < r₀) (hδ : 0 < δ₀) (q₀ anchor : Plane) :
    Function.Injective (zpt r₀ δ₀ q₀ anchor) := by
  intro x y hxy
  have h0 := congrArg (fun z : Plane => z 0) hxy
  have h1 := congrArg (fun z : Plane => z 1) hxy
  simp only [zpt_zero, zpt_one] at h0 h1
  have h0' : x 0 = y 0 := by
    have := (div_left_inj' (by positivity : (4 * r₀) ≠ 0)).mp h0
    linarith
  have h1' := (div_left_inj' (by positivity : (4 * δ₀) ≠ 0)).mp h1
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h0'
  · change x 1 = y 1
    simp only [Submission.Lib.BR3Incidence.residual] at h1'
    rw [h0'] at h1'
    linarith

/-- A chart ball is a physical ball around `unzpt` intersected with a residual strip. -/
theorem physical_of_zball {r₀ δ₀ u : ℝ} (hr : 0 < r₀) (hδ : 0 < δ₀) (hu : 0 ≤ u)
    {q₀ anchor x ζ : Plane} (hball : dist (zpt r₀ δ₀ q₀ anchor x) ζ ≤ u) :
    dist x (unzpt r₀ δ₀ q₀ anchor ζ) ≤ (4 * r₀ * (1 + |anchor 0|) + 4 * δ₀) * u ∧
      |residual x anchor - 4 * δ₀ * ζ 1| ≤ 4 * δ₀ * u := by
  have hc0 : |zpt r₀ δ₀ q₀ anchor x 0 - ζ 0| ≤ u :=
    (Submission.Obl.br3_discrete_high_low.coordinate_dist_le _ _ 0).trans hball
  have hc1 : |zpt r₀ δ₀ q₀ anchor x 1 - ζ 1| ≤ u :=
    (Submission.Obl.br3_discrete_high_low.coordinate_dist_le _ _ 1).trans hball
  simp only [zpt_zero, zpt_one] at hc0 hc1
  have h4r : 0 < 4 * r₀ := by positivity
  have h4δ : 0 < 4 * δ₀ := by positivity
  -- the longitudinal offset
  have hx0 : |x 0 - (q₀ 0 + 4 * r₀ * ζ 0)| ≤ 4 * r₀ * u := by
    have he : x 0 - (q₀ 0 + 4 * r₀ * ζ 0) = (4 * r₀) * ((x 0 - q₀ 0) / (4 * r₀) - ζ 0) := by
      field_simp
      ring
    rw [he, abs_mul, abs_of_pos h4r]
    exact mul_le_mul_of_nonneg_left hc0 h4r.le
  -- the transverse offset
  have hres : |residual x anchor - 4 * δ₀ * ζ 1| ≤ 4 * δ₀ * u := by
    have he : residual x anchor - 4 * δ₀ * ζ 1 =
        (4 * δ₀) * (residual x anchor / (4 * δ₀) - ζ 1) := by
      field_simp
    rw [he, abs_mul, abs_of_pos h4δ]
    exact mul_le_mul_of_nonneg_left hc1 h4δ.le
  refine ⟨?_, hres⟩
  have hx1 : |x 1 - unzpt r₀ δ₀ q₀ anchor ζ 1| ≤ 4 * δ₀ * u + |anchor 0| * (4 * r₀ * u) := by
    have he : x 1 - unzpt r₀ δ₀ q₀ anchor ζ 1 =
        (residual x anchor - 4 * δ₀ * ζ 1) + anchor 0 * (x 0 - (q₀ 0 + 4 * r₀ * ζ 0)) := by
      simp only [unzpt, Submission.Lib.BR3Incidence.residual]
      norm_num
      ring
    rw [he]
    calc _ ≤ |residual x anchor - 4 * δ₀ * ζ 1| + |anchor 0 * (x 0 - (q₀ 0 + 4 * r₀ * ζ 0))| :=
          abs_add_le _ _
      _ ≤ 4 * δ₀ * u + |anchor 0| * (4 * r₀ * u) := by
          rw [abs_mul]
          exact add_le_add hres (mul_le_mul_of_nonneg_left hx0 (abs_nonneg _))
  have hx0' : |x 0 - unzpt r₀ δ₀ q₀ anchor ζ 0| ≤ 4 * r₀ * u := by
    simpa [unzpt] using hx0
  calc dist x (unzpt r₀ δ₀ q₀ anchor ζ)
      ≤ |x 0 - unzpt r₀ δ₀ q₀ anchor ζ 0| + |x 1 - unzpt r₀ δ₀ q₀ anchor ζ 1| := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
        have h1 := sq_abs (x 0 - unzpt r₀ δ₀ q₀ anchor ζ 0)
        have h2 := sq_abs (x 1 - unzpt r₀ δ₀ q₀ anchor ζ 1)
        rw [Real.sqrt_le_left]
        · nlinarith [abs_nonneg (x 0 - unzpt r₀ δ₀ q₀ anchor ζ 0),
            abs_nonneg (x 1 - unzpt r₀ δ₀ q₀ anchor ζ 1)]
        · positivity
    _ ≤ 4 * r₀ * u + (4 * δ₀ * u + |anchor 0| * (4 * r₀ * u)) := add_le_add hx0' hx1
    _ = (4 * r₀ * (1 + |anchor 0|) + 4 * δ₀) * u := by ring

/-- The population of a zoomed chart ball: at most `81 H` points use the slope cell of the
anchor, whenever the canonical degrees at a spatial level of mesh `1/M` are at most `H` and
the chart ball fits that level. -/
theorem zball_population {r₀ δ₀ R M H u : ℝ} {P : Finset Plane}
    {W : Plane → Finset Plane} {g : Plane → Fin 2 → ℤ}
    (hr : 0 < r₀) (hR : 0 < R) (hδ : δ₀ = R * r₀) (hM : 0 < M) (hu : 0 ≤ u) (hH : 0 ≤ H)
    {anchor : Plane} (ha : |anchor 0| ≤ 2) (hR1 : R ≤ 1)
    (hfit : M * (16 * r₀ * u) ≤ 1) (hwidth : 4 * r₀ * u ≤ 1 / M)
    (hg : ∀ x i, g x i = ⌊M * x i⌋)
    (hinc : ∀ x ∈ P, ∀ l ∈ W x, |residual x l| ≤ R * (1 / M))
    (hdegree : ∀ c ∈ P.image g, ∀ j : ℤ × ℤ,
      ((P.filter (fun x => g x = c ∧ j ∈ (W x).image
        (canonicalCell (R * (1 / M)) R (Coarse.rep P g c)))).card : ℝ) ≤ H)
    (q₀ ζ : Plane) :
    ((P.filter (fun x => dist (zpt r₀ δ₀ q₀ anchor x) ζ ≤ u ∧
      ∃ l ∈ W x, ⌊l 0 / R⌋ = ⌊anchor 0 / R⌋)).card : ℝ) ≤ 81 * H := by
  classical
  have hδ0 : 0 < δ₀ := by rw [hδ]; positivity
  have hRM : 0 < R * (1 / M) := by positivity
  have hh := slope_rectangle_population (r := 16 * r₀ * u) hRM hR hM rfl hfit hH hg hinc
    hdegree (unzpt r₀ δ₀ q₀ anchor ζ) anchor (4 * δ₀ * ζ 1)
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans hh
  intro x hx
  obtain ⟨hxP, hball, htube⟩ := mem_filter.mp hx
  obtain ⟨hphys, hres⟩ := physical_of_zball hr hδ0 hu hball
  refine mem_filter.mpr ⟨hxP, ?_, ?_, htube⟩
  · refine hphys.trans ?_
    have h1 : 4 * r₀ * (1 + |anchor 0|) ≤ 12 * r₀ := by nlinarith
    have h2 : 4 * δ₀ ≤ 4 * r₀ := by rw [hδ]; nlinarith
    nlinarith
  · refine hres.trans ?_
    rw [hδ]
    calc 4 * (R * r₀) * u = R * (4 * r₀ * u) := by ring
      _ ≤ R * (1 / M) := mul_le_mul_of_nonneg_left hwidth hR.le

end Submission.Obl.br3_ren_wang.SupercriticalChart.Chart
