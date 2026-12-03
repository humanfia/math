/-
Adapted from this LOT tree, o078, branch x0518, commit 8af322e04b402c7050d3c81763d9a8a11308f1e6.
Source: Submission/Obl/br3_rw_subcritical_step/CanonicalMass.lean.
The source file and its own attribution comments are retained below,
with its local module and namespace names changed for o162.
-/
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.CanonicalRealization

/-!
# Population and ball-count transport for canonical line parameters

The inverse line chart is uniformly Lipschitz when the spatial origin is
bounded and `r ≤ 1`. Heavy disjoint cells therefore transport the original
normalized ball counts to the realized fibers and give a multiplicity factor
when their unions are lifted back to the original lines.
-/

namespace Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

open Submission.Lib.BR3Incidence (Plane Nonconcentrated plane_dist_le)

/-- The inverse chart has a fixed Lipschitz constant. -/
theorem sourceLine_dist_le {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    {q : Plane} (hq : |q 0| ≤ 1) (z z' : Plane) :
    dist (sourceLine r q z) (sourceLine r q z') ≤ 8 * dist z z' := by
  have h0 := Submission.Obl.br3_rw_critical_endpoint.Boot.abs_coord0_le_dist z z'
  have h1 := Submission.Obl.br3_rw_critical_endpoint.Boot.abs_coord1_le_dist z z'
  have hc0 : |sourceLine r q z 0 - sourceLine r q z' 0| ≤ 2 * dist z z' := by
    simp only [sourceLine, Matrix.cons_val_zero]
    rw [show 2 * z 0 - 2 * z' 0 = 2 * (z 0 - z' 0) by ring, abs_mul]
    norm_num
    linarith
  have hc1 : |sourceLine r q z 1 - sourceLine r q z' 1| ≤ 6 * dist z z' := by
    simp only [sourceLine, Matrix.cons_val_one, Matrix.cons_val_zero]
    have he : (4 * r * z 1 - 2 * z 0 * q 0 + q 1) -
        (4 * r * z' 1 - 2 * z' 0 * q 0 + q 1) =
        4 * r * (z 1 - z' 1) - 2 * q 0 * (z 0 - z' 0) := by ring
    rw [he]
    calc
      _ ≤ |4 * r * (z 1 - z' 1)| + |2 * q 0 * (z 0 - z' 0)| := abs_sub _ _
      _ = 4 * r * |z 1 - z' 1| + 2 * |q 0| * |z 0 - z' 0| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * r), abs_mul, abs_mul]
        norm_num
      _ ≤ 4 * dist z z' + 2 * dist z z' := by
        apply add_le_add
        · calc
            4 * r * |z 1 - z' 1| ≤ 4 * r * dist z z' :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
            _ ≤ 4 * dist z z' := by nlinarith [(show 0 ≤ dist z z' from dist_nonneg)]
        · calc
            2 * |q 0| * |z 0 - z' 0| ≤ 2 * |q 0| * dist z z' :=
              mul_le_mul_of_nonneg_left h0 (by positivity)
            _ ≤ 2 * dist z z' := by nlinarith [(show 0 ≤ dist z z' from dist_nonneg)]
      _ = _ := by ring
  exact (plane_dist_le _ _).trans (by linarith)

/-- Original lines lie within `3R` of the inverse of their canonical
representative. This estimate needs no incidence hypothesis. -/
theorem canonical_source_close {δ R r : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hδR : δ ≤ R) (hscale : R * r = δ) {q : Plane} (hq : |q 0| ≤ 1) (l : Plane) :
    dist l (sourceLine r q (canonicalLine R (canonicalCell δ R q l))) ≤ 3 * R := by
  have herr := canonical_coordinate_errors hδ hR hscale q l
  let L := canonicalLine R (canonicalCell δ R q l)
  have h0 : |l 0 - sourceLine r q L 0| ≤ R := by
    simpa only [sourceLine, Matrix.cons_val_zero] using herr.1
  have h1 : |l 1 - sourceLine r q L 1| ≤ 2 * R := by
    have hid : l 1 - sourceLine r q L 1 =
        (localIntercept q l - 4 * r * L 1) - (l 0 - 2 * L 0) * q 0 := by
      simp only [sourceLine, localIntercept, Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
    rw [hid]
    calc
      _ ≤ |localIntercept q l - 4 * r * L 1| + |(l 0 - 2 * L 0) * q 0| := abs_sub _ _
      _ ≤ δ + R * 1 := by
        apply add_le_add herr.2
        rw [abs_mul]
        exact mul_le_mul herr.1 hq (abs_nonneg _) hR.le
      _ ≤ 2 * R := by linarith
  exact (plane_dist_le _ _).trans (by linarith)

/-- A ball of realized cells lifts into a source ball with radius twelve
times larger, uniformly over every useful local radius. -/
theorem source_ball_of_canonical_ball {δ R r u : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hscale : R * r = δ) {q : Plane} (hq : |q 0| ≤ 1)
    (hu : 3 * R / 4 ≤ u) (l z : Plane)
    (hl : dist (canonicalLine R (canonicalCell δ R q l)) z ≤ u) :
    dist l (sourceLine r q z) ≤ 12 * u := by
  have hδR : δ ≤ R := by nlinarith
  calc
    _ ≤ dist l (sourceLine r q (canonicalLine R (canonicalCell δ R q l))) +
        dist (sourceLine r q (canonicalLine R (canonicalCell δ R q l))) (sourceLine r q z) :=
      dist_triangle _ _ _
    _ ≤ 3 * R + 8 * dist (canonicalLine R (canonicalCell δ R q l)) z :=
      add_le_add (canonical_source_close hδ hR hδR hscale hq l)
        (sourceLine_dist_le hr hr1 hq _ _)
    _ ≤ 12 * u := by linarith

/-- Heavy canonical fibers preserve normalized nonconcentration. The
population-ratio cost is explicit and independent of the multiplicity. -/
theorem canonical_family_nonconcentrated {δ R r s C A μ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hscale : R * r = δ) {q : Plane} (hq : |q 0| ≤ 1)
    (hs : 0 ≤ s) (hC : 1 ≤ C) (hμ : 0 < μ)
    (T : Finset Plane) (S : Finset (ℤ × ℤ))
    (hT : Nonconcentrated δ s C T)
    (hheavy : ∀ c ∈ S, μ ≤ ((T.filter (fun l => canonicalCell δ R q l = c)).card : ℝ))
    (hpop : (T.card : ℝ) ≤ A * μ * S.card) :
    Nonconcentrated (3 * R / 4) s (A * C * (12 : ℝ) ^ s)
      (S.image (canonicalLine R)) := by
  classical
  intro z u hu hu1
  have hu0 : 0 < u := (by positivity : 0 < 3 * R / 4).trans_le hu
  let B := S.filter (fun c => dist (canonicalLine R c) z ≤ u)
  have hmass : μ * B.card ≤ ((T.filter (fun l => dist l (sourceLine r q z) ≤ 12 * u)).card : ℝ) := by
    apply heavy_labels_region_card T (canonicalCell δ R q) B μ
      (fun l => dist l (sourceLine r q z) ≤ 12 * u)
    · intro c hc
      exact hheavy c (Finset.mem_filter.mp hc).1
    · intro l hl hlB
      have hh := (Finset.mem_filter.mp hlB).2
      exact source_ball_of_canonical_ball hδ hR hr hr1 hscale hq hu l z hh
  have hδu : δ ≤ 12 * u := by nlinarith
  have hcount := hT.count_le hC hs (sourceLine r q z) (12 * u) hδu
  have hfinal : μ * (B.card : ℝ) ≤
      μ * ((A * C * (12 : ℝ) ^ s) * u ^ s * S.card) := by
    calc
      _ ≤ C * (12 * u) ^ s * T.card := hmass.trans hcount
      _ ≤ C * (12 * u) ^ s * (A * μ * S.card) :=
        mul_le_mul_of_nonneg_left hpop (by positivity)
      _ = _ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 12) hu0.le]; ring
  have hbound := le_of_mul_le_mul_left hfinal hμ
  rw [Finset.filter_image, Finset.card_image_of_injective _ (canonicalLine_injective hR.ne')]
  rw [Finset.card_image_of_injective _ (canonicalLine_injective hR.ne')]
  exact hbound

/-- Lifting a union of realized canonical families pays the common
original population of every occupied cell. -/
theorem canonical_union_lift {I : Type*} {δ R μ : ℝ} (hR : 0 < R)
    (P : Finset I) (T : I → Finset Plane) (S : I → Finset (ℤ × ℤ)) (q : Plane)
    (hheavy : ∀ x ∈ P, ∀ c ∈ S x,
      μ ≤ (((T x).filter (fun l => canonicalCell δ R q l = c)).card : ℝ)) :
    μ * (P.biUnion (fun x => (S x).image (canonicalLine R))).card ≤
      ((P.biUnion T).card : ℝ) := by
  classical
  have heq : P.biUnion (fun x => (S x).image (canonicalLine R)) =
      (P.biUnion S).image (canonicalLine R) := by
    ext l
    simp only [Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, c, hc, hcl⟩
      exact ⟨c, ⟨x, hx, hc⟩, hcl⟩
    · rintro ⟨c, ⟨x, hx, hc⟩, hcl⟩
      exact ⟨x, hx, c, hc, hcl⟩
  rw [heq, Finset.card_image_of_injective _ (canonicalLine_injective hR.ne')]
  exact heavy_label_union_lift P T S (canonicalCell δ R q) μ hheavy

end Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
