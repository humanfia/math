-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- SupercriticalChart/Chart/TubeNC.lean; existing attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Chart/TubeNC.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.SupercriticalChart.Chart.TubeLabels

/-!
# Nonconcentration of the conditional chart laws of one tube

Own code of session x0827. On the retained law of a graph `W ⊆ T`, the conditional chart
point law of a tube is nonconcentrated once canonical degrees bound the populations of
chart rectangles (`zball_population`) relative to the number of retained incidences of the
tube. The conditional chart line law at a chart point is nonconcentrated once the retained
rows in the tube are not too short and the original pencils put few lines in short slope
intervals. Both statements are counts: the conditional masses of `ChartInfoVar` are ratios of
numbers of retained incidences.
-/

namespace Submission.Obl.br3_ren_wang.SupercriticalChart.Chart

open scoped BigOperators
open Finset
open Submission.Lib.BR3Incidence (residual)
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
open Submission.Obl.br3_ren_wang.SupercriticalChart.P157
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
  (IΩ lab lab_eq_iff lab_key roundGrid roundGrid_close roundGrid_coordinate_close)
open scoped Classical

variable {N a₀ k : ℕ} {σ : ℝ} {P : Finset Plane} {T W : Plane → Finset Plane}

/-- The number of retained incidences of `x` in a tube key. -/
noncomputable def rowIn (N a₀ k : ℕ) (P : Finset Plane) (W : Plane → Finset Plane)
    (κ : (Fin 2 → ℤ) × (ℤ × ℤ)) (x : Plane) : ℕ :=
  ((W x).filter (fun l => tubeKey N a₀ k P x l = κ)).card

/-- All lines of one tube key at one point have the same chart point. -/
theorem chartPt_eq_of_key {x l l' : Plane}
    (h : tubeKey N a₀ k P x l = tubeKey N a₀ k P x l') :
    chartPt N a₀ k σ P x l = chartPt N a₀ k σ P x l' := by
  unfold chartPt
  rw [tubeAnchor_congr h]

/-- The anchor of a key, through its cell key and its tag. -/
theorem tubeAnchor_eq_of_key {x l : Plane} {κ : (Fin 2 → ℤ) × (ℤ × ℤ)}
    (h : tubeKey N a₀ k P x l = κ) :
    tubeAnchor N a₀ k P x l =
      anchorOf (smesh N k) (twidth N a₀ k) (Coarse.rep P (blockGrid N a₀) κ.1) κ.2 := by
  have h1 : blockGrid N a₀ x = κ.1 := congrArg Prod.fst h
  have h2 : tubeTag N a₀ k P x l = κ.2 := congrArg Prod.snd h
  unfold tubeAnchor cellRep
  rw [h1, h2]

/-- The slope cell of a line is the first tag coordinate of its tube. -/
theorem slope_floor_of_key {x l : Plane} {κ : (Fin 2 → ℤ) × (ℤ × ℤ)}
    (h : tubeKey N a₀ k P x l = κ) :
    ⌊l 0 / smesh N k⌋ = κ.2.1 := by
  have h2 : tubeTag N a₀ k P x l = κ.2 := congrArg Prod.snd h
  have := congrArg Prod.fst h2
  simpa [tubeTag, canonicalCell] using this

/-- The anchor slope of a key lies in the slope cell of the key. -/
theorem anchor_slope_floor (κ : (Fin 2 → ℤ) × (ℤ × ℤ)) (q₀ : Plane) :
    ⌊anchorOf (smesh N k) (twidth N a₀ k) q₀ κ.2 0 / smesh N k⌋ = κ.2.1 := by
  rw [anchorOf_zero, mul_div_assoc, div_self (smesh_pos N k).ne', mul_one, Int.floor_intCast]

/-- The chart point law of a tube on the retained law: the weight of a chart ball is the
number of retained incidences of the tube whose chart point is in the ball, divided by the
number of retained incidences of the tube. -/
theorem retained_ball_weight (hW : ∀ x ∈ P, W x ⊆ T x) [Nonempty (IΩ P T)]
    (ω₀ : IΩ P T) (S : Plane → Prop) :
    (∑ ω : IΩ P T, if lab (fun ω : IΩ P T => tubeKey N a₀ k P ω.1.1 ω.1.2) ω =
        lab (fun ω : IΩ P T => tubeKey N a₀ k P ω.1.1 ω.1.2) ω₀ ∧
        S (chartPt N a₀ k σ P ω.1.1 ω.1.2) then retLaw P T W ω else 0) =
      (∑ x ∈ P, (((W x).filter (fun l => tubeKey N a₀ k P x l =
        tubeKey N a₀ k P ω₀.1.1 ω₀.1.2 ∧ S (chartPt N a₀ k σ P x l))).card : ℝ)) /
        retTotal P W := by
  have h := sum_retLaw_filter hW (fun x l => tubeKey N a₀ k P x l =
    tubeKey N a₀ k P ω₀.1.1 ω₀.1.2 ∧ S (chartPt N a₀ k σ P x l))
  refine Eq.trans ?_ (h.trans ?_)
  swap
  · congr 1
    apply Finset.sum_congr rfl
    intro x _
    congr 2
    exact Finset.filter_congr_decidable _ _ _
  apply Finset.sum_congr rfl
  intro ω _
  have hiff : (lab (fun ω : IΩ P T => tubeKey N a₀ k P ω.1.1 ω.1.2) ω =
        lab (fun ω : IΩ P T => tubeKey N a₀ k P ω.1.1 ω.1.2) ω₀ ∧
        S (chartPt N a₀ k σ P ω.1.1 ω.1.2)) ↔
      (tubeKey N a₀ k P ω.1.1 ω.1.2 = tubeKey N a₀ k P ω₀.1.1 ω₀.1.2 ∧
        S (chartPt N a₀ k σ P ω.1.1 ω.1.2)) := by
    rw [lab_eq_iff]
  by_cases hc : tubeKey N a₀ k P ω.1.1 ω.1.2 = tubeKey N a₀ k P ω₀.1.1 ω₀.1.2 ∧
      S (chartPt N a₀ k σ P ω.1.1 ω.1.2)
  · rw [if_pos (hiff.mpr hc), if_pos hc]
  · rw [if_neg (fun h' => hc (hiff.mp h')), if_neg hc]

/-- The retained incidences of a tube whose chart point is in a set are carried by the points
of the tube with that chart point: a count bound. -/
theorem count_ball_le (μ : ℕ) (hμ : ∀ x ∈ P, ∀ κ, rowIn N a₀ k P W κ x ≤ μ)
    (κ : (Fin 2 → ℤ) × (ℤ × ℤ)) (S : Plane → Prop) :
    (∑ x ∈ P, (((W x).filter (fun l => tubeKey N a₀ k P x l = κ ∧
        S (chartPt N a₀ k σ P x l))).card : ℝ)) ≤
      ((P.filter (fun x => ∃ l ∈ W x, tubeKey N a₀ k P x l = κ ∧
        S (chartPt N a₀ k σ P x l))).card : ℝ) * μ := by
  rw [← Finset.sum_filter_add_sum_filter_not P (fun x => ∃ l ∈ W x, tubeKey N a₀ k P x l = κ ∧
    S (chartPt N a₀ k σ P x l))]
  have hzero : ∑ x ∈ P.filter (fun x => ¬ ∃ l ∈ W x, tubeKey N a₀ k P x l = κ ∧
      S (chartPt N a₀ k σ P x l)), (((W x).filter (fun l => tubeKey N a₀ k P x l = κ ∧
        S (chartPt N a₀ k σ P x l))).card : ℝ) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    have : (W x).filter (fun l => tubeKey N a₀ k P x l = κ ∧ S (chartPt N a₀ k σ P x l)) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro l hl hcond
      exact hx' ⟨l, hl, hcond⟩
    rw [this, Finset.card_empty, Nat.cast_zero]
  rw [hzero, add_zero]
  calc _ ≤ ∑ _x ∈ P.filter (fun x => ∃ l ∈ W x, tubeKey N a₀ k P x l = κ ∧
        S (chartPt N a₀ k σ P x l)), (μ : ℝ) := by
        apply Finset.sum_le_sum
        intro x hx
        have hxP := (Finset.mem_filter.mp hx).1
        have hsub : (W x).filter (fun l => tubeKey N a₀ k P x l = κ ∧
            S (chartPt N a₀ k σ P x l)) ⊆ (W x).filter (fun l => tubeKey N a₀ k P x l = κ) := by
          intro l hl
          simp only [Finset.mem_filter] at hl ⊢
          exact ⟨hl.1, hl.2.1⟩
        exact_mod_cast (Finset.card_le_card hsub).trans (hμ x hxP κ)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Points of a tube with chart point in a ball have their zoomed chart point in the
enlarged ball and use the slope cell of the anchor. -/
theorem tube_ball_subset {r : ℝ} (hσ : 0 < σ) (hσr : σ ≤ r) (κ : (Fin 2 → ℤ) × (ℤ × ℤ))
    (ζ : Plane) :
    P.filter (fun x => ∃ l ∈ W x, tubeKey N a₀ k P x l = κ ∧
        dist (chartPt N a₀ k σ P x l) ζ ≤ r) ⊆
      P.filter (fun x => dist (zpt (cside N a₀) (twidth N a₀ k)
          (Coarse.rep P (blockGrid N a₀) κ.1)
          (anchorOf (smesh N k) (twidth N a₀ k) (Coarse.rep P (blockGrid N a₀) κ.1) κ.2) x)
          ζ ≤ 3 * r ∧
        ∃ l ∈ W x, ⌊l 0 / smesh N k⌋ = ⌊anchorOf (smesh N k) (twidth N a₀ k)
          (Coarse.rep P (blockGrid N a₀) κ.1) κ.2 0 / smesh N k⌋) := by
  intro x hx
  obtain ⟨hxP, l, hlW, hkey, hdist⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hxP, ?_, l, hlW, ?_⟩
  · have hcp : chartPt N a₀ k σ P x l = roundGrid σ (zpt (cside N a₀) (twidth N a₀ k)
        (Coarse.rep P (blockGrid N a₀) κ.1)
        (anchorOf (smesh N k) (twidth N a₀ k) (Coarse.rep P (blockGrid N a₀) κ.1) κ.2) x) := by
      unfold chartPt
      rw [tubeAnchor_eq_of_key hkey]
      have h1 : blockGrid N a₀ x = κ.1 := congrArg Prod.fst hkey
      unfold cellRep
      rw [h1]
    rw [hcp] at hdist
    have hround := roundGrid_close hσ (zpt (cside N a₀) (twidth N a₀ k)
        (Coarse.rep P (blockGrid N a₀) κ.1)
        (anchorOf (smesh N k) (twidth N a₀ k) (Coarse.rep P (blockGrid N a₀) κ.1) κ.2) x)
    calc _ ≤ dist (zpt (cside N a₀) (twidth N a₀ k) (Coarse.rep P (blockGrid N a₀) κ.1)
          (anchorOf (smesh N k) (twidth N a₀ k) (Coarse.rep P (blockGrid N a₀) κ.1) κ.2) x)
          (roundGrid σ (zpt (cside N a₀) (twidth N a₀ k) (Coarse.rep P (blockGrid N a₀) κ.1)
            (anchorOf (smesh N k) (twidth N a₀ k) (Coarse.rep P (blockGrid N a₀) κ.1) κ.2) x)) +
          dist (roundGrid σ (zpt (cside N a₀) (twidth N a₀ k)
            (Coarse.rep P (blockGrid N a₀) κ.1)
            (anchorOf (smesh N k) (twidth N a₀ k) (Coarse.rep P (blockGrid N a₀) κ.1) κ.2) x)) ζ :=
          dist_triangle _ _ _
      _ ≤ 2 * σ + r := by rw [dist_comm]; exact add_le_add hround hdist
      _ ≤ 3 * r := by linarith
  · rw [slope_floor_of_key hkey, anchor_slope_floor]

/-- The number of retained incidences of a tube. -/
noncomputable def tubeMass (N a₀ k : ℕ) (P : Finset Plane) (W : Plane → Finset Plane)
    (κ : (Fin 2 → ℤ) × (ℤ × ℤ)) : ℝ :=
  ∑ x ∈ P, (rowIn N a₀ k P W κ x : ℝ)

/-- The weight of a chart ball of a tube is at most `81 H μ / tubeMass`, at any spatial level
whose canonical degrees are at most `H` and which fits the ball. -/
theorem tube_ball_weight_le (hW : ∀ x ∈ P, W x ⊆ T x) (hTbox : ∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1)
    (μ : ℕ) (hμ : ∀ x ∈ P, ∀ κ, rowIn N a₀ k P W κ x ≤ μ)
    {κ : (Fin 2 → ℤ) × (ℤ × ℤ)} (hκ : ∃ x ∈ P, ∃ l ∈ W x, tubeKey N a₀ k P x l = κ)
    {r M H : ℝ} (hσ : 0 < σ) (hσr : σ ≤ r) (hM : 0 < M) (hH : 0 ≤ H)
    (hfit : M * (16 * cside N a₀ * (3 * r)) ≤ 1) (hwidth : 4 * cside N a₀ * (3 * r) ≤ 1 / M)
    (hinc : ∀ x ∈ P, ∀ l ∈ W x, |residual x l| ≤ smesh N k * (1 / M))
    (hdegree : ∀ c ∈ P.image (fun x i => ⌊M * x i⌋), ∀ j : ℤ × ℤ,
      ((P.filter (fun x => (fun i => ⌊M * x i⌋) = c ∧ j ∈ (W x).image
        (canonicalCell (smesh N k * (1 / M)) (smesh N k)
          (Coarse.rep P (fun x i => ⌊M * x i⌋) c)))).card : ℝ) ≤ H)
    (ζ : Plane) :
    (∑ x ∈ P, (((W x).filter (fun l => tubeKey N a₀ k P x l = κ ∧
        dist (chartPt N a₀ k σ P x l) ζ ≤ r)).card : ℝ)) ≤ 81 * H * μ := by
  have hc := count_ball_le (σ := σ) (P := P) (W := W) μ hμ κ (fun y => dist y ζ ≤ r)
  refine hc.trans ?_
  have hsub := tube_ball_subset (N := N) (a₀ := a₀) (k := k) (σ := σ) (P := P) (W := W)
    hσ hσr κ ζ
  set q₀ := Coarse.rep P (blockGrid N a₀) κ.1
  set α := anchorOf (smesh N k) (twidth N a₀ k) q₀ κ.2
  -- the anchor slope is bounded
  have hα : |α 0| ≤ 2 := by
    obtain ⟨x, hxP, l, hlW, hkey⟩ := hκ
    have hfl := slope_floor_of_key hkey
    have hl0 := hTbox x hxP l (hW x hxP hlW)
    have hR := smesh_pos N k
    have hR1 := smesh_le_one N k
    have hlo := Int.floor_le (l 0 / smesh N k)
    have hhi := Int.lt_floor_add_one (l 0 / smesh N k)
    rw [hfl] at hlo hhi
    have e1 : (κ.2.1 : ℝ) * smesh N k ≤ l 0 := by
      have := mul_le_mul_of_nonneg_right hlo hR.le
      rwa [div_mul_cancel₀ _ hR.ne'] at this
    have e2 : l 0 < ((κ.2.1 : ℝ) + 1) * smesh N k := by
      have := mul_lt_mul_of_pos_right hhi hR
      rwa [div_mul_cancel₀ _ hR.ne'] at this
    simp only [α, anchorOf_zero]
    rw [abs_le] at hl0 ⊢
    constructor <;> nlinarith
  have hpop := zball_population (r₀ := cside N a₀) (δ₀ := twidth N a₀ k) (R := smesh N k)
    (M := M) (H := H) (u := 3 * r) (P := P) (W := W) (g := fun x i => ⌊M * x i⌋)
    (cside_pos N a₀) (smesh_pos N k) rfl hM (by linarith) hH hα (smesh_le_one N k) hfit hwidth
    (fun x i => rfl) hinc hdegree q₀ ζ
  have hcard := Finset.card_le_card hsub
  have hμ0 : (0 : ℝ) ≤ μ := Nat.cast_nonneg μ
  calc _ ≤ ((P.filter (fun x => dist (zpt (cside N a₀) (twidth N a₀ k) q₀ α x) ζ ≤ 3 * r ∧
          ∃ l ∈ W x, ⌊l 0 / smesh N k⌋ = ⌊α 0 / smesh N k⌋)).card : ℝ) * μ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hμ0
    _ ≤ 81 * H * μ := mul_le_mul_of_nonneg_right hpop hμ0

/-- A chart line within `r` of a chart line in the first coordinate comes from a line whose
slope is within `2 r R` of the corresponding slope. -/
theorem slope_close_of_chartLn {r : ℝ} (hσ : 0 < σ) (hσr : σ ≤ r) {x l : Plane} {ζ : Plane}
    {κ : (Fin 2 → ℤ) × (ℤ × ℤ)} (hkey : tubeKey N a₀ k P x l = κ)
    (hd : dist (chartLn N a₀ k σ P x l) ζ ≤ r) :
    |l 0 - (anchorOf (smesh N k) (twidth N a₀ k) (Coarse.rep P (blockGrid N a₀) κ.1) κ.2 0 +
      smesh N k * ζ 0)| ≤ 2 * r * smesh N k := by
  have hR := smesh_pos N k
  have hc0 : |chartLn N a₀ k σ P x l 0 - ζ 0| ≤ r :=
    (Submission.Obl.br3_discrete_high_low.coordinate_dist_le _ _ 0).trans hd
  have hround := roundGrid_coordinate_close hσ
    (zln (smesh N k) (twidth N a₀ k) (cellRep N a₀ P x) (tubeAnchor N a₀ k P x l) l) 0
  have hanc := tubeAnchor_eq_of_key hkey
  unfold chartLn at hc0
  rw [hanc] at hc0 hround
  have h1 : blockGrid N a₀ x = κ.1 := congrArg Prod.fst hkey
  have hrep : cellRep N a₀ P x = Coarse.rep P (blockGrid N a₀) κ.1 := by
    unfold cellRep; rw [h1]
  rw [hrep] at hc0 hround
  simp only [zln_zero] at hround
  set α := anchorOf (smesh N k) (twidth N a₀ k) (Coarse.rep P (blockGrid N a₀) κ.1) κ.2
  have hz : |(l 0 - α 0) / smesh N k - ζ 0| ≤ 2 * r := by
    calc _ = |((l 0 - α 0) / smesh N k - roundGrid σ (zln (smesh N k) (twidth N a₀ k)
            (Coarse.rep P (blockGrid N a₀) κ.1) α l) 0) +
          (roundGrid σ (zln (smesh N k) (twidth N a₀ k)
            (Coarse.rep P (blockGrid N a₀) κ.1) α l) 0 - ζ 0)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ σ + r := by
          rw [abs_sub_comm] at hround
          exact add_le_add hround hc0
      _ ≤ 2 * r := by linarith
  have he : l 0 - (α 0 + smesh N k * ζ 0) = smesh N k * ((l 0 - α 0) / smesh N k - ζ 0) := by
    field_simp
    ring
  rw [he, abs_mul, abs_of_pos hR]
  nlinarith

/-- The line law at a chart point of a tube is `S`-nonconcentrated with constant `Apen`, when
every nonempty retained row of the tube has at least `μmin` lines and every original pencil has
at most `Apen r^S μmin` lines in each slope interval of length `4 r R`. -/
theorem tube_line_weight_le (hW : ∀ x ∈ P, W x ⊆ T x) {μmin : ℕ}
    {κ : (Fin 2 → ℤ) × (ℤ × ℤ)}
    (hrow : ∀ x ∈ P, ∀ l ∈ W x, tubeKey N a₀ k P x l = κ → μmin ≤ rowIn N a₀ k P W κ x)
    {r Apen S : ℝ} (hσ : 0 < σ) (hσr : σ ≤ r)
    (hpen : ∀ x ∈ P, ∀ c : ℝ,
      (((T x).filter (fun l => |l 0 - c| ≤ 2 * r * smesh N k)).card : ℝ) ≤ Apen * r ^ S * μmin)
    (hA : 0 ≤ Apen * r ^ S) (y ζ : Plane) :
    (∑ x ∈ P, (((W x).filter (fun l => tubeKey N a₀ k P x l = κ ∧ chartPt N a₀ k σ P x l = y ∧
        dist (chartLn N a₀ k σ P x l) ζ ≤ r)).card : ℝ)) ≤
      Apen * r ^ S * ∑ x ∈ P, (((W x).filter (fun l => tubeKey N a₀ k P x l = κ ∧
        chartPt N a₀ k σ P x l = y)).card : ℝ) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hxP
  set c := anchorOf (smesh N k) (twidth N a₀ k) (Coarse.rep P (blockGrid N a₀) κ.1) κ.2 0 +
    smesh N k * ζ 0
  by_cases hne : ((W x).filter (fun l => tubeKey N a₀ k P x l = κ ∧
      chartPt N a₀ k σ P x l = y)).Nonempty
  · obtain ⟨l₀, hl₀⟩ := hne
    obtain ⟨hl₀W, hkey₀, hpt₀⟩ := Finset.mem_filter.mp hl₀
    -- the whole tube row of `x` has chart point `y`
    have hrowEq : (W x).filter (fun l => tubeKey N a₀ k P x l = κ ∧ chartPt N a₀ k σ P x l = y) =
        (W x).filter (fun l => tubeKey N a₀ k P x l = κ) := by
      ext l
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hl, hk, -⟩; exact ⟨hl, hk⟩
      · rintro ⟨hl, hk⟩
        refine ⟨hl, hk, ?_⟩
        rw [chartPt_eq_of_key (σ := σ) (hk.trans hkey₀.symm)]
        exact hpt₀
    rw [hrowEq]
    have hrowμ : (μmin : ℝ) ≤ ((W x).filter (fun l => tubeKey N a₀ k P x l = κ)).card := by
      exact_mod_cast hrow x hxP l₀ hl₀W hkey₀
    have hsub : (W x).filter (fun l => tubeKey N a₀ k P x l = κ ∧ chartPt N a₀ k σ P x l = y ∧
        dist (chartLn N a₀ k σ P x l) ζ ≤ r) ⊆
        (T x).filter (fun l => |l 0 - c| ≤ 2 * r * smesh N k) := by
      intro l hl
      obtain ⟨hlW, hk, -, hd⟩ := Finset.mem_filter.mp hl
      exact Finset.mem_filter.mpr ⟨hW x hxP hlW, slope_close_of_chartLn hσ hσr hk hd⟩
    calc _ ≤ (((T x).filter (fun l => |l 0 - c| ≤ 2 * r * smesh N k)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ Apen * r ^ S * μmin := hpen x hxP c
      _ ≤ _ := mul_le_mul_of_nonneg_left hrowμ hA
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hsub : (W x).filter (fun l => tubeKey N a₀ k P x l = κ ∧ chartPt N a₀ k σ P x l = y ∧
        dist (chartLn N a₀ k σ P x l) ζ ≤ r) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro l hl hcond
      have : l ∈ (W x).filter (fun l => tubeKey N a₀ k P x l = κ ∧
          chartPt N a₀ k σ P x l = y) := Finset.mem_filter.mpr ⟨hl, hcond.1, hcond.2.1⟩
      rw [hne] at this
      exact absurd this (Finset.notMem_empty l)
    rw [hsub, hne, Finset.card_empty, Nat.cast_zero, mul_zero]

end Submission.Obl.br3_ren_wang.SupercriticalChart.Chart
