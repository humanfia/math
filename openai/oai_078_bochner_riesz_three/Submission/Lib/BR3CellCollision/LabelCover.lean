/- Adapted from: here:o161

Generic finite counting prerequisites promoted once for the local pencil
coarsening shared by o161 and its new localization child o190.

Accepted o171 Cells.lean and Longitudinal/CenteredCells.lean retain this provenance:
  Adapted from this LOT tree, o162, x0587, commit b6738e8;
  Submission/Obl/br3_rw_small_slope_preprojection_extraction/Cells.lean and
  Longitudinal/CenteredCells.lean.
  Cells was adapted from o078, x0283, e5a984a1ffda6387b6e6e3e57df93349c0aca726,
  Submission/Obl/br3_rw_subcritical_step/AhlforsCells.lean.
  CenteredCells was adapted from o078, x0518, 8af322e04b402c7050d3c81763d9a8a11308f1e6,
  Submission/Obl/br3_rw_subcritical_step/CenteredCells.lean.

The compact separated cover is from accepted o045,
Submission/Obl/br3_measurable_endpoint_sampling/Geometry.lean.
The finite image bound is from accepted o064,
Submission/Obl/br3_isotropic_grid_projections/Counting.lean.
-/
import Mathlib

namespace Submission.Lib.BR3CellCollision.Cover

open Set Metric Finset
open scoped BigOperators ENNReal NNReal

theorem finite_separated_cover {E : Type*} [MetricSpace E] {K : Set E}
    (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    ∃ s : Finset E, (↑s : Set E) ⊆ K ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y) ∧
      ∀ x ∈ K, ∃ y ∈ s, dist x y ≤ r := by
  classical
  let ε : ℝ≥0 := ⟨r, hr.le⟩
  have hε : 0 < ε := hr
  obtain ⟨N, hNK, hNfin, hNcover⟩ :=
    Metric.exists_finite_isCover_of_isCompact (ε := ε / 2) (div_ne_zero (ne_of_gt hε) (by norm_num)) hK
  have hpack : Metric.packingNumber ε K ≠ ⊤ := by
    apply ne_of_lt
    calc
      Metric.packingNumber ε K = Metric.packingNumber (2 * (ε / 2)) K := by
        congr 1
        ring
      _ ≤ Metric.externalCoveringNumber (ε / 2) K :=
        Metric.packingNumber_two_mul_le_externalCoveringNumber _ _
      _ ≤ N.encard := hNcover.externalCoveringNumber_le_encard
      _ < ⊤ := hNfin.encard_lt_top
  let S := Metric.maximalSeparatedSet ε K
  have hSfin : S.Finite := by
    apply Set.encard_ne_top_iff.mp
    simpa only [S, Metric.encard_maximalSeparatedSet hpack] using hpack
  have hSK : S ⊆ K := Metric.maximalSeparatedSet_subset
  have hsep : Metric.IsSeparated ε S := Metric.isSeparated_maximalSeparatedSet
  have hcover : Metric.IsCover ε K S := Metric.isCover_maximalSeparatedSet hpack
  refine ⟨hSfin.toFinset, by simpa using hSK, ?_, ?_⟩
  · intro x hx y hy hxy
    have h := hsep (by simpa using hx) (by simpa using hy) hxy
    have hdist : ε < nndist x y := by
      simpa only [edist_nndist, ENNReal.coe_lt_coe] using h
    exact_mod_cast hdist.le
  · intro x hx
    obtain ⟨y, hy, hdist⟩ := hcover hx
    refine ⟨y, by simpa using hy, ?_⟩
    change edist x y ≤ (ε : ℝ≥0∞) at hdist
    have hdist' : nndist x y ≤ ε := by
      simpa only [edist_nndist, ENNReal.coe_le_coe] using hdist
    exact_mod_cast hdist'

/-- A nearest-center partition of a finite nonempty metric population.
Each cell contains the population in the radius `r/3` ball around its
center, and is contained in the radius `r` ball. -/
theorem exists_centered_partition {E : Type*} [MetricSpace E] [DecidableEq E]
    (P : Finset E) (hP : P.Nonempty) {r : ℝ} (hr : 0 < r) :
    ∃ (S : Finset E) (cell : E → E), S ⊆ P ∧ S.Nonempty ∧
      (∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → r ≤ dist q q') ∧
      (∀ x, cell x ∈ S) ∧
      (∀ x ∈ P, dist x (cell x) ≤ r) ∧
      (∀ q ∈ S, ∀ x ∈ P, dist x q ≤ r / 3 → cell x = q) ∧
      P.image cell = S := by
  classical
  obtain ⟨S, hSP, hsep, hcover⟩ :=
    finite_separated_cover
      P.finite_toSet.isCompact hr
  have hS : S.Nonempty := by
    obtain ⟨x, hx⟩ := hP
    obtain ⟨q, hq, _⟩ := hcover x hx
    exact ⟨q, hq⟩
  have hmin : ∀ x : E, ∃ q ∈ S, ∀ q' ∈ S, dist x q ≤ dist x q' :=
    fun x => Finset.exists_min_image S (dist x) hS
  choose cell hcell hnearest using hmin
  have hinner : ∀ q ∈ S, ∀ x ∈ P, dist x q ≤ r / 3 → cell x = q := by
    intro q hq x _ hx
    by_contra hne
    have hs := hsep (cell x) (hcell x) q hq hne
    have ht := dist_triangle (cell x) x q
    rw [dist_comm (cell x) x] at ht
    have hn := hnearest x q hq
    linarith
  refine ⟨S, cell, hSP, hS, hsep, hcell, ?_, hinner, ?_⟩
  · intro x hx
    obtain ⟨q, hq, hdist⟩ := hcover x hx
    exact (hnearest x q hq).trans hdist
  · apply Finset.Subset.antisymm
    · intro q hq
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hq
      exact hcell x
    · intro q hq
      exact Finset.mem_image.mpr ⟨q, hSP hq,
        hinner q hq q (hSP hq) (by simp; positivity)⟩

/-- Sum the numbers of image values occurring over each fiber of another map. -/
theorem image_card_le_of_fibers {X A B : Type*} [DecidableEq A] [DecidableEq B]
    (S : Finset X) (f : X → A) (g : X → B) {K : ℝ}
    (hK : ∀ b, (((S.filter (fun x => g x = b)).image f).card : ℝ) ≤ K) :
    ((S.image f).card : ℝ) ≤ K * (S.image g).card := by
  classical
  have heq : S.image f = (S.image g).biUnion
      (fun b => (S.filter (fun x => g x = b)).image f) := by
    ext a
    constructor
    · intro ha
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      exact mem_biUnion.mpr ⟨g x, mem_image_of_mem g hx,
        mem_image_of_mem f (mem_filter.mpr ⟨hx, rfl⟩)⟩
    · intro ha
      obtain ⟨b, hb, ha⟩ := mem_biUnion.mp ha
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      exact mem_image_of_mem f (mem_filter.mp hx).1
  calc
    ((S.image f).card : ℝ) ≤ ∑ b ∈ S.image g,
        (((S.filter (fun x => g x = b)).image f).card : ℝ) := by
      rw [heq]
      exact_mod_cast card_biUnion_le
    _ ≤ ∑ _b ∈ S.image g, K := sum_le_sum (fun b hb => hK b)
    _ = K * (S.image g).card := by simp [mul_comm]

/-- A bounded number of labels on each radius-r ball, combined with
centered lower masses, controls the total number of occupied labels. -/
theorem weighted_image_count_of_centered_lower
    {Ω E A : Type*} [DecidableEq Ω] [MetricSpace E] [DecidableEq E] [DecidableEq A]
    (I : Finset Ω) (v : Ω → E) (p : Ω → ℝ) (label : Ω → A)
    {r L K : ℝ} (hI : I.Nonempty) (hr : 0 < r) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hp : ∀ ω, 0 ≤ p ω) (hmass : 0 < ∑ ω ∈ I, p ω)
    (hlower : ∀ ω ∈ I, L * (∑ ν ∈ I, p ν) ≤
      ∑ ν ∈ I.filter (fun ν => dist (v ν) (v ω) ≤ r / 3), p ν)
    (hlocal : ∀ z : E, ((I.filter (fun ω => dist (v ω) z ≤ r)).image label).card ≤ K) :
    L * ((I.image label).card : ℝ) ≤ K := by
  classical
  let P := I.image v
  obtain ⟨S, cell, hSP, _, _, hcell, houter, hinner, _⟩ :=
    exists_centered_partition P (hI.image v) hr
  have hlowerCell : ∀ q ∈ S, L * (∑ ν ∈ I, p ν) ≤
      ∑ ν ∈ I.filter (fun ν => cell (v ν) = q), p ν := by
    intro q hq
    obtain ⟨ω, hω, hωq⟩ := Finset.mem_image.mp (hSP hq)
    apply (hlower ω hω).trans
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun ν _ _ => hp ν)
    intro ν hν
    obtain ⟨hνI, hνclose⟩ := Finset.mem_filter.mp hν
    exact Finset.mem_filter.mpr ⟨hνI,
      hinner q hq (v ν) (Finset.mem_image.mpr ⟨ν, hνI, rfl⟩) (hωq ▸ hνclose)⟩
  have hsumCells : (∑ q ∈ S, ∑ ν ∈ I.filter (fun ν => cell (v ν) = q), p ν) =
      ∑ ν ∈ I, p ν := by
    rw [Finset.sum_fiberwise_eq_sum_filter]
    congr 1
    exact Finset.filter_true_of_mem (fun ν _ => hcell (v ν))
  have hsum := Finset.sum_le_sum hlowerCell
  rw [hsumCells] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcenterCount : L * (S.card : ℝ) ≤ 1 := by nlinarith
  have hlabelCount := image_card_le_of_fibers
    I label (fun ω => cell (v ω)) (K := K) (by
      intro q
      have hsub : I.filter (fun ω => cell (v ω) = q) ⊆
          I.filter (fun ω => dist (v ω) q ≤ r) := by
        intro ω hω
        obtain ⟨hωI, hωq⟩ := Finset.mem_filter.mp hω
        exact Finset.mem_filter.mpr ⟨hωI, hωq ▸
          houter (v ω) (Finset.mem_image.mpr ⟨ω, hωI, rfl⟩)⟩
      exact (show (((I.filter (fun ω => cell (v ω) = q)).image label).card : ℝ) ≤
        ((I.filter (fun ω => dist (v ω) q ≤ r)).image label).card by
          exact_mod_cast Finset.card_le_card (Finset.image_subset_image hsub)).trans (hlocal q))
  have hsub : I.image (fun ω => cell (v ω)) ⊆ S := by
    intro q hq
    obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hq
    exact hcell (v ω)
  have hcard : ((I.image (fun ω => cell (v ω))).card : ℝ) ≤ S.card := by
    exact_mod_cast Finset.card_le_card hsub
  have hlabelCount' := hlabelCount.trans (mul_le_mul_of_nonneg_left hcard hK)
  have hh := mul_le_mul_of_nonneg_left hlabelCount' hL
  have hh' := mul_le_mul_of_nonneg_left hcenterCount hK
  nlinarith

end Submission.Lib.BR3CellCollision.Cover
