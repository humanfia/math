-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/Schoenflies/SkeletonAccess.lean, DifferentialGeometry/External/Schoenflies/RealizeSplit.lean, DifferentialGeometry/External/Schoenflies/MatchedSplit.lean, DifferentialGeometry/External/Schoenflies/BoundaryCyclesGenerated.lean, DifferentialGeometry/External/Schoenflies/Graph/Relabel.lean, DifferentialGeometry/External/Schoenflies/FiniteTransfer.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.External.Schoenflies.SkeletonSectors
import Submission.DG.External.Schoenflies.AccessibleJoin
import Submission.DG.External.Schoenflies.Square
import Submission.DG.External.Schoenflies.CellulationInvariants
import Submission.DG.External.Schoenflies.JordanClosed
import Submission.DG.External.Schoenflies.Graph.PathGraph
import Submission.DG.External.Schoenflies.FaceCycles
import Submission.DG.External.Schoenflies.BoundaryCycles
import Submission.DG.External.Schoenflies.Graph.Drawing
import Submission.DG.External.Schoenflies.Graph.TwoConnected
import Submission.DG.External.Schoenflies.OverlayGraph
import Submission.DG.External.Schoenflies.Graph.CycleJordan
import Submission.DG.External.Schoenflies.MatchedArc

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/Schoenflies/SkeletonAccess.lean ======
section


/-!
# The sector decomposition at every point, and polygonal-side accessibility

Two things are done here. First, the last clause of Lemma "Local structure of a polygonal
skeleton" (`lem:local-skeleton-structure`) is closed: `Schoenflies/SkeletonSectors.lean` proves
it only at a point with **at least two** local branches, and the blueprint states it for every
point. Second, its consumer, Lemma "Polygonal-side accessibility"
(`lem:polygonal-side-accessibility`), is proved.

## 1. The two degenerate points

`Schoenflies.IsLocalRadius.ball_diff_eq_iUnion_cone` writes the punctured local disk as the
union of the sectors `Plane.cone x (Plane.arcCCW d w) r` between *consecutive* local directions
`d, w`. With fewer than two local directions there is no consecutive pair, and the two missing
configurations are genuinely different sets:

* **one** local direction `d` — the disk slit along the radius in direction `d`, a sector of
  full turn (`Schoenflies.IsLocalRadius.ball_diff_eq_slit`);
* **no** local direction — the punctured disk, `x` being an isolated point of the skeleton
  (`Schoenflies.IsLocalRadius.ball_diff_eq_punctured`).

Both are connected (`Schoenflies.isConnected_ball_diff_radial`,
`Schoenflies.isConnected_ball_diff_singleton`), which is everything the decomposition claims
about a sector, so the blueprint's clause holds at every point with a single sector. Both proofs
cut the set into convex pieces cut out by the sign of `Plane.det` and glue them along explicit
overlaps: no angle, no arctangent, no cyclic order.

The sectors are then named, for every point at once, as what
`Schoenflies.IsLocalRadius.connectedComponentIn_eq_cone` already proves them to be — the
connected components of the punctured disk:

  `Schoenflies.localSectors S x r : Set (Set Plane)`

with `Schoenflies.localSectors_finite`, `Schoenflies.sUnion_localSectors`,
`Schoenflies.localSectors_pairwiseDisjoint`, `Schoenflies.isOpen_of_mem_localSectors` and
`Schoenflies.isConnected_of_mem_localSectors`. In the generic case the members are exactly the
cones (`Schoenflies.cone_mem_localSectors`); in the degenerate cases there is exactly one
member (`Schoenflies.localSectors_eq_of_subsingleton`). A set of sets rather than an indexed
family, because the natural index — a consecutive pair of local directions — does not exist at
the two degenerate points.

## 2. Polygonal-side accessibility

`Graph.exists_access_segment` is the theorem, and it exports the *construction*: a point `y` of
the 2-cell `F`, as close to `x` as prescribed, whose straight segment from `x` lies in `F` apart
from `x` itself. `Graph.polygonal_side_accessibility` packages it as
`Schoenflies.PolyAccessible F x`. The length bound is not in the blueprint statement; the
shrinking-star arguments downstream need it, and it is free.

The blueprint's proof is followed step by step. Shrink the disk at `x` below the distance to the
compact wild curve `C` (`lem:compact-separation`(c)), so that inside it the whole skeleton
`K = |G| ∪ C` is just `|G|`; the punctured disk is then the union of the sectors; the sector
containing `y` is connected and misses `K`, so it lies in a single 2-cell, and that cell is `F`
because the sector meets `F` at `y` (`Graph.localSector_subset_cell` — this is the clause the
audit found missing from `Graph.exists_access_sector`); the straight segment from `x` to `y`
lies in that sector
(`Schoenflies.IsLocalRadius.openSegment_subset_connectedComponentIn`).

The case `x ∉ |G|` — not excluded by the statement, since `x` need only lie on the boundary of
`F` — is the degenerate configuration of part 1: the disk misses the skeleton entirely, is
itself the only sector, and `x` turns out to lie in `F`.

The sector is taken throughout as the connected component of `y` in the punctured disk, so the
*number* of local branches at `x` never enters the accessibility proof. Part 1 is what makes
that component a sector in the blueprint's sense — at a point with one branch or none there is
no consecutive pair of local directions to name it by, and the component is the whole punctured
disk.

## The one hypothesis

`Schoenflies.CellsAbsorb K cells` is `lem:cellulation-invariants`(i), *a connected set disjoint
from the skeleton lies in a single open 2-cell*, in the "meets, hence contained" reading. It is
the only thing assumed; two dischargers are supplied
(`Schoenflies.cellsAbsorb_of_isComponent`, `Schoenflies.cellsAbsorb_of_isComponent_in`), the
second of which covers the target side, where the 2-cells only fill an ambient region `Q` whose
frontier belongs to the skeleton.

## The target side

`Graph.polygonal_side_accessibility_target` and `Graph.polygonal_side_accessibility_square`.
The blueprint keeps a sector from leaking out of the square by applying `thm:polygonal-jordan`
to the square boundary; that is not needed here. The corresponding step is
`Schoenflies.subset_of_isPreconnected_of_frontier_disjoint` — a connected set missing the
frontier of an open set and meeting it lies inside it — together with
`Schoenflies.frontier_openSquare_subset`. Both are elementary, so the target side rests on
nothing beyond the shared hypothesis.

## Blueprint

* `Schoenflies.isConnected_ball_diff_radial`, `Schoenflies.isConnected_ball_diff_singleton`,
  `Schoenflies.IsLocalRadius.ball_diff_eq_slit`,
  `Schoenflies.IsLocalRadius.ball_diff_eq_punctured`,
  `Schoenflies.IsLocalRadius.isConnected_ball_diff_of_subsingleton` — "consequently
  `B(x,r) \ |G|` is a finite union of open circular sectors" of `lem:local-skeleton-structure`,
  at the two points where `Schoenflies/SkeletonSectors.lean` leaves it open.
* `Schoenflies.localSectors` and its API, `Graph.IsDrawing.localSectors_finite`,
  `Graph.IsDrawing.isOpen_of_mem_localSectors` — the same clause for a finite
  plane graph with polygonal edges.
* `Schoenflies.localDirs_union_of_disjoint`, `Schoenflies.IsLocalRadius.union_of_disjoint`,
  `Graph.IsDrawing.exists_isLocalRadius_union` — "shrink the disk at `x` until it also misses
  the compact set `C`; the disk then meets the whole skeleton in the finitely many radial
  segments" of `lem:polygonal-side-accessibility`.
* `Schoenflies.CellsAbsorb`, `Schoenflies.cellsAbsorb_of_isComponent`,
  `Schoenflies.cellsAbsorb_of_isComponent_in` — `lem:cellulation-invariants`(i), assumed, and
  the two ways a cellulation discharges it.
* `Graph.localSector_subset_face`, `Graph.localSector_subset_cell`,
  `Schoenflies.IsLocalRadius.openSegment_subset_connectedComponentIn` — "each sector is
  connected and disjoint from the skeleton, so … lies in a single open 2-cell; and at least one
  sector lies in `F` … a short straight segment from `x` into that sector is a polygonal access
  arc" of `lem:polygonal-side-accessibility`.
* `Graph.exists_access_segment`, `Graph.polygonal_side_accessibility` —
  `lem:polygonal-side-accessibility`, source side.
* `Graph.polygonal_side_accessibility_target`, `Graph.polygonal_side_accessibility_square`,
  `Schoenflies.subset_of_isPreconnected_of_frontier_disjoint`,
  `Schoenflies.frontier_openSquare_subset` — "the analogous assertion holds at every boundary
  point of a target face" of the same lemma.
-/

open Metric Set
open scoped Graph

namespace Schoenflies

variable {S F Q K N : Set Plane} {x y z d : Plane} {r ε : ℝ}

/-! ### Bilinearity conveniences -/

private theorem det_sub_right (a b c : Plane) :
    Plane.det a (b - c) = Plane.det a b - Plane.det a c := by
  rw [show b - c = b + (-1 : ℝ) • c by module, Plane.det_add_right, Plane.det_smul_right]; ring

private theorem det_neg_right (a b : Plane) : Plane.det a (-b) = -Plane.det a b := by
  rw [show (-b : Plane) = (-1 : ℝ) • b by module, Plane.det_smul_right]; ring

private theorem det_zero_right (a : Plane) : Plane.det a 0 = 0 := by
  rw [show (0 : Plane) = (0 : ℝ) • (0 : Plane) by module, Plane.det_smul_right, zero_mul]

/-! ### Two ways to miss a radius

A point of the disk fails to lie on the radius at `x` in direction `d` for one of two reasons:
it is off the line of `d` altogether, or it is on that line but on the far side. Both are sign
conditions on `Plane.det`, and both are used three times below. -/

/-- A point off the line of `d` through `x` is not on the radius at `x` in direction `d`. -/
theorem notMem_radial_of_det_ne_zero (hd : Plane.IsDirection d) (hr : 0 < r)
    (h : Plane.det d (z - x) ≠ 0) : z ∉ segment ℝ x (x + r • d) := by
  intro hseg
  rcases ((mem_radial_iff hd hr).1 hseg).2 with hzx | hdir
  · exact h (by rw [hzx, sub_self, det_zero_right])
  · have hne : z - x ≠ 0 := fun h0 => h (by rw [h0, det_zero_right])
    have hrep : ‖z - x‖ • d = z - x := by rw [← hdir]; exact smul_norm_dir hne
    exact h (by rw [← hrep, Plane.det_smul_right, Plane.det_self, mul_zero])

/-- A point on the *far* side of `x` along the line of `d` is not on the radius at `x` in
direction `d`. The hypothesis `0 < det (perp d) (z - x)` is `⟪d, z - x⟫ < 0` written without an
inner product (`Plane.det_perp_left`). -/
theorem notMem_radial_of_det_perp_pos (hd : Plane.IsDirection d) (hr : 0 < r)
    (h : 0 < Plane.det (Plane.perp d) (z - x)) : z ∉ segment ℝ x (x + r • d) := by
  have hpd : Plane.det (Plane.perp d) d = -1 := by
    rw [Plane.det_comm, Plane.det_perp_self, hd.norm, one_pow]
  intro hseg
  rcases ((mem_radial_iff hd hr).1 hseg).2 with hzx | hdir
  · rw [hzx, sub_self, det_zero_right] at h; exact lt_irrefl 0 h
  · have hne : z - x ≠ 0 := by
      intro h0
      rw [h0, det_zero_right] at h
      exact lt_irrefl 0 h
    have hrep : ‖z - x‖ • d = z - x := by rw [← hdir]; exact smul_norm_dir hne
    rw [← hrep, Plane.det_smul_right, hpd] at h
    nlinarith [norm_nonneg (z - x)]

/-! ### The disk minus one radius, and the punctured disk

`Schoenflies/SkeletonSectors.lean` decomposes the punctured local disk into the open sectors
between *consecutive* local directions, and that decomposition says nothing when there are fewer
than two directions to be consecutive. The two missing configurations are settled here: with one
local direction the punctured disk is the disk slit along a single radius, and with none it is
the punctured disk itself. Both are connected, which is everything the decomposition claims
about a sector, so the blueprint's clause holds at every point with the number of sectors equal
to one. -/

/-- A cone over a *convex* set of directions is connected as soon as it is nonempty: it is the
translate of an intersection of two convex sets. -/
theorem isConnected_cone_of_convex {A : Set Plane} (hA : Convex ℝ A)
    (hne : (Plane.cone x A r).Nonempty) : IsConnected (Plane.cone x A r) := by
  rw [Plane.cone_eq_image] at hne ⊢
  exact ⟨hne, ((hA.inter (convex_ball (0 : Plane) r)).isPreconnected).image _
    ((continuous_const.add continuous_id).continuousOn)⟩

/-- A witness inside a cone: a quarter of the radius along any vector of length at most `2`. -/
private theorem mem_cone_quarter {A : Set Plane} (hr : 0 < r) (v : Plane) (hv : ‖v‖ ≤ 2)
    (hvA : (r / 4) • v ∈ A) : x + (r / 4) • v ∈ Plane.cone x A r := by
  refine Plane.mem_cone_iff.2 ⟨?_, ?_⟩
  · rw [show x + (r / 4) • v - x = (r / 4) • v by module]; exact hvA
  · rw [dist_eq_norm, show x + (r / 4) • v - x = (r / 4) • v by module, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < r / 4)]
    nlinarith [norm_nonneg v]

/-- **The disk slit along one radius is connected.** When `d` is the only local direction at
`x`, this single set is the "sector of full turn" that `lem:local-skeleton-structure` claims;
it is *not* of the form `arcCCW d w` for two local directions, which is why
`Schoenflies.IsLocalRadius.ball_diff_eq_iUnion_cone` has to assume two branches.

The proof cuts the slit disk into three convex half-disks — the two open sides of the line of
`d`, and the open half-disk pointing away from `d` — and glues them along their two overlaps.
No angle and no cyclic order enters. -/
theorem isConnected_ball_diff_radial (hd : Plane.IsDirection d) (hr : 0 < r) :
    IsConnected (ball x r \ segment ℝ x (x + r • d)) := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have hdp : Plane.det d (Plane.perp d) = 1 := by rw [Plane.det_perp_self, hd.norm, one_pow]
  have hpd : Plane.det (Plane.perp d) d = -1 := by rw [Plane.det_comm, hdp]
  have hnd : ‖d‖ = 1 := hd.norm
  have hnp : ‖Plane.perp d‖ = 1 := by rw [Plane.norm_perp, hnd]
  -- The three convex half-disks.
  set A : Set Plane := Plane.cone x {u | 0 < Plane.det d u} r with hAdef
  set B : Set Plane := Plane.cone x {u | Plane.det d u < 0} r with hBdef
  set E : Set Plane := Plane.cone x {u | 0 < Plane.det (Plane.perp d) u} r with hEdef
  -- Witnesses in each piece and in each overlap.
  have hAne : x + (r / 4) • Plane.perp d ∈ A :=
    mem_cone_quarter hr _ (by rw [hnp]; norm_num)
      (by rw [Set.mem_ofPred_eq]; rw [Plane.det_smul_right, hdp]; positivity)
  have hEne : x + (r / 4) • (-d) ∈ E :=
    mem_cone_quarter hr _ (by rw [norm_neg, hnd]; norm_num)
      (by
        rw [Set.mem_ofPred_eq]
        rw [Plane.det_smul_right, det_neg_right, hpd]
        norm_num
        positivity)
  have hBne : x + (r / 4) • (-Plane.perp d) ∈ B :=
    mem_cone_quarter hr _ (by rw [norm_neg, hnp]; norm_num)
      (by
        rw [Set.mem_ofPred_eq]
        rw [Plane.det_smul_right, det_neg_right, hdp]
        nlinarith)
  have hAE : x + (r / 4) • (Plane.perp d - d) ∈ A ∩ E := by
    have hvn : ‖Plane.perp d - d‖ ≤ 2 := by
      refine le_trans (norm_sub_le _ _) ?_
      rw [hnp, hnd]; norm_num
    refine ⟨mem_cone_quarter hr _ hvn ?_, mem_cone_quarter hr _ hvn ?_⟩
    · rw [Set.mem_ofPred_eq]
      rw [Plane.det_smul_right, det_sub_right, hdp, Plane.det_self]
      norm_num
      positivity
    · rw [Set.mem_ofPred_eq]
      rw [Plane.det_smul_right, det_sub_right, Plane.det_self, hpd]
      norm_num
      positivity
  have hBE : x + (r / 4) • (-Plane.perp d - d) ∈ B ∩ E := by
    have hvn : ‖-Plane.perp d - d‖ ≤ 2 := by
      refine le_trans (norm_sub_le _ _) ?_
      rw [norm_neg, hnp, hnd]; norm_num
    refine ⟨mem_cone_quarter hr _ hvn ?_, mem_cone_quarter hr _ hvn ?_⟩
    · rw [Set.mem_ofPred_eq]
      rw [Plane.det_smul_right, det_sub_right, det_neg_right, hdp, Plane.det_self]
      nlinarith
    · rw [Set.mem_ofPred_eq]
      rw [Plane.det_smul_right, det_sub_right, det_neg_right, Plane.det_self, hpd]
      norm_num
      positivity
  -- The three pieces are exactly the slit disk.
  have hsplit : ball x r \ segment ℝ x (x + r • d) = (A ∪ E) ∪ (B ∪ E) := by
    ext w
    constructor
    · rintro ⟨hzb, hzs⟩
      have hdist : dist w x < r := mem_ball.1 hzb
      have hz : w ≠ x ∧ Plane.dir (w - x) ≠ d := by
        by_contra hcon
        push Not at hcon
        exact hzs ((mem_radial_iff hd hr).2 ⟨hdist.le,
          by rcases eq_or_ne w x with h | h; exacts [Or.inl h, Or.inr (hcon h)]⟩)
      rcases lt_trichotomy (Plane.det d (w - x)) 0 with hlt | heq | hgt
      · exact Or.inr (Or.inl (Plane.mem_cone_iff.2 ⟨hlt, hdist⟩))
      · -- On the line of `d`: the point must be on the far side, since it is not on the radius.
        obtain ⟨c, hc⟩ := (Plane.det_eq_zero_iff_smul d (w - x) hd0).1 heq
        have hcne : c ≠ 0 := by
          rintro rfl
          refine hz.1 (sub_eq_zero.1 ?_)
          rw [hc]; module
        have hcneg : c < 0 := by
          rcases lt_or_gt_of_ne hcne with h | h
          · exact h
          · exact absurd (by rw [hc, dir_smul_of_isDirection hd h]) hz.2
        refine Or.inl (Or.inr (Plane.mem_cone_iff.2 ⟨?_, hdist⟩))
        change 0 < Plane.det (Plane.perp d) (w - x)
        rw [hc, Plane.det_smul_right, hpd]
        nlinarith
      · exact Or.inl (Or.inl (Plane.mem_cone_iff.2 ⟨hgt, hdist⟩))
    · rintro ((hz | hz) | (hz | hz))
      · exact ⟨Plane.cone_subset_ball hz,
          notMem_radial_of_det_ne_zero hd hr (ne_of_gt (Plane.mem_cone_iff.1 hz).1)⟩
      · exact ⟨Plane.cone_subset_ball hz,
          notMem_radial_of_det_perp_pos hd hr (Plane.mem_cone_iff.1 hz).1⟩
      · exact ⟨Plane.cone_subset_ball hz,
          notMem_radial_of_det_ne_zero hd hr (ne_of_lt (Plane.mem_cone_iff.1 hz).1)⟩
      · exact ⟨Plane.cone_subset_ball hz,
          notMem_radial_of_det_perp_pos hd hr (Plane.mem_cone_iff.1 hz).1⟩
  rw [hsplit]
  have hAc : IsConnected A :=
    isConnected_cone_of_convex (Plane.convex_det_right_pos d) ⟨_, hAne⟩
  have hBc : IsConnected B :=
    isConnected_cone_of_convex (Plane.convex_det_right_neg d) ⟨_, hBne⟩
  have hEc : IsConnected E :=
    isConnected_cone_of_convex (Plane.convex_det_right_pos (Plane.perp d)) ⟨_, hEne⟩
  exact IsConnected.union ⟨_, Or.inr hEne, Or.inr hEne⟩
    (IsConnected.union ⟨_, hAE.1, hAE.2⟩ hAc hEc) (IsConnected.union ⟨_, hBE.1, hBE.2⟩ hBc hEc)

/-- The horizontal unit vector, used only to have *some* direction to slit along. -/
theorem isDirection_mk_one_zero : Plane.IsDirection (Plane.mk 1 0) := by
  rw [Plane.IsDirection, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two]

/-- **The punctured disk is connected.** Two disks slit along opposite radii cover it and
overlap off the line of the slit. This is the "sector" at a point of the skeleton with *no*
local direction — an isolated vertex. -/
theorem isConnected_ball_diff_singleton (hr : 0 < r) : IsConnected (ball x r \ {x}) := by
  set d : Plane := Plane.mk 1 0 with hddef
  have hd : Plane.IsDirection d := isDirection_mk_one_zero
  have hnd : Plane.IsDirection (-d) := by rw [Plane.IsDirection, norm_neg]; exact hd.norm
  have hne : d ≠ -d := by
    intro h
    refine hd.ne_zero ?_
    have h2 : (2 : ℝ) • d = 0 := by
      rw [two_smul]
      nth_rewrite 2 [h]
      module
    rcases smul_eq_zero.1 h2 with h' | h'
    · norm_num at h'
    · exact h'
  have hsplit : ball x r \ {x} =
      (ball x r \ segment ℝ x (x + r • d)) ∪ (ball x r \ segment ℝ x (x + r • (-d))) := by
    ext w
    constructor
    · rintro ⟨hzb, hzx⟩
      by_cases h : w ∈ segment ℝ x (x + r • d)
      · exact Or.inr ⟨hzb, fun h' => hzx (radial_inter_radial hd hnd hne hr ⟨h, h'⟩)⟩
      · exact Or.inl ⟨hzb, h⟩
    · have key : ∀ (e : Plane) (w : Plane), w ∉ segment ℝ x (x + r • e) → w ∉ ({x} : Set Plane) :=
        fun e w h hw => h (by rw [mem_singleton_iff] at hw; rw [hw]; exact left_mem_segment ℝ _ _)
      rintro (⟨hzb, h⟩ | ⟨hzb, h⟩)
      · exact ⟨hzb, key d w h⟩
      · exact ⟨hzb, key (-d) w h⟩
  rw [hsplit]
  refine IsConnected.union ?_ (isConnected_ball_diff_radial hd hr)
    (isConnected_ball_diff_radial hnd hr)
  -- Off the line of the slit the two slit disks agree; `perp d` points there.
  have hnp : ‖Plane.perp d‖ = 1 := by rw [Plane.norm_perp, hd.norm]
  have hdp : Plane.det d (Plane.perp d) = 1 := by rw [Plane.det_perp_self, hd.norm, one_pow]
  have hmem : x + (r / 2) • Plane.perp d ∈ ball x r := by
    rw [mem_ball, dist_eq_norm, show x + (r / 2) • Plane.perp d - x = (r / 2) • Plane.perp d by
      module, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < r / 2), hnp]
    linarith
  have hsub : x + (r / 2) • Plane.perp d - x = (r / 2) • Plane.perp d := by module
  have hdet : Plane.det d (x + (r / 2) • Plane.perp d - x) = r / 2 := by
    rw [hsub, Plane.det_smul_right, hdp, mul_one]
  refine ⟨x + (r / 2) • Plane.perp d, ⟨hmem, ?_⟩, hmem, ?_⟩
  · exact notMem_radial_of_det_ne_zero hd hr (by rw [hdet]; positivity)
  · refine notMem_radial_of_det_ne_zero hnd hr ?_
    rw [show Plane.det (-d) (x + (r / 2) • Plane.perp d - x)
        = -Plane.det d (x + (r / 2) • Plane.perp d - x) by
      rw [show (-d : Plane) = (-1 : ℝ) • d by module, Plane.det_smul_left]; ring, hdet]
    have : (0 : ℝ) < r / 2 := by positivity
    linarith

/-! ### The degenerate local disks

With `Schoenflies.isConnected_ball_diff_radial` and
`Schoenflies.isConnected_ball_diff_singleton` in hand, the two configurations that
`Schoenflies/SkeletonSectors.lean` had to exclude are read off the membership criterion. -/

/-- A local radius is a radius *at a point of the set*: take `z = x` in the criterion. -/
theorem IsLocalRadius.center_mem (h : IsLocalRadius S x r) : x ∈ S :=
  (h.2 x (by rw [dist_self]; exact h.pos.le)).2 (Or.inl rfl)

/-- **No local branch**: inside the disk the set is the single point `x`. -/
theorem IsLocalRadius.ball_diff_eq_punctured (h : IsLocalRadius S x r)
    (hzero : localDirs S x = ∅) : ball x r \ S = ball x r \ {x} := by
  ext z
  simp only [mem_sdiff, mem_ball, mem_singleton_iff]
  refine and_congr_right fun hz => not_congr ?_
  rw [h.2 z hz.le, hzero]
  simp

/-- **One local branch**: inside the disk the set is the single radius in that direction. -/
theorem IsLocalRadius.ball_diff_eq_slit (h : IsLocalRadius S x r)
    (hone : localDirs S x = {d}) : ball x r \ S = ball x r \ segment ℝ x (x + r • d) := by
  have hdmem : d ∈ localDirs S x := by rw [hone]; rfl
  have hd : Plane.IsDirection d := isDirection_of_mem_localDirs hdmem
  ext z
  simp only [mem_sdiff, mem_ball]
  refine and_congr_right fun hz => not_congr ?_
  rw [h.2 z hz.le, hone, mem_radial_iff hd h.pos]
  simp [hz.le]

/-- **The punctured local disk is connected when `x` has fewer than two branches.** This closes
the two configurations `Schoenflies.IsLocalRadius.ball_diff_eq_iUnion_cone` excludes: there is
one sector, and it is the whole punctured disk. -/
theorem IsLocalRadius.isConnected_ball_diff_of_subsingleton (h : IsLocalRadius S x r)
    (hsub : (localDirs S x).Subsingleton) : IsConnected (ball x r \ S) := by
  rcases hsub.eq_empty_or_singleton with hzero | ⟨e, hone⟩
  · rw [h.ball_diff_eq_punctured hzero]
    exact isConnected_ball_diff_singleton h.pos
  · rw [h.ball_diff_eq_slit hone]
    exact isConnected_ball_diff_radial
      (isDirection_of_mem_localDirs (show e ∈ localDirs S x by rw [hone]; rfl)) h.pos

/-- The punctured local disk is open. `IsLocalRadius` does not say that `S` is closed, and does
not have to: inside the disk, `S` is a point together with finitely many closed segments. -/
theorem IsLocalRadius.isOpen_ball_diff (h : IsLocalRadius S x r)
    (hfin : (localDirs S x).Finite) : IsOpen (ball x r \ S) := by
  have hclosed : IsClosed (closedBall x r ∩ S) := by
    rw [h.closedBall_inter h.center_mem, insert_eq]
    exact isClosed_singleton.union
      (hfin.isClosed_biUnion fun e _ => (isCompact_segment _ _).isClosed)
  have heq : ball x r \ S = ball x r ∩ (closedBall x r ∩ S)ᶜ := by
    ext z
    simp only [mem_sdiff, mem_inter_iff, mem_compl_iff, mem_ball, mem_closedBall, not_and]
    exact and_congr_right fun hz => ⟨fun hnS _ => hnS, fun hf hS => hf hz.le hS⟩
  rw [heq]
  exact isOpen_ball.inter hclosed.isOpen_compl

/-! ### Adding a set the disk misses

The blueprint's "shrink the disk at `x` until it also misses the compact set `C`; the disk then
meets the *whole* skeleton in the finitely many radial segments". Once the disk is clear of `C`,
neither the membership criterion nor the set of local directions can tell `S` from `S ∪ C`. -/

/-- A set the closed disk misses contributes no local direction. -/
theorem localDirs_union_of_disjoint {C : Set Plane} (hr : 0 < r)
    (hC : Disjoint (closedBall x r) C) : localDirs (S ∪ C) x = localDirs S x := by
  refine subset_antisymm ?_ (localDirs_mono subset_union_left)
  rintro e ⟨he, t, ht, hsub⟩
  refine ⟨he, min t r, lt_min ht hr, fun w hw => ?_⟩
  -- Shorten the germ to fit inside the disk; there it cannot meet `C`.
  rw [← radial_inter_closedBall he (lt_min ht hr) (min_le_left t r)] at hw
  rcases hsub hw.1 with hwS | hwC
  · exact hwS
  · exact absurd hwC (Set.disjoint_left.1 hC
      (Metric.closedBall_subset_closedBall (min_le_right t r) hw.2))

/-- **A local radius survives adjoining a set the closed disk misses.** This is the step that
turns a local radius for the polygonal part of a skeleton into one for the whole skeleton. -/
theorem IsLocalRadius.union_of_disjoint {C : Set Plane} (h : IsLocalRadius S x r)
    (hC : Disjoint (closedBall x r) C) : IsLocalRadius (S ∪ C) x r := by
  refine ⟨h.pos, fun w hw => ?_⟩
  rw [localDirs_union_of_disjoint h.pos hC]
  refine ⟨?_, fun hcase => Or.inl ((h.2 w hw).2 hcase)⟩
  rintro (hwS | hwC)
  · exact (h.2 w hw).1 hwS
  · exact absurd hwC (Set.disjoint_left.1 hC (mem_closedBall.2 hw))

/-! ### The sectors of a local disk, at every point

The blueprint's "`B(x,r) \ |G|` is a finite union of open circular sectors" is delivered here
without the two-branch hypothesis, by naming the sectors as what they are proved to be in
`Schoenflies.IsLocalRadius.connectedComponentIn_eq_cone`: the connected components of the
punctured disk. With at least two branches each component *is* one of the cones
(`Schoenflies.cone_mem_localSectors`); with fewer there is exactly one component, the whole
punctured disk (`Schoenflies.localSectors_eq_of_subsingleton`). -/

/-- **The sectors of the punctured local disk at `x`**: its connected components.

Defined as a set of sets rather than as an indexed family, because the two degenerate
configurations have no natural index — the index in the generic case is a consecutive pair of
local directions, and there is no such pair when there are fewer than two of them. -/
noncomputable def localSectors (S : Set Plane) (x : Plane) (r : ℝ) : Set (Set Plane) :=
  (fun z => connectedComponentIn (ball x r \ S) z) '' (ball x r \ S)

theorem mem_localSectors (hz : z ∈ ball x r \ S) :
    connectedComponentIn (ball x r \ S) z ∈ localSectors S x r := ⟨z, hz, rfl⟩

theorem subset_ball_diff_of_mem_localSectors (hN : N ∈ localSectors S x r) :
    N ⊆ ball x r \ S := by
  obtain ⟨z, -, rfl⟩ := hN
  exact connectedComponentIn_subset _ _

/-- Each sector is connected — in particular nonempty. -/
theorem isConnected_of_mem_localSectors (hN : N ∈ localSectors S x r) : IsConnected N := by
  obtain ⟨z, hz, rfl⟩ := hN
  exact ⟨⟨z, mem_connectedComponentIn hz⟩, isPreconnected_connectedComponentIn⟩

/-- Each sector is open. -/
theorem isOpen_of_mem_localSectors (h : IsLocalRadius S x r) (hfin : (localDirs S x).Finite)
    (hN : N ∈ localSectors S x r) : IsOpen N := by
  obtain ⟨z, -, rfl⟩ := hN
  exact Plane.isOpen_connectedComponentIn (h.isOpen_ball_diff hfin)

/-- **The sectors cover the punctured disk.** No hypothesis: this is true of components. -/
theorem sUnion_localSectors : ⋃₀ localSectors S x r = ball x r \ S := by
  refine subset_antisymm ?_ fun w hw => ⟨_, mem_localSectors hw, mem_connectedComponentIn hw⟩
  rintro w ⟨N, hN, hw⟩
  exact subset_ball_diff_of_mem_localSectors hN hw

/-- **The sectors are pairwise disjoint**, so the cover is a partition. -/
theorem localSectors_pairwiseDisjoint : (localSectors S x r).PairwiseDisjoint id := by
  rintro _ ⟨z₁, -, rfl⟩ _ ⟨z₂, -, rfl⟩ hne
  simp only [Function.onFun, id]
  rw [Set.disjoint_left]
  intro w hw₁ hw₂
  exact hne ((connectedComponentIn_eq hw₁).trans (connectedComponentIn_eq hw₂).symm)

/-- **There are finitely many sectors.** With at least two branches each is a cone between a
consecutive pair of local directions, and there are finitely many such pairs; with fewer there
is exactly one sector. -/
theorem localSectors_finite (h : IsLocalRadius S x r) (hfin : (localDirs S x).Finite) :
    (localSectors S x r).Finite := by
  by_cases hsub : (localDirs S x).Subsingleton
  · refine Set.Finite.subset (Set.finite_singleton (ball x r \ S)) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact mem_singleton_iff.2 (subset_antisymm (connectedComponentIn_subset _ _)
      ((h.isConnected_ball_diff_of_subsingleton hsub).isPreconnected.subset_connectedComponentIn
        hz (subset_refl _)))
  · obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.1 hsub
    have h2 : ∃ a ∈ localDirs S x, ∃ b ∈ localDirs S x, a ≠ b := ⟨a, ha, b, hb, hab⟩
    refine Set.Finite.subset (Set.Finite.image
      (fun p : Plane × Plane => Plane.cone x (Plane.arcCCW p.1 p.2) r)
      (Plane.sectorPairs_finite hfin)) ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨p, hp, hzp⟩ := Set.mem_iUnion₂.1 ((h.ball_diff_eq_iUnion_cone hfin h2) ▸ hz)
    exact ⟨p, hp, (h.connectedComponentIn_eq_cone hfin h2 (Plane.mem_sectorPairs_iff.1 hp)
      hzp).symm⟩

/-- With at least two branches, every cone between consecutive local directions is a sector. -/
theorem cone_mem_localSectors (h : IsLocalRadius S x r) (hfin : (localDirs S x).Finite)
    (h2 : ∃ a ∈ localDirs S x, ∃ b ∈ localDirs S x, a ≠ b) {e w : Plane}
    (hp : Plane.IsSectorPair (localDirs S x) e w) :
    Plane.cone x (Plane.arcCCW e w) r ∈ localSectors S x r := by
  obtain ⟨z, hz⟩ := (h.isConnected_cone hp).nonempty
  exact ⟨z, h.cone_subset_ball_diff hp hz, h.connectedComponentIn_eq_cone hfin h2 hp hz⟩

/-- With fewer than two branches there is exactly one sector: the whole punctured disk. -/
theorem localSectors_eq_of_subsingleton (h : IsLocalRadius S x r)
    (hfin : (localDirs S x).Finite) (hsub : (localDirs S x).Subsingleton) :
    localSectors S x r = {ball x r \ S} := by
  obtain ⟨w, hwb, hwS⟩ := h.exists_mem_ball_diff hfin
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact mem_singleton_iff.2 (subset_antisymm (connectedComponentIn_subset _ _)
      ((h.isConnected_ball_diff_of_subsingleton hsub).isPreconnected.subset_connectedComponentIn
        hz (subset_refl _)))
  · rintro _ rfl
    refine ⟨w, ⟨hwb, hwS⟩, subset_antisymm (connectedComponentIn_subset _ _) ?_⟩
    exact (h.isConnected_ball_diff_of_subsingleton hsub).isPreconnected.subset_connectedComponentIn
      ⟨hwb, hwS⟩ (subset_refl _)

/-- **The access sector, with no hypothesis on the number of branches.** The straight segment
from `x` to a point `y` of the punctured disk lies in `y`'s own sector, so the sector is reached
from `x` without leaving it.

The sector is named — it is `connectedComponentIn (ball x r \ S) y`, a member of
`Schoenflies.localSectors` by `Schoenflies.mem_localSectors` — rather than packaged in an `∃`,
so a consumer can speak about it before producing it. -/
theorem IsLocalRadius.openSegment_subset_connectedComponentIn (h : IsLocalRadius S x r)
    (hy : y ∈ ball x r) (hyS : y ∉ S) :
    openSegment ℝ x y ⊆ connectedComponentIn (ball x r \ S) y := by
  -- The half-open segment `(x, y]` is connected, contains `y`, and misses `S`.
  have hTsub : AffineMap.lineMap x y '' Ioc (0 : ℝ) 1 ⊆ ball x r \ S := by
    rintro w ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    rcases eq_or_lt_of_le hθ1 with rfl | hlt
    · rw [AffineMap.lineMap_apply_one]; exact ⟨hy, hyS⟩
    · exact h.openSegment_subset_ball_diff hy hyS
        (by rw [openSegment_eq_image_lineMap]; exact ⟨θ, ⟨hθ0, hlt⟩, rfl⟩)
  have hconn : IsPreconnected (AffineMap.lineMap x y '' Ioc (0 : ℝ) 1) :=
    ((convex_Ioc (0 : ℝ) 1).affine_image (AffineMap.lineMap x y)).isPreconnected
  have hyT : y ∈ AffineMap.lineMap x y '' Ioc (0 : ℝ) 1 :=
    ⟨1, ⟨zero_lt_one, le_refl 1⟩, AffineMap.lineMap_apply_one x y⟩
  refine subset_trans ?_ (hconn.subset_connectedComponentIn hyT hTsub)
  rw [openSegment_eq_image_lineMap]
  exact Set.image_mono Ioo_subset_Ioc_self

/-! ### `lem:cellulation-invariants`(i), as a hypothesis

The only thing assumed in this module. It is *not* a restatement of the goal: it speaks about
the cells of a cellulation, an object that has no Lean definition yet, and it is exactly the
invariant that another module is proving by induction over the two elementary operations. -/

/-- **`lem:cellulation-invariants`(i)** for a family `cells` of open 2-cells whose skeleton is
`K`: *a connected set disjoint from the skeleton lies in a single open 2-cell.*

Stated in the "meets, hence contained" reading, which is the form the proof of
`lem:polygonal-side-accessibility` uses and which packages the word *single* — with the usual
`∃`-reading one still has to know that distinct 2-cells are disjoint before concluding that the
cell found is the prescribed one. It is discharged by
`Schoenflies.cellsAbsorb_of_isComponent` (each 2-cell is a connected component of the
complement of the skeleton, which is what invariant (i) asserts) or, when the cells live inside
an ambient region whose frontier belongs to the skeleton, by
`Schoenflies.cellsAbsorb_of_isComponent_in`. -/
def CellsAbsorb (K : Set Plane) (cells : Set (Set Plane)) : Prop :=
  ∀ N : Set Plane, IsPreconnected N → Disjoint N K → ∀ R ∈ cells, (N ∩ R).Nonempty → N ⊆ R

/-- A connected set that misses the frontier of an open set and meets it lies inside it. -/
theorem subset_of_isPreconnected_of_frontier_disjoint (hQ : IsOpen Q) (hN : IsPreconnected N)
    (hfr : Disjoint N (frontier Q)) (hmeet : (N ∩ Q).Nonempty) : N ⊆ Q := by
  have hcover : N ⊆ Q ∪ (closure Q)ᶜ := by
    intro w hw
    by_cases hwQ : w ∈ Q
    · exact Or.inl hwQ
    · refine Or.inr fun hcl => Set.disjoint_left.1 hfr hw ?_
      rw [hQ.frontier_eq]
      exact ⟨hcl, hwQ⟩
  have hempty : ¬ (N ∩ (closure Q)ᶜ).Nonempty := by
    intro hne
    obtain ⟨w, -, hwQ, hwc⟩ :=
      hN Q (closure Q)ᶜ hQ isClosed_closure.isOpen_compl hcover hmeet hne
    exact hwc (subset_closure hwQ)
  intro w hw
  rcases hcover hw with hq | hc
  · exact hq
  · exact absurd ⟨w, hw, hc⟩ hempty

/-- **The discharger for `Schoenflies.CellsAbsorb`**: the 2-cells are the connected components
of the complement of the skeleton. That is the content of `lem:cellulation-invariants`(i). -/
theorem cellsAbsorb_of_isComponent {cells : Set (Set Plane)}
    (h : ∀ R ∈ cells, ∃ z, R = connectedComponentIn Kᶜ z) : CellsAbsorb K cells := by
  rintro N hN hdisj R hR ⟨w, hwN, hwR⟩
  obtain ⟨z, rfl⟩ := h R hR
  have hNK : N ⊆ Kᶜ := fun v hv => Set.disjoint_left.1 hdisj hv
  rw [connectedComponentIn_eq hwR]
  exact hN.subset_connectedComponentIn hwN hNK

/-- **The discharger on the target side**: the 2-cells are the connected components of what is
left of an ambient open region `Q` after the skeleton is removed, and the frontier of `Q`
belongs to the skeleton. The second clause is what stops a sector from leaking out of `Q`; in
the blueprint it is `thm:polygonal-jordan` applied to the square boundary, and here it is
`Schoenflies.subset_of_isPreconnected_of_frontier_disjoint`. -/
theorem cellsAbsorb_of_isComponent_in (hQ : IsOpen Q) (hQK : frontier Q ⊆ K)
    {cells : Set (Set Plane)}
    (h : ∀ R ∈ cells, R ⊆ Q ∧ ∃ z, R = connectedComponentIn (Q \ K) z) : CellsAbsorb K cells := by
  rintro N hN hdisj R hR ⟨w, hwN, hwR⟩
  obtain ⟨hRQ, z, rfl⟩ := h R hR
  have hNQ : N ⊆ Q := subset_of_isPreconnected_of_frontier_disjoint hQ hN
    (hdisj.mono_right hQK) ⟨w, hwN, hRQ hwR⟩
  rw [connectedComponentIn_eq hwR]
  exact hN.subset_connectedComponentIn hwN
    fun v hv => ⟨hNQ hv, Set.disjoint_left.1 hdisj hv⟩

/-- The frontier of an open axis-parallel square lies in the square's boundary. This is how the
hypothesis "the boundary of `Q` is part of the skeleton" is checked on the target side. -/
theorem frontier_openSquare_subset (c : Plane) (s : ℝ) :
    frontier (Plane.openSquare c s) ⊆ Plane.closedSquare c s \ Plane.openSquare c s := by
  have hsub : Plane.openSquare c s ⊆ Plane.closedSquare c s := by
    intro w hw
    simp only [Plane.openSquare, mem_ofPred_eq] at hw
    simp only [Plane.closedSquare, mem_ofPred_eq]
    exact hw.le
  rw [(Plane.isOpen_openSquare c s).frontier_eq]
  exact Set.sdiff_subset_sdiff_left
    ((Plane.isClosed_closedSquare c s).closure_subset_iff.2 hsub)

end Schoenflies

/-! ## `lem:polygonal-side-accessibility` -/

namespace Graph

open Schoenflies

variable {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane}
variable {C F K Q : Set Plane} {cells : Set (Set Plane)} {x y : Plane} {r ε : ℝ}

/-! ### The sector decomposition for a finite polygonal plane graph

`lem:local-skeleton-structure`'s last clause, "consequently `B(x,r) \ |G|` is a finite union of
open circular sectors", now holds at *every* point of `|G|`: at a point with at least two local
branches the sectors are the cones of `Schoenflies.IsLocalRadius.ball_diff_eq_iUnion_cone`, and
at the two degenerate points there is a single one. -/

/-- **The disk meets the whole skeleton in the finitely many radial segments.** The blueprint's
first step in `lem:polygonal-side-accessibility`: at a point of the polygonal graph off the
compact wild set `C`, a small enough disk is a local disk for `|G| ∪ C`, not merely for `|G|`.

Not used below — the accessibility proof works with `|G|` inside the disk and disposes of `C`
by disjointness — but it is the blueprint sentence, and a consumer wanting the sectors of the
*whole* skeleton wants this. -/
theorem IsDrawing.exists_isLocalRadius_union [G.Finite] (h : IsDrawing G drawing)
    (hpoly : ∀ e ∈ E(G), IsPolygonal (edgeArc drawing e)) (hC : IsCompact C)
    (hx : x ∈ pointSet G drawing) (hxC : x ∉ C) :
    ∃ r, IsLocalRadius (pointSet G drawing ∪ C) x r := by
  obtain ⟨r₀, hr₀⟩ := h.exists_isLocalRadius hpoly hx
  obtain ⟨ρ, hρ, hballC⟩ :=
    Schoenflies.Plane.exists_ball_subset_diff isOpen_univ hC ⟨mem_univ x, hxC⟩
  refine ⟨min r₀ (ρ / 2),
    (hr₀.mono (lt_min hr₀.pos (by linarith)) (min_le_left _ _)).union_of_disjoint ?_⟩
  refine Set.disjoint_left.2 fun w hw => ?_
  refine (hballC (mem_ball.2 ?_)).2
  have h1 := mem_closedBall.1 hw
  have h2 : min r₀ (ρ / 2) ≤ ρ / 2 := min_le_right _ _
  linarith

/-- **There are finitely many sectors at every point of `|G|`.** -/
theorem IsDrawing.localSectors_finite [G.Finite] (h : IsDrawing G drawing)
    (hpoly : ∀ e ∈ E(G), IsPolygonal (edgeArc drawing e))
    (hr : IsLocalRadius (pointSet G drawing) x r) :
    (localSectors (pointSet G drawing) x r).Finite :=
  Schoenflies.localSectors_finite hr (h.finite_localDirs hpoly x)

/-- **Every sector at a point of `|G|` is open.** -/
theorem IsDrawing.isOpen_of_mem_localSectors [G.Finite] (h : IsDrawing G drawing)
    (hpoly : ∀ e ∈ E(G), IsPolygonal (edgeArc drawing e))
    (hr : IsLocalRadius (pointSet G drawing) x r) {N : Set Plane}
    (hN : N ∈ localSectors (pointSet G drawing) x r) : IsOpen N :=
  Schoenflies.isOpen_of_mem_localSectors hr (h.finite_localDirs hpoly x) hN

/-- **Each sector lies in a single face**, namely the face of any of its points. This is the
clause `Graph.exists_access_sector` proves under the two-branch hypothesis, here with none — and
in fact with no hypothesis on the radius either, since a component of the punctured disk is a
connected subset of the exterior whatever the radius. -/
theorem localSector_subset_face (hy : y ∈ ball x r) (hyE : y ∈ exterior G drawing) :
    connectedComponentIn (ball x r \ pointSet G drawing) y ⊆ face G drawing y :=
  isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn ⟨hy, hyE⟩)
    fun _ hw => (connectedComponentIn_subset _ _ hw).2

/-- **At least one sector lies in `F`.** The clause of `lem:polygonal-side-accessibility` that
`Graph.exists_access_sector` was credited with and does not prove: the sector containing a point
`y` of the 2-cell `F` lies wholly inside `F`.

The reasoning is the blueprint's, once the disk has been shrunk below the distance to the wild
set `C`: the sector is connected and misses the whole skeleton `K = |G| ∪ C`, so by
`lem:cellulation-invariants`(i) it lies in a single 2-cell, and that cell is `F` because the
sector meets `F` at `y`. -/
theorem localSector_subset_cell (hK : K = pointSet G drawing ∪ C)
    (hcells : CellsAbsorb K cells) (hF : F ∈ cells)
    (hballC : Disjoint (ball x r) C) (hy : y ∈ ball x r) (hyF : y ∈ F)
    (hyS : y ∉ pointSet G drawing) :
    connectedComponentIn (ball x r \ pointSet G drawing) y ⊆ F := by
  refine hcells _ isPreconnected_connectedComponentIn ?_ F hF
    ⟨y, mem_connectedComponentIn ⟨hy, hyS⟩, hyF⟩
  rw [Set.disjoint_left]
  intro w hw hwK
  have hwd := connectedComponentIn_subset _ _ hw
  rcases hK ▸ hwK with hwP | hwC
  · exact hwd.2 hwP
  · exact Set.disjoint_left.1 hballC hwd.1 hwC

/-- **The access segment of `lem:polygonal-side-accessibility`, with a prescribed length
bound.** Let `G` be a finite plane graph with polygonal edges, `C` a compact set — the wild
outer curve — and `K = |G| ∪ C` the whole skeleton. Let `F` be an open 2-cell, and `x` a point
at which `F` accumulates, lying off `C`. Then arbitrarily near `x` there is a point `y` of `F`
whose straight segment from `x` lies, apart from `x` itself, inside `F`.

The straight segment is exported rather than the accessibility predicate, because the later
shrinking-star arguments need the access arc to be short; `PolyAccessible` follows in
`Graph.polygonal_side_accessibility`.

The proof is the blueprint's. Shrink the disk at `x` below the distance to `C`, so that inside
it the whole skeleton is `|G|`; then the punctured disk is the union of the sectors of
`Schoenflies.localSectors`, each of them connected and disjoint from the skeleton, and the one
containing `y` lies in a single 2-cell by the assumed `lem:cellulation-invariants`(i). That cell
is `F`, because the sector meets `F` at `y`. When `x` is not on `|G|` at all — which the
statement does not exclude, since `x` need only be a limit of points of `F` — the disk misses
the skeleton entirely and is itself the access region.

The sector is named as the connected component of `y` in the punctured disk, so no hypothesis
on the number of local branches at `x` is needed anywhere. -/
theorem exists_access_segment [G.Finite] (h : IsDrawing G drawing)
    (hpoly : ∀ e ∈ E(G), IsPolygonal (edgeArc drawing e))
    (hC : IsCompact C) (hK : K = pointSet G drawing ∪ C)
    (hcells : CellsAbsorb K cells) (hF : F ∈ cells) (hFK : Disjoint F K)
    (hx : x ∈ closure F) (hxC : x ∉ C) (hε : 0 < ε) :
    ∃ y, y ∈ F ∧ y ≠ x ∧ dist y x < ε ∧ openSegment ℝ x y ⊆ F := by
  -- A disk about `x` missing the wild curve (`lem:compact-separation`(c)).
  obtain ⟨ρ, hρ, hballC⟩ :=
    Schoenflies.Plane.exists_ball_subset_diff isOpen_univ hC ⟨mem_univ x, hxC⟩
  by_cases hxP : x ∈ pointSet G drawing
  · -- `x` is on the polygonal skeleton: shrink to a local radius as well.
    obtain ⟨r₀, hr₀⟩ := h.exists_isLocalRadius hpoly hxP
    have hrpos : 0 < min (min r₀ ρ) ε := lt_min (lt_min hr₀.pos hρ) hε
    have hr : IsLocalRadius (pointSet G drawing) x (min (min r₀ ρ) ε) :=
      hr₀.mono hrpos ((min_le_left _ _).trans (min_le_left _ _))
    -- `x` lies on the skeleton, so it is not in the 2-cell.
    have hxF : x ∉ F := fun hmem =>
      Set.disjoint_left.1 hFK hmem (by rw [hK]; exact Or.inl hxP)
    obtain ⟨y, hyF, hdist⟩ := Metric.mem_closure_iff.1 hx _ hrpos
    have hyx : y ≠ x := fun hh => hxF (hh ▸ hyF)
    have hyball : y ∈ ball x (min (min r₀ ρ) ε) := by rw [mem_ball, dist_comm]; exact hdist
    have hyS : y ∉ pointSet G drawing := fun hmem =>
      Set.disjoint_left.1 hFK hyF (by rw [hK]; exact Or.inl hmem)
    -- The sector of `y`: its component in the punctured disk.
    have hdisjC : Disjoint (ball x (min (min r₀ ρ) ε)) C :=
      Set.disjoint_left.2 fun w hw =>
        (hballC (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hw)).2
    have hNF : connectedComponentIn (ball x (min (min r₀ ρ) ε) \ pointSet G drawing) y ⊆ F :=
      localSector_subset_cell hK hcells hF hdisjC hyball hyF hyS
    exact ⟨y, hyF, hyx,
      lt_of_lt_of_le (by rw [dist_comm]; exact hdist) (min_le_right _ _),
      (hr.openSegment_subset_connectedComponentIn hyball hyS).trans hNF⟩
  · -- `x` is off the polygonal skeleton: a whole disk about it misses the skeleton.
    obtain ⟨ρ', hρ', hballP⟩ := Schoenflies.Plane.exists_ball_subset_diff isOpen_univ
      h.isCompact_pointSet ⟨mem_univ x, hxP⟩
    have hrpos : 0 < min (min ρ ρ') ε := lt_min (lt_min hρ hρ') hε
    have hbK : Disjoint (ball x (min (min ρ ρ') ε)) K := by
      rw [Set.disjoint_left]
      intro w hw hwK
      rcases hK ▸ hwK with hwP | hwC
      · exact (hballP (Metric.ball_subset_ball
          ((min_le_left _ _).trans (min_le_right _ _)) hw)).2 hwP
      · exact (hballC (Metric.ball_subset_ball
          ((min_le_left _ _).trans (min_le_left _ _)) hw)).2 hwC
    obtain ⟨w, hwF, hwdist⟩ := Metric.mem_closure_iff.1 hx _ hrpos
    have hsub : ball x (min (min ρ ρ') ε) ⊆ F :=
      hcells _ (convex_ball x _).isPreconnected hbK F hF
        ⟨w, by rw [mem_ball, dist_comm]; exact hwdist, hwF⟩
    -- Any short segment out of `x` will do.
    set d : Plane := Plane.mk 1 0 with hddef
    have hd : Plane.IsDirection d := isDirection_mk_one_zero
    have hsm : x + (min (min ρ ρ') ε / 2) • d - x = (min (min ρ ρ') ε / 2) • d := by module
    have hdd : dist (x + (min (min ρ ρ') ε / 2) • d) x = min (min ρ ρ') ε / 2 := by
      rw [dist_eq_norm, hsm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < min (min ρ ρ') ε / 2), hd.norm, mul_one]
    have hyball : x + (min (min ρ ρ') ε / 2) • d ∈ ball x (min (min ρ ρ') ε) := by
      rw [mem_ball, hdd]; linarith
    have hshort : dist (x + (min (min ρ ρ') ε / 2) • d) x < ε := by
      have h1 : min (min ρ ρ') ε ≤ ε := min_le_right _ _
      rw [hdd]; linarith
    refine ⟨x + (min (min ρ ρ') ε / 2) • d, hsub hyball, ?_, hshort, ?_⟩
    · intro hh
      have h0 : (min (min ρ ρ') ε / 2) • d = 0 := by rw [← hsm, hh, sub_self]
      rcases smul_eq_zero.1 h0 with h' | h'
      · exact absurd h' (by positivity)
      · exact hd.ne_zero h'
    · exact ((openSegment_subset_segment ℝ _ _).trans
        ((convex_ball x _).segment_subset (mem_ball_self hrpos) hyball)).trans hsub

/-- **`lem:polygonal-side-accessibility`, source side.** A boundary point of a 2-cell `F` of a
finite cellulation, lying off the wild outer curve `C`, is polygonally accessible from `F`.

`x ∈ closure F` is assumed rather than `x ∈ frontier F`: the proof never uses `x ∉ F`, and the
weaker hypothesis is what a consumer holding a limit of points of `F` actually has. -/
theorem polygonal_side_accessibility [G.Finite] (h : IsDrawing G drawing)
    (hpoly : ∀ e ∈ E(G), IsPolygonal (edgeArc drawing e))
    (hC : IsCompact C) (hK : K = pointSet G drawing ∪ C)
    (hcells : CellsAbsorb K cells) (hF : F ∈ cells) (hFK : Disjoint F K)
    (hx : x ∈ closure F) (hxC : x ∉ C) :
    PolyAccessible F x := by
  obtain ⟨y, hyF, -, -, hseg⟩ :=
    exists_access_segment h hpoly hC hK hcells hF hFK hx hxC one_pos
  exact PolyAccessible.of_openSegment hyF hseg

/-- **`lem:polygonal-side-accessibility`, target side.** On the target every edge is polygonal,
including every outer edge, so there is no wild set to avoid; but the 2-cells only fill an
ambient region `Q` whose frontier belongs to the skeleton, and a sector at a boundary point of
`Q` may lie outside `Q` and belong to no cell. That is exactly what
`Schoenflies.cellsAbsorb_of_isComponent_in` handles. -/
theorem polygonal_side_accessibility_target [G.Finite] (h : IsDrawing G drawing)
    (hpoly : ∀ e ∈ E(G), IsPolygonal (edgeArc drawing e))
    (hQ : IsOpen Q) (hQK : frontier Q ⊆ pointSet G drawing)
    (hcell : ∀ R ∈ cells, R ⊆ Q ∧
      ∃ z, R = connectedComponentIn (Q \ pointSet G drawing) z)
    (hF : F ∈ cells) (hx : x ∈ closure F) :
    PolyAccessible F x := by
  have hFK : Disjoint F (pointSet G drawing) := by
    obtain ⟨-, z, hz⟩ := hcell F hF
    exact Set.disjoint_left.2 fun w hw =>
      (connectedComponentIn_subset (Q \ pointSet G drawing) z (hz ▸ hw)).2
  exact polygonal_side_accessibility h hpoly isCompact_empty (union_empty _).symm
    (cellsAbsorb_of_isComponent_in hQ hQK hcell) hF hFK hx (notMem_empty x)

/-- `Graph.polygonal_side_accessibility_target` with the ambient region the open square. The
blueprint gets "a sector meeting `F` lies in `Q°`" from `thm:polygonal-jordan` applied to the
square boundary; here it comes from `Schoenflies.frontier_openSquare_subset` and the clopen
argument in `Schoenflies.subset_of_isPreconnected_of_frontier_disjoint`, so the polygonal Jordan
theorem is not needed. -/
theorem polygonal_side_accessibility_square [G.Finite] (h : IsDrawing G drawing)
    (hpoly : ∀ e ∈ E(G), IsPolygonal (edgeArc drawing e)) (c : Plane) (s : ℝ)
    (hS : Plane.closedSquare c s \ Plane.openSquare c s ⊆ pointSet G drawing)
    (hcell : ∀ R ∈ cells, R ⊆ Plane.openSquare c s ∧
      ∃ z, R = connectedComponentIn (Plane.openSquare c s \ pointSet G drawing) z)
    (hF : F ∈ cells) (hx : x ∈ closure F) :
    PolyAccessible F x :=
  polygonal_side_accessibility_target h hpoly (Plane.isOpen_openSquare c s)
    ((frontier_openSquare_subset c s).trans hS) hcell hF hx

end Graph
end
-- ====== end DifferentialGeometry/External/Schoenflies/SkeletonAccess.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/RealizeSplit.lean ======
section


/-!
# Realizing a 2-cell split

`Schoenflies/CellulationInvariants.lean` proves the *step* theorems of the second elementary
operation: given a realization `R'` of `S.splitFace d` standing in the relation
`SplitData.IsCrosscutSplit` to a realization `R` of `S`, the two invariants of
`lem:cellulation-invariants` propagate. Nothing built such an `R'`. This module does.

## Blueprint

* `def:generated-structure`, operation 2 — the 2-cell split whose realization is constructed
  here.
* `lem:cellulation-invariants` (i), (vii) — the invariants that
  `SplitData.IsCrosscutSplit.isCellDecomposition_and_isFaceJordan` derives from the output of
  this module.
* `thm:general-crosscut` (`Schoenflies.crosscut_theorem`) — what turns the constructed ear into
  the two new open 2-cells; it is applied inside `IsCrosscutSplit.isRefinement`, and this module
  supplies its hypotheses.

## What is constructed

* `Schoenflies.CellStructure.SplitData.EarCrosscut` — the geometric input: an assignment of
  points to the ear's vertices and of parametrizations to the ear's edges, drawing the ear as a
  polygonal crosscut of the realized open 2-cell.
* `Schoenflies.CellStructure.SplitData.realize` — the realization of `S.splitFace d` built from
  `R` and such an ear. It is a `def` with lemmas, not an existential: `splitPos`,
  `splitDrawing`, `splitCell` are its three components, each with its own reduction lemmas
  (`splitCell_face₁`, `splitCell_of_mem_cells`, `splitCell_earVertex`, `splitCell_earEdge`, …),
  and `realize_pos` / `realize_drawing` / `realize_cell` connect them to the record.
* `Schoenflies.CellStructure.SplitData.isCrosscutSplit_realize` — the constructed realization
  stands in the relation `IsCrosscutSplit` to `R`. Composed with
  `IsCrosscutSplit.isCellDecomposition_and_isFaceJordan` this is the full induction step.

## What is assumed, and who discharges it

`realize` itself asks only for `EarCrosscut`, whose six fields — `pos_source`, `pos_target`,
`injOn`, `isDrawing`, `subset_face`, `polygonal` — say that the ear is drawn as a simple
polygonal arc from `R.pos d.source` to `R.pos d.target` whose interior lies in the open 2-cell,
plus the seventh, `disjoint_skeleton`, which is a fact about `R` alone and is discharged by
`Realization.disjoint_cell_skeletonSet` from assertion (i). A producer that starts from
`Schoenflies.exists_crosscut_of_polyAccessible` — a polygonal arc inside the face with both
ends on its boundary — and cuts that arc into the ear's edges has all seven in hand.

`isCrosscutSplit_realize` asks in addition only for `R.IsCellDecomposition D` and
`R.IsFaceJordan`.

It used to ask for a third thing — that the two boundary paths of the split 2-cell share nothing
but their two ends — because `SplitData` did not imply it: its field `paths_disjoint` forbade
the two paths a common *edge* but said nothing about a common interior *vertex*, and with a
common interior vertex the two realized paths meet in a third point, so the `IsCutPair` clause
of `IsCrosscutSplit` is false. That gap has since been closed at the source: `SplitData` now
carries `paths_meet` and derives `paths_disjoint` from it. What follows is the record of a
condition that
producer of the `SplitData` chooses them (as the two arcs of one boundary cycle) and so can
supply it. If a later wave prefers it as a field of `SplitData`, that is the right place for it.

## The general lemmas this needed

Three facts about drawings and paths had no home on `main` and are proved here in the root
`Graph` namespace. If a second consumer appears they belong in `Schoenflies/Graph/`:

* `Graph.IsPath.map`, `Graph.walkVertices_map`, `Graph.IsPathGraph.map` — a path pushes forward
  along an injective relabelling of the vertices. `Graph.IsWalk.map` was already on `main` (in
  `Schoenflies/CombinatorialInvariance.lean`); the path version needs the injectivity, because
  the freshness clause is a *non*-membership.
* `Graph.IsDrawing.isArcBetween_walkPointSet` — **the point set of a drawn path is a simple
  arc between its two ends.** This is the workhorse: it is what makes the realized ear an arc
  (so `IsCrosscut` applies) and what makes each realized boundary path an arc (so `IsCutPair`
  applies). The induction is on `Graph.IsPath`, and the freshness clause of a path is exactly
  what rules out the returning point that would break `IsArcBetween.concatenate`.
-/

open Set Schoenflies
open scoped Graph

namespace Graph

/-! ### Pushing a path forward along a relabelling -/

section Map

variable {α α' β : Type*} {G : Graph α β} {f : α → α'} {u v : α} {W : List β}

theorem coveredVertices_map (f : α → α') :
    (G.map f).coveredVertices W = f '' G.coveredVertices W := by
  ext x
  simp only [mem_coveredVertices_iff, map_inc, Set.mem_image]
  constructor
  · rintro ⟨e, he, v, hv, rfl⟩
    exact ⟨v, ⟨e, he, hv⟩, rfl⟩
  · rintro ⟨v, ⟨e, he, hv⟩, rfl⟩
    exact ⟨e, he, v, hv, rfl⟩

theorem walkVertices_map (f : α → α') (u : α) (W : List β) :
    (G.map f).walkVertices (f u) W = f '' G.walkVertices u W := by
  rw [walkVertices, walkVertices, coveredVertices_map, Set.image_insert_eq]

/-- **A path pushes forward along an injective relabelling.** Unlike `Graph.IsWalk.map` this
needs the injectivity: the freshness clause is a non-membership, and only an injective map
reflects it. -/
theorem IsPath.map (hf : InjOn f V(G)) (h : G.IsPath u W v) : (G.map f).IsPath (f u) W (f v) := by
  induction h with
  | nil hx => exact .nil (by simpa using Set.mem_image_of_mem f hx)
  | @cons u w v e W hl hW hfresh ih =>
    refine .cons (hl.map f) ih ?_
    rw [walkVertices_map]
    rintro ⟨z, hz, hzf⟩
    have hzV : z ∈ V(G) := walkVertices_subset_vertexSet hW.isWalk.left_mem hz
    exact hfresh (hf hzV hl.left_mem hzf ▸ hz)

/-- Relabelling commutes with the union. Both sides resolve a shared edge name in favour of
the left-hand graph, and `Graph.map` keeps the edge set, so the two resolutions agree. -/
theorem map_union (G H : Graph α β) (f : α → α') :
    (G.union H).map f = (G.map f).union (H.map f) := by
  refine Graph.ext (by simp [Set.image_union]) fun e x y => ?_
  simp only [map_isLink, union_isLink, Relation.map_apply, edgeSet_map]
  constructor
  · rintro ⟨a, b, hab | ⟨he, hab⟩, rfl, rfl⟩
    · exact Or.inl ⟨a, b, hab, rfl, rfl⟩
    · exact Or.inr ⟨he, a, b, hab, rfl, rfl⟩
  · rintro (⟨a, b, hab, rfl, rfl⟩ | ⟨he, a, b, hab, rfl, rfl⟩)
    · exact ⟨a, b, Or.inl hab, rfl, rfl⟩
    · exact ⟨a, b, Or.inr ⟨he, hab⟩, rfl, rfl⟩

theorem IsPathGraph.map {P : Graph α β} (hf : InjOn f V(P)) (h : P.IsPathGraph u W v) :
    (P.map f).IsPathGraph (f u) W (f v) where
  isPath := h.isPath.map hf
  edgeSet_eq := by rw [edgeSet_map]; exact h.edgeSet_eq
  vertexSet_eq := by rw [vertexSet_map, walkVertices_map, h.vertexSet_eq]

end Map

section Drawing

variable {β : Type*} {H K : Graph Plane β} {drw : β → ℝ → Plane}

/-! ### The point set of a drawn path

`Graph.pointSet` reads the vertex set and the edge set of a graph. Along a walk both are read
off the list instead, and that is the form the induction below runs on. -/

/-- The point set a walk occupies: the vertices it visits together with the arcs of its
edges. For a path graph this is the whole of `Graph.pointSet` (`walkPointSet_eq_pointSet`). -/
def walkPointSet (H : Graph Plane β) (drw : β → ℝ → Plane) (u : Plane) (W : List β) : Set Plane :=
  H.walkVertices u W ∪ ⋃ e ∈ ({e | e ∈ W} : Set β), edgeArc drw e

theorem walkPointSet_eq_pointSet {u v : Plane} {W : List β} (h : H.IsPathGraph u W v) :
    walkPointSet H drw u W = pointSet H drw := by
  rw [walkPointSet, pointSet, h.vertexSet_eq, h.edgeSet_eq]

theorem walkPointSet_nil (u : Plane) : walkPointSet H drw u ([] : List β) = {u} := by
  rw [walkPointSet, walkVertices_nil]
  simp

/-- Peeling the first step off a walk peels its arc off the point set. The vertex the step
departs from is an end of that arc, which is why nothing is left behind. -/
theorem walkPointSet_cons (hD : IsDrawing H drw) {e : β} {u w : Plane} {W : List β}
    (hl : H.IsLink e u w) :
    walkPointSet H drw u (e :: W) = edgeArc drw e ∪ walkPointSet H drw w W := by
  have hu : u ∈ edgeArc drw e := (hD.edge_isArcBetween hl).left_mem
  have hset : ({f | f ∈ e :: W} : Set β) = insert e {f | f ∈ W} := by
    ext f; simp [List.mem_cons]
  rw [walkPointSet, walkPointSet, walkVertices_cons hl, hset, Set.biUnion_insert]
  refine Set.Subset.antisymm ?_ ?_
  · rintro z (hz | hz)
    · rcases hz with rfl | hz
      · exact Or.inl hu
      · exact Or.inr (Or.inl hz)
    · rcases hz with hz | hz
      · exact Or.inl hz
      · exact Or.inr (Or.inr hz)
  · rintro z (hz | hz | hz)
    · exact Or.inr (Or.inl hz)
    · exact Or.inl (Or.inr hz)
    · exact Or.inr (Or.inr hz)

/-- **The point set of a drawn path is a simple arc between its two ends.**

The two pieces glued at each step are the arc of the first edge and the point set of the rest
of the path, and `IsArcBetween.concatenate` asks that they meet only at the vertex between
them. That is precisely the freshness clause of `Graph.IsPath`: the vertex the path departs
from is not among those the rest of it visits, and every point the first arc shares with the
rest of the drawing is a vertex the rest visits — a vertex by `vertex_mem_edgeArc` if it is
one of the rest's vertices, and by `edge_inter` if it lies on one of the rest's arcs. -/
theorem IsDrawing.isArcBetween_walkPointSet (hD : IsDrawing H drw) :
    ∀ {u v : Plane} {W : List β}, H.IsPath u W v → u ≠ v →
      IsArcBetween (walkPointSet H drw u W) u v := by
  intro u v W hp
  induction hp with
  | nil => exact fun h => absurd rfl h
  | @cons u w v e W hl hW hfresh ih =>
    intro _
    rw [walkPointSet_cons hD hl]
    have harc : IsArcBetween (edgeArc drw e) u w := hD.edge_isArcBetween hl
    by_cases hwv : w = v
    · subst hwv
      rw [hW.eq_nil_of_eq, walkPointSet_nil,
        Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.2 harc.right_mem)]
      exact harc
    · refine harc.concatenate (ih hwv) ?_
      intro z hz hz'
      -- every point the first arc shares with the rest is a vertex the rest visits
      have hzw : z ∈ H.walkVertices w W := by
        rcases hz' with hz' | hz'
        · exact hz'
        · obtain ⟨f, hf, hzf⟩ := Set.mem_iUnion₂.1 hz'
          have hfe : e ≠ f := by
            rintro rfl
            exact (List.nodup_cons.1 (IsPath.cons hl hW hfresh).nodup).1 hf
          exact mem_walkVertices_of_mem_covered ⟨f, hf,
            (hD.edge_inter hl.edge_mem (hW.isWalk.edge_mem hf) hfe hz hzf).2.2⟩
      have hzV : z ∈ V(H) := walkVertices_subset_vertexSet hW.isWalk.left_mem hzw
      rcases hD.vertex_mem_edgeArc hl hzV hz with rfl | rfl
      · exact absurd hzw hfresh
      · rfl

theorem IsDrawing.isArcBetween_pointSet (hD : IsDrawing H drw) {u v : Plane} {W : List β}
    (h : H.IsPathGraph u W v) (huv : u ≠ v) : IsArcBetween (pointSet H drw) u v := by
  rw [← walkPointSet_eq_pointSet h]
  exact hD.isArcBetween_walkPointSet h.isPath huv

end Drawing

end Graph

namespace Schoenflies

namespace CellStructure

variable {γ : Type*} {S : CellStructure γ}

/-! ## What a realization does to a walk

Two facts about an existing realization, both of the shape "the realized cells of a piece of
the skeleton occupy the point set that piece of the drawing occupies". They are what let the
crosscut theorem, which speaks of point sets, be fed from the cell structure, which speaks of
cells. -/

namespace Realization

variable (R : S.Realization)

theorem walkVertices_graph (u : γ) (W : List γ) :
    R.graph.walkVertices (R.pos u) W = R.pos '' S.skel.walkVertices u W :=
  Graph.walkVertices_map _ _ _

/-- **The realized cells of a path occupy the point set the drawn path occupies.** The two
differ only in the endpoints an open 1-cell drops, and those are the points of the 0-cells the
walk visits. -/
theorem cellUnion_pathCells {u v : γ} {W : List γ} (h : S.skel.IsWalk u W v) :
    R.cellUnion (S.pathCells u W) = Graph.walkPointSet R.graph R.drawing (R.pos u) W := by
  have hsub : S.skel.walkVertices u W ⊆ V(S.skel) :=
    Graph.walkVertices_subset_vertexSet h.left_mem
  have hV : R.cellUnion (S.skel.walkVertices u W) = R.pos '' S.skel.walkVertices u W := by
    refine Set.Subset.antisymm (cellUnion_subset fun z hz => ?_) ?_
    · rw [R.cell_vertex (hsub hz)]
      exact Set.singleton_subset_iff.2 ⟨z, hz, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact cell_subset_cellUnion hz (by rw [R.cell_vertex (hsub hz)]; rfl)
  rw [CellStructure.pathCells, cellUnion_union, hV, Graph.walkPointSet, R.walkVertices_graph]
  refine Set.Subset.antisymm ?_ ?_
  · refine Set.union_subset (cellUnion_subset fun f hf => ?_) Set.subset_union_left
    obtain ⟨a, b, hl⟩ := Graph.exists_isLink_of_mem_edgeSet (h.edge_mem hf)
    rw [R.cell_edge hl]
    exact fun x hx => Or.inr (Set.mem_biUnion hf hx.1)
  · refine Set.union_subset Set.subset_union_right (Set.iUnion₂_subset fun f hf x hx => ?_)
    obtain ⟨a, b, hl⟩ := Graph.exists_isLink_of_mem_edgeSet (h.edge_mem hf)
    by_cases hxab : x ∈ ({R.pos a, R.pos b} : Set Plane)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxab
      rcases hxab with rfl | rfl
      · exact Or.inr ⟨a, Graph.mem_walkVertices_of_mem_covered ⟨f, hf, hl.inc_left⟩, rfl⟩
      · exact Or.inr ⟨b, Graph.mem_walkVertices_of_mem_covered ⟨f, hf, hl.inc_right⟩, rfl⟩
    · exact Or.inl (cell_subset_cellUnion hf (by rw [R.cell_edge hl]; exact ⟨hx, hxab⟩))

/-- The drawn skeleton is covered by the open cells of dimension 0 and 1. -/
theorem skeletonSet_subset_cellUnion :
    R.skeletonSet ⊆ R.cellUnion (V(S.skel) ∪ E(S.skel)) := by
  intro x hx
  rcases hx with hx | hx
  · rw [Realization.vertexSet_graph] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    refine cell_subset_cellUnion (Set.mem_union_left _ hz) ?_
    rw [R.cell_vertex hz]
    rfl
  · obtain ⟨f, hf, hxf⟩ := Set.mem_iUnion₂.1 hx
    rw [Realization.edgeSet_graph] at hf
    obtain ⟨a, b, hl⟩ := Graph.exists_isLink_of_mem_edgeSet hf
    by_cases hxab : x ∈ ({R.pos a, R.pos b} : Set Plane)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxab
      rcases hxab with rfl | rfl
      · refine cell_subset_cellUnion (Set.mem_union_left _ hl.left_mem) ?_
        rw [R.cell_vertex hl.left_mem]
        rfl
      · refine cell_subset_cellUnion (Set.mem_union_left _ hl.right_mem) ?_
        rw [R.cell_vertex hl.right_mem]
        rfl
    · refine cell_subset_cellUnion (Set.mem_union_right _ hf) ?_
      rw [R.cell_edge hl]
      exact ⟨hxf, hxab⟩

/-- **An open 2-cell misses the drawn skeleton.** Immediate from the disjointness clause of
assertion (i): the skeleton is covered by cells of lower dimension. -/
theorem disjoint_cell_skeletonSet {D : Set Plane} (hcd : R.IsCellDecomposition D) {F : γ}
    (hF : F ∈ S.faces) : Disjoint (R.cell F) R.skeletonSet := by
  refine Set.disjoint_right.2 fun x hx hxF => ?_
  obtain ⟨σ, hσ, hxσ⟩ := mem_cellUnion_iff.1 (R.skeletonSet_subset_cellUnion hx)
  have hne : F ≠ σ := by
    rintro rfl
    rcases hσ with hσ | hσ
    exacts [Set.disjoint_left.1 S.disjoint_faces_vertexSet hF hσ,
      Set.disjoint_left.1 S.disjoint_faces_edgeSet hF hσ]
  have hσc : σ ∈ S.cells := by
    rcases hσ with hσ | hσ
    exacts [S.mem_cells_of_mem_vertexSet hσ, S.mem_cells_of_mem_edgeSet hσ]
  exact Set.disjoint_left.1 (hcd.disjoint (S.mem_cells_of_mem_faces hF) hσc hne) hxF hxσ

end Realization

/-! ## The ear, drawn

`SplitData` fixes the *abstract* ear: a path graph `d.ear` glued to the skeleton at
`d.source` and `d.target`. Drawing it means choosing a point for each of its vertices and a
parametrization for each of its edges. `EarCrosscut` is the bundle of conditions under which
that drawing is a polygonal crosscut of the realized open 2-cell `R.cell d.face`. -/

namespace SplitData

variable (d : S.SplitData)

theorem source_mem_ear : d.source ∈ V(d.ear) :=
  (d.vertexSet_inter ▸ (Set.mem_insert _ _ : d.source ∈ ({d.source, d.target} : Set γ))).1

theorem target_mem_ear : d.target ∈ V(d.ear) :=
  (d.vertexSet_inter ▸
    (Set.mem_insert_of_mem _ rfl : d.target ∈ ({d.source, d.target} : Set γ))).1

theorem source_mem_cells₂ : d.source ∈ d.cells₂ :=
  Or.inr Graph.mem_walkVertices_self

theorem target_mem_cells₂ : d.target ∈ d.cells₂ :=
  Or.inr d.isPath₂.isWalk.target_mem_walkVertices

/-- **The cells strictly below the split 2-cell are the cells of its two boundary paths.**
This is `SplitData.sub_face` read as a set identity; with assertion (i) it identifies the
frontier of the old open 2-cell with the two realized boundary paths. -/
theorem subcells_face_diff : S.subcells d.face \ {d.face} = d.cells₁ ∪ d.cells₂ := by
  ext σ
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, CellStructure.mem_subcells_iff, Set.mem_union]
  constructor
  · rintro ⟨⟨-, hsub⟩, hne⟩
    rcases d.sub_face.1 hsub with rfl | h
    · exact absurd rfl hne
    · exact h
  · intro h
    refine ⟨⟨?_, d.sub_face.2 (Or.inr h)⟩, ?_⟩
    · rcases h with h | h
      exacts [d.cells₁_subset h, d.cells₂_subset h]
    · rcases h with h | h
      exacts [d.cells₁_ne_face h, d.cells₂_ne_face h]

/-- The drawn ear: the abstract ear pushed into the plane along the chosen positions. -/
def earGraph (d : S.SplitData) (earPos : γ → Plane) : Graph Plane γ := d.ear.map earPos

@[simp] theorem vertexSet_earGraph (earPos : γ → Plane) :
    V(d.earGraph earPos) = earPos '' V(d.ear) := Graph.vertexSet_map _ _

@[simp] theorem edgeSet_earGraph (earPos : γ → Plane) :
    E(d.earGraph earPos) = E(d.ear) := Graph.edgeSet_map _ _

/-- The point set the drawn ear occupies: the crosscut `P` of `thm:general-crosscut`. -/
def earSet (d : S.SplitData) (earPos : γ → Plane) (earDraw : γ → ℝ → Plane) : Set Plane :=
  Graph.pointSet (d.earGraph earPos) earDraw

/-- **The geometric input of one 2-cell split.** A position for each vertex of the abstract
ear and a parametrization for each of its edges, drawing the ear as a polygonal crosscut of
the realized open 2-cell `R.cell d.face`.

Every clause is a statement about the ear's own drawing, and every one of them is what the
finite-transfer module has in hand when it produces a crosscut from
`Schoenflies.exists_crosscut_of_polyAccessible`: it starts from a simple polygonal arc `P`
inside the face with its two ends on the boundary, and cuts `P` into the ear's edges. -/
structure EarCrosscut (d : S.SplitData) (R : S.Realization) (earPos : γ → Plane)
    (earDraw : γ → ℝ → Plane) : Prop where
  /-- The ear starts where the old 0-cell `d.source` sits. -/
  pos_source : earPos d.source = R.pos d.source
  /-- …and ends where `d.target` sits. -/
  pos_target : earPos d.target = R.pos d.target
  /-- Distinct vertices of the ear are drawn at distinct points. -/
  injOn : InjOn earPos V(d.ear)
  /-- The ear is drawn as a plane graph. -/
  isDrawing : Graph.IsDrawing (d.earGraph earPos) earDraw
  /-- Every point of the drawn ear but its two ends is inside the old open 2-cell. -/
  subset_face : d.earSet earPos earDraw \ {R.pos d.source, R.pos d.target} ⊆ R.cell d.face
  /-- The old open 2-cell misses the old drawn skeleton. This is a property of `R` alone, not
  of the ear; it is carried here so that the construction below depends on no ambient domain.
  `Realization.disjoint_cell_skeletonSet` discharges it from assertion (i). -/
  disjoint_skeleton : Disjoint (R.cell d.face) R.skeletonSet
  /-- The drawn ear is polygonal. -/
  polygonal : IsPolygonal (d.earSet earPos earDraw)

namespace EarCrosscut

variable {d} {R : S.Realization} {earPos : γ → Plane} {earDraw : γ → ℝ → Plane}
theorem source_ne_target_pos : R.pos d.source ≠ R.pos d.target := fun h =>
  d.source_ne_target (R.injOn_pos d.source_mem_skel d.target_mem_skel h)

theorem mem_earSet_of_mem_ear {z : γ} (hz : z ∈ V(d.ear)) : earPos z ∈ d.earSet earPos earDraw :=
  Graph.vertexSet_subset_pointSet (by rw [d.vertexSet_earGraph]; exact ⟨z, hz, rfl⟩)

theorem edgeArc_subset_earSet {f : γ} (hf : f ∈ E(d.ear)) :
    Graph.edgeArc earDraw f ⊆ d.earSet earPos earDraw :=
  Graph.edgeArc_subset_pointSet (by rw [d.edgeSet_earGraph]; exact hf)

variable (hE : d.EarCrosscut R earPos earDraw)

include hE

/-- On the two ends — the only vertices the ear shares with the old skeleton — the ear's
positions agree with the old ones. -/
theorem earPos_eq {z : γ} (hz : z ∈ V(d.ear)) (hz' : z ∈ V(S.skel)) : earPos z = R.pos z := by
  have : z ∈ ({d.source, d.target} : Set γ) := d.vertexSet_inter ▸ ⟨hz, hz'⟩
  rcases this with rfl | rfl
  exacts [hE.pos_source, hE.pos_target]

theorem pos_source_mem_earSet : R.pos d.source ∈ d.earSet earPos earDraw :=
  hE.pos_source ▸ mem_earSet_of_mem_ear d.source_mem_ear

theorem pos_target_mem_earSet : R.pos d.target ∈ d.earSet earPos earDraw :=
  hE.pos_target ▸ mem_earSet_of_mem_ear d.target_mem_ear

/-- An interior vertex of the ear is drawn strictly inside the old open 2-cell. -/
theorem earPos_mem_cell_face {z : γ} (hz : z ∈ V(d.ear)) (hs : z ≠ d.source)
    (ht : z ≠ d.target) : earPos z ∈ R.cell d.face := by
  refine hE.subset_face ⟨mem_earSet_of_mem_ear hz, ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro (h | h)
  · exact hs (hE.injOn hz d.source_mem_ear (h.trans hE.pos_source.symm))
  · exact ht (hE.injOn hz d.target_mem_ear (h.trans hE.pos_target.symm))

/-- **The drawn ear meets the old skeleton exactly in its two ends.** The interior of the ear
is inside the open 2-cell, and an open 2-cell misses the drawn skeleton. -/
theorem earSet_inter_skeletonSet :
    d.earSet earPos earDraw ∩ R.skeletonSet ⊆ {R.pos d.source, R.pos d.target} := by
  rintro x ⟨hx, hx'⟩
  by_contra hcon
  exact Set.disjoint_left.1 hE.disjoint_skeleton (hE.subset_face ⟨hx, hcon⟩) hx'

/-- **An ear edge's arc meets the ear's vertices exactly at its own two ends**, so dropping
all of the ear's vertices from it is the same as dropping its own two ends. This is what makes
the definition of the new open 1-cells independent of a choice of orientation. -/
theorem edgeArc_diff {f a b : γ} (hl : d.ear.IsLink f a b) :
    Graph.edgeArc earDraw f \ earPos '' V(d.ear) =
      Graph.edgeArc earDraw f \ {earPos a, earPos b} := by
  have hlm : (d.earGraph earPos).IsLink f (earPos a) (earPos b) := hl.map earPos
  refine Set.Subset.antisymm (Set.sdiff_subset_sdiff_right ?_) (fun x ⟨hx, hx'⟩ => ⟨hx, ?_⟩)
  · rintro _ (rfl | rfl)
    exacts [⟨a, hl.left_mem, rfl⟩, ⟨b, hl.right_mem, rfl⟩]
  · rintro ⟨w, hw, rfl⟩
    have hwV : earPos w ∈ V(d.earGraph earPos) := by
      rw [d.vertexSet_earGraph]; exact ⟨w, hw, rfl⟩
    exact hx' (hE.isDrawing.vertex_mem_edgeArc hlm hwV hx)

end EarCrosscut

/-! ## The realization built from a drawn ear -/

open scoped Classical in
/-- Where the split puts each 0-cell: the ear's vertices go where the ear's drawing puts them,
everything else stays. On the ear's two ends the two prescriptions agree. -/
noncomputable def splitPos (d : S.SplitData) (R : S.Realization) (earPos : γ → Plane) :
    γ → Plane := fun z => if z ∈ V(d.ear) then earPos z else R.pos z

open scoped Classical in
/-- How the split draws each 1-cell. -/
noncomputable def splitDrawing (d : S.SplitData) (R : S.Realization)
    (earDraw : γ → ℝ → Plane) : γ → ℝ → Plane :=
  fun f => if f ∈ E(d.ear) then earDraw f else R.drawing f

open scoped Classical in
/-- The point set of each open cell after the split: the two new 2-cells are the two sides of
the crosscut, the ear's vertices and edges are their points and their open arcs, and every
surviving cell keeps its old point set. -/
noncomputable def splitCell (d : S.SplitData) (R : S.Realization) (earPos : γ → Plane)
    (earDraw : γ → ℝ → Plane) : γ → Set Plane := fun σ =>
  if σ = d.face₁ then inside (R.cellUnion d.cells₁ ∪ d.earSet earPos earDraw)
  else if σ = d.face₂ then inside (R.cellUnion d.cells₂ ∪ d.earSet earPos earDraw)
  else if σ ∈ V(d.ear) ∧ σ ∉ V(S.skel) then {earPos σ}
  else if σ ∈ E(d.ear) then Graph.edgeArc earDraw σ \ earPos '' V(d.ear)
  else R.cell σ

variable {d} {R : S.Realization} {earPos : γ → Plane} {earDraw : γ → ℝ → Plane}

theorem splitPos_of_mem_ear {z : γ} (hz : z ∈ V(d.ear)) : d.splitPos R earPos z = earPos z := by
  classical
  simp only [splitPos, ite_eq_left hz]

theorem splitPos_of_notMem_ear {z : γ} (hz : z ∉ V(d.ear)) : d.splitPos R earPos z = R.pos z := by
  classical
  simp only [splitPos, ite_eq_right hz]

theorem EarCrosscut.splitPos_eq (hE : d.EarCrosscut R earPos earDraw) {z : γ}
    (hz : z ∈ V(S.skel)) : d.splitPos R earPos z = R.pos z := by
  by_cases hz' : z ∈ V(d.ear)
  · rw [splitPos_of_mem_ear hz', hE.earPos_eq hz' hz]
  · rw [splitPos_of_notMem_ear hz']

theorem splitDrawing_of_mem_ear {f : γ} (hf : f ∈ E(d.ear)) :
    d.splitDrawing R earDraw f = earDraw f := by
  classical
  simp only [splitDrawing, ite_eq_left hf]

theorem splitDrawing_of_mem_skel {f : γ} (hf : f ∈ E(S.skel)) :
    d.splitDrawing R earDraw f = R.drawing f := by
  classical
  simp only [splitDrawing, ite_eq_right (Set.disjoint_left.1 d.disjoint_edgeSet hf)]

theorem splitCell_face₁ : d.splitCell R earPos earDraw d.face₁ =
    inside (R.cellUnion d.cells₁ ∪ d.earSet earPos earDraw) := by
  classical
  unfold splitCell
  rw [ite_eq_left rfl]

theorem splitCell_face₂ : d.splitCell R earPos earDraw d.face₂ =
    inside (R.cellUnion d.cells₂ ∪ d.earSet earPos earDraw) := by
  classical
  unfold splitCell
  rw [ite_eq_right (Ne.symm d.face_ne), ite_eq_left rfl]

theorem splitCell_of_mem_cells {σ : γ} (hσ : σ ∈ S.cells) :
    d.splitCell R earPos earDraw σ = R.cell σ := by
  classical
  have h₁ : σ ≠ d.face₁ := by rintro rfl; exact d.face₁_notMem hσ
  have h₂ : σ ≠ d.face₂ := by rintro rfl; exact d.face₂_notMem hσ
  have h₃ : ¬ (σ ∈ V(d.ear) ∧ σ ∉ V(S.skel)) := by
    rintro ⟨hv, hnv⟩
    rcases d.mem_cells_of_mem_ear_vertexSet hv hσ with rfl | rfl
    exacts [hnv d.source_mem_skel, hnv d.target_mem_skel]
  have h₄ : σ ∉ E(d.ear) := fun h => d.edge_fresh h hσ
  unfold splitCell
  rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃, ite_eq_right h₄]

theorem EarCrosscut.splitCell_earVertex (hE : d.EarCrosscut R earPos earDraw) {z : γ}
    (hz : z ∈ V(d.ear)) : d.splitCell R earPos earDraw z = {earPos z} := by
  classical
  by_cases hz' : z ∈ V(S.skel)
  · rw [splitCell_of_mem_cells (S.mem_cells_of_mem_vertexSet hz'), R.cell_vertex hz',
      hE.earPos_eq hz hz']
  · have h₁ : z ≠ d.face₁ := by rintro rfl; exact d.face₁_notMem_ear (Or.inl hz)
    have h₂ : z ≠ d.face₂ := by rintro rfl; exact d.face₂_notMem_ear (Or.inl hz)
    unfold splitCell
    rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_left (show z ∈ V(d.ear) ∧ z ∉ V(S.skel) from ⟨hz, hz'⟩)]

theorem splitCell_earEdge {f : γ} (hf : f ∈ E(d.ear)) :
    d.splitCell R earPos earDraw f = Graph.edgeArc earDraw f \ earPos '' V(d.ear) := by
  classical
  have h₁ : f ≠ d.face₁ := by rintro rfl; exact d.face₁_notMem_ear (Or.inr hf)
  have h₂ : f ≠ d.face₂ := by rintro rfl; exact d.face₂_notMem_ear (Or.inr hf)
  have h₃ : ¬ (f ∈ V(d.ear) ∧ f ∉ V(S.skel)) := fun h =>
    Set.disjoint_left.1 d.ear_disjoint h.1 hf
  unfold splitCell
  rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃, ite_eq_left hf]

theorem edgeArc_splitDrawing_of_mem_skel {f : γ} (hf : f ∈ E(S.skel)) :
    Graph.edgeArc (d.splitDrawing R earDraw) f = Graph.edgeArc R.drawing f := by
  rw [Graph.edgeArc, Graph.edgeArc, splitDrawing_of_mem_skel hf]

theorem edgeArc_splitDrawing_of_mem_ear {f : γ} (hf : f ∈ E(d.ear)) :
    Graph.edgeArc (d.splitDrawing R earDraw) f = Graph.edgeArc earDraw f := by
  rw [Graph.edgeArc, Graph.edgeArc, splitDrawing_of_mem_ear hf]

namespace EarCrosscut

variable (hE : d.EarCrosscut R earPos earDraw)

include hE

/-- The skeleton of the split structure, drawn: the old drawn skeleton with the drawn ear
glued on. -/
theorem splitGraph_eq :
    (S.splitFace d).skel.map (d.splitPos R earPos) = R.graph.union (d.earGraph earPos) := by
  change (S.skel.union d.ear).map (d.splitPos R earPos) = _
  rw [Graph.map_union]
  congr 1
  · exact Graph.map_eq_of_eqOn fun z hz => hE.splitPos_eq hz
  · exact Graph.map_eq_of_eqOn fun z hz => splitPos_of_mem_ear hz

/-- **The old drawn skeleton with the drawn ear glued on is a plane graph.** The three clauses
of `Graph.IsDrawing` all reduce, on a mixed pair, to the same fact: the ear meets the old
drawing only at its two ends, because its interior lies in an open 2-cell and an open 2-cell
misses the drawn skeleton. -/
theorem isDrawing_split :
    Graph.IsDrawing (R.graph.union (d.earGraph earPos)) (d.splitDrawing R earDraw) := by
  have hEskel : E(R.graph) = E(S.skel) := Realization.edgeSet_graph R
  have hcompat : R.graph.Compatible (d.earGraph earPos) :=
    Graph.Compatible.of_disjoint_edgeSet (by
      rw [hEskel, d.edgeSet_earGraph]; exact d.disjoint_edgeSet)
  have hle₁ : R.graph ≤ R.graph.union (d.earGraph earPos) := Graph.left_le_union _ _
  have hle₂ : d.earGraph earPos ≤ R.graph.union (d.earGraph earPos) := hcompat.right_le_union
  have hmeet := hE.earSet_inter_skeletonSet
  have hends : ∀ {x : Plane}, x ∈ ({R.pos d.source, R.pos d.target} : Set Plane) →
      x ∈ V(R.graph) ∧ x ∈ V(d.earGraph earPos) := by
    rintro x (rfl | rfl)
    · exact ⟨by rw [Realization.vertexSet_graph]; exact ⟨_, d.source_mem_skel, rfl⟩,
        by rw [d.vertexSet_earGraph]; exact ⟨d.source, d.source_mem_ear, hE.pos_source⟩⟩
    · exact ⟨by rw [Realization.vertexSet_graph]; exact ⟨_, d.target_mem_skel, rfl⟩,
        by rw [d.vertexSet_earGraph]; exact ⟨d.target, d.target_mem_ear, hE.pos_target⟩⟩
  have hcross : ∀ {x : Plane}, x ∈ d.earSet earPos earDraw → x ∈ R.skeletonSet →
      x ∈ V(R.graph) ∧ x ∈ V(d.earGraph earPos) := fun hx hx' => hends (hmeet ⟨hx, hx'⟩)
  have hmix : ∀ {p : Plane} {e g : γ}, e ∈ E(S.skel) → g ∈ E(d.ear) →
      p ∈ Graph.edgeArc R.drawing e → p ∈ Graph.edgeArc earDraw g →
      p ∈ V(R.graph.union (d.earGraph earPos)) ∧
        (R.graph.union (d.earGraph earPos)).Inc e p ∧
        (R.graph.union (d.earGraph earPos)).Inc g p := by
    intro p e g he hg hpe hpg
    have hp1 : p ∈ R.skeletonSet :=
      Graph.edgeArc_subset_pointSet (by rwa [hEskel]) hpe
    have hp2 : p ∈ d.earSet earPos earDraw := edgeArc_subset_earSet hg hpg
    obtain ⟨hpV1, hpV2⟩ := hcross hp2 hp1
    obtain ⟨a, b, hlab⟩ := Graph.exists_isLink_of_mem_edgeSet (show e ∈ E(R.graph) by rwa [hEskel])
    obtain ⟨c, c', hlcc⟩ := Graph.exists_isLink_of_mem_edgeSet
      (show g ∈ E(d.earGraph earPos) by rwa [d.edgeSet_earGraph])
    have hInc1 : R.graph.Inc e p := by
      rcases R.isDrawing.vertex_mem_edgeArc hlab hpV1 hpe with rfl | rfl
      exacts [hlab.inc_left, hlab.inc_right]
    have hInc2 : (d.earGraph earPos).Inc g p := by
      rcases hE.isDrawing.vertex_mem_edgeArc hlcc hpV2 hpg with rfl | rfl
      exacts [hlcc.inc_left, hlcc.inc_right]
    exact ⟨Or.inl hpV1, hInc1.mono hle₁, hInc2.mono hle₂⟩
  refine ⟨?_, ?_, ?_⟩
  · -- each edge is drawn by its own parametrization
    intro e he
    rcases he with he | he
    · rw [hEskel] at he
      obtain ⟨hc, hi, hl⟩ := R.isDrawing.edge_param (by rwa [Graph.edgeSet_map])
      rw [splitDrawing_of_mem_skel he]
      exact ⟨hc, hi, Graph.union_isLink.2 (Or.inl hl)⟩
    · rw [d.edgeSet_earGraph] at he
      obtain ⟨hc, hi, hl⟩ := hE.isDrawing.edge_param (by rwa [d.edgeSet_earGraph])
      rw [splitDrawing_of_mem_ear he]
      exact ⟨hc, hi, Graph.union_isLink.2
        (Or.inr ⟨by rw [hEskel]; exact Set.disjoint_right.1 d.disjoint_edgeSet he, hl⟩)⟩
  · -- an edge's arc meets the vertices only at its own ends
    intro e x y v hl hv hmem
    rcases Graph.union_isLink.1 hl with hl | ⟨-, hl⟩
    · have he : e ∈ E(S.skel) := by rw [← hEskel]; exact hl.edge_mem
      rw [edgeArc_splitDrawing_of_mem_skel he] at hmem
      have hvg : v ∈ V(R.graph) := by
        rcases hv with hv | hv
        · exact hv
        · exact (hcross (Graph.vertexSet_subset_pointSet hv)
            (Graph.edgeArc_subset_pointSet (by rwa [hEskel]) hmem)).1
      exact R.isDrawing.vertex_mem_edgeArc hl hvg hmem
    · have he : e ∈ E(d.ear) := by rw [← d.edgeSet_earGraph]; exact hl.edge_mem
      rw [edgeArc_splitDrawing_of_mem_ear he] at hmem
      have hvg : v ∈ V(d.earGraph earPos) := by
        rcases hv with hv | hv
        · exact (hcross (edgeArc_subset_earSet he hmem)
            (Graph.vertexSet_subset_pointSet hv)).2
        · exact hv
      exact hE.isDrawing.vertex_mem_edgeArc hl hvg hmem
  · -- two distinct edges meet only at shared vertices
    intro e f he hf hef p hpe hpf
    rcases he with he | he <;> rcases hf with hf | hf
    · rw [hEskel] at he hf
      rw [edgeArc_splitDrawing_of_mem_skel he] at hpe
      rw [edgeArc_splitDrawing_of_mem_skel hf] at hpf
      obtain ⟨hpV, hIe, hIf⟩ := R.isDrawing.edge_inter (by rwa [Graph.edgeSet_map])
        (by rwa [Graph.edgeSet_map]) hef hpe hpf
      exact ⟨Or.inl hpV, hIe.mono hle₁, hIf.mono hle₁⟩
    · rw [hEskel] at he
      rw [d.edgeSet_earGraph] at hf
      rw [edgeArc_splitDrawing_of_mem_skel he] at hpe
      rw [edgeArc_splitDrawing_of_mem_ear hf] at hpf
      exact hmix he hf hpe hpf
    · rw [d.edgeSet_earGraph] at he
      rw [hEskel] at hf
      rw [edgeArc_splitDrawing_of_mem_ear he] at hpe
      rw [edgeArc_splitDrawing_of_mem_skel hf] at hpf
      obtain ⟨hv, h1, h2⟩ := hmix hf he hpf hpe
      exact ⟨hv, h2, h1⟩
    · rw [d.edgeSet_earGraph] at he hf
      rw [edgeArc_splitDrawing_of_mem_ear he] at hpe
      rw [edgeArc_splitDrawing_of_mem_ear hf] at hpf
      obtain ⟨hpV, hIe, hIf⟩ := hE.isDrawing.edge_inter (by rwa [d.edgeSet_earGraph])
        (by rwa [d.edgeSet_earGraph]) hef hpe hpf
      exact ⟨Or.inr hpV, hIe.mono hle₂, hIf.mono hle₂⟩

end EarCrosscut

/-- **The frontier of the old open 2-cell is the union of its two realized boundary paths.**
`SplitData.sub_face` says which cells lie below the split 2-cell, and assertion (i) turns the
union of those open cells into the topological frontier. -/
theorem frontier_cell_face {D : Set Plane} (hcd : R.IsCellDecomposition D)
    (hJ : R.IsFaceJordan) :
    frontier (R.cell d.face) = R.cellUnion d.cells₁ ∪ R.cellUnion d.cells₂ := by
  rw [← hJ.faceBoundary_eq hcd d.face_mem, Realization.faceBoundary, d.subcells_face_diff,
    Realization.cellUnion_union]

theorem pos_source_mem_cellUnion_cells₁ : R.pos d.source ∈ R.cellUnion d.cells₁ :=
  Realization.cell_subset_cellUnion d.source_mem_cells₁
    (by rw [R.cell_vertex d.source_mem_skel]; rfl)

theorem pos_source_mem_cellUnion_cells₂ : R.pos d.source ∈ R.cellUnion d.cells₂ :=
  Realization.cell_subset_cellUnion d.source_mem_cells₂
    (by rw [R.cell_vertex d.source_mem_skel]; rfl)

theorem pos_target_mem_cellUnion_cells₁ : R.pos d.target ∈ R.cellUnion d.cells₁ :=
  Realization.cell_subset_cellUnion d.target_mem_cells₁
    (by rw [R.cell_vertex d.target_mem_skel]; rfl)

theorem pos_target_mem_cellUnion_cells₂ : R.pos d.target ∈ R.cellUnion d.cells₂ :=
  Realization.cell_subset_cellUnion d.target_mem_cells₂
    (by rw [R.cell_vertex d.target_mem_skel]; rfl)

/-- **A realized boundary path is a simple arc between the ear's two ends.** -/
theorem isArcBetween_cellUnion_cells₁ :
    IsArcBetween (R.cellUnion d.cells₁) (R.pos d.source) (R.pos d.target) := by
  rw [cells₁, R.cellUnion_pathCells d.isPath₁.isWalk]
  exact R.isDrawing.isArcBetween_walkPointSet (d.isPath₁.map R.injOn_pos)
    (fun h => d.source_ne_target (R.injOn_pos d.source_mem_skel d.target_mem_skel h))

theorem isArcBetween_cellUnion_cells₂ :
    IsArcBetween (R.cellUnion d.cells₂) (R.pos d.source) (R.pos d.target) := by
  rw [cells₂, R.cellUnion_pathCells d.isPath₂.isWalk]
  exact R.isDrawing.isArcBetween_walkPointSet (d.isPath₂.map R.injOn_pos)
    (fun h => d.source_ne_target (R.injOn_pos d.source_mem_skel d.target_mem_skel h))

/-- **The two boundary paths cut the old 2-cell's boundary curve in two.**

This is where `SplitData.paths_meet` is spent, and it is the only place: `paths_disjoint` alone
forbids the two paths a common *edge* but not a common interior *vertex*, and with a common
interior vertex the two realized paths meet in more than the two cut points. See the module
docstring. -/
theorem isCutPair_of_inter {D : Set Plane} (hcd : R.IsCellDecomposition D)
    (hJ : R.IsFaceJordan) :
    IsCutPair (frontier (R.cell d.face)) (R.pos d.source) (R.pos d.target)
      (R.cellUnion d.cells₁) (R.cellUnion d.cells₂) where
  fst := isArcBetween_cellUnion_cells₁
  snd := isArcBetween_cellUnion_cells₂
  union_eq := (frontier_cell_face hcd hJ).symm
  inter_eq := by
    refine Set.Subset.antisymm (fun x ⟨hx₁, hx₂⟩ => ?_) ?_
    · obtain ⟨σ, hσ, hxσ⟩ := Realization.mem_cellUnion_iff.1 hx₁
      obtain ⟨τ, hτ, hxτ⟩ := Realization.mem_cellUnion_iff.1 hx₂
      have hστ : σ = τ := by
        by_contra hne
        exact Set.disjoint_left.1
          (hcd.disjoint (d.cells₁_subset hσ) (d.cells₂_subset hτ) hne) hxσ hxτ
      subst hστ
      have hmem : σ ∈ ({d.source, d.target} : Set γ) := d.paths_meet ▸ ⟨hσ, hτ⟩
      rcases hmem with rfl | rfl
      · rw [R.cell_vertex d.source_mem_skel] at hxσ
        exact Or.inl hxσ
      · rw [R.cell_vertex d.target_mem_skel] at hxσ
        exact Or.inr hxσ
    · rintro x (rfl | rfl)
      exacts [⟨pos_source_mem_cellUnion_cells₁, pos_source_mem_cellUnion_cells₂⟩,
        ⟨pos_target_mem_cellUnion_cells₁, pos_target_mem_cellUnion_cells₂⟩]

namespace EarCrosscut

variable (hE : d.EarCrosscut R earPos earDraw)

include hE

/-- The drawn ear is a path graph in the plane. -/
theorem isPathGraph_earGraph :
    (d.earGraph earPos).IsPathGraph (R.pos d.source) d.earWalk (R.pos d.target) := by
  have := d.isPathGraph.map hE.injOn
  rwa [hE.pos_source, hE.pos_target] at this

/-- **The drawn ear is a simple arc between the two old 0-cells it is glued to.** -/
theorem isArcBetween_earSet :
    IsArcBetween (d.earSet earPos earDraw) (R.pos d.source) (R.pos d.target) :=
  hE.isDrawing.isArcBetween_pointSet hE.isPathGraph_earGraph source_ne_target_pos

/-- **The drawn ear is a crosscut of the old Jordan face.** -/
theorem isCrosscut_earSet {D : Set Plane} (hcd : R.IsCellDecomposition D)
    (hJ : R.IsFaceJordan) :
    IsCrosscut (frontier (R.cell d.face)) (d.earSet earPos earDraw)
      (R.pos d.source) (R.pos d.target) where
  curve := hJ.isJordanCurve d.face_mem
  arc := hE.isArcBetween_earSet
  polygonal := hE.polygonal
  left_mem := (frontier_cell_face hcd hJ) ▸ Or.inl pos_source_mem_cellUnion_cells₁
  right_mem := (frontier_cell_face hcd hJ) ▸ Or.inl pos_target_mem_cellUnion_cells₁
  sdiff_subset := by
    rw [← hJ.cell_eq_inside d.face_mem]
    exact hE.subset_face

/-- The closure of an ear edge's open arc is the closed arc. -/
theorem closure_edgeArc_diff {f a b : γ} (hl : d.ear.IsLink f a b) :
    closure (Graph.edgeArc earDraw f \ {earPos a, earPos b}) = Graph.edgeArc earDraw f := by
  have harc : IsArcBetween (Graph.edgeArc earDraw f) (earPos a) (earPos b) :=
    hE.isDrawing.edge_isArcBetween (hl.map earPos)
  refine Set.Subset.antisymm (closure_minimal Set.sdiff_subset harc.isArc.isCompact.isClosed) ?_
  intro x hx
  by_cases hxab : x ∈ ({earPos a, earPos b} : Set Plane)
  · rcases hxab with rfl | rfl
    exacts [harc.left_mem_closure_diff, harc.right_mem_closure_diff]
  · exact subset_closure ⟨hx, hxab⟩

end EarCrosscut

/-! ## The realization -/

/-- **The realization of a 2-cell split.**

The old realization `R`, a drawing of the ear as a polygonal crosscut of the old open 2-cell,
and assertion (i) at the old stage produce a realization of `S.splitFace d`:

* the ear's interior 0-cells go where the ear's drawing puts them, and its 1-cells to their
  open arcs;
* the two new 2-cells go to the two sides of the crosscut, `inside (Bᵢ ∪ P)`;
* every surviving cell keeps its old point set.

This is the object the whole split step of `lem:cellulation-invariants` was missing:
`SplitData.isCrosscutSplit_realize` puts it in the relation `IsCrosscutSplit` to `R`, and
`IsCrosscutSplit.isCellDecomposition_and_isFaceJordan` then propagates both invariants. -/
noncomputable def realize (R : S.Realization) (d : S.SplitData) (earPos : γ → Plane)
    (earDraw : γ → ℝ → Plane) (hE : d.EarCrosscut R earPos earDraw) :
    (S.splitFace d).Realization where
  pos := d.splitPos R earPos
  drawing := d.splitDrawing R earDraw
  injOn_pos := by
    have hsep : ∀ ⦃x y : γ⦄, x ∈ V(S.skel) → y ∈ V(d.ear) → y ∉ V(S.skel) →
        d.splitPos R earPos x ≠ d.splitPos R earPos y := by
      intro x y hx hy hyn hxy
      rw [hE.splitPos_eq hx, splitPos_of_mem_ear hy] at hxy
      have h1 : R.pos x ∈ R.cell d.face := by
        rw [hxy]
        exact hE.earPos_mem_cell_face hy (fun h => hyn (h ▸ d.source_mem_skel))
          (fun h => hyn (h ▸ d.target_mem_skel))
      have h2 : R.pos x ∈ R.skeletonSet :=
        Graph.vertexSet_subset_pointSet (by rw [Realization.vertexSet_graph]; exact ⟨x, hx, rfl⟩)
      exact Set.disjoint_left.1 hE.disjoint_skeleton h1 h2
    intro x hx y hy hxy
    have hx' : x ∈ V(S.skel) ∪ V(d.ear) := hx
    have hy' : y ∈ V(S.skel) ∪ V(d.ear) := hy
    rcases hx' with hxs | hxe <;> rcases hy' with hys | hye
    · rw [hE.splitPos_eq hxs, hE.splitPos_eq hys] at hxy
      exact R.injOn_pos hxs hys hxy
    · by_cases hyy : y ∈ V(S.skel)
      · rw [hE.splitPos_eq hxs, hE.splitPos_eq hyy] at hxy
        exact R.injOn_pos hxs hyy hxy
      · exact absurd hxy (hsep hxs hye hyy)
    · by_cases hxx : x ∈ V(S.skel)
      · rw [hE.splitPos_eq hxx, hE.splitPos_eq hys] at hxy
        exact R.injOn_pos hxx hys hxy
      · exact absurd hxy.symm (hsep hys hxe hxx)
    · rw [splitPos_of_mem_ear hxe, splitPos_of_mem_ear hye] at hxy
      exact hE.injOn hxe hye hxy
  isDrawing := by
    rw [hE.splitGraph_eq]
    exact hE.isDrawing_split
  cell := d.splitCell R earPos earDraw
  cell_vertex := by
    intro v hv
    have hv' : v ∈ V(S.skel) ∪ V(d.ear) := hv
    rcases hv' with hv' | hv'
    · rw [splitCell_of_mem_cells (S.mem_cells_of_mem_vertexSet hv'), R.cell_vertex hv',
        hE.splitPos_eq hv']
    · rw [hE.splitCell_earVertex hv', splitPos_of_mem_ear hv']
  cell_edge := by
    intro e x y hl
    have hl' : (S.skel.union d.ear).IsLink e x y := hl
    rcases Graph.union_isLink.1 hl' with hk | ⟨-, hk⟩
    · rw [splitCell_of_mem_cells (S.mem_cells_of_mem_edgeSet hk.edge_mem), R.cell_edge hk,
        edgeArc_splitDrawing_of_mem_skel hk.edge_mem, hE.splitPos_eq hk.left_mem,
        hE.splitPos_eq hk.right_mem]
    · rw [splitCell_earEdge hk.edge_mem, hE.edgeArc_diff hk,
        edgeArc_splitDrawing_of_mem_ear hk.edge_mem, splitPos_of_mem_ear hk.left_mem,
        splitPos_of_mem_ear hk.right_mem]

variable (hE : d.EarCrosscut R earPos earDraw)

@[simp] theorem realize_pos : (realize R d earPos earDraw hE).pos = d.splitPos R earPos := rfl

@[simp] theorem realize_drawing :
    (realize R d earPos earDraw hE).drawing = d.splitDrawing R earDraw := rfl

@[simp] theorem realize_cell :
    (realize R d earPos earDraw hE).cell = d.splitCell R earPos earDraw := rfl

include hE

/-- **The realized ear is the drawn ear.** The open cells of the ear together with the two old
0-cells at its ends occupy exactly the crosscut. -/
theorem cellUnion_earCells :
    (realize R d earPos earDraw hE).cellUnion d.earCells = d.earSet earPos earDraw := by
  refine Set.Subset.antisymm (Realization.cellUnion_subset fun σ hσ => ?_) ?_
  · have hσ' : σ ∈ V(d.ear) ∪ E(d.ear) := hσ
    rcases hσ' with hσ' | hσ'
    · rw [realize_cell, hE.splitCell_earVertex hσ']
      exact Set.singleton_subset_iff.2 (EarCrosscut.mem_earSet_of_mem_ear hσ')
    · rw [realize_cell, splitCell_earEdge hσ']
      exact Set.Subset.trans Set.sdiff_subset (EarCrosscut.edgeArc_subset_earSet hσ')
  · intro x hx
    have hx' : x ∈ V(d.earGraph earPos) ∪
        ⋃ e ∈ E(d.earGraph earPos), Graph.edgeArc earDraw e := hx
    by_cases hxv : x ∈ earPos '' V(d.ear)
    · obtain ⟨z, hz, rfl⟩ := hxv
      refine Realization.cell_subset_cellUnion (Set.mem_union_left _ hz) ?_
      rw [realize_cell, hE.splitCell_earVertex hz]
      rfl
    · rcases hx' with hx' | hx'
      · rw [d.vertexSet_earGraph] at hx'
        exact absurd hx' hxv
      · obtain ⟨f, hf, hxf⟩ := Set.mem_iUnion₂.1 hx'
        rw [d.edgeSet_earGraph] at hf
        refine Realization.cell_subset_cellUnion (Set.mem_union_right _ hf) ?_
        rw [realize_cell, splitCell_earEdge hf]
        exact ⟨hxf, hxv⟩

/-- **The open cells the ear creates are the crosscut minus its two endpoints.** -/
theorem cellUnion_earNewCells :
    (realize R d earPos earDraw hE).cellUnion d.earNewCells =
      d.earSet earPos earDraw \ {R.pos d.source, R.pos d.target} := by
  refine Set.Subset.antisymm (Realization.cellUnion_subset fun σ hσ => ?_) ?_
  · have hσ' : σ ∈ (V(d.ear) \ {d.source, d.target}) ∪ E(d.ear) := hσ
    rcases hσ' with ⟨hσV, hσn⟩ | hσE
    · rw [realize_cell, hE.splitCell_earVertex hσV]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσn
      push Not at hσn
      refine Set.singleton_subset_iff.2 ⟨EarCrosscut.mem_earSet_of_mem_ear hσV, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (h | h)
      · exact hσn.1 (hE.injOn hσV d.source_mem_ear (h.trans hE.pos_source.symm))
      · exact hσn.2 (hE.injOn hσV d.target_mem_ear (h.trans hE.pos_target.symm))
    · rw [realize_cell, splitCell_earEdge hσE]
      rintro x ⟨hxa, hxv⟩
      refine ⟨EarCrosscut.edgeArc_subset_earSet hσE hxa, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact hxv ⟨d.source, d.source_mem_ear, hE.pos_source⟩
      · exact hxv ⟨d.target, d.target_mem_ear, hE.pos_target⟩
  · rintro x ⟨hx, hxn⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxn
    push Not at hxn
    have hx' : x ∈ V(d.earGraph earPos) ∪
        ⋃ e ∈ E(d.earGraph earPos), Graph.edgeArc earDraw e := hx
    by_cases hxv : x ∈ earPos '' V(d.ear)
    · obtain ⟨z, hz, rfl⟩ := hxv
      have hzs : z ≠ d.source := fun h => hxn.1 (by rw [h, hE.pos_source])
      have hzt : z ≠ d.target := fun h => hxn.2 (by rw [h, hE.pos_target])
      have hzmem : z ∈ V(d.ear) \ ({d.source, d.target} : Set γ) := by
        refine ⟨hz, ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        push Not
        exact ⟨hzs, hzt⟩
      refine Realization.cell_subset_cellUnion (Set.mem_union_left _ hzmem) ?_
      rw [realize_cell, hE.splitCell_earVertex hz]
      rfl
    · rcases hx' with hx' | hx'
      · rw [d.vertexSet_earGraph] at hx'
        exact absurd hx' hxv
      · obtain ⟨f, hf, hxf⟩ := Set.mem_iUnion₂.1 hx'
        rw [d.edgeSet_earGraph] at hf
        refine Realization.cell_subset_cellUnion (Set.mem_union_right _ hf) ?_
        rw [realize_cell, splitCell_earEdge hf]
        exact ⟨hxf, hxv⟩

/-- **The constructed realization is a crosscut split of the old one** — every clause of
`SplitData.IsCrosscutSplit`, discharged.

Composed with `IsCrosscutSplit.isCellDecomposition_and_isFaceJordan` this is the whole
induction step of `lem:cellulation-invariants` over the second elementary operation. -/
theorem isCrosscutSplit_realize {D : Set Plane} (hcd : R.IsCellDecomposition D)
    (hJ : R.IsFaceJordan) :
    d.IsCrosscutSplit R (realize R d earPos earDraw hE) where
  cell_eq := fun _ hσ _ => splitCell_of_mem_cells hσ
  isCrosscut := by
    rw [cellUnion_earCells]
    exact hE.isCrosscut_earSet hcd hJ
  isCutPair := isCutPair_of_inter hcd hJ
  cell_face₁ := by rw [realize_cell, splitCell_face₁, cellUnion_earCells]
  cell_face₂ := by rw [realize_cell, splitCell_face₂, cellUnion_earCells]
  cellUnion_earNewCells := by rw [cellUnion_earNewCells, cellUnion_earCells]
  earNonempty := by
    intro σ hσ
    have hσ' : σ ∈ (V(d.ear) \ {d.source, d.target}) ∪ E(d.ear) := hσ
    rcases hσ' with ⟨hσV, -⟩ | hσE
    · rw [realize_cell, hE.splitCell_earVertex hσV]
      exact ⟨earPos σ, rfl⟩
    · obtain ⟨a, b, hl⟩ := Graph.exists_isLink_of_mem_edgeSet hσE
      rw [realize_cell, splitCell_earEdge hσE, hE.edgeArc_diff hl]
      exact (hE.isDrawing.edge_isArcBetween (hl.map earPos)).nonempty_diff
  earDisjoint := by
    intro σ τ hσ hτ hne
    have hσ' : σ ∈ (V(d.ear) \ {d.source, d.target}) ∪ E(d.ear) := hσ
    have hτ' : τ ∈ (V(d.ear) \ {d.source, d.target}) ∪ E(d.ear) := hτ
    rcases hσ' with ⟨hσV, -⟩ | hσE <;> rcases hτ' with ⟨hτV, -⟩ | hτE
    · rw [realize_cell, hE.splitCell_earVertex hσV, hE.splitCell_earVertex hτV]
      refine Set.disjoint_left.2 ?_
      rintro x rfl hx
      exact hne (hE.injOn hσV hτV (Set.mem_singleton_iff.1 hx))
    · rw [realize_cell, hE.splitCell_earVertex hσV, splitCell_earEdge hτE]
      refine Set.disjoint_left.2 ?_
      rintro x rfl hx
      exact hx.2 ⟨σ, hσV, rfl⟩
    · rw [realize_cell, splitCell_earEdge hσE, hE.splitCell_earVertex hτV]
      refine Set.disjoint_right.2 ?_
      rintro x rfl hx
      exact hx.2 ⟨τ, hτV, rfl⟩
    · rw [realize_cell, splitCell_earEdge hσE, splitCell_earEdge hτE]
      refine Set.disjoint_left.2 fun x hx hx' => hx.2 ?_
      have hmem := hE.isDrawing.edge_inter (by rwa [d.edgeSet_earGraph])
        (by rwa [d.edgeSet_earGraph]) hne hx.1 hx'.1
      rw [d.vertexSet_earGraph] at hmem
      exact hmem.1
  closure_earVertex := by
    intro z hz _ _
    rw [realize_cell, hE.splitCell_earVertex hz]
    exact closure_singleton
  closure_earEdge := by
    intro f a b hl
    have harc := hE.isDrawing.edge_isArcBetween (hl.map earPos)
    rw [realize_cell, splitCell_earEdge hl.edge_mem, hE.edgeArc_diff hl,
      hE.splitCell_earVertex hl.left_mem, hE.splitCell_earVertex hl.right_mem,
      hE.closure_edgeArc_diff hl]
    refine Set.Subset.antisymm (fun x hx => ?_) ?_
    · by_cases hxab : x ∈ ({earPos a, earPos b} : Set Plane)
      · rcases hxab with rfl | rfl
        exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
      · exact Or.inl ⟨hx, hxab⟩
    · rintro x (hx | hx | hx)
      · exact hx.1
      · rw [Set.mem_singleton_iff.1 hx]
        exact harc.left_mem
      · rw [Set.mem_singleton_iff.1 hx]
        exact harc.right_mem

/-- **The induction step of `lem:cellulation-invariants` over the second elementary operation,
end to end.** From a realization of `S` satisfying assertions (i) and (vii) and a drawing of
the ear as a polygonal crosscut, a realization of `S.splitFace d` satisfying (i) and (vii),
refining it along `SplitData.parent`. -/
theorem isCellDecomposition_and_isFaceJordan_realize (hS : S.CombInvariants) {D : Set Plane}
    (hcd : R.IsCellDecomposition D) (hJ : R.IsFaceJordan) :
    (realize R d earPos earDraw hE).IsCellDecomposition D ∧
      (realize R d earPos earDraw hE).IsFaceJordan ∧
      (realize R d earPos earDraw hE).Refines R d.parent :=
  (isCrosscutSplit_realize hE hcd hJ).isCellDecomposition_and_isFaceJordan hS hcd hJ

end SplitData

end CellStructure

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/RealizeSplit.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/MatchedSplit.lean ======
section


/-!
# The skeleton homeomorphism across a 2-cell split

`Schoenflies/RealizeSplit.lean` builds **one** realization of `S.splitFace d` from a realization
`R` of `S` and a drawing of the ear as a polygonal crosscut. A *matched* cellulation is two
realizations of one abstract structure together with the skeleton homeomorphism between them
(`def:matched-pair` clause 3), so the split has to be performed on both sides at once and the
skeleton homeomorphism has to be carried across. That is what this module does.

## Blueprint

* `def:matched-pair`, clause 3 — the chosen homeomorphism `g : |Γ| → |Γ'|`, recorded as
  `Schoenflies.CellStructure.SkeletonHomeo`, extended across one split.
* `def:generated-structure`, operation 2 — the 2-cell split, whose two realizations are the
  output of `Schoenflies.CellStructure.SplitData.realize`.

## What is constructed

* `Schoenflies.CellStructure.SplitData.skeletonSet_realize` — **the split's realized 1-skeleton
  is the old one together with the drawn ear**, as a point set. Everything else rests on this.
* `Schoenflies.CellStructure.SplitData.EarHomeo` — the chosen homeomorphism between the two
  drawn ears (see the next section).
* `Schoenflies.CellStructure.SplitData.EarHomeo.symm` — the same chosen matching with source
  and target reversed, used by finite-transfer direction (b).
* `Schoenflies.CellStructure.SplitData.splitMap` / `splitInvMap` — the transported map and its
  inverse, as plain functions `Plane → Plane`: `g` on the old skeleton, the ear map off it.
* `Schoenflies.CellStructure.SplitData.splitHomeo` — the `SkeletonHomeo` between the two split
  realizations. A `def` with lemmas, not an `∃`-packaged bundle.
* `Schoenflies.CellStructure.SplitData.splitHomeo_eqOn` — **the transported map agrees with `g`
  on the whole old skeleton.** This is exactly `Schoenflies.StageSequence.skelHomeo_succ` at a
  split step, and it is the reason the construction is "extend `g` by the ear map" rather than
  "rebuild a homeomorphism from scratch".

## How the ear map is presented, and why

Two shapes were available.

(a) **As data**: a map `Plane → Plane` (with an inverse) carrying the drawn source ear onto the
drawn target ear, vertex to corresponding vertex and edge arc to corresponding edge arc.

(b) **Built edge by edge** from the two `EarCrosscut`s, by composing one edge's parametrization
with the inverse of the other's.

This module takes **(a)**, as `EarHomeo`. The reason is the consumer, not the construction:
`def:matched-pair` clause 3 says that `g` *restricts to a fixed chosen homeomorphism* on each
corresponding pair of cells, so a caller assembling a matched pair is holding such a chosen
homeomorphism already — for the old cells it is `g` itself, and for the ear's cells it is
whatever the producer of the two crosscuts chose. Shape (b) would manufacture a second,
different homeomorphism from the two parametrizations, and the caller would then have to prove
that its own choice agrees with the manufactured one. It would also silently fix an orientation
of every ear edge: `Graph.IsDrawing.edge_param` is orientation-free, so `earDraw₁ f 0` and
`earDraw₂ f 0` need not be the ends that correspond, and (b) would need the `SubdivData.leftParam`
trick of `Schoenflies/RealizeSubdiv.lean` replayed per edge.

Every field of `EarHomeo` is therefore something the caller supplies, and none of them mentions
`R₁`, `R₂` or `g`: the ear map is a statement about the two drawn ears alone. In particular
**no compatibility hypothesis between `m` and `g` is asked for**, because none is needed: at the
ear's two ends `m.toFun` and `g.toFun` are *forced* to agree, both being pinned to
`R₂.pos d.source` and `R₂.pos d.target` — `m` by `earPos_apply` together with the two `pos_source`
/ `pos_target` clauses of the two `EarCrosscut`s, and `g` by its own `pos_apply`. That is
`EarHomeo.toFun_pos_source` / `toFun_pos_target` below.

## The proof, in one paragraph

The new skeleton is a union of two **closed** sets — the old realized skeleton
(`Realization.isCompact_skeletonSet`) and the drawn ear, which is an arc
(`EarCrosscut.isArcBetween_earSet`) and hence compact. Continuity of the transported map is the
pasting lemma `Schoenflies.Plane.continuousOn_union_of_isClosed` on those two pieces; the two
pieces meet exactly in the ear's two ends (`EarCrosscut.earSet_inter_skeletonSet`, which is
`SplitData.vertexSet_inter` made geometric), and there the two prescriptions agree. Injectivity
and the two inverse laws are injectivity on each piece plus the fact that the *images* also meet
only in the two images of the ends — for which the target-side
`EarCrosscut.earSet_inter_skeletonSet` is again what is spent. `pos_apply` and `edgeArc_image`
split into the old cells, where `g`'s own fields serve verbatim, and the ear's cells, where
`EarHomeo`'s two matching clauses are the statement.

## What is *not* here

The **subdivision** analogue — the transported skeleton homeomorphism across an edge
subdivision — is deliberately absent. It is being built concurrently on branch
`wt/arc-monotone`, where the missing ingredient (a homeomorphism between two arcs fixing their
ends is monotone, hence carries initial subarcs to initial subarcs — see the section
"What is *not* here" of `Schoenflies/RealizeSubdiv.lean`) is the actual content. Nothing below
depends on it, and nothing below should be duplicated there: this module is the split case only.

## The general lemma this needed

`Graph.pointSet_congr` — the point set of a plane graph depends on the drawing only through the
arcs of the graph's own edges. It is stated in the root `Graph` namespace next to
`Graph.pointSet_union` (which lives in `Schoenflies/FaceCycles.lean`); if a second consumer
appears it belongs there or in `Schoenflies/Graph/Drawing.lean`.
-/

open Set Schoenflies
open scoped Graph

namespace Graph

variable {β : Type*} {G : Graph Plane β}

/-- **The point set of a plane graph only sees the arcs of its own edges.** Two drawings that
agree, arc for arc, on `E(G)` give `G` the same point set. This is what makes the split's
`splitDrawing` — which is `R.drawing` on the old edges and `earDraw` on the ear's — restrict on
each half of the union to the drawing that half came with. -/
theorem pointSet_congr {drw drw' : β → ℝ → Plane}
    (h : ∀ ⦃e⦄, e ∈ E(G) → edgeArc drw e = edgeArc drw' e) :
    pointSet G drw = pointSet G drw' := by
  rw [pointSet, pointSet]
  exact congrArg _ (Set.iUnion₂_congr fun e he => h he)

end Graph

namespace Schoenflies

namespace CellStructure

variable {γ : Type*} {S : CellStructure γ}

/-- **A realized 0-cell is a point of the realized 1-skeleton.** The inlined form of this
appears at least four times on `main` (`SkeletonHomeo.symm`, `Realization.disjoint_skeleton`
arguments in `Schoenflies/RealizeSplit.lean`, …); it belongs next to
`Realization.skeletonSet` in `Schoenflies/CombinatorialInvariance.lean`. -/
theorem Realization.pos_mem_skeletonSet (R : S.Realization) {v : γ} (hv : v ∈ V(S.skel)) :
    R.pos v ∈ R.skeletonSet :=
  Graph.vertexSet_subset_pointSet (by rw [Realization.vertexSet_graph]; exact ⟨v, hv, rfl⟩)

namespace SplitData

variable {d : S.SplitData}

/-! ## The realized 1-skeleton of a split

A 2-cell split adds the drawn ear to the drawn 1-skeleton and changes nothing else. This is the
geometric statement the whole module rests on: it turns every clause of `SkeletonHomeo`, which
quantifies over the *new* skeleton, into a pair of clauses over the two closed pieces. -/

/-- **The realized 1-skeleton after a 2-cell split is the old one together with the drawn ear.**

`EarCrosscut.splitGraph_eq` says the new drawn graph is the union of the old one with the drawn
ear; `Graph.pointSet_union` splits the point set of that union; and `Graph.pointSet_congr`
replaces the split drawing by the drawing each half came with. -/
theorem skeletonSet_realize {R : S.Realization} {earPos : γ → Plane} {earDraw : γ → ℝ → Plane}
    (hE : d.EarCrosscut R earPos earDraw) :
    (d.realize R earPos earDraw hE).skeletonSet = R.skeletonSet ∪ d.earSet earPos earDraw := by
  have hstep : (d.realize R earPos earDraw hE).skeletonSet =
      Graph.pointSet (R.graph.union (d.earGraph earPos)) (d.splitDrawing R earDraw) := by
    rw [← hE.splitGraph_eq]
    rfl
  rw [hstep, Graph.pointSet_union]
  congr 1
  · exact Graph.pointSet_congr fun e he =>
      edgeArc_splitDrawing_of_mem_skel (by rwa [Realization.edgeSet_graph] at he)
  · exact Graph.pointSet_congr fun e he =>
      edgeArc_splitDrawing_of_mem_ear (by rwa [d.edgeSet_earGraph] at he)

/-- **A 2-cell split only grows the realized 1-skeleton.** This is the field
`Schoenflies.StageSequence.skeletonSet_mono` at a split step. -/
theorem skeletonSet_subset_realize {R : S.Realization} {earPos : γ → Plane}
    {earDraw : γ → ℝ → Plane} (hE : d.EarCrosscut R earPos earDraw) :
    R.skeletonSet ⊆ (d.realize R earPos earDraw hE).skeletonSet :=
  (skeletonSet_realize hE).symm ▸ Set.subset_union_left

/-- The drawn ear is closed: it is a simple arc, hence compact. -/
theorem isClosed_earSet {R : S.Realization} {earPos : γ → Plane} {earDraw : γ → ℝ → Plane}
    (hE : d.EarCrosscut R earPos earDraw) : IsClosed (d.earSet earPos earDraw) :=
  hE.isArcBetween_earSet.isArc.isCompact.isClosed

/-! ## The chosen homeomorphism between the two drawn ears -/

/-- **The chosen homeomorphism between two drawings of one abstract ear.**

This is `def:matched-pair` clause 3 restricted to the cells the split creates: a homeomorphism
between the two drawn ears which matches corresponding vertices and corresponding edges. It is
data, not a proposition, and it mentions neither realization: everything it says is a statement
about the two drawings of `d.ear`.

`earPos_apply` and `edgeArc_image` are the two matching clauses. Together they force
`toFun '' (source ear) = (target ear)` (`EarHomeo.image_earSet`), which is why no separate
surjectivity clause is asked for. The inverse is supplied as data, exactly as in
`CellStructure.SkeletonHomeo`, so that no compactness argument is needed to speak of a
homeomorphism. -/
structure EarHomeo (d : S.SplitData) (earPos₁ : γ → Plane) (earDraw₁ : γ → ℝ → Plane)
    (earPos₂ : γ → Plane) (earDraw₂ : γ → ℝ → Plane) where
  /-- The map. -/
  toFun : Plane → Plane
  /-- Its inverse. -/
  invFun : Plane → Plane
  /-- The map is continuous on the source ear. -/
  continuousOn_toFun : ContinuousOn toFun (d.earSet earPos₁ earDraw₁)
  /-- The inverse is continuous on the target ear. -/
  continuousOn_invFun : ContinuousOn invFun (d.earSet earPos₂ earDraw₂)
  /-- The inverse undoes the map. -/
  leftInvOn : LeftInvOn invFun toFun (d.earSet earPos₁ earDraw₁)
  /-- The map undoes the inverse. -/
  rightInvOn : RightInvOn invFun toFun (d.earSet earPos₂ earDraw₂)
  /-- Corresponding vertices of the ear correspond. -/
  earPos_apply : ∀ ⦃z⦄, z ∈ V(d.ear) → toFun (earPos₁ z) = earPos₂ z
  /-- Corresponding edges of the ear correspond. -/
  edgeArc_image : ∀ ⦃f⦄, f ∈ E(d.ear) →
    toFun '' Graph.edgeArc earDraw₁ f = Graph.edgeArc earDraw₂ f

namespace EarHomeo

variable {earPos₁ earPos₂ : γ → Plane} {earDraw₁ earDraw₂ : γ → ℝ → Plane}
  (m : d.EarHomeo earPos₁ earDraw₁ earPos₂ earDraw₂)

/-- **The chosen map carries the source ear onto the target ear.** The point set of a drawn
graph is its vertices together with its edge arcs, and the two matching clauses handle those
two halves. -/
theorem image_earSet :
    m.toFun '' d.earSet earPos₁ earDraw₁ = d.earSet earPos₂ earDraw₂ := by
  rw [earSet, earSet, Graph.pointSet, Graph.pointSet, Set.image_union, Set.image_iUnion₂]
  congr 1
  · rw [d.vertexSet_earGraph, d.vertexSet_earGraph, ← Set.image_comp]
    exact Set.image_congr fun z hz => m.earPos_apply hz
  · rw [d.edgeSet_earGraph, d.edgeSet_earGraph]
    exact Set.iUnion₂_congr fun f hf => m.edgeArc_image hf

theorem injOn : InjOn m.toFun (d.earSet earPos₁ earDraw₁) := m.leftInvOn.injOn

theorem mapsTo :
    MapsTo m.toFun (d.earSet earPos₁ earDraw₁) (d.earSet earPos₂ earDraw₂) :=
  fun _ hx => m.image_earSet ▸ Set.mem_image_of_mem _ hx

/-- The inverse carries the target ear back into the source ear. Not a field: every point of
the target ear is the image of a point of the source ear, and there the inverse is a left
inverse. -/
theorem mapsTo_invFun :
    MapsTo m.invFun (d.earSet earPos₂ earDraw₂) (d.earSet earPos₁ earDraw₁) := by
  intro y hy
  rw [← m.image_earSet] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [m.leftInvOn hx]
  exact hx

/-- Reverse a chosen matching of two realized ears.  Direction (b) of finite transfer first
constructs the ear on the target side, so it naturally obtains the matching in the opposite
direction from the one consumed by `GeneratedPair.split`. -/
def symm : d.EarHomeo earPos₂ earDraw₂ earPos₁ earDraw₁ where
  toFun := m.invFun
  invFun := m.toFun
  continuousOn_toFun := m.continuousOn_invFun
  continuousOn_invFun := m.continuousOn_toFun
  leftInvOn := m.rightInvOn
  rightInvOn := m.leftInvOn
  earPos_apply := by
    intro z hz
    rw [← m.earPos_apply hz]
    apply m.leftInvOn
    exact Graph.vertexSet_subset_pointSet (by
      rw [d.vertexSet_earGraph]
      exact ⟨z, hz, rfl⟩)
  edgeArc_image := by
    intro f hf
    rw [← m.edgeArc_image hf]
    exact m.leftInvOn.image_image'
      (Graph.edgeArc_subset_pointSet (by rw [d.edgeSet_earGraph]; exact hf))

@[simp] theorem symm_toFun : m.symm.toFun = m.invFun := rfl

@[simp] theorem symm_invFun : m.symm.invFun = m.toFun := rfl

variable {R₁ R₂ : S.Realization}

/-- **At the ear's source end the chosen map is pinned to the old 0-cell's target position.**
This — with `SkeletonHomeo.pos_apply` — is why no compatibility hypothesis between the ear map
and `g` has to be asked for. -/
theorem toFun_pos_source (hE₁ : d.EarCrosscut R₁ earPos₁ earDraw₁)
    (hE₂ : d.EarCrosscut R₂ earPos₂ earDraw₂) :
    m.toFun (R₁.pos d.source) = R₂.pos d.source := by
  rw [← hE₁.pos_source, m.earPos_apply d.source_mem_ear, hE₂.pos_source]

theorem toFun_pos_target (hE₁ : d.EarCrosscut R₁ earPos₁ earDraw₁)
    (hE₂ : d.EarCrosscut R₂ earPos₂ earDraw₂) :
    m.toFun (R₁.pos d.target) = R₂.pos d.target := by
  rw [← hE₁.pos_target, m.earPos_apply d.target_mem_ear, hE₂.pos_target]

theorem invFun_pos_source (hE₁ : d.EarCrosscut R₁ earPos₁ earDraw₁)
    (hE₂ : d.EarCrosscut R₂ earPos₂ earDraw₂) :
    m.invFun (R₂.pos d.source) = R₁.pos d.source := by
  rw [← m.toFun_pos_source hE₁ hE₂, m.leftInvOn hE₁.pos_source_mem_earSet]

theorem invFun_pos_target (hE₁ : d.EarCrosscut R₁ earPos₁ earDraw₁)
    (hE₂ : d.EarCrosscut R₂ earPos₂ earDraw₂) :
    m.invFun (R₂.pos d.target) = R₁.pos d.target := by
  rw [← m.toFun_pos_target hE₁ hE₂, m.leftInvOn hE₁.pos_target_mem_earSet]

end EarHomeo

/-! ## The transported map -/

variable {R₁ R₂ : S.Realization} {earPos₁ earPos₂ : γ → Plane}
  {earDraw₁ earDraw₂ : γ → ℝ → Plane}

open scoped Classical in
/-- **The transported skeleton map**: `g` on the old realized skeleton, the chosen ear map off
it. Written with a test on the old skeleton rather than on the ear so that agreement with `g`
— `splitHomeo_eqOn`, i.e. `StageSequence.skelHomeo_succ` — holds by definition. -/
noncomputable def splitMap (g : SkeletonHomeo R₁ R₂)
    (m : d.EarHomeo earPos₁ earDraw₁ earPos₂ earDraw₂) : Plane → Plane :=
  fun x => if x ∈ R₁.skeletonSet then g.toFun x else m.toFun x

open scoped Classical in
/-- The transported inverse, by the same recipe on the target side. -/
noncomputable def splitInvMap (g : SkeletonHomeo R₁ R₂)
    (m : d.EarHomeo earPos₁ earDraw₁ earPos₂ earDraw₂) : Plane → Plane :=
  fun y => if y ∈ R₂.skeletonSet then g.invFun y else m.invFun y

variable {g : SkeletonHomeo R₁ R₂} {m : d.EarHomeo earPos₁ earDraw₁ earPos₂ earDraw₂}

theorem splitMap_of_mem_skeletonSet {x : Plane} (hx : x ∈ R₁.skeletonSet) :
    splitMap g m x = g.toFun x := by
  classical
  simp only [splitMap, ite_eq_left hx]

theorem splitMap_eqOn_skeletonSet : EqOn (splitMap g m) g.toFun R₁.skeletonSet :=
  fun _ hx => splitMap_of_mem_skeletonSet hx

theorem splitInvMap_of_mem_skeletonSet {y : Plane} (hy : y ∈ R₂.skeletonSet) :
    splitInvMap g m y = g.invFun y := by
  classical
  simp only [splitInvMap, ite_eq_left hy]

theorem splitInvMap_of_notMem_skeletonSet {y : Plane} (hy : y ∉ R₂.skeletonSet) :
    splitInvMap g m y = m.invFun y := by
  classical
  simp only [splitInvMap, ite_eq_right hy]

variable (hE₁ : d.EarCrosscut R₁ earPos₁ earDraw₁) (hE₂ : d.EarCrosscut R₂ earPos₂ earDraw₂)

include hE₁ hE₂

/-- **On the drawn ear the transported map is the chosen ear map** — including at the two ends,
where the two prescriptions agree because both are pinned to the target position of the old
0-cell. -/
theorem splitMap_of_mem_earSet {x : Plane} (hx : x ∈ d.earSet earPos₁ earDraw₁) :
    splitMap g m x = m.toFun x := by
  classical
  by_cases hs : x ∈ R₁.skeletonSet
  · rw [splitMap, ite_eq_left hs]
    have hends := hE₁.earSet_inter_skeletonSet ⟨hx, hs⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hends
    rcases hends with rfl | rfl
    · rw [g.pos_apply d.source_mem_skel, m.toFun_pos_source hE₁ hE₂]
    · rw [g.pos_apply d.target_mem_skel, m.toFun_pos_target hE₁ hE₂]
  · rw [splitMap, ite_eq_right hs]

theorem splitMap_eqOn_earSet : EqOn (splitMap g m) m.toFun (d.earSet earPos₁ earDraw₁) :=
  fun _ hx => splitMap_of_mem_earSet hE₁ hE₂ hx

/-- On the drawn target ear the transported inverse is the chosen ear map's inverse. -/
theorem splitInvMap_eqOn_earSet :
    EqOn (splitInvMap g m) m.invFun (d.earSet earPos₂ earDraw₂) := by
  classical
  intro y hy
  by_cases hs : y ∈ R₂.skeletonSet
  · rw [splitInvMap, ite_eq_left hs]
    have hends := hE₂.earSet_inter_skeletonSet ⟨hy, hs⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hends
    rcases hends with rfl | rfl
    · have h : g.invFun (R₂.pos d.source) = R₁.pos d.source := g.symm.pos_apply d.source_mem_skel
      rw [h, m.invFun_pos_source hE₁ hE₂]
    · have h : g.invFun (R₂.pos d.target) = R₁.pos d.target := g.symm.pos_apply d.target_mem_skel
      rw [h, m.invFun_pos_target hE₁ hE₂]
  · rw [splitInvMap, ite_eq_right hs]

/-- **A point of the source ear off the old skeleton is carried off the old target skeleton.**
The image lies on the target ear, and the target ear meets the target skeleton only in the two
ends — whose preimages under the (injective) ear map are the two ends on the source side, which
*are* on the source skeleton. -/
theorem toFun_notMem_skeletonSet {x : Plane} (hx : x ∈ d.earSet earPos₁ earDraw₁)
    (hs : x ∉ R₁.skeletonSet) : m.toFun x ∉ R₂.skeletonSet := by
  intro hcon
  have hends := hE₂.earSet_inter_skeletonSet ⟨m.mapsTo hx, hcon⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hends
  rcases hends with heq | heq
  · rw [← m.toFun_pos_source hE₁ hE₂] at heq
    exact hs (m.injOn hx hE₁.pos_source_mem_earSet heq ▸ R₁.pos_mem_skeletonSet d.source_mem_skel)
  · rw [← m.toFun_pos_target hE₁ hE₂] at heq
    exact hs (m.injOn hx hE₁.pos_target_mem_earSet heq ▸ R₁.pos_mem_skeletonSet d.target_mem_skel)

/-- The mirror statement on the target side, for the inverse. -/
theorem invFun_notMem_skeletonSet {y : Plane} (hy : y ∈ d.earSet earPos₂ earDraw₂)
    (hs : y ∉ R₂.skeletonSet) : m.invFun y ∉ R₁.skeletonSet := by
  intro hcon
  have hx : m.invFun y ∈ d.earSet earPos₁ earDraw₁ := m.mapsTo_invFun hy
  have hends := hE₁.earSet_inter_skeletonSet ⟨hx, hcon⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hends
  have hback : m.toFun (m.invFun y) = y := m.rightInvOn hy
  rcases hends with heq | heq
  · rw [heq, m.toFun_pos_source hE₁ hE₂] at hback
    exact hs (hback ▸ R₂.pos_mem_skeletonSet d.source_mem_skel)
  · rw [heq, m.toFun_pos_target hE₁ hE₂] at hback
    exact hs (hback ▸ R₂.pos_mem_skeletonSet d.target_mem_skel)

/-! ## The skeleton homeomorphism across the split -/

/-- **The skeleton homeomorphism, transported across a 2-cell split.**

Given two realizations of one abstract cell structure, the skeleton homeomorphism `g` between
them, a drawing of the ear as a polygonal crosscut on *each* side, and the chosen homeomorphism
between the two drawn ears, this is the skeleton homeomorphism between the two split
realizations — `def:matched-pair` clause 3 for the structure `S.splitFace d`.

It is an *extension* of `g`, not a new map: `splitHomeo_eqOn` says it agrees with `g` on the
whole old realized skeleton, which is precisely the field `StageSequence.skelHomeo_succ`. -/
noncomputable def splitHomeo (g : SkeletonHomeo R₁ R₂)
    (hE₁ : d.EarCrosscut R₁ earPos₁ earDraw₁) (hE₂ : d.EarCrosscut R₂ earPos₂ earDraw₂)
    (m : d.EarHomeo earPos₁ earDraw₁ earPos₂ earDraw₂) :
    SkeletonHomeo (d.realize R₁ earPos₁ earDraw₁ hE₁) (d.realize R₂ earPos₂ earDraw₂ hE₂) where
  toFun := splitMap g m
  invFun := splitInvMap g m
  continuousOn_toFun := by
    rw [skeletonSet_realize hE₁]
    refine Plane.continuousOn_union_of_isClosed R₁.isCompact_skeletonSet.isClosed
      (isClosed_earSet hE₁) (g.continuousOn_toFun.congr splitMap_eqOn_skeletonSet) ?_
    exact m.continuousOn_toFun.congr (splitMap_eqOn_earSet hE₁ hE₂)
  continuousOn_invFun := by
    rw [skeletonSet_realize hE₂]
    refine Plane.continuousOn_union_of_isClosed R₂.isCompact_skeletonSet.isClosed
      (isClosed_earSet hE₂) (g.continuousOn_invFun.congr fun _ hy =>
        splitInvMap_of_mem_skeletonSet hy) ?_
    exact m.continuousOn_invFun.congr (splitInvMap_eqOn_earSet hE₁ hE₂)
  leftInvOn := by
    rw [skeletonSet_realize hE₁]
    rintro x (hx | hx)
    · rw [splitMap_of_mem_skeletonSet hx,
        splitInvMap_of_mem_skeletonSet (g.image_skeletonSet ▸ Set.mem_image_of_mem _ hx),
        g.leftInvOn hx]
    · by_cases hs : x ∈ R₁.skeletonSet
      · rw [splitMap_of_mem_skeletonSet hs,
          splitInvMap_of_mem_skeletonSet (g.image_skeletonSet ▸ Set.mem_image_of_mem _ hs),
          g.leftInvOn hs]
      · rw [splitMap_of_mem_earSet hE₁ hE₂ hx,
          splitInvMap_of_notMem_skeletonSet (toFun_notMem_skeletonSet hE₁ hE₂ hx hs),
          m.leftInvOn hx]
  rightInvOn := by
    rw [skeletonSet_realize hE₂]
    rintro y (hy | hy)
    · rw [splitInvMap_of_mem_skeletonSet hy,
        splitMap_of_mem_skeletonSet (g.symm.image_skeletonSet ▸ Set.mem_image_of_mem _ hy),
        g.rightInvOn hy]
    · by_cases hs : y ∈ R₂.skeletonSet
      · rw [splitInvMap_of_mem_skeletonSet hs,
          splitMap_of_mem_skeletonSet (g.symm.image_skeletonSet ▸ Set.mem_image_of_mem _ hs),
          g.rightInvOn hs]
      · rw [splitInvMap_of_notMem_skeletonSet hs,
          splitMap_of_mem_earSet hE₁ hE₂ (m.mapsTo_invFun hy), m.rightInvOn hy]
  pos_apply := by
    intro v hv
    have hv' : v ∈ V(S.skel) ∪ V(d.ear) := hv
    rcases hv' with hv' | hv'
    · change splitMap g m (d.splitPos R₁ earPos₁ v) = d.splitPos R₂ earPos₂ v
      rw [hE₁.splitPos_eq hv', hE₂.splitPos_eq hv',
        splitMap_of_mem_skeletonSet (R₁.pos_mem_skeletonSet hv'), g.pos_apply hv']
    · change splitMap g m (d.splitPos R₁ earPos₁ v) = d.splitPos R₂ earPos₂ v
      rw [splitPos_of_mem_ear hv', splitPos_of_mem_ear hv',
        splitMap_of_mem_earSet hE₁ hE₂ (EarCrosscut.mem_earSet_of_mem_ear hv'),
        m.earPos_apply hv']
  edgeArc_image := by
    intro e he
    have he' : e ∈ E(S.skel) ∪ E(d.ear) := he
    rcases he' with he' | he'
    · change splitMap g m '' Graph.edgeArc (d.splitDrawing R₁ earDraw₁) e =
        Graph.edgeArc (d.splitDrawing R₂ earDraw₂) e
      rw [edgeArc_splitDrawing_of_mem_skel he', edgeArc_splitDrawing_of_mem_skel he',
        Set.image_congr (fun x hx => splitMap_of_mem_skeletonSet
          (Graph.edgeArc_subset_pointSet (by rwa [Realization.edgeSet_graph]) hx)),
        g.edgeArc_image he']
    · change splitMap g m '' Graph.edgeArc (d.splitDrawing R₁ earDraw₁) e =
        Graph.edgeArc (d.splitDrawing R₂ earDraw₂) e
      rw [edgeArc_splitDrawing_of_mem_ear he', edgeArc_splitDrawing_of_mem_ear he',
        Set.image_congr (fun x hx => splitMap_of_mem_earSet hE₁ hE₂
          (EarCrosscut.edgeArc_subset_earSet he' hx)),
        m.edgeArc_image he']

@[simp] theorem splitHomeo_toFun : (splitHomeo g hE₁ hE₂ m).toFun = splitMap g m := rfl

@[simp] theorem splitHomeo_invFun : (splitHomeo g hE₁ hE₂ m).invFun = splitInvMap g m := rfl

/-- **The transported map agrees with `g` on the whole old realized skeleton.**

This is the field `Schoenflies.StageSequence.skelHomeo_succ` at a 2-cell split step: consecutive
skeleton maps agree wherever both are defined. It holds by definition, which is the point of
building the map by extension rather than by rebuilding. -/
theorem splitHomeo_eqOn :
    EqOn (splitHomeo g hE₁ hE₂ m).toFun g.toFun R₁.skeletonSet :=
  splitMap_eqOn_skeletonSet

/-- On the drawn ear the transported map is the chosen ear map — the other half of
`def:matched-pair` clause 3 for a split. -/
theorem splitHomeo_eqOn_earSet :
    EqOn (splitHomeo g hE₁ hE₂ m).toFun m.toFun (d.earSet earPos₁ earDraw₁) :=
  splitMap_eqOn_earSet hE₁ hE₂

end SplitData

end CellStructure

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/MatchedSplit.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/BoundaryCyclesGenerated.lean ======
section


/-!
# Boundary cycles under the elementary cellulation operations

This module proves that the face-boundary invariant used to construct the two paths of an ear
step is closed under face splitting and edge subdivision.  The split proof is combinatorial:
each new boundary is one old boundary arc followed by the reverse of the inserted ear.

## Blueprint

* `Schoenflies.CellStructure.SplitData.boundaryCycles` — preservation under operation 2 of
  `def:generated-structure`.
* `Schoenflies.CellStructure.SubdivData.boundaryCycles` — preservation under operation 1.
* `Schoenflies.GeneratedStructure.boundaryCycles` — the closed induction.
-/

open Set
open scoped Graph

namespace Schoenflies

namespace CellStructure

variable {γ : Type*} {S : CellStructure γ}

namespace SplitData

variable (d : S.SplitData)

/-- An old walk visits the same vertices when read in the enlarged skeleton. -/
theorem walkVertices_oldWalk {u v : γ} {W : List γ} (h : S.skel.IsWalk u W v) :
    d.skeleton.walkVertices u W = S.skel.walkVertices u W := by
  apply Set.Subset.antisymm
  · intro z hz
    rcases Graph.mem_walkVertices_iff.1 hz with rfl | ⟨f, hf, y, hlink⟩
    · exact Graph.mem_walkVertices_self
    · rw [SplitData.skeleton, d.compatible.union_isLink] at hlink
      rcases hlink with hlink | hlink
      · exact Graph.mem_walkVertices_of_mem_covered ⟨f, hf, y, hlink⟩
      · exact (Set.disjoint_left.1 d.disjoint_edgeSet (h.edge_mem hf)
          hlink.edge_mem).elim
  · exact Graph.walkVertices_mono_of_le d.le_skeleton

/-- The ear walk visits exactly the vertices of the abstract ear graph, even when read in the
enlarged skeleton. -/
theorem walkVertices_earWalk :
    d.skeleton.walkVertices d.source d.earWalk = V(d.ear) := by
  apply Set.Subset.antisymm
  · intro z hz
    rcases Graph.mem_walkVertices_iff.1 hz with rfl | ⟨f, hf, y, hlink⟩
    · exact d.isPathGraph.source_mem
    · rw [SplitData.skeleton, d.compatible.union_isLink] at hlink
      rcases hlink with hlink | hlink
      · exact (Set.disjoint_left.1 d.disjoint_edgeSet hlink.edge_mem
          (d.isPathGraph.mem_edgeSet hf)).elim
      · exact hlink.left_mem
  · rw [d.isPathGraph.vertexSet_eq]
    exact Graph.walkVertices_mono_of_le d.ear_le_skeleton

/-- The reverse ear walk has the same vertex carrier. -/
theorem walkVertices_reverse_earWalk :
    d.skeleton.walkVertices d.target d.earWalk.reverse = V(d.ear) := by
  rw [(d.isPathGraph.isWalk.mono d.ear_le_skeleton).reverse_walkVertices]
  exact d.walkVertices_earWalk

/-- The cells of an old walk are unchanged in the enlarged skeleton. -/
theorem pathCells_oldWalk {u v : γ} {W : List γ} (h : S.skel.IsWalk u W v) :
    (S.splitFace d).pathCells u W = S.pathCells u W := by
  rw [CellStructure.pathCells, CellStructure.pathCells, splitFace_skel,
    d.walkVertices_oldWalk h]

/-- The cells of the ear walk, read in the enlarged skeleton, are exactly the cells of the
abstract ear graph. -/
theorem pathCells_earWalk :
    (S.splitFace d).pathCells d.source d.earWalk = d.earCells := by
  rw [CellStructure.pathCells, splitFace_skel, d.walkVertices_earWalk, SplitData.earCells,
    d.isPathGraph.edgeSet_eq]
  exact Set.union_comm _ _

/-- Reversing the ear walk does not change its cell carrier. -/
theorem pathCells_reverse_earWalk :
    (S.splitFace d).pathCells d.target d.earWalk.reverse = d.earCells := by
  rw [FaceCycle.pathCells_reverse (d.isPathGraph.isPath.mono d.ear_le_skeleton).isWalk]
  exact d.pathCells_earWalk

/-- One old boundary path closed by the reverse ear is a boundary cycle of a new face. -/
theorem faceCycle_of_boundaryPath {newFace : γ} {P : List γ}
    (hface : newFace ∈ (S.splitFace d).faces)
    (hboundary : (S.splitFace d).boundary newFace = P ++ d.earWalk.reverse)
    (hP : S.skel.IsPath d.source P d.target)
    (hsub : ∀ ⦃σ : γ⦄, (S.splitFace d).sub σ newFace ↔
      σ = newFace ∨ σ ∈ d.earCells ∨ σ ∈ S.pathCells d.source P) :
    Nonempty ((S.splitFace d).FaceCycle newFace) := by
  have hPne : P ≠ [] := hP.ne_nil d.source_ne_target
  cases P with
  | nil => exact (hPne rfl).elim
  | cons f R => cases hP with
  | @cons _ w _ _ _ hlink hR hfresh =>
    have hR' := hR.mono d.le_skeleton
    have hQ' := d.isPathGraph.isPath.reverse.mono d.ear_le_skeleton
    have hmeet : ∀ y ∈ d.skeleton.walkVertices w R,
        y ∈ d.skeleton.walkVertices d.target d.earWalk.reverse → y = d.target := by
      intro y hyR hyQ
      have hyOld : y ∈ S.skel.walkVertices w R := by
        rw [← d.walkVertices_oldWalk hR.isWalk]
        exact hyR
      have hyEar : y ∈ V(d.ear) := d.walkVertices_reverse_earWalk ▸ hyQ
      have hyEnds : y ∈ ({d.source, d.target} : Set γ) := by
        rw [← d.vertexSet_inter]
        exact ⟨hyEar, hR.isWalk.walkVertices_subset hyOld⟩
      rcases hyEnds with rfl | rfl
      · exact (hfresh hyOld).elim
      · rfl
    have hpath : d.skeleton.IsPath w (R ++ d.earWalk.reverse) d.source :=
      hR'.append hQ' hmeet
    have hfreshEdge : f ∉ R ++ d.earWalk.reverse := by
      rw [List.mem_append, List.mem_reverse]
      rintro (hfR | hfQ)
      · exact (List.nodup_cons.1 (Graph.IsPath.nodup (.cons hlink hR hfresh))).1 hfR
      · exact Set.disjoint_left.1 d.disjoint_edgeSet hlink.edge_mem
          (d.isPathGraph.mem_edgeSet hfQ)
    have hcarrier : (S.splitFace d).pathCells d.source
          ((f :: R) ++ d.earWalk.reverse) =
        S.pathCells d.source (f :: R) ∪ d.earCells := by
      calc
        (S.splitFace d).pathCells d.source ((f :: R) ++ d.earWalk.reverse) =
            (S.splitFace d).pathCells d.source (f :: R) ∪
              (S.splitFace d).pathCells d.target d.earWalk.reverse :=
          FaceCycle.pathCells_append
            ((Graph.IsWalk.cons hlink hR.isWalk).mono d.le_skeleton)
            hQ'.isWalk
        _ = S.pathCells d.source (f :: R) ∪ d.earCells := by
          rw [d.pathCells_oldWalk (Graph.IsWalk.cons hlink hR.isWalk),
            d.pathCells_reverse_earWalk]
    refine ⟨{
      face_mem := hface
      edge := f
      source := w
      target := d.source
      walk := R ++ d.earWalk.reverse
      boundary_eq := hboundary
      isCycle := ⟨hlink.symm.mono d.le_skeleton, hpath, hfreshEdge⟩
      sub_face := ?_
    }⟩
    intro σ
    rw [hsub]
    change (σ = newFace ∨ σ ∈ d.earCells ∨ σ ∈ S.pathCells d.source (f :: R)) ↔
      σ = newFace ∨ σ ∈ (S.splitFace d).pathCells d.source
        ((f :: R) ++ d.earWalk.reverse)
    rw [hcarrier]
    simp only [Set.mem_union]
    tauto

/-- Face splitting preserves cyclic boundaries. -/
theorem boundaryCycles (hcycles : S.BoundaryCycles) (hS : S.CombInvariants) :
    (S.splitFace d).BoundaryCycles where
  cycle F hF := by
    rw [splitFace_faces] at hF
    rcases hF with rfl | rfl | ⟨hF, hFne⟩
    · apply d.faceCycle_of_boundaryPath (P := d.path₁)
      · rw [splitFace_faces]; exact Set.mem_insert _ _
      · simp [CellStructure.splitFace]
      · exact d.isPath₁
      · intro σ
        rw [splitFace_sub, d.subRel_face₁_iff]
        rfl
    · apply d.faceCycle_of_boundaryPath (P := d.path₂)
      · rw [splitFace_faces]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · simp [CellStructure.splitFace, d.face_ne.symm]
      · exact d.isPath₂
      · intro σ
        rw [splitFace_sub, d.subRel_face₂_iff]
        rfl
    · obtain ⟨c⟩ := hcycles.cycle F hF
      have hFc : F ∈ S.cells := S.mem_cells_of_mem_faces hF
      have hF₁ : F ≠ d.face₁ := fun heq => d.face₁_notMem (heq ▸ hFc)
      have hF₂ : F ≠ d.face₂ := fun heq => d.face₂_notMem (heq ▸ hFc)
      have hsubOld : ∀ σ, (S.splitFace d).sub σ F ↔ S.sub σ F := by
        intro σ
        rw [splitFace_sub, subRel_iff_of_mem_cells hS d hFc hFne]
        constructor
        · exact fun h => h.2.2
        · intro h
          refine ⟨hS.sub_mem_left h, ?_, h⟩
          rintro rfl
          exact hFne (hS.face_maximal d.face_mem h)
      have hclosed : S.skel.IsWalk c.target (c.edge :: c.walk) c.target :=
        .cons c.isCycle.isLink.symm c.isCycle.isPath.isWalk
      refine ⟨{
        face_mem := by
          rw [splitFace_faces]
          exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨hF, hFne⟩)
        edge := c.edge
        source := c.source
        target := c.target
        walk := c.walk
        boundary_eq := by
          simp [CellStructure.splitFace, hF₁, hF₂, c.boundary_eq]
        isCycle := ⟨c.isCycle.isLink.mono d.le_skeleton,
          c.isCycle.isPath.mono d.le_skeleton, c.isCycle.notMem⟩
        sub_face := ?_
      }⟩
      intro σ
      rw [hsubOld, c.sub_face, d.pathCells_oldWalk hclosed]

end SplitData

namespace SubdivData

variable (d : S.SubdivData)

/-- A list which is a path in one orientation is a path in every orientation in which the
same ordered edge list is a walk.  The only alternative first orientation can occur for a
single-edge path. -/
theorem isPath_of_isWalk_of_isPath {G : Graph γ γ} {a b x y : γ} {W : List γ}
    (hP : G.IsPath a W b) (hW : G.IsWalk x W y) : G.IsPath x W y := by
  induction hP generalizing x y with
  | nil ha =>
      cases hW with
      | nil hx => exact .nil hx
  | @cons a w b e W hl hP hfresh ih =>
      cases hW with
      | @cons _ w' _ _ _ hl' hW =>
        rcases hl.eq_and_eq_or_eq_and_eq hl' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .cons hl (ih hW) hfresh
        · have hnil : W = [] := by
            by_contra hne
            obtain ⟨f, hf, hinc⟩ := hW.exists_inc_source hne
            exact hfresh (Graph.mem_walkVertices_of_mem_covered ⟨f, hf, hinc⟩)
          subst W
          cases hW with
          | nil hu => exact Graph.IsPath.single hl.symm (Graph.IsPath.cons_ne hP hfresh).symm

/-- A walk avoiding the subdivided edge visits exactly the same vertices in the subdivided
skeleton. -/
theorem walkVertices_eq_of_notMem {u v : γ} {W : List γ} (h : S.skel.IsWalk u W v)
    (he : d.edge ∉ W) : d.skeleton.walkVertices u W = S.skel.walkVertices u W := by
  apply Set.Subset.antisymm
  · intro z hz
    rcases Graph.mem_walkVertices_iff.1 hz with rfl | ⟨f, hf, y, hl⟩
    · exact Graph.mem_walkVertices_self
    · rw [d.skeleton_isLink] at hl
      rcases hl with ⟨hl, -, -, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Graph.mem_walkVertices_of_mem_covered ⟨f, hf, y, hl⟩
      · exact (d.newEdge₁_notMem_edgeSet (h.edge_mem hf)).elim
      · exact (d.newEdge₂_notMem_edgeSet (h.edge_mem hf)).elim
  · intro z hz
    rcases Graph.mem_walkVertices_iff.1 hz with rfl | ⟨f, hf, y, hl⟩
    · exact Graph.mem_walkVertices_self
    · apply Graph.mem_walkVertices_of_mem_covered
      refine ⟨f, hf, y, d.skeleton_isLink.2 (Or.inl ⟨hl, ?_, ?_, ?_⟩)⟩
      · exact fun hfe => he (hfe ▸ hf)
      · exact fun hfe => d.newEdge₁_notMem_edgeSet (hfe ▸ hl.edge_mem)
      · exact fun hfe => d.newEdge₂_notMem_edgeSet (hfe ▸ hl.edge_mem)

namespace SubstWalk

variable {d : S.SubdivData} {u v : γ} {W W' : List γ}

/-- Every old visited vertex is still visited after subdivision. -/
theorem old_walkVertices_subset (hsub : d.SubstWalk u W W') :
    S.skel.walkVertices u W ⊆ d.skeleton.walkVertices u W' := by
  induction hsub with
  | nil u => intro z hz; simpa only [Graph.walkVertices_nil] using hz
  | forward hs ih =>
      intro z hz
      rcases Graph.mem_walkVertices_cons d.isLink hz with rfl | hz
      · exact Graph.mem_walkVertices_self
      · have hlink₁ : d.skeleton.IsLink d.newEdge₁ d.left d.newVertex :=
          d.skeleton_isLink.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have hlink₂ : d.skeleton.IsLink d.newEdge₂ d.newVertex d.right :=
          d.skeleton_isLink.2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
        exact Graph.mem_walkVertices_cons_of_mem hlink₁
          (Graph.mem_walkVertices_cons_of_mem hlink₂ (ih hz))
  | backward hs ih =>
      intro z hz
      rcases Graph.mem_walkVertices_cons d.isLink.symm hz with rfl | hz
      · exact Graph.mem_walkVertices_self
      · have hlink₂ : d.skeleton.IsLink d.newEdge₂ d.right d.newVertex :=
          d.skeleton_isLink.2 (Or.inr (Or.inr ⟨rfl, Sym2.eq_swap⟩))
        have hlink₁ : d.skeleton.IsLink d.newEdge₁ d.newVertex d.left :=
          d.skeleton_isLink.2 (Or.inr (Or.inl ⟨rfl, Sym2.eq_swap⟩))
        exact Graph.mem_walkVertices_cons_of_mem hlink₂
          (Graph.mem_walkVertices_cons_of_mem hlink₁ (ih hz))
  | other hl hf hs ih =>
      intro z hz
      rcases Graph.mem_walkVertices_cons hl hz with rfl | hz
      · exact Graph.mem_walkVertices_self
      · have hlink : d.skeleton.IsLink _ _ _ := d.skeleton_isLink.2 (Or.inl
          ⟨hl, hf, fun h => d.newEdge₁_notMem_edgeSet (h ▸ hl.edge_mem),
            fun h => d.newEdge₂_notMem_edgeSet (h ▸ hl.edge_mem)⟩)
        exact Graph.mem_walkVertices_cons_of_mem hlink (ih hz)

/-- A subdivision introduces no visited vertex except the named subdivision vertex. -/
theorem new_walkVertices_subset (hsub : d.SubstWalk u W W') {z : γ}
    (hz : z ∈ d.skeleton.walkVertices u W') :
    z = d.newVertex ∨ z ∈ S.skel.walkVertices u W := by
  induction hsub with
  | nil u => exact Or.inr (by simpa only [Graph.walkVertices_nil] using hz)
  | forward hs ih =>
      have hlink₁ : d.skeleton.IsLink d.newEdge₁ d.left d.newVertex :=
        d.skeleton_isLink.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have hlink₂ : d.skeleton.IsLink d.newEdge₂ d.newVertex d.right :=
        d.skeleton_isLink.2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
      rcases Graph.mem_walkVertices_cons hlink₁ hz with rfl | hz
      · exact Or.inr Graph.mem_walkVertices_self
      · rcases Graph.mem_walkVertices_cons hlink₂ hz with rfl | hz
        · exact Or.inl rfl
        · rcases ih hz with rfl | hz
          · exact Or.inl rfl
          · exact Or.inr (Graph.mem_walkVertices_cons_of_mem d.isLink hz)
  | backward hs ih =>
      have hlink₂ : d.skeleton.IsLink d.newEdge₂ d.right d.newVertex :=
        d.skeleton_isLink.2 (Or.inr (Or.inr ⟨rfl, Sym2.eq_swap⟩))
      have hlink₁ : d.skeleton.IsLink d.newEdge₁ d.newVertex d.left :=
        d.skeleton_isLink.2 (Or.inr (Or.inl ⟨rfl, Sym2.eq_swap⟩))
      rcases Graph.mem_walkVertices_cons hlink₂ hz with rfl | hz
      · exact Or.inr Graph.mem_walkVertices_self
      · rcases Graph.mem_walkVertices_cons hlink₁ hz with rfl | hz
        · exact Or.inl rfl
        · rcases ih hz with rfl | hz
          · exact Or.inl rfl
          · exact Or.inr (Graph.mem_walkVertices_cons_of_mem d.isLink.symm hz)
  | other hl hf hs ih =>
      have hlink : d.skeleton.IsLink _ _ _ := d.skeleton_isLink.2 (Or.inl
        ⟨hl, hf, fun h => d.newEdge₁_notMem_edgeSet (h ▸ hl.edge_mem),
          fun h => d.newEdge₂_notMem_edgeSet (h ▸ hl.edge_mem)⟩)
      rcases Graph.mem_walkVertices_cons hlink hz with rfl | hz
      · exact Or.inr Graph.mem_walkVertices_self
      · rcases ih hz with rfl | hz
        · exact Or.inl rfl
        · exact Or.inr (Graph.mem_walkVertices_cons_of_mem hl hz)

/-- Replacing one edge of a simple path by its two subdivision edges preserves simplicity. -/
theorem isPath (hsub : d.SubstWalk u W W') (hP : S.skel.IsPath u W v) :
    d.skeleton.IsPath u W' v := by
  induction hsub generalizing v with
  | nil u =>
      cases hP with
      | nil hu =>
          exact .nil (by rw [d.skeleton_vertexSet]; exact Set.mem_insert_of_mem _ hu)
  | forward hs ih =>
      cases hP with
      | @cons _ w _ _ _ hl hP hfresh =>
        have hw : d.right = w := d.isLink.right_unique hl
        subst w
        have heW : d.edge ∉ _ :=
          (List.nodup_cons.1 (Graph.IsPath.nodup (Graph.IsPath.cons hl hP hfresh))).1
        have hEq := SubdivData.SubstWalk.eq_of_notMem hs heW
        rw [hEq] at ih ⊢
        have htail := ih hP
        have hverts := d.walkVertices_eq_of_notMem hP.isWalk heW
        have hlink₁ : d.skeleton.IsLink d.newEdge₁ d.left d.newVertex :=
          d.skeleton_isLink.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have hlink₂ : d.skeleton.IsLink d.newEdge₂ d.newVertex d.right :=
          d.skeleton_isLink.2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
        refine .cons hlink₁ (.cons hlink₂ htail ?_) ?_
        · intro hz
          rw [hverts] at hz
          exact d.newVertex_notMem
            (S.mem_cells_of_mem_vertexSet (hP.isWalk.walkVertices_subset hz))
        · intro hz
          rcases Graph.mem_walkVertices_cons hlink₂ hz with hEq | hz
          · exact d.newVertex_notMem (hEq ▸ d.left_mem_cells)
          · apply hfresh
            rw [← hverts]
            exact hz
  | backward hs ih =>
      cases hP with
      | @cons _ w _ _ _ hl hP hfresh =>
        have hw : d.left = w := d.isLink.symm.right_unique hl
        subst w
        have heW : d.edge ∉ _ :=
          (List.nodup_cons.1 (Graph.IsPath.nodup (Graph.IsPath.cons hl hP hfresh))).1
        have hEq := SubdivData.SubstWalk.eq_of_notMem hs heW
        rw [hEq] at ih ⊢
        have htail := ih hP
        have hverts := d.walkVertices_eq_of_notMem hP.isWalk heW
        have hlink₂ : d.skeleton.IsLink d.newEdge₂ d.right d.newVertex :=
          d.skeleton_isLink.2 (Or.inr (Or.inr ⟨rfl, Sym2.eq_swap⟩))
        have hlink₁ : d.skeleton.IsLink d.newEdge₁ d.newVertex d.left :=
          d.skeleton_isLink.2 (Or.inr (Or.inl ⟨rfl, Sym2.eq_swap⟩))
        refine .cons hlink₂ (.cons hlink₁ htail ?_) ?_
        · intro hz
          rw [hverts] at hz
          exact d.newVertex_notMem
            (S.mem_cells_of_mem_vertexSet (hP.isWalk.walkVertices_subset hz))
        · intro hz
          rcases Graph.mem_walkVertices_cons hlink₁ hz with hEq | hz
          · exact d.newVertex_notMem (hEq ▸ d.right_mem_cells)
          · apply hfresh
            rw [← hverts]
            exact hz
  | other hl hf hs ih =>
      cases hP with
      | @cons _ w _ _ _ hl' hP hfresh =>
        have hw : _ = w := hl.right_unique hl'
        subst w
        have htail := ih hP
        have hlink : d.skeleton.IsLink _ _ _ := d.skeleton_isLink.2 (Or.inl
          ⟨hl, hf, fun h => d.newEdge₁_notMem_edgeSet (h ▸ hl.edge_mem),
            fun h => d.newEdge₂_notMem_edgeSet (h ▸ hl.edge_mem)⟩)
        refine .cons hlink htail ?_
        intro hz
        rcases SubdivData.SubstWalk.new_walkVertices_subset hs hz with hEq | hz
        · exact d.newVertex_notMem
            (hEq ▸ S.mem_cells_of_mem_vertexSet hl.left_mem)
        · exact hfresh hz

/-- Every output edge is either one of the two replacement edges or an old input edge. -/
theorem mem_input_of_mem_output (hsub : d.SubstWalk u W W') {x : γ} (hx : x ∈ W') :
    x = d.newEdge₁ ∨ x = d.newEdge₂ ∨ x ∈ W := by
  induction hsub with
  | nil => simp at hx
  | forward hs ih =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases ih hx with h | h | h
        exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (List.mem_cons_of_mem _ h))]
  | backward hs ih =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · rcases ih hx with h | h | h
        exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (List.mem_cons_of_mem _ h))]
  | other hl hne hs ih =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Or.inr (Or.inr (List.mem_cons_self ..))
      · rcases ih hx with h | h | h
        exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (List.mem_cons_of_mem _ h))]

/-- Every surviving old input edge occurs in the output. -/
theorem mem_output_of_mem_input_of_ne (hsub : d.SubstWalk u W W') {x : γ}
    (hx : x ∈ W) (hne : x ≠ d.edge) : x ∈ W' := by
  induction hsub with
  | nil => simp at hx
  | forward hs ih =>
      simp only [List.mem_cons] at hx
      rcases hx with h | hx
      · exact absurd h hne
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih hx))
  | backward hs ih =>
      simp only [List.mem_cons] at hx
      rcases hx with h | hx
      · exact absurd h hne
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih hx))
  | other hl hfe hs ih =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hx)

/-- The removed edge name never occurs in the replacement list. -/
theorem edge_notMem_output (hsub : d.SubstWalk u W W') : d.edge ∉ W' := by
  intro he
  induction hsub with
  | nil => simp at he
  | forward hs ih =>
      simp only [List.mem_cons] at he
      rcases he with h | h | he
      · exact d.newEdge₁_notMem (h ▸ d.edge_mem_cells)
      · exact d.newEdge₂_notMem (h ▸ d.edge_mem_cells)
      · exact ih he
  | backward hs ih =>
      simp only [List.mem_cons] at he
      rcases he with h | h | he
      · exact d.newEdge₂_notMem (h ▸ d.edge_mem_cells)
      · exact d.newEdge₁_notMem (h ▸ d.edge_mem_cells)
      · exact ih he
  | other hl hne hs ih =>
      simp only [List.mem_cons] at he
      rcases he with h | he
      · exact hne h.symm
      · exact ih he

/-- If the old walk crosses the subdivided edge, all three replacement cells occur in the
new path carrier. -/
theorem newCells_subset_pathCells (hsub : d.SubstWalk u W W') (he : d.edge ∈ W) :
    d.newCells ⊆ (S.subdivideEdge d).pathCells u W' := by
  induction hsub with
  | nil => simp at he
  | forward hs ih =>
      intro z hz
      rcases hz with rfl | rfl | rfl
      · exact Or.inr (Graph.mem_walkVertices_cons_of_mem
          (d.skeleton_isLink.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))) Graph.mem_walkVertices_self)
      · exact Or.inl (List.mem_cons_self ..)
      · exact Or.inl (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  | backward hs ih =>
      intro z hz
      rcases hz with rfl | rfl | rfl
      · exact Or.inr (Graph.mem_walkVertices_cons_of_mem
          (d.skeleton_isLink.2 (Or.inr (Or.inr ⟨rfl, Sym2.eq_swap⟩)))
          Graph.mem_walkVertices_self)
      · exact Or.inl (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      · exact Or.inl (List.mem_cons_self ..)
  | other hl hne hs ih =>
      simp only [List.mem_cons] at he
      rcases he with h | he
      · exact absurd h.symm hne
      · intro z hz
        rcases ih he hz with hz | hz
        · exact Or.inl (List.mem_cons_of_mem _ hz)
        · have hlink : d.skeleton.IsLink _ _ _ := d.skeleton_isLink.2 (Or.inl
            ⟨hl, hne, fun h => d.newEdge₁_notMem_edgeSet (h ▸ hl.edge_mem),
              fun h => d.newEdge₂_notMem_edgeSet (h ▸ hl.edge_mem)⟩)
          exact Or.inr (Graph.mem_walkVertices_cons_of_mem hlink hz)

/-- The exact cell-carrier update performed by an orientation-aware subdivision. -/
theorem pathCells_eq (hsub : d.SubstWalk u W W') (hW : S.skel.IsWalk u W v) :
    (S.subdivideEdge d).pathCells u W' =
      {z | (z ∈ S.pathCells u W ∧ z ≠ d.edge) ∨
        (d.edge ∈ W ∧ z ∈ d.newCells)} := by
  ext z
  by_cases he : d.edge ∈ W
  · constructor
    · rintro (hzOut | hz)
      · rcases hsub.mem_input_of_mem_output hzOut with rfl | rfl | hz
        · exact Or.inr ⟨he, Or.inr (Or.inl rfl)⟩
        · exact Or.inr ⟨he, Or.inr (Or.inr rfl)⟩
        · exact Or.inl ⟨Or.inl hz, fun h => hsub.edge_notMem_output (h ▸ hzOut)⟩
      · rcases hsub.new_walkVertices_subset hz with rfl | hz
        · exact Or.inr ⟨he, Or.inl rfl⟩
        · exact Or.inl ⟨Or.inr hz, fun h => Set.disjoint_left.1
            S.disjoint_vertexSet_edgeSet (hW.walkVertices_subset hz) (h ▸ d.edge_mem_edgeSet)⟩
    · rintro (⟨hz, hze⟩ | ⟨-, hz⟩)
      · rcases hz with hz | hz
        · exact Or.inl (hsub.mem_output_of_mem_input_of_ne hz hze)
        · exact Or.inr (hsub.old_walkVertices_subset hz)
      · exact hsub.newCells_subset_pathCells he hz
  · have hEq := SubdivData.SubstWalk.eq_of_notMem hsub he
    have hvertices := d.walkVertices_eq_of_notMem hW he
    constructor
    · rintro (hz | hz)
      · refine Or.inl ⟨Or.inl ?_, ?_⟩
        · rwa [hEq] at hz
        · intro h
          subst z
          exact hsub.edge_notMem_output hz
      · refine Or.inl ⟨Or.inr ?_, ?_⟩
        · rw [subdivideEdge_skel, hEq, hvertices] at hz
          exact hz
        · intro h
          subst z
          rw [subdivideEdge_skel, hEq, hvertices] at hz
          exact Set.disjoint_left.1 S.disjoint_vertexSet_edgeSet
            (hW.walkVertices_subset hz) d.edge_mem_edgeSet
    · rintro (⟨hz, -⟩ | ⟨h, -⟩)
      · rcases hz with hz | hz
        · exact Or.inl (hEq.symm ▸ hz)
        · exact Or.inr (by
            rw [subdivideEdge_skel, hEq, hvertices]
            exact hz)
      · exact absurd h he

/-- Substituting an edge in a cyclic boundary list produces another presentation of a simple
cycle, regardless of which admissible start vertex the boundary data selected. -/
theorem exists_isCycleThrough {e a b : γ} {D : List γ}
    (hsub : d.SubstWalk u (e :: D) W') (hW : S.skel.IsWalk u (e :: D) u)
    (hc : S.skel.IsCycleThrough e a b D) :
    ∃ e' a' D', W' = e' :: D' ∧ d.skeleton.IsCycleThrough e' a' u D' := by
  cases hsub with
  | forward hs =>
      cases hW with
      | @cons _ w _ _ _ hl htail =>
        have hw : d.right = w := d.isLink.right_unique hl
        subst w
        have htailP := SubdivData.isPath_of_isWalk_of_isPath hc.isPath htail
        have htail' := SubdivData.SubstWalk.isPath hs htailP
        have hEq := SubdivData.SubstWalk.eq_of_notMem hs hc.notMem
        rw [hEq] at htail'
        have hverts := d.walkVertices_eq_of_notMem htailP.isWalk hc.notMem
        have hlink₁ : d.skeleton.IsLink d.newEdge₁ d.left d.newVertex :=
          d.skeleton_isLink.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have hlink₂ : d.skeleton.IsLink d.newEdge₂ d.newVertex d.right :=
          d.skeleton_isLink.2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
        have hfresh : d.newVertex ∉ d.skeleton.walkVertices d.right D := by
          intro hz
          rw [hverts] at hz
          exact d.newVertex_notMem
            (S.mem_cells_of_mem_vertexSet (htailP.isWalk.walkVertices_subset hz))
        have hpath : d.skeleton.IsPath d.newVertex (d.newEdge₂ :: D) d.left :=
          .cons hlink₂ htail' hfresh
        have hnot : d.newEdge₁ ∉ d.newEdge₂ :: D := by
          intro hz
          rcases List.mem_cons.1 hz with hz | hz
          · exact d.newEdge_ne hz
          · exact d.newEdge₁_notMem_edgeSet (htailP.edge_mem hz)
        exact ⟨d.newEdge₁, d.newVertex, d.newEdge₂ :: D, by rw [hEq],
          hlink₁.symm, hpath, hnot⟩
  | backward hs =>
      cases hW with
      | @cons _ w _ _ _ hl htail =>
        have hw : d.left = w := d.isLink.symm.right_unique hl
        subst w
        have htailP := SubdivData.isPath_of_isWalk_of_isPath hc.isPath htail
        have htail' := SubdivData.SubstWalk.isPath hs htailP
        have hEq := SubdivData.SubstWalk.eq_of_notMem hs hc.notMem
        rw [hEq] at htail'
        have hverts := d.walkVertices_eq_of_notMem htailP.isWalk hc.notMem
        have hlink₂ : d.skeleton.IsLink d.newEdge₂ d.right d.newVertex :=
          d.skeleton_isLink.2 (Or.inr (Or.inr ⟨rfl, Sym2.eq_swap⟩))
        have hlink₁ : d.skeleton.IsLink d.newEdge₁ d.newVertex d.left :=
          d.skeleton_isLink.2 (Or.inr (Or.inl ⟨rfl, Sym2.eq_swap⟩))
        have hfresh : d.newVertex ∉ d.skeleton.walkVertices d.left D := by
          intro hz
          rw [hverts] at hz
          exact d.newVertex_notMem
            (S.mem_cells_of_mem_vertexSet (htailP.isWalk.walkVertices_subset hz))
        have hpath : d.skeleton.IsPath d.newVertex (d.newEdge₁ :: D) d.right :=
          .cons hlink₁ htail' hfresh
        have hnot : d.newEdge₂ ∉ d.newEdge₁ :: D := by
          intro hz
          rcases List.mem_cons.1 hz with hz | hz
          · exact d.newEdge_ne hz.symm
          · exact d.newEdge₂_notMem_edgeSet (htailP.edge_mem hz)
        exact ⟨d.newEdge₂, d.newVertex, d.newEdge₁ :: D, by rw [hEq],
          hlink₂.symm, hpath, hnot⟩
  | other hl hne hs =>
      cases hW with
      | @cons _ w _ _ _ hl' htail =>
        have hw : _ = w := hl.right_unique hl'
        subst w
        have htailP := SubdivData.isPath_of_isWalk_of_isPath hc.isPath htail
        have htail' := SubdivData.SubstWalk.isPath hs htailP
        have hlink : d.skeleton.IsLink _ _ _ := d.skeleton_isLink.2 (Or.inl
          ⟨hl, hne, fun h => d.newEdge₁_notMem_edgeSet (h ▸ hl.edge_mem),
            fun h => d.newEdge₂_notMem_edgeSet (h ▸ hl.edge_mem)⟩)
        refine ⟨e, _, _, rfl, hlink.symm, htail', ?_⟩
        show e ∉ _
        intro he
        rcases SubdivData.SubstWalk.mem_input_of_mem_output hs he with h | h | h
        · exact d.newEdge₁_notMem (h ▸ S.mem_cells_of_mem_edgeSet hl.edge_mem)
        · exact d.newEdge₂_notMem (h ▸ S.mem_cells_of_mem_edgeSet hl.edge_mem)
        · exact hc.notMem h

end SubstWalk

/-- Edge subdivision preserves cyclic boundaries. -/
theorem boundaryCycles (d : S.SubdivData) (hcycles : S.BoundaryCycles)
    (hS : S.CombInvariants) : (S.subdivideEdge d).BoundaryCycles where
  cycle F hF := by
    rw [subdivideEdge_faces] at hF
    obtain ⟨c⟩ := hcycles.cycle F hF
    obtain ⟨u, hW, hsub⟩ := d.boundary_subst hF
    rw [c.boundary_eq] at hW hsub
    obtain ⟨e', a', D', hlist, hcycle⟩ :=
      SubdivData.SubstWalk.exists_isCycleThrough hsub hW c.isCycle
    have hclosed : S.skel.IsWalk c.target (c.edge :: c.walk) c.target :=
      .cons c.isCycle.isLink.symm c.isCycle.isPath.isWalk
    have hOldCarrier : S.pathCells u (c.edge :: c.walk) =
        S.pathCells c.target (c.edge :: c.walk) :=
      FaceCycle.pathCells_eq_of_perm hW hclosed (.refl _) (by simp) (by simp)
    have hNewCarrier : (S.subdivideEdge d).pathCells u (e' :: D') =
        {z | (z ∈ S.pathCells u (c.edge :: c.walk) ∧ z ≠ d.edge) ∨
          (d.edge ∈ c.edge :: c.walk ∧ z ∈ d.newCells)} := by
      rw [← hlist]
      exact SubdivData.SubstWalk.pathCells_eq hsub hW
    have hedgeList : d.edge ∈ S.pathCells u (c.edge :: c.walk) ↔
        d.edge ∈ c.edge :: c.walk := by
      constructor
      · rintro (he | hv)
        · exact he
        · exact (Set.disjoint_left.1 S.disjoint_vertexSet_edgeSet
            (hW.walkVertices_subset hv) d.edge_mem_edgeSet).elim
      · exact Or.inl
    have hFc : F ∈ S.cells := S.mem_cells_of_mem_faces hF
    have hFe : F ≠ d.edge := S.faces_ne_edgeSet hF d.edge_mem_edgeSet
    refine ⟨{
      face_mem := by rwa [subdivideEdge_faces]
      edge := e'
      source := a'
      target := u
      walk := D'
      boundary_eq := hlist
      isCycle := hcycle
      sub_face := ?_
    }⟩
    intro σ
    rw [subdivideEdge_sub, hNewCarrier]
    change d.subRel σ F ↔ σ = F ∨
      ((σ ∈ S.pathCells u (c.edge :: c.walk) ∧ σ ≠ d.edge) ∨
        (d.edge ∈ c.edge :: c.walk ∧ σ ∈ d.newCells))
    constructor
    · intro h
      rcases h with ⟨-, -, hσe, -, h⟩ | ⟨heq, hnew⟩ | ⟨hσ, hFnew⟩ |
          ⟨hσ, hFnew⟩ | ⟨hσ, hFnew⟩ | ⟨hnew, -, h⟩
      · rcases c.sub_face.1 h with rfl | hcarrier
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨hOldCarrier.symm ▸ hcarrier, hσe⟩)
      · exact absurd (heq ▸ hnew) (SubdivData.notMem_newCells_of_mem_cells hFc)
      · rcases hFnew with rfl | rfl
        exacts [(d.newEdge₁_notMem hFc).elim, (d.newEdge₂_notMem hFc).elim]
      · exact (d.newEdge₁_notMem (hFnew ▸ hFc)).elim
      · exact (d.newEdge₂_notMem (hFnew ▸ hFc)).elim
      · rcases c.sub_face.1 h with hedge | hcarrier
        · exact absurd hedge.symm hFe
        · exact Or.inr (Or.inr ⟨hedgeList.1 (hOldCarrier.symm ▸ hcarrier), hnew⟩)
    · rintro (rfl | (⟨hcarrier, hσe⟩ | ⟨helist, hnew⟩))
      · exact d.subRel_of_old hFc hFc hFe hFe (hS.sub_refl hFc)
      · have hσc : σ ∈ S.cells := CellStructure.pathCells_subset_cells hW hcarrier
        have hsubOld : S.sub σ F := c.sub_face.2
          (Or.inr (hOldCarrier ▸ hcarrier))
        exact d.subRel_of_old hσc hFc hσe hFe hsubOld
      · have hsubEdge : S.sub d.edge F := c.sub_face.2
          (Or.inr (hOldCarrier ▸ hedgeList.2 helist))
        exact (d.newCells_subRel_iff hnew hFc).2 ⟨hFe, hsubEdge⟩

end SubdivData

/-! ### The invariant at every generated stage -/

/-- Every generated structure has cyclic face boundaries once the base structure does. -/
theorem _root_.Schoenflies.GeneratedStructure.boundaryCycles {S₀ S : CellStructure γ}
    (h : GeneratedStructure S₀ S) (hcycles : S₀.BoundaryCycles)
    (h₀ : S₀.CombInvariants) : S.BoundaryCycles := by
  induction h with
  | base => exact hcycles
  | subdivideEdge h d ih => exact d.boundaryCycles ih (h.combInvariants h₀)
  | splitFace h d ih => exact d.boundaryCycles ih (h.combInvariants h₀)

end CellStructure

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/BoundaryCyclesGenerated.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/Graph/Relabel.lean ======
section


/-!
# Relabelling the edges of a multigraph

Mathlib's `Graph.map` changes vertex names and deliberately leaves edge names fixed.  The ear
construction needs the complementary operation: give the finitely many edges of an ambient path
fresh abstract cell names while retaining every vertex and every incidence.

The relabelling map only has to be injective on the graph's edge set.  Walks, paths, and path
graphs then push forward by mapping their edge lists.
-/

open Set
open Schoenflies
open unitInterval
open scoped Graph

namespace Graph

variable {α β δ : Type*} {G : Graph α β} {f : β → δ}
  {e : β} {x y u v : α} {W : List β}

/-- Relabel every edge of `G` by a map injective on `E(G)`, without changing its vertices. -/
def relabelEdges (G : Graph α β) (f : β → δ) (hf : InjOn f E(G)) : Graph α δ where
  vertexSet := V(G)
  edgeSet := f '' E(G)
  IsLink d x y := ∃ e ∈ E(G), f e = d ∧ G.IsLink e x y
  isLink_symm := by
    intro d _
    constructor
    intro x y
    rintro ⟨e, he, rfl, hxy⟩
    exact ⟨e, he, rfl, hxy.symm⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro d x y v w ⟨e, he, hfe, hxy⟩ ⟨e', he', hfe', hvw⟩
    have heq : e = e' := hf he he' (hfe.trans hfe'.symm)
    exact hxy.left_eq_or_eq (heq ▸ hvw)
  edge_mem_iff_exists_isLink := by
    intro d
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
      exact ⟨x, y, e, he, rfl, hxy⟩
    · rintro ⟨x, y, e, he, rfl, -⟩
      exact ⟨e, he, rfl⟩
  left_mem_of_isLink := by
    rintro d x y ⟨e, -, -, hxy⟩
    exact hxy.left_mem

@[simp] theorem vertexSet_relabelEdges (G : Graph α β) (f : β → δ) (hf : InjOn f E(G)) :
    V(G.relabelEdges f hf) = V(G) := rfl

@[simp] theorem edgeSet_relabelEdges (G : Graph α β) (f : β → δ) (hf : InjOn f E(G)) :
    E(G.relabelEdges f hf) = f '' E(G) := rfl

@[simp] theorem relabelEdges_isLink (G : Graph α β) (f : β → δ) (hf : InjOn f E(G))
    (d : δ) (x y : α) :
    (G.relabelEdges f hf).IsLink d x y ↔
      ∃ e ∈ E(G), f e = d ∧ G.IsLink e x y :=
  Iff.rfl

/-- An old link survives after its edge receives its new name. -/
theorem IsLink.relabelEdges (hf : InjOn f E(G)) (h : G.IsLink e x y) :
    (G.relabelEdges f hf).IsLink (f e) x y :=
  ⟨e, h.edge_mem, rfl, h⟩

/-- Incidence in an edge-relabelled graph is exactly incidence of the uniquely represented
old edge. -/
theorem relabelEdges_inc (G : Graph α β) (f : β → δ) (hf : InjOn f E(G))
    (d : δ) (x : α) :
    (G.relabelEdges f hf).Inc d x ↔
      ∃ e ∈ E(G), f e = d ∧ G.Inc e x := by
  constructor
  · rintro ⟨y, e, he, hfe, hxy⟩
    exact ⟨e, he, hfe, y, hxy⟩
  · rintro ⟨e, he, rfl, y, hxy⟩
    exact ⟨y, hxy.relabelEdges hf⟩

/-- Relabelling an edge list does not change the vertices it covers. -/
theorem coveredVertices_relabelEdges (hf : InjOn f E(G)) {W : List β}
    (hW : ∀ e ∈ W, e ∈ E(G)) :
    (G.relabelEdges f hf).coveredVertices (W.map f) = G.coveredVertices W := by
  ext x
  constructor
  · rintro ⟨d, hd, y, hdy⟩
    obtain ⟨e, heW, rfl⟩ := List.mem_map.1 hd
    rcases hdy with ⟨g, hg, hge, hgy⟩
    have hgeq : g = e := hf hg (hW e heW) hge
    exact ⟨e, heW, y, hgeq ▸ hgy⟩
  · rintro ⟨e, heW, y, hey⟩
    exact ⟨f e, List.mem_map_of_mem heW, y, hey.relabelEdges hf⟩

/-- Relabelling a walk's edge list does not change its visited vertices. -/
theorem walkVertices_relabelEdges (hf : InjOn f E(G)) (u : α) {W : List β}
    (hW : ∀ e ∈ W, e ∈ E(G)) :
    (G.relabelEdges f hf).walkVertices u (W.map f) = G.walkVertices u W := by
  rw [walkVertices, walkVertices, coveredVertices_relabelEdges hf hW]

/-- A walk pushes forward along an injective relabelling of its edges. -/
theorem IsWalk.relabelEdges (hf : InjOn f E(G)) (h : G.IsWalk u W v) :
    (G.relabelEdges f hf).IsWalk u (W.map f) v := by
  induction h with
  | nil hx => exact .nil hx
  | cons hl _ ih => exact .cons (hl.relabelEdges hf) ih

/-- A path pushes forward along an injective relabelling of its edges. -/
theorem IsPath.relabelEdges (hf : InjOn f E(G)) (h : G.IsPath u W v) :
    (G.relabelEdges f hf).IsPath u (W.map f) v := by
  induction h with
  | nil hx => exact .nil hx
  | @cons u w v e W hl hW fresh ih =>
    refine .cons (hl.relabelEdges hf) ih ?_
    rw [walkVertices_relabelEdges hf w hW.isWalk.edgeSet_subset]
    exact fresh

/-- A graph which is exactly a path remains so after an injective edge relabelling. -/
theorem IsPathGraph.relabelEdges {P : Graph α β} (hf : InjOn f E(P))
    (h : P.IsPathGraph u W v) :
    (P.relabelEdges f hf).IsPathGraph u (W.map f) v where
  isPath := h.isPath.relabelEdges hf
  edgeSet_eq := by
    rw [edgeSet_relabelEdges, h.edgeSet_eq]
    ext d
    simp
  vertexSet_eq := by
    rw [vertexSet_relabelEdges, walkVertices_relabelEdges hf u h.isWalk.edgeSet_subset,
      h.vertexSet_eq]

/-- Relabelling preserves graph finiteness. -/
theorem Finite.relabelEdges [G.Finite] (hf : InjOn f E(G)) :
    (G.relabelEdges f hf).Finite where
  finite_vertexSet := by
    rw [vertexSet_relabelEdges]
    exact _root_.Graph.finite_vertexSet G
  finite_edgeSet := by
    rw [edgeSet_relabelEdges]
    exact (_root_.Graph.finite_edgeSet G).image f

/-- Relabelling preserves connectedness because every old walk pushes forward. -/
theorem Connected.relabelEdges (h : G.Connected) (hf : InjOn f E(G)) :
    (G.relabelEdges f hf).Connected := by
  constructor
  · simpa using h.nonempty
  · intro u hu v hv
    obtain ⟨W, hW⟩ := h.reaches (by simpa using hu) (by simpa using hv)
    exact ⟨W.map f, hW.relabelEdges hf⟩

/-- A walk surviving a vertex deletion still survives that deletion after edge relabelling. -/
theorem IsWalk.relabelEdges_deleteVerts {X : Set α} {u v : α} {W : List β}
    (hf : InjOn f E(G)) (h : (G.deleteVerts X).IsWalk u W v) :
    ((G.relabelEdges f hf).deleteVerts X).IsWalk u (W.map f) v := by
  induction h with
  | nil hx =>
      apply IsWalk.nil
      rw [vertexSet_deleteVerts, vertexSet_relabelEdges]
      exact hx
  | cons hl hW ih =>
      apply IsWalk.cons _ ih
      rw [deleteVerts_isLink] at hl ⊢
      exact ⟨hl.1.relabelEdges hf, hl.2.1, hl.2.2⟩

/-- Edge relabelling preserves 2-connectivity, including connectedness after deleting any one
vertex. -/
theorem IsTwoConnected.relabelEdges (h : G.IsTwoConnected) (hf : InjOn f E(G)) :
    (G.relabelEdges f hf).IsTwoConnected where
  hasThreeVertices := by
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := h.hasThreeVertices
    exact ⟨a, by simpa, b, by simpa, c, by simpa, hab, hac, hbc⟩
  connected := h.connected.relabelEdges hf
  deleteVerts_connected := by
    intro x hx
    have hxG : x ∈ V(G) := by simpa using hx
    have hdel := h.deleteVerts_connected hxG
    constructor
    · simpa only [vertexSet_deleteVerts, vertexSet_relabelEdges] using hdel.nonempty
    · intro u hu v hv
      have huG : u ∈ V(G.deleteVerts {x}) := by
        simpa only [vertexSet_deleteVerts, vertexSet_relabelEdges] using hu
      have hvG : v ∈ V(G.deleteVerts {x}) := by
        simpa only [vertexSet_deleteVerts, vertexSet_relabelEdges] using hv
      obtain ⟨W, hW⟩ := hdel.reaches huG hvG
      exact ⟨W.map f, hW.relabelEdges_deleteVerts hf⟩

/-! ### Relabelling a drawing -/

section Drawing

variable {G : Graph Plane β} {drawing : β → ℝ → Plane}

/-- The drawing with its edge argument translated back through an injective relabelling. -/
noncomputable def relabelDrawing [Nonempty β] (G : Graph α β) (f : β → δ)
    (drawing : β → ℝ → Plane) : δ → ℝ → Plane :=
  fun d => drawing (Function.invFunOn f E(G) d)

@[simp] theorem relabelDrawing_apply [Nonempty β] (hf : InjOn f E(G))
    {e : β} (he : e ∈ E(G)) :
    relabelDrawing G f drawing (f e) = drawing e := by
  rw [relabelDrawing, hf.leftInvOn_invFunOn he]

theorem edgeArc_relabelDrawing [Nonempty β] (hf : InjOn f E(G))
    {e : β} (he : e ∈ E(G)) :
    edgeArc (relabelDrawing G f drawing) (f e) = edgeArc drawing e := by
  change relabelDrawing G f drawing (f e) '' I = drawing e '' I
  rw [relabelDrawing_apply hf he]

/-- Edge relabelling changes neither the occupied point set nor any geometric edge arc. -/
theorem pointSet_relabelEdges [Nonempty β] (hf : InjOn f E(G)) :
    pointSet (G.relabelEdges f hf) (relabelDrawing G f drawing) = pointSet G drawing := by
  rw [pointSet, pointSet, vertexSet_relabelEdges, edgeSet_relabelEdges]
  congr 1
  apply Set.Subset.antisymm
  · refine Set.iUnion₂_subset fun d hd => ?_
    obtain ⟨e, he, rfl⟩ := hd
    rw [edgeArc_relabelDrawing hf he]
    intro x hx
    exact Set.mem_iUnion₂_of_mem he hx
  · refine Set.iUnion₂_subset fun e he => ?_
    rw [← edgeArc_relabelDrawing hf he]
    intro x hx
    exact Set.mem_iUnion₂_of_mem (show f e ∈ f '' E(G) from ⟨e, he, rfl⟩) hx

/-- Injectively changing edge names preserves a plane drawing and all of its drawn arcs. -/
theorem IsDrawing.relabelEdges [Nonempty β] (h : IsDrawing G drawing)
    (hf : InjOn f E(G)) :
    IsDrawing (G.relabelEdges f hf) (relabelDrawing G f drawing) where
  edge_param := by
    intro d hd
    obtain ⟨e, he, rfl⟩ := hd
    rw [relabelDrawing_apply hf he]
    obtain ⟨hc, hi, hlink⟩ := h.edge_param he
    exact ⟨hc, hi, hlink.relabelEdges hf⟩
  vertex_mem_edgeArc := by
    intro d x y v hlink hv hz
    rcases hlink with ⟨e, he, rfl, hxy⟩
    rw [edgeArc_relabelDrawing hf he] at hz
    exact h.vertex_mem_edgeArc hxy hv hz
  edge_inter := by
    intro d g hd hg hdg z hzd hzg
    obtain ⟨e, he, rfl⟩ := hd
    obtain ⟨e', he', rfl⟩ := hg
    rw [edgeArc_relabelDrawing hf he] at hzd
    rw [edgeArc_relabelDrawing hf he'] at hzg
    have hee' : e ≠ e' := fun hEq => hdg (congrArg f hEq)
    obtain ⟨hzV, ⟨x, hex⟩, ⟨y, he'y⟩⟩ := h.edge_inter he he' hee' hzd hzg
    exact ⟨hzV, ⟨x, hex.relabelEdges hf⟩, ⟨y, he'y.relabelEdges hf⟩⟩

end Drawing

end Graph
end
-- ====== end DifferentialGeometry/External/Schoenflies/Graph/Relabel.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/FiniteTransfer.lean ======
section


/-!
# Finite transfer, direction (a): toward the square

`thm:finite-transfer` is the largest single statement of the manuscript. This module states it —
in full, with every hypothesis — for **direction (a)** only, and proves as much of its four-step
proof as is within reach of what is on `main`.

Direction (b) is deliberately absent: its extra accessibility problem at the wild source
boundary needs `lem:tangent-cone`, `lem:compact-separation`(c) and the fresh-point bookkeeping
of the target mesh, none of which enters (a).

## The statement, and how it is read

The blueprint's (a) reads: *let `(Γ, Γ')` be a generated matched cellulation; suppose `H` is a
finite 2-connected plane graph containing a subdivision of `Γ`, with outer cycle `C`, with every
nonboundary edge polygonal, and with `|H| ∖ C` connected; then the common subdivision can be
made on `Γ'`, and `H` can be transferred to an admissible target realization `H'`; the resulting
generated matched cellulation refines the old one by explicit parent maps.*

Four objects carry that sentence.

* `Schoenflies.CellStructure.Realization.IsWeaklyAdmissible` and
  `Schoenflies.CellStructure.Realization.IsAdmissible` — `def:admissible-graph`. The weak form
  is exactly the strong one with connectedness of the open nonboundary part waived, which is
  what `def:generated-structure` requires of an intermediate stage and what
  `rem:intermediate-disconnection` insists on.
* `Schoenflies.GeneratedPair` — a generated matched cell structure *with its geometry*: the
  abstract structure, its two realizations, the skeleton homeomorphism, and the two cell
  decompositions. This is the Lean form of "`(Γ, Γ')` is a generated matched cellulation".
  It is a bundle of **data**, not an existential: every consumer reads `.src`, `.tgt`, `.homeo`
  by name.
* `Schoenflies.IsSourceExtension` — the hypotheses on `H`.
* `Schoenflies.IsTransferOf` — the conclusion, relating the new pair to the old one by an
  explicit parent map.

The one place where the Lean statement is *weaker in form* than the prose, and deliberately so:
"`H` can be transferred" is recorded as `T.src.skeletonSet = pointSet H Hdraw`, an equality of
point sets, rather than as a graph isomorphism onto `H`. The reason is step 1: the common
subdivision inserts a vertex at every intersection of a new edge with an old one, so the source
realization of the transferred structure realizes a *subdivision* of `H`, never `H` itself. What
survives verbatim is what the construction uses downstream — the occupied set, the
2-connectivity (which `lem:combinatorial-invariance` moves to the target) and the refinement.

## What is proved here

* **Step 1, the overlay** — `Schoenflies.exists_overlay_of_biUnion_finite`: the union of
  finitely many nondegenerate polygonal sets is the point set of a finite plane graph drawn by
  straight segments. That is `lem:polygonal-overlay` in the form step 1 needs, bridging
  `Schoenflies.polygonal_overlay`, which is stated for a list of segments, to the finite family
  of polygonal *arcs* a skeleton stage arrives as.
* **Step 4, target side** — `Schoenflies.exists_target_crosscut` and
  `Schoenflies.exists_target_crosscut_split`. In direction (a) the target face `F*` is a
  polygonal Jordan region in the square by `lem:cellulation-invariants`(vii); every point of its
  boundary is polygonally accessible from its interior by `lem:polygonal-side-accessibility`
  (target half); and `lem:accessible-endpoints` gives a polygonal crosscut `P* ⊆ closure F*`
  from `v*` to `w*`, which by `thm:general-crosscut` splits `F*` into exactly the two Jordan
  regions bounded by `P*` and the two boundary paths. These constructions supply the complete
  target-side argument.
* **The second sentence of step 2** — `…IsCellDecomposition.exists_unique_face_subset_cell` and
  `…IsCellDecomposition.exists_face_of_ear`: the interior of an ear lies in one current face,
  because it is connected and disjoint from the current skeleton, and its two endpoints then lie
  on that face's boundary cycle. `IsCellDecomposition.cellsAbsorb` derives the formerly named
  `CellsAbsorb` premise from the maintained cell-decomposition and Jordan-face invariants, so
  this requires no additional interface.
* **One ear insertion, step 3** — `exists_sourceEarStepData`,
  `EarCrosscut.exists_matched_target`, `earStepConstruction`, and `earStep`. The ambient source
  path is given fresh abstract cell names, its face split is realized on both sides, and a
  parameter-matching homeomorphism divides the target polygonal crosscut into exactly the same
  abstract edges. Matching source and target crosscuts then produce the next pair, compose both
  refinement maps, preserve every bundle invariant, and enlarge the occupied source graph by
  exactly the supplied ear, under the necessary `[Infinite γ]` name supply.
* **The last paragraph of the proof** — `Schoenflies.GeneratedPair.src_isAdmissible` and
  `Schoenflies.GeneratedPair.tgt_isAdmissible`. Admissibility of the *final* object is
  recovered from `lem:combinatorial-invariance`: the reproduced realization has the same
  2-connectivity and the same connectedness of the open nonboundary part as the given one.
  This uses only the hypotheses of the finite-transfer statement.
* **The induction scheme, steps 2 and 3** — `Schoenflies.transfer_of_ears`. With `earStep`
  supplying each insertion, `lem:relative-ear` in its iterated form
  (`Graph.IsTwoConnected.ear_decomposition`) transfers the whole extension. This is the backbone
  of the induction, and it honours `rem:intermediate-disconnection`: the invariant carried
  through the induction, `Schoenflies.IsPartialTransferOf`, asks only for *weak* admissibility,
  and connectedness of the open nonboundary part is restored only at the very end.

## Completion of step 1

This module keeps `Schoenflies.CommonSubdivision` as the compositional interface consumed by the
ear induction.  `Schoenflies/CommonSubdivision.lean` constructs it: it traces the part of `H`
supported on the old skeleton, proves that trace 2-connected, and carries all of its finitely many
vertices through matched source/target edge subdivisions.  Consequently direction (a) is exposed
there as `Schoenflies.finite_transfer_toward_square`.

## Blueprint

* `Schoenflies.CellStructure.Realization.IsWeaklyAdmissible`,
  `Schoenflies.CellStructure.Realization.IsAdmissible` — `def:admissible-graph`.
* `Schoenflies.GeneratedPair` — `def:generated-structure` with its two realizations,
  `def:matched-pair` and `def:matched-cellulation` folded in.
* `Schoenflies.IsSourceExtension` — the hypotheses of `thm:finite-transfer`(a) on `H`.
* `Schoenflies.IsPartialTransferOf`, `Schoenflies.IsTransferOf` — the conclusion of
  `thm:finite-transfer`, at an intermediate stage and at the end.
* `Schoenflies.exists_target_crosscut`, `Schoenflies.exists_target_crosscut_split` —
  the fourth paragraph of the proof of `thm:finite-transfer`, direction (a):
  `lem:cellulation-invariants`(vii) + `lem:polygonal-side-accessibility` +
  `lem:accessible-endpoints` + `thm:general-crosscut`.
* `Schoenflies.CellStructure.Realization.IsCellDecomposition.exists_unique_face_subset_cell`,
  `…IsCellDecomposition.exists_face_of_ear`,
  `…IsCellDecomposition.sub_of_pos_mem_closure_cell` — "the interior of each ear lies in one
  current face", with the two supporting facts
  `Schoenflies.CellStructure.Realization.cell_subset_skeletonSet` (hoisted to
  `Schoenflies/CombinatorialInvariance.lean`) and
  `Schoenflies.CellStructure.Realization.mem_faces_of_notMem_skeletonSet`.
* `Schoenflies.CellStructure.Realization.pos_mem_closure_cell_congr`,
  `Schoenflies.exists_target_ear` — "let `F*, v*, w*` be the corresponding face and endpoints in
  the other realization", and the whole fourth paragraph assembled from the source-side data.
* `Schoenflies.GeneratedPair.src_isAdmissible`, `Schoenflies.GeneratedPair.tgt_isAdmissible` —
  the last paragraph of the proof, via `lem:combinatorial-invariance`.
* `Schoenflies.exists_overlay_of_biUnion_finite` — `lem:polygonal-overlay` and
  `rem:polygonal-overlay-convention`, for a finite family of polygonal sets: the first half of
  step 1.
* `Schoenflies.earStep` — step 3; `Schoenflies.CommonSubdivision` — the step-1 interface,
  discharged by `Schoenflies.commonSubdivision` in `CommonSubdivision.lean`.
* `Schoenflies.transfer_of_ears_of_commonSubdivision_of_earStep`,
  `Schoenflies.finite_transfer_toward_square_of_commonSubdivision_of_earStep` — the
  finite-transfer induction parametrized by its two construction interfaces.
-/

open Metric Set
open scoped Graph

namespace Schoenflies

open Graph

variable {γ : Type*}

/-! ### `def:admissible-graph`

An admissible graph in the closed Jordan domain is a finite 2-connected plane graph whose outer
cycle is `C`, whose edges not contained in `C` are polygonal arcs with interiors in `D`, and
whose open nonboundary part `|Γ| ∖ C` is connected. A *weakly* admissible graph satisfies
everything but the last clause.

`outer` is the realized outer cycle and `dom` the closed domain; the open domain is `dom ∖
outer`. On the source side that reads `C` and `C ∪ D`; on the target side `S` and `Q`. -/

namespace CellStructure

namespace Realization

variable {S : CellStructure γ}

/-- **A weakly admissible realization** — `def:admissible-graph` with connectedness of the open
nonboundary part waived, which is what `def:generated-structure` requires of every intermediate
stage (`rem:intermediate-disconnection`). -/
structure IsWeaklyAdmissible (R : S.Realization) (outer dom : Set Plane) : Prop where
  /-- The drawn skeleton is 2-connected. -/
  isTwoConnected : R.graph.IsTwoConnected
  /-- The realized outer cycle is the prescribed curve. -/
  outerSet_eq : R.outerSet = outer
  /-- Every nonboundary edge is a polygonal arc. -/
  isPolygonal : ∀ ⦃e⦄, e ∈ E(S.skel) → e ∉ E(S.outerGraph) → IsPolygonal (edgeArc R.drawing e)
  /-- Every nonboundary edge has its interior in the open domain. Endpoints may lie on the
  outer cycle, as for a crosscut. -/
  cell_subset : ∀ ⦃e⦄, e ∈ E(S.skel) → e ∉ E(S.outerGraph) → R.cell e ⊆ dom \ outer
  /-- The whole skeleton lies in the closed domain. -/
  skeletonSet_subset : R.skeletonSet ⊆ dom

/-- **An admissible realization** — `def:admissible-graph` in full. -/
structure IsAdmissible (R : S.Realization) (outer dom : Set Plane) : Prop
    extends R.IsWeaklyAdmissible outer dom where
  /-- The open nonboundary part `|Γ| ∖ C` is connected. -/
  isConnected_nonboundary : IsConnected R.nonboundary

end Realization

namespace SplitData.EarCrosscut

variable {S : CellStructure γ}
variable {d : S.SplitData} {R : S.Realization} {outer dom : Set Plane}
  {earPos : γ → Plane} {earDraw : γ → ℝ → Plane}

/-- Weak admissibility is preserved by adjoining a polygonal ear inside one old face.  This is
the geometric bookkeeping common to the source and target halves of every ear step. -/
theorem isWeaklyAdmissible_realize (hE : d.EarCrosscut R earPos earDraw)
    (hR : R.IsWeaklyAdmissible outer dom) (hcd : R.IsCellDecomposition dom)
    (hpoly : ∀ ⦃e⦄, e ∈ E(d.ear) → IsPolygonal (edgeArc earDraw e)) :
    (d.realize R earPos earDraw hE).IsWeaklyAdmissible outer dom where
  isTwoConnected := by
    change ((S.splitFace d).skel.map (d.splitPos R earPos)).IsTwoConnected
    rw [hE.splitGraph_eq]
    have hcompat : R.graph.Compatible (d.earGraph earPos) :=
      Graph.Compatible.of_disjoint_edgeSet (by
        rw [Realization.edgeSet_graph, d.edgeSet_earGraph]
        exact d.disjoint_edgeSet)
    exact hR.isTwoConnected.ear hcompat hE.isPathGraph_earGraph source_ne_target_pos
      (by rw [R.vertexSet_graph]; exact ⟨d.source, d.source_mem_skel, rfl⟩)
      (by rw [R.vertexSet_graph]; exact ⟨d.target, d.target_mem_skel, rfl⟩)
  outerSet_eq := by
    change Graph.pointSet ((S.splitFace d).outerGraph.map (d.splitPos R earPos))
      (d.splitDrawing R earDraw) = outer
    rw [CellStructure.splitFace_outerGraph]
    have hgraph : S.outerGraph.map (d.splitPos R earPos) = S.outerGraph.map R.pos :=
      Graph.map_eq_of_eqOn fun z hz => hE.splitPos_eq (S.outerGraph_le.vertexSet_mono hz)
    rw [hgraph]
    calc
      Graph.pointSet (S.outerGraph.map R.pos) (d.splitDrawing R earDraw) =
          Graph.pointSet (S.outerGraph.map R.pos) R.drawing := by
        apply Graph.pointSet_congr
        intro e he
        rw [Graph.edgeSet_map] at he
        exact d.edgeArc_splitDrawing_of_mem_skel (S.outerGraph_le.edgeSet_mono he)
      _ = R.outerSet := rfl
      _ = outer := hR.outerSet_eq
  isPolygonal := by
    intro e he houter
    change e ∈ E(d.skeleton) at he
    rw [CellStructure.splitFace_outerGraph] at houter
    rcases he with he | he
    · change IsPolygonal (edgeArc (d.splitDrawing R earDraw) e)
      rw [d.edgeArc_splitDrawing_of_mem_skel he]
      exact hR.isPolygonal he houter
    · change IsPolygonal (edgeArc (d.splitDrawing R earDraw) e)
      rw [d.edgeArc_splitDrawing_of_mem_ear he]
      exact hpoly he
  cell_subset := by
    intro e he houter
    change e ∈ E(d.skeleton) at he
    rw [CellStructure.splitFace_outerGraph] at houter
    rcases he with he | he
    · rw [CellStructure.SplitData.realize_cell,
        d.splitCell_of_mem_cells (S.mem_cells_of_mem_edgeSet he)]
      exact hR.cell_subset he houter
    · rw [CellStructure.SplitData.realize_cell, d.splitCell_earEdge he]
      intro x hx
      have hxEar : x ∈ d.earSet earPos earDraw :=
        edgeArc_subset_earSet he hx.1
      have hxEnds : x ∉ ({R.pos d.source, R.pos d.target} : Set Plane) := by
        rintro (rfl | rfl)
        · exact hx.2 ⟨d.source, d.source_mem_ear, hE.pos_source⟩
        · exact hx.2 ⟨d.target, d.target_mem_ear, hE.pos_target⟩
      have hxFace : x ∈ R.cell d.face := hE.subset_face ⟨hxEar, hxEnds⟩
      refine ⟨hcd.cell_subset_domain (S.mem_cells_of_mem_faces d.face_mem) hxFace, ?_⟩
      intro hxOuter
      have hxSkel : x ∈ R.skeletonSet := by
        apply R.outerSet_subset_skeletonSet
        rw [hR.outerSet_eq]
        exact hxOuter
      exact Set.disjoint_left.1 (R.disjoint_cell_skeletonSet hcd d.face_mem) hxFace hxSkel
  skeletonSet_subset := by
    rw [d.skeletonSet_realize hE]
    refine Set.union_subset hR.skeletonSet_subset ?_
    intro x hx
    by_cases hxEnds : x ∈ ({R.pos d.source, R.pos d.target} : Set Plane)
    · rcases hxEnds with rfl | rfl
      · exact hR.skeletonSet_subset (R.pos_mem_skeletonSet d.source_mem_skel)
      · exact hR.skeletonSet_subset (R.pos_mem_skeletonSet d.target_mem_skel)
    · exact hcd.cell_subset_domain (S.mem_cells_of_mem_faces d.face_mem)
        (hE.subset_face ⟨hx, hxEnds⟩)

end SplitData.EarCrosscut

namespace SplitData.EarCrosscut

variable {S : CellStructure γ} {d : S.SplitData} {R₁ R₂ : S.Realization}
  {srcPos : γ → Plane} {srcDraw : γ → ℝ → Plane}

/-- A set-level target crosscut can be divided into exactly the abstract edges of an already
drawn source ear.  The division is obtained by matching the parameters of the two whole arcs:
each target edge is the image of its source counterpart.  Closed subarcs of the polygonal
target crosscut are polygonal, so no relation between the number of straight segments on the
two sides is needed. -/
theorem exists_matched_target (hsrc : d.EarCrosscut R₁ srcPos srcDraw)
    {A : Set Plane} (hApoly : IsPolygonal A)
    (hAarc : IsArcBetween A (R₂.pos d.source) (R₂.pos d.target))
    (hAsub : A \ {R₂.pos d.source, R₂.pos d.target} ⊆ R₂.cell d.face)
    (hdisj : Disjoint (R₂.cell d.face) R₂.skeletonSet) :
    ∃ tgtPos : γ → Plane, ∃ tgtDraw : γ → ℝ → Plane,
      ∃ _ : d.EarHomeo srcPos srcDraw tgtPos tgtDraw,
      d.EarCrosscut R₂ tgtPos tgtDraw ∧
      ∀ ⦃e⦄, e ∈ E(d.ear) → IsPolygonal (Graph.edgeArc tgtDraw e) := by
  classical
  let m : ArcHomeo (d.earSet srcPos srcDraw) A
      (R₁.pos d.source) (R₁.pos d.target) (R₂.pos d.source) (R₂.pos d.target) :=
    Classical.choice (exists_arcHomeo hsrc.isArcBetween_earSet hAarc)
  let tgtPos : γ → Plane := fun z => m.toFun (srcPos z)
  let tgtDraw : γ → ℝ → Plane := Graph.mapDrawing m srcDraw
  have hgraph : d.earGraph tgtPos = (d.earGraph srcPos).map m.toFun := by
    change d.ear.map tgtPos = (d.ear.map srcPos).map m.toFun
    rw [Graph.map_map]
    rfl
  have hset : d.earSet tgtPos tgtDraw = A := by
    rw [CellStructure.SplitData.earSet, hgraph,
      Graph.pointSet_map_mapDrawing (G := d.earGraph srcPos)]
    exact m.image_eq
  have htgt : d.EarCrosscut R₂ tgtPos tgtDraw := {
    pos_source := by
      change m.toFun (srcPos d.source) = R₂.pos d.source
      rw [hsrc.pos_source]
      exact m.map_left
    pos_target := by
      change m.toFun (srcPos d.target) = R₂.pos d.target
      rw [hsrc.pos_target]
      exact m.map_right
    injOn := by
      intro x hx y hy hxy
      apply hsrc.injOn hx hy
      apply m.injOn (CellStructure.SplitData.EarCrosscut.mem_earSet_of_mem_ear hx)
        (CellStructure.SplitData.EarCrosscut.mem_earSet_of_mem_ear hy)
      exact hxy
    isDrawing := by
      rw [hgraph]
      exact hsrc.isDrawing.map_arcHomeo m rfl
    subset_face := by
      intro x hx
      apply hAsub
      exact ⟨hset ▸ hx.1, hx.2⟩
    disjoint_skeleton := hdisj
    polygonal := hset ▸ hApoly
  }
  have hhomeo : d.EarHomeo srcPos srcDraw tgtPos tgtDraw := {
    toFun := m.toFun
    invFun := m.invFun
    continuousOn_toFun := m.continuousOn_toFun
    continuousOn_invFun := by
      rw [hset]
      exact m.continuousOn_invFun
    leftInvOn := m.leftInvOn
    rightInvOn := by
      rw [hset]
      exact m.rightInvOn
    earPos_apply := by intro z _; rfl
    edgeArc_image := by
      intro e _
      exact (Graph.edgeArc_mapDrawing m e).symm
  }
  refine ⟨tgtPos, tgtDraw, hhomeo, htgt, ?_⟩
  intro e he
  obtain ⟨x, y, hxy⟩ := d.ear.exists_isLink_of_mem_edgeSet he
  have hedge : IsArcBetween (Graph.edgeArc tgtDraw e) (tgtPos x) (tgtPos y) :=
    htgt.isDrawing.edge_isArcBetween (hxy.map tgtPos)
  exact hedge.isPolygonal_of_subset_arc hAarc hApoly
    (hset ▸ CellStructure.SplitData.EarCrosscut.edgeArc_subset_earSet he)

end SplitData.EarCrosscut

namespace Realization

variable {S : CellStructure γ}

/-! #### Where an ear can lie

*The interior of each ear lies in one current face, because it is connected and disjoint from the
current skeleton.* That is the second sentence of step 2, and it is proved here for an arbitrary
connected subset of the closed domain missing the skeleton.

The only input beyond assertion (i) is `Schoenflies.CellsAbsorb` — assertion (i) in the
"a connected set disjoint from the skeleton that meets a 2-cell lies in it" reading, which
`Schoenflies/SkeletonAccess.lean` also carries as its single hypothesis and which
`Schoenflies.cellsAbsorb_of_isComponent_in` discharges on the target side. -/

variable {R : S.Realization} {D N Q : Set Plane} {F σ : γ} {z : Plane}

/-- A cell whose open part contains a point off the skeleton is a 2-cell. -/
theorem mem_faces_of_notMem_skeletonSet (R : S.Realization) (hσ : σ ∈ S.cells)
    (hz : z ∈ R.cell σ) (hznot : z ∉ R.skeletonSet) : σ ∈ S.faces := by
  rcases hσ with hσ | hσ
  · exact absurd (cell_subset_skeletonSet hσ hz) hznot
  · exact hσ

namespace IsCellDecomposition

/-- The frontier of a Jordan face is part of the realized 1-skeleton.  Assertion (i) writes the
frontier as the union of strict subcells; assertion (vii) rules out a second face among those
subcells, leaving only vertices and edges. -/
theorem frontier_cell_subset_skeletonSet (h : R.IsCellDecomposition D)
    (hJ : R.IsFaceJordan) (hF : F ∈ S.faces) : frontier (R.cell F) ⊆ R.skeletonSet := by
  rw [← hJ.faceBoundary_eq h hF, Realization.faceBoundary]
  rintro z hz
  obtain ⟨σ, ⟨⟨hσ, hσF⟩, hσne⟩, hz⟩ := Realization.mem_cellUnion_iff.1 hz
  rcases hσ with (hv | he) | hface
  · exact R.cell_subset_skeletonSet (Or.inl hv) hz
  · exact R.cell_subset_skeletonSet (Or.inr he) hz
  · exact absurd (h.sub_face_eq hJ hface hF hσF) hσne

/-- Assertions (i) and (vii) discharge the `CellsAbsorb` reading of the cellulation invariant:
a connected set missing the skeleton cannot cross the Jordan frontier of a face it meets. -/
theorem cellsAbsorb (h : R.IsCellDecomposition D) (hJ : R.IsFaceJordan) :
    CellsAbsorb R.skeletonSet {A | ∃ F ∈ S.faces, A = R.cell F} := by
  rintro N hN hNdisj A ⟨F, hF, rfl⟩ hmeet
  exact subset_of_isPreconnected_of_frontier_disjoint (hJ.isOpen hF) hN
    (hNdisj.mono_right (h.frontier_cell_subset_skeletonSet hJ hF)) hmeet

/-- A Jordan face contained in an ambient open set `Q` is a connected component of
`Q \ skeleton` as soon as its frontier belongs to the skeleton. -/
theorem face_eq_connectedComponentIn (h : R.IsCellDecomposition D) (hJ : R.IsFaceJordan)
    (hF : F ∈ S.faces) (hFQ : R.cell F ⊆ Q) (z : Plane)
    (hz : z ∈ R.cell F) :
    R.cell F = connectedComponentIn (Q \ R.skeletonSet) z := by
  symm
  refine Plane.connectedComponentIn_eq_of_frontier_disjoint (hJ.isOpen hF)
    (hJ.isConnected hF).isPreconnected ?_ ?_ hz
  · exact fun x hx => ⟨hFQ hx,
      Set.disjoint_left.1 (R.disjoint_cell_skeletonSet h hF) hx⟩
  · refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro x ⟨hxfr, -, hxskel⟩
    exact hxskel (h.frontier_cell_subset_skeletonSet hJ hF hxfr)

/-- A 0-cell in the closure of an open 2-cell is a subcell of it — assertion (ix) read at a
vertex. This is how an ear's endpoint is recognised as lying on the boundary cycle of the face
its interior occupies. -/
theorem sub_of_pos_mem_closure_cell (h : R.IsCellDecomposition D) {a F : γ}
    (ha : a ∈ V(S.skel)) (hF : F ∈ S.faces) (hmem : R.pos a ∈ closure (R.cell F)) :
    S.sub a F := by
  refine h.sub_of_subset_closure (S.mem_cells_of_mem_vertexSet ha)
    (S.mem_cells_of_mem_faces hF) ?_
  rw [R.cell_vertex ha]
  exact Set.singleton_subset_iff.2 hmem

/-- **An ear lies in a single current face.** A nonempty connected subset of the closed domain
disjoint from the realized skeleton lies inside one open 2-cell, and inside only that one. -/
theorem exists_unique_face_subset_cell (h : R.IsCellDecomposition D)
    (hcells : CellsAbsorb R.skeletonSet {A | ∃ F ∈ S.faces, A = R.cell F})
    (hN : IsPreconnected N) (hNne : N.Nonempty) (hND : N ⊆ D)
    (hNdisj : Disjoint N R.skeletonSet) :
    ∃ F ∈ S.faces, N ⊆ R.cell F ∧ ∀ T ∈ S.faces, N ⊆ R.cell T → T = F := by
  obtain ⟨z, hz⟩ := hNne
  obtain ⟨F, hFc, hzF⟩ := h.exists_cell (hND hz)
  have hznot : z ∉ R.skeletonSet := Set.disjoint_left.1 hNdisj hz
  have hFf : F ∈ S.faces := R.mem_faces_of_notMem_skeletonSet hFc hzF hznot
  refine ⟨F, hFf, hcells N hN hNdisj (R.cell F) ⟨F, hFf, rfl⟩ ⟨z, hz, hzF⟩, fun T hT hNT => ?_⟩
  by_contra hne
  exact Set.disjoint_left.1 (h.disjoint (S.mem_cells_of_mem_faces hT) hFc hne) (hNT hz) hzF

/-- **One ear, placed — the source-side input of the induction step.** The open part `N` of the
ear is connected, inside the closed domain and disjoint from the current skeleton, so it lies in
a unique current 2-cell `F`; and each endpoint of the ear, being a 0-cell in the closure of `N`,
is a subcell of `F`, i.e. lies on its boundary cycle.

Feeding the two `S.sub` conclusions back through `IsCellDecomposition.subset_closure` in the
*other* realization is exactly `Schoenflies.exists_target_ear`'s two closure hypotheses. -/
theorem exists_face_of_ear (h : R.IsCellDecomposition D)
    (hcells : CellsAbsorb R.skeletonSet {A | ∃ F ∈ S.faces, A = R.cell F})
    (hN : IsPreconnected N) (hNne : N.Nonempty) (hND : N ⊆ D)
    (hNdisj : Disjoint N R.skeletonSet) {a b : γ}
    (ha : a ∈ V(S.skel)) (hb : b ∈ V(S.skel))
    (hacl : R.pos a ∈ closure N) (hbcl : R.pos b ∈ closure N) :
    ∃ F ∈ S.faces, N ⊆ R.cell F ∧ S.sub a F ∧ S.sub b F ∧
      ∀ T ∈ S.faces, N ⊆ R.cell T → T = F := by
  obtain ⟨F, hF, hNF, huniq⟩ := h.exists_unique_face_subset_cell hcells hN hNne hND hNdisj
  exact ⟨F, hF, hNF,
    h.sub_of_pos_mem_closure_cell ha hF (closure_mono hNF hacl),
    h.sub_of_pos_mem_closure_cell hb hF (closure_mono hNF hbcl), huniq⟩

end IsCellDecomposition

end Realization

end CellStructure

/-! ### A generated matched cell structure, with its geometry

`def:generated-structure` says what the *abstract* object is; `GeneratedStructure` in
`Schoenflies/GeneratedStructure.lean` is that. What a transfer produces, and what the
finite-transfer theorem consumes, is the abstract object together with its two realizations, the
skeleton homeomorphism between them, and the two cell decompositions of
`lem:cellulation-invariants`(i). That bundle is `GeneratedPair`.

It is data, not a `Prop`: a consumer reads `.src`, `.tgt`, `.homeo`, `.str` by name. -/

/-- **A generated matched cell structure with its two realizations.** The Lean form of
"`(Γ, Γ')` is a generated matched cellulation", except that only *weak* admissibility is a
field — `rem:intermediate-disconnection` — with the connected form carried separately by the
consumers that have it. -/
structure GeneratedPair (S₀ : CellStructure γ) (srcOuter srcDom tgtOuter tgtDom : Set Plane)
    where
  /-- The abstract cell structure. -/
  str : CellStructure γ
  /-- It is generated from the base by a finite sequence of elementary operations. -/
  generated : GeneratedStructure S₀ str
  /-- The maintained combinatorial invariants of the current abstract structure. -/
  str_combInvariants : str.CombInvariants
  /-- Every current face has a simple cyclic abstract boundary. -/
  str_boundaryCycles : str.BoundaryCycles
  /-- The realization in the closed Jordan domain. -/
  src : str.Realization
  /-- The realization in the closed square. -/
  tgt : str.Realization
  /-- The skeleton homeomorphism `g : |Γ| → |Γ'|` of `def:matched-pair`. -/
  homeo : CellStructure.SkeletonHomeo src tgt
  /-- **Assertion (i)** on the source side. -/
  src_isCellDecomposition : src.IsCellDecomposition srcDom
  /-- **Assertion (i)** on the target side. -/
  tgt_isCellDecomposition : tgt.IsCellDecomposition tgtDom
  /-- **Assertion (vii)** on the source side: every face is the inside of its Jordan frontier. -/
  src_isFaceJordan : src.IsFaceJordan
  /-- **Assertion (vii)** on the target side.  A split needs this geometric information in
  addition to the cell-decomposition clauses. -/
  tgt_isFaceJordan : tgt.IsFaceJordan
  /-- The open part of the target domain. -/
  tgtInterior_isOpen : IsOpen (tgtDom \ tgtOuter)
  /-- Its frontier is already part of the target skeleton. -/
  tgtInterior_frontier_subset : frontier (tgtDom \ tgtOuter) ⊆ tgt.skeletonSet
  /-- Every target edge is polygonal, including the distinguished outer edges. -/
  tgt_isPolygonal : ∀ ⦃e⦄, e ∈ E(str.skel) → IsPolygonal (edgeArc tgt.drawing e)
  /-- The source realization is weakly admissible. -/
  src_isWeaklyAdmissible : src.IsWeaklyAdmissible srcOuter srcDom
  /-- The target realization is weakly admissible. -/
  tgt_isWeaklyAdmissible : tgt.IsWeaklyAdmissible tgtOuter tgtDom

namespace GeneratedPair

variable {S₀ : CellStructure γ} {srcOuter srcDom tgtOuter tgtDom : Set Plane}

/-- The combinatorial invariants hold at every generated stage, once they hold at the base —
`Schoenflies.GeneratedStructure.combInvariants`, read off the bundle. -/
theorem combInvariants (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (h₀ : S₀.CombInvariants) : P.str.CombInvariants :=
  P.generated.combInvariants h₀

/-- Every face of a generated pair has a simple cyclic boundary once this is true at the base.
This is the source of the two abstract boundary paths consumed by an ear split. -/
theorem boundaryCycles (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (hcycles : S₀.BoundaryCycles) (h₀ : S₀.CombInvariants) :
    P.str.BoundaryCycles :=
  P.generated.boundaryCycles hcycles h₀

/-- The open nonboundary part of the source realization, read off the two clauses that pin the
skeleton and the outer cycle. -/
theorem src_nonboundary_eq (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) :
    P.src.nonboundary = P.src.skeletonSet \ srcOuter := by
  rw [CellStructure.Realization.nonboundary, P.src_isWeaklyAdmissible.outerSet_eq]

/-- **The last paragraph of the proof of `thm:finite-transfer`, target half.** Once the source
realization's open nonboundary part is connected, so is the target's — this is part (b) of
`lem:combinatorial-invariance` — and the target realization, weakly admissible by construction,
is therefore admissible. -/
theorem tgt_isAdmissible (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (h : IsConnected P.src.nonboundary) : P.tgt.IsAdmissible tgtOuter tgtDom :=
  { P.tgt_isWeaklyAdmissible with
    isConnected_nonboundary := P.homeo.isConnected_nonboundary_iff.1 h }

/-- **The last paragraph of the proof, source half.** -/
theorem src_isAdmissible (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (h : IsConnected P.src.nonboundary) : P.src.IsAdmissible srcOuter srcDom :=
  { P.src_isWeaklyAdmissible with isConnected_nonboundary := h }

/-- Every target face lies in the open part of the prescribed target domain. -/
theorem tgt_face_subset_interior (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    {F : γ} (hF : F ∈ P.str.faces) : P.tgt.cell F ⊆ tgtDom \ tgtOuter := by
  intro x hx
  refine ⟨P.tgt_isCellDecomposition.cell_subset_domain
    (P.str.mem_cells_of_mem_faces hF) hx, ?_⟩
  intro hxOuter
  have hxSkel : x ∈ P.tgt.skeletonSet := by
    rw [← P.tgt_isWeaklyAdmissible.outerSet_eq] at hxOuter
    exact P.tgt.outerSet_subset_skeletonSet hxOuter
  exact Set.disjoint_left.1
    (P.tgt.disjoint_cell_skeletonSet P.tgt_isCellDecomposition hF) hx hxSkel

/-- Target faces have the component presentation consumed by polygonal side accessibility. -/
theorem tgt_face_isComponent (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    {F : γ} (hF : F ∈ P.str.faces) :
    P.tgt.cell F ⊆ tgtDom \ tgtOuter ∧
      ∃ z, P.tgt.cell F =
        connectedComponentIn ((tgtDom \ tgtOuter) \ P.tgt.skeletonSet) z := by
  have hne := P.tgt_isFaceJordan.nonempty hF
  obtain ⟨z, hz⟩ := hne
  exact ⟨P.tgt_face_subset_interior hF, z,
    P.tgt_isCellDecomposition.face_eq_connectedComponentIn P.tgt_isFaceJordan hF
      (P.tgt_face_subset_interior hF) z hz⟩

/-! #### The matched split constructor

`RealizeSplit` and `MatchedSplit` construct the two new realizations and their skeleton
homeomorphism.  The definition below is the missing bundle-level constructor: it installs those
objects in a `GeneratedPair` and records the propagated cell-decomposition and Jordan-face
invariants.  Weak admissibility is then derived from the old pair and the two polygonal ear
drawings by `EarCrosscut.isWeaklyAdmissible_realize`. -/

/-- Build the next generated pair from matching geometric realizations of one abstract face
split. -/
noncomputable def split (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (hS : P.str.CombInvariants) (d : P.str.SplitData)
    (srcPos : γ → Plane) (srcDraw : γ → ℝ → Plane)
    (tgtPos : γ → Plane) (tgtDraw : γ → ℝ → Plane)
    (hsrc : d.EarCrosscut P.src srcPos srcDraw)
    (htgt : d.EarCrosscut P.tgt tgtPos tgtDraw)
    (m : d.EarHomeo srcPos srcDraw tgtPos tgtDraw)
    (hsrcEdgePoly : ∀ ⦃e⦄, e ∈ E(d.ear) → IsPolygonal (edgeArc srcDraw e))
    (htgtEdgePoly : ∀ ⦃e⦄, e ∈ E(d.ear) → IsPolygonal (edgeArc tgtDraw e)) :
    GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom where
  str := P.str.splitFace d
  generated := .splitFace P.generated d
  str_combInvariants := d.combInvariants hS
  str_boundaryCycles := d.boundaryCycles P.str_boundaryCycles hS
  src := d.realize P.src srcPos srcDraw hsrc
  tgt := d.realize P.tgt tgtPos tgtDraw htgt
  homeo := d.splitHomeo P.homeo hsrc htgt m
  src_isCellDecomposition :=
    (d.isCellDecomposition_and_isFaceJordan_realize hsrc hS
      P.src_isCellDecomposition P.src_isFaceJordan).1
  tgt_isCellDecomposition :=
    (d.isCellDecomposition_and_isFaceJordan_realize htgt hS
      P.tgt_isCellDecomposition P.tgt_isFaceJordan).1
  src_isFaceJordan :=
    (d.isCellDecomposition_and_isFaceJordan_realize hsrc hS
      P.src_isCellDecomposition P.src_isFaceJordan).2.1
  tgt_isFaceJordan :=
    (d.isCellDecomposition_and_isFaceJordan_realize htgt hS
      P.tgt_isCellDecomposition P.tgt_isFaceJordan).2.1
  tgtInterior_isOpen := P.tgtInterior_isOpen
  tgtInterior_frontier_subset := P.tgtInterior_frontier_subset.trans
    (d.skeletonSet_subset_realize htgt)
  tgt_isPolygonal := by
    intro e he
    change e ∈ E(d.skeleton) at he
    rcases he with he | he
    · change IsPolygonal (edgeArc (d.splitDrawing P.tgt tgtDraw) e)
      rw [CellStructure.SplitData.edgeArc_splitDrawing_of_mem_skel he]
      exact P.tgt_isPolygonal he
    · change IsPolygonal (edgeArc (d.splitDrawing P.tgt tgtDraw) e)
      rw [CellStructure.SplitData.edgeArc_splitDrawing_of_mem_ear he]
      exact htgtEdgePoly he
  src_isWeaklyAdmissible := hsrc.isWeaklyAdmissible_realize P.src_isWeaklyAdmissible
    P.src_isCellDecomposition hsrcEdgePoly
  tgt_isWeaklyAdmissible := htgt.isWeaklyAdmissible_realize P.tgt_isWeaklyAdmissible
    P.tgt_isCellDecomposition htgtEdgePoly

@[simp] theorem split_str (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (hS : P.str.CombInvariants) (d : P.str.SplitData)
    (srcPos : γ → Plane) (srcDraw : γ → ℝ → Plane)
    (tgtPos : γ → Plane) (tgtDraw : γ → ℝ → Plane)
    (hsrc : d.EarCrosscut P.src srcPos srcDraw)
    (htgt : d.EarCrosscut P.tgt tgtPos tgtDraw)
    (m : d.EarHomeo srcPos srcDraw tgtPos tgtDraw)
    (hsrcEdgePoly : ∀ ⦃e⦄, e ∈ E(d.ear) → IsPolygonal (edgeArc srcDraw e))
    (htgtEdgePoly : ∀ ⦃e⦄, e ∈ E(d.ear) → IsPolygonal (edgeArc tgtDraw e)) :
    (P.split hS d srcPos srcDraw tgtPos tgtDraw hsrc htgt m hsrcEdgePoly
      htgtEdgePoly).str =
      P.str.splitFace d := rfl

end GeneratedPair

/-! ### The hypotheses of direction (a) on the given extension

*`H` is a finite 2-connected plane graph containing a subdivision of `Γ`, with outer cycle `C`,
with every nonboundary edge polygonal, and with `|H| ∖ C` connected.*

"Contains a subdivision of `Γ`" is recorded by three clauses: every old vertex is a vertex of
`H`; the old skeleton is inside `|H|`; and any edge of `H` whose nonvertex part meets an *open*
old edge lies inside that old edge. Together those say that each old edge is cut into a chain of
`H`-edges. A transverse crossing is allowed only at a vertex of `H`, exactly as produced by the
polygonal overlay.

"With outer cycle `C`, with every nonboundary edge polygonal" is `edge_dichotomy`: each edge of
`H` either lies inside the outer curve or is polygonal with its interior in the open domain.
Recording the outer cycle as a *subgraph* would put data inside a `Prop`; this reading is what
every step of the proof actually uses, and `outer ⊆ pointSet H Hdraw` comes for free from
`skeletonSet_subset`. -/

/-- **The hypotheses of `thm:finite-transfer`(a) on the extension `H`.** -/
structure IsSourceExtension {S : CellStructure γ} (R : S.Realization) (outer dom : Set Plane)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane) : Prop where
  /-- `H` is finite. -/
  finite : H.Finite
  /-- `H` is a plane graph. -/
  isDrawing : IsDrawing H Hdraw
  /-- `H` is 2-connected. -/
  isTwoConnected : H.IsTwoConnected
  /-- Every 0-cell of `Γ` is a vertex of `H`. -/
  vertexSet_subset : V(R.graph) ⊆ V(H)
  /-- `|Γ| ⊆ |H|`. -/
  skeletonSet_subset : R.skeletonSet ⊆ pointSet H Hdraw
  /-- An edge of `H` whose interior meets an open edge of `Γ` runs inside it.  Intersections at
  vertices of `H` are deliberately excluded: a transverse crossing is first made a vertex by
  the polygonal overlay, and does not make either of its two incident branches part of the old
  edge. -/
  edge_subset : ∀ ⦃e⦄, e ∈ E(S.skel) → ∀ ⦃f⦄, f ∈ E(H) →
    (edgeArc Hdraw f ∩ (R.cell e \ V(H))).Nonempty →
      edgeArc Hdraw f ⊆ edgeArc R.drawing e
  /-- `H` is drawn in the closed domain. -/
  pointSet_subset : pointSet H Hdraw ⊆ dom
  /-- Each edge of `H` is an outer edge or a polygonal nonboundary edge with interior in the
  open domain. -/
  edge_dichotomy : ∀ ⦃f⦄, f ∈ E(H) → edgeArc Hdraw f ⊆ outer ∨
    (IsPolygonal (edgeArc Hdraw f) ∧ edgeArc Hdraw f \ V(H) ⊆ dom \ outer)
  /-- `|H| ∖ C` is connected. -/
  isConnected : IsConnected (pointSet H Hdraw \ outer)

namespace IsSourceExtension

variable {S : CellStructure γ} {R : S.Realization} {outer dom : Set Plane}
  {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}

/-- A plane graph has no loops, so `lem:relative-ear` applies to `H`. -/
theorem not_isLoopAt (h : IsSourceExtension R outer dom H Hdraw) ⦃f : γ⦄ ⦃x : Plane⦄ :
    ¬ H.IsLoopAt f x := h.isDrawing.not_isLoopAt f x

end IsSourceExtension

/-! ### The conclusion

`IsPartialTransferOf T P B par` is the invariant the induction of steps 2–3 carries: `T` is a
generated pair refining `P` along `par` whose source realization occupies exactly what the
current subgraph `B` of `H` occupies. It asks for **no** connectedness of the open nonboundary
part — `rem:intermediate-disconnection` — because an ear with both endpoints on the outer cycle
really does disconnect it, and later ears reconnect it.

`IsTransferOf` is the same with admissibility of both final realizations added; that is the
theorem's conclusion, and `GeneratedPair.src_isAdmissible` / `GeneratedPair.tgt_isAdmissible`
are what produce it from the connectedness hypothesis on `H`. -/

variable {S₀ : CellStructure γ} {srcOuter srcDom tgtOuter tgtDom : Set Plane}

/-- A finite family of fresh names can be chosen injectively outside any finite used set.  This
is the name-supply lemma used by the concrete ear relabelling: vertex, edge, and face requests
are put in one finite sum type so their chosen names are automatically pairwise distinct. -/
theorem exists_injective_avoiding [Infinite γ] (used : Set γ) (hused : used.Finite)
    (ι : Type*) [Finite ι] :
    ∃ fresh : ι → γ, Function.Injective fresh ∧ ∀ i, fresh i ∉ used := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let code : ι ↪ ℕ := (Fintype.equivFin ι).toEmbedding.trans Fin.valEmbedding
  let supply : ℕ ↪ {x // x ∈ (usedᶜ : Set γ)} :=
    hused.infinite_compl.natEmbedding (usedᶜ : Set γ)
  refine ⟨fun i => supply (code i), ?_, fun i => (supply (code i)).2⟩
  intro i j hij
  exact code.injective (supply.injective (Subtype.ext hij))

/-- Extend two prescribed, distinct names to an injection on a finite set, with every other
value fresh outside a prescribed finite set. -/
theorem exists_injective_pinned_avoiding {α : Type*} [Infinite γ]
    {used : Set γ} (hused : used.Finite) {u v : γ}
    (hu : u ∈ used) (hv : v ∈ used) (huv : u ≠ v)
    {s : Set α} (hs : s.Finite) {a b : α} (hab : a ≠ b) :
    ∃ name : α → γ, name a = u ∧ name b = v ∧ InjOn name s ∧
      ∀ x ∈ s, x ≠ a → x ≠ b → name x ∉ used := by
  classical
  let inner := {x : α // x ∈ s ∧ x ≠ a ∧ x ≠ b}
  have : Finite inner :=
    Set.finite_coe_iff.mpr (hs.subset (t := {x | x ∈ s ∧ x ≠ a ∧ x ≠ b}) fun x hx => hx.1)
  obtain ⟨fresh, hfresh, havoid⟩ := exists_injective_avoiding used hused inner
  let name : α → γ := fun x =>
    if hxa : x = a then u else if hxb : x = b then v
    else if hx : x ∈ s then fresh ⟨x, hx, hxa, hxb⟩ else u
  have hnamea : name a = u := by simp [name]
  have hnameb : name b = v := by simp [name, Ne.symm hab]
  have hname_inner (x : α) (hx : x ∈ s) (hxa : x ≠ a) (hxb : x ≠ b) :
      name x = fresh (⟨x, hx, hxa, hxb⟩ : inner) := by
    simp [name, hxa, hxb, hx]
  refine ⟨name, hnamea, hnameb, ?_, ?_⟩
  · intro x hx y hy hxy
    by_cases hxa : x = a
    · subst x
      by_cases hya : y = a
      · exact hya.symm
      by_cases hyb : y = b
      · subst y
        exact absurd (hnamea.symm.trans (hxy.trans hnameb)) huv
      · exfalso
        apply havoid ⟨y, hy, hya, hyb⟩
        rw [← hname_inner y hy hya hyb, ← hxy, hnamea]
        exact hu
    · by_cases hxb : x = b
      · subst x
        by_cases hya : y = a
        · subst y
          exact absurd (hnameb.symm.trans (hxy.trans hnamea)) huv.symm
        by_cases hyb : y = b
        · exact hyb.symm
        · exfalso
          apply havoid ⟨y, hy, hya, hyb⟩
          rw [← hname_inner y hy hya hyb, ← hxy, hnameb]
          exact hv
      · by_cases hya : y = a
        · subst y
          exfalso
          apply havoid ⟨x, hx, hxa, hxb⟩
          rw [← hname_inner x hx hxa hxb, hxy, hnamea]
          exact hu
        by_cases hyb : y = b
        · subst y
          exfalso
          apply havoid ⟨x, hx, hxa, hxb⟩
          rw [← hname_inner x hx hxa hxb, hxy, hnameb]
          exact hv
        · have hsub : (⟨x, hx, hxa, hxb⟩ : inner) = ⟨y, hy, hya, hyb⟩ := by
            apply hfresh
            calc
            fresh (⟨x, hx, hxa, hxb⟩ : inner) = name x :=
              (hname_inner x hx hxa hxb).symm
            _ = name y := hxy
            _ = fresh (⟨y, hy, hya, hyb⟩ : inner) := hname_inner y hy hya hyb
          exact congrArg (fun z : inner => z.1) hsub
  · intro x hx hxa hxb
    rw [hname_inner x hx hxa hxb]
    exact havoid ⟨x, hx, hxa, hxb⟩

/-- **An intermediate stage of the transfer.** -/
structure IsPartialTransferOf (T P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (B : Graph Plane γ) (Hdraw : γ → ℝ → Plane) (par : γ → γ) : Prop where
  /-- The new source realization refines the old one along `par` — assertion (iv). -/
  refines_src : T.src.Refines P.src par
  /-- The new target realization refines the old one along the *same* parent map. That sharing
  is `lem:refinement-compatibility`(c). -/
  refines_tgt : T.tgt.Refines P.tgt par
  /-- The evolving source skeleton contains the original source skeleton. -/
  sourceSkeletonSet_subset : P.src.skeletonSet ⊆ T.src.skeletonSet
  /-- On the original source skeleton, the evolving skeleton map is still the original map. -/
  homeo_eqOn : Set.EqOn T.homeo.toFun P.homeo.toFun P.src.skeletonSet
  /-- The new source skeleton occupies exactly what the current subgraph occupies. -/
  skeletonSet_eq : T.src.skeletonSet = pointSet B Hdraw
  /-- Every vertex of the current subgraph is a 0-cell of the new structure: the new structure
  realizes a subdivision of `B`, so it has at least `B`'s vertices. -/
  vertexSet_subset : V(B) ⊆ V(T.src.graph)

/-! #### The output data of one realized ear

The former `EarStep` interface ended directly in an existential `GeneratedPair`.  That hid all
of the actual constructor data and made the last half of the proof impossible to reuse or
inspect.  `EarStepData` exposes the abstract split, its two geometric crosscuts, and the chosen
map between them.  Its `pair` and `isPartialTransferOf_pair` declarations below perform the
assembly. -/

/-- Complete constructor data for adjoining the geometric path `D` to a partial transfer. -/
structure EarStepData (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (B H : Graph Plane γ) (Hdraw : γ → ℝ → Plane) (a : Plane) (D : List γ) where
  /-- The abstract face split, including the freshly named copy of the ear. -/
  splitData : T.str.SplitData
  /-- The source positions and edge parametrizations of that abstract ear. -/
  srcPos : γ → Plane
  srcDraw : γ → ℝ → Plane
  /-- The target positions and edge parametrizations. -/
  tgtPos : γ → Plane
  tgtDraw : γ → ℝ → Plane
  /-- Both drawings are crosscuts of the corresponding old face. -/
  srcCrosscut : splitData.EarCrosscut T.src srcPos srcDraw
  tgtCrosscut : splitData.EarCrosscut T.tgt tgtPos tgtDraw
  /-- The cellwise homeomorphism used to extend the old skeleton homeomorphism. -/
  earHomeo : splitData.EarHomeo srcPos srcDraw tgtPos tgtDraw
  /-- Every edge of both realized ears is polygonal. -/
  srcEdgePolygonal : ∀ ⦃e⦄, e ∈ E(splitData.ear) →
    IsPolygonal (edgeArc srcDraw e)
  tgtEdgePolygonal : ∀ ⦃e⦄, e ∈ E(splitData.ear) →
    IsPolygonal (edgeArc tgtDraw e)
  /-- The relabelled source ear occupies exactly the path supplied by the ambient graph. -/
  srcEarSet_eq : splitData.earSet srcPos srcDraw = Graph.edgesCover Hdraw D
  /-- Every old or newly introduced graph vertex is a vertex of the new realization. -/
  vertexSet_subset :
    V(B.union (H.pathGraphOf a D)) ⊆
      V((splitData.realize T.src srcPos srcDraw srcCrosscut).graph)

namespace EarStepData

variable {T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
  {B H : Graph Plane γ} {Hdraw : γ → ℝ → Plane} {a : Plane} {D : List γ}

/-- The generated pair assembled from the data of one realized ear. -/
noncomputable def pair (w : EarStepData T B H Hdraw a D) :
    GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom :=
  T.split T.str_combInvariants w.splitData w.srcPos w.srcDraw w.tgtPos w.tgtDraw
    w.srcCrosscut w.tgtCrosscut w.earHomeo w.srcEdgePolygonal w.tgtEdgePolygonal

@[simp] theorem pair_src (w : EarStepData T B H Hdraw a D) :
    w.pair.src = w.splitData.realize T.src w.srcPos w.srcDraw w.srcCrosscut := rfl

@[simp] theorem pair_tgt (w : EarStepData T B H Hdraw a D) :
    w.pair.tgt = w.splitData.realize T.tgt w.tgtPos w.tgtDraw w.tgtCrosscut := rfl

/-- The exposed constructor data really performs one `EarStep`: the pair it builds refines the
original pair along the composite parent map, occupies the enlarged source graph, and contains
all of that graph's vertices as 0-cells. -/
theorem isPartialTransferOf_pair
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom} {b : Plane}
    {par : γ → γ} (w : EarStepData T B H Hdraw a D)
    (hdraw : H.IsDrawing Hdraw) (hpath : H.IsPath a D b) (hab : a ≠ b)
    (hT : IsPartialTransferOf T P B Hdraw par) :
    IsPartialTransferOf w.pair P (B.union (H.pathGraphOf a D)) Hdraw
      (par ∘ w.splitData.parent) where
  refines_src :=
    ((w.splitData.isCellDecomposition_and_isFaceJordan_realize w.srcCrosscut
      T.str_combInvariants T.src_isCellDecomposition T.src_isFaceJordan).2.2).trans hT.refines_src
  refines_tgt :=
    ((w.splitData.isCellDecomposition_and_isFaceJordan_realize w.tgtCrosscut
      T.str_combInvariants T.tgt_isCellDecomposition T.tgt_isFaceJordan).2.2).trans hT.refines_tgt
  sourceSkeletonSet_subset :=
    hT.sourceSkeletonSet_subset.trans
      (w.splitData.skeletonSet_subset_realize w.srcCrosscut)
  homeo_eqOn := by
    intro x hx
    calc
      w.pair.homeo.toFun x = T.homeo.toFun x :=
        w.splitData.splitHomeo_eqOn
          (g := T.homeo) (hE₁ := w.srcCrosscut) (hE₂ := w.tgtCrosscut)
          (m := w.earHomeo) (hT.sourceSkeletonSet_subset hx)
      _ = P.homeo.toFun x := hT.homeo_eqOn hx
  skeletonSet_eq := by
    change (w.splitData.realize T.src w.srcPos w.srcDraw w.srcCrosscut).skeletonSet = _
    rw [w.splitData.skeletonSet_realize, hT.skeletonSet_eq, w.srcEarSet_eq,
      Graph.pointSet_union, hdraw.pointSet_pathGraphOf hpath.isWalk (hpath.ne_nil hab)]
  vertexSet_subset := by
    change V(B.union (H.pathGraphOf a D)) ⊆
      V((w.splitData.realize T.src w.srcPos w.srcDraw w.srcCrosscut).graph)
    exact w.vertexSet_subset

end EarStepData

/-! #### Locating the source face of a graph-theoretic ear -/

/-- A nontrivial graph-theoretic ear determines two abstract endpoint vertices and a unique
source face containing its open arc.  This is the complete source-side input needed to choose
the boundary paths of `SplitData`; in particular `CellsAbsorb` is no longer an extra
hypothesis. -/
theorem exists_source_face_of_ear
    {P T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {B H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    {a b : Plane} {D : List γ} {par : γ → γ}
    (hH : IsSourceExtension P.src srcOuter srcDom H Hdraw)
    (hBH : B ≤ H) (hpath : H.IsPath a D b) (hab : a ≠ b)
    (haB : a ∈ V(B)) (hbB : b ∈ V(B))
    (hint : ∀ y ∈ H.walkVertices a D, y ≠ a → y ≠ b → y ∉ V(B))
    (hnew : ∀ g ∈ D, g ∉ E(B))
    (hT : IsPartialTransferOf T P B Hdraw par) :
    ∃ u v F, u ∈ V(T.str.skel) ∧ v ∈ V(T.str.skel) ∧ u ≠ v ∧
      T.src.pos u = a ∧ T.src.pos v = b ∧ F ∈ T.str.faces ∧
      Graph.edgesCover Hdraw D \ {a, b} ⊆ T.src.cell F ∧
      T.str.sub u F ∧ T.str.sub v F := by
  have haT := hT.vertexSet_subset haB
  have hbT := hT.vertexSet_subset hbB
  rw [CellStructure.Realization.vertexSet_graph] at haT hbT
  obtain ⟨u, hu, hua⟩ := haT
  obtain ⟨v, hv, hvb⟩ := hbT
  have huv : u ≠ v := by
    intro huv
    apply hab
    rw [← hua, ← hvb, huv]
  have harc : IsArcBetween (Graph.edgesCover Hdraw D) a b :=
    hH.isDrawing.path_isArcBetween hpath (hpath.ne_nil hab)
  let N := Graph.edgesCover Hdraw D \ {a, b}
  have hNconn : IsPreconnected N := harc.isConnected_diff.isPreconnected
  have hNne : N.Nonempty := harc.isConnected_diff.nonempty
  have hND : N ⊆ srcDom := by
    intro x hx
    exact hH.pointSet_subset
      (Graph.edgesCover_subset_pointSet (fun g hg => hpath.edge_mem hg) hx.1)
  have hNdisj : Disjoint N T.src.skeletonSet := by
    rw [hT.skeletonSet_eq]
    refine Set.disjoint_left.2 fun x hx hxB ↦ hx.2 ?_
    exact hH.isDrawing.edgesCover_inter_pointSet hBH hpath hint hnew ⟨hx.1, hxB⟩
  obtain ⟨F, hF, hNF, huF, hvF, -⟩ :=
    T.src_isCellDecomposition.exists_face_of_ear
      (T.src_isCellDecomposition.cellsAbsorb T.src_isFaceJordan)
      hNconn hNne hND hNdisj hu hv
      (hua ▸ harc.left_mem_closure_diff) (hvb ▸ harc.right_mem_closure_diff)
  exact ⟨u, v, F, hu, hv, huv, hua, hvb, hF, hNF, huF, hvF⟩

/-- Every edge of a genuine source ear is polygonal.  The source-extension dichotomy allows an
edge to be nonpolygonal only when its whole arc lies in the outer curve.  But that curve is in
the current skeleton, whereas the open ear lies in one current face and hence misses the
skeleton; a nondegenerate drawn edge cannot then remain. -/
theorem source_ear_edge_polygonal
    {P T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    {a b : Plane} {D : List γ} {F : γ}
    (hH : IsSourceExtension P.src srcOuter srcDom H Hdraw)
    (hpath : H.IsPath a D b) (hF : F ∈ T.str.faces)
    (hinside : Graph.edgesCover Hdraw D \ {a, b} ⊆ T.src.cell F) :
    ∀ e ∈ D, IsPolygonal (edgeArc Hdraw e) := by
  intro e he
  rcases hH.edge_dichotomy (hpath.edge_mem he) with houter | hpoly
  · exfalso
    have houterSkel : srcOuter ⊆ T.src.skeletonSet := by
      intro z hz
      apply T.src.outerSet_subset_skeletonSet
      rw [T.src_isWeaklyAdmissible.outerSet_eq]
      exact hz
    have harcPair : edgeArc Hdraw e ⊆ ({a, b} : Set Plane) := by
      intro z hz
      by_contra hzpair
      have hzCell : z ∈ T.src.cell F :=
        hinside ⟨Graph.mem_edgesCover he hz, hzpair⟩
      have hzSkel : z ∈ T.src.skeletonSet := houterSkel (houter hz)
      exact Set.disjoint_left.1
        (T.src.disjoint_cell_skeletonSet T.src_isCellDecomposition hF) hzCell hzSkel
    obtain ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet (hpath.edge_mem he)
    have harc := hH.isDrawing.edge_isArcBetween hxy
    have hxyne := hH.isDrawing.ne_of_isLink hxy
    rcases harcPair harc.left_mem with rfl | rfl <;>
      rcases harcPair harc.right_mem with rfl | rfl
    · exact hxyne rfl
    · exact harc.not_subset_pair harcPair
    · exact harc.not_subset_pair (by simpa [Set.pair_comm] using harcPair)
    · exact hxyne rfl
  · exact hpoly.1

/-- **The conclusion of `thm:finite-transfer`(a).** -/
structure IsTransferOf (T P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane) (par : γ → γ) : Prop
    extends IsPartialTransferOf T P H Hdraw par where
  /-- The transferred source realization is admissible. -/
  src_isAdmissible : T.src.IsAdmissible srcOuter srcDom
  /-- The transferred target realization is admissible — "`H` can be transferred to an
  admissible target realization `H'`". -/
  tgt_isAdmissible : T.tgt.IsAdmissible tgtOuter tgtDom

/-! ### The two assumed steps

Both are strictly weaker than `thm:finite-transfer`(a) itself, and both are statements a later
module can discharge without circularity.

`CommonSubdivision` is **step 1**: after overlaying the proposed polygonal nonboundary edges
with the old polygonal nonboundary skeleton and subdividing at every intersection — and
transferring each new point to the other realization along the chosen edge parametrization —
the old skeleton is literally a subgraph of the new one on both sides. In Lean that is: some
2-connected subgraph `K ≤ H` carries a generated pair refining the given one. It is not the
theorem: it makes only edge subdivisions, inserts no ear, and its conclusion is about a subgraph
of `H`, not about `H`.

`EarStep` is **step 3**: one ear insertion — at most two edge subdivisions followed by one
2-cell split — carries a partial transfer of `B` to a partial transfer of `B` with the ear glued
on. Its geometric core in direction (a) is `Schoenflies.exists_target_crosscut_split` below,
which is proved here; only the abstract-data bookkeeping around it is assumed.

**`EarStep` carries `[Infinite γ]`, and without it the hypothesis is false.** Every cell of
every structure in sight is a *name* drawn from the one type `γ`: `V(skel)`, `E(skel)` and
`faces` are three disjoint subsets of it. An ear insertion consumes fresh names — one per
interior vertex of the ear, one per ear edge, and two for the 2-cells the split creates
(`SplitData.edge_fresh`, `.vertex_fresh`, `.face₁_notMem`, `.face₂_notMem`) — while the
conclusion `IsPartialTransferOf T' P (B ∪ ear) Hdraw par'` forces `T'` to realize a subdivision
of the enlarged graph, so `V(B ∪ ear) ⊆ V(T'.src.graph) = T'.src.pos '' V(T'.str.skel)` and the
new skeleton must occupy strictly more of the plane than the old one. On a finite `γ` those
demands eventually exceed the supply: a structure realizing a subdivision of a 2-connected graph
with `e` edges needs at least `e` edge names, at least as many vertex names, and at least one
face name per complementary region, all pairwise distinct inside `γ`. A `γ` large enough to
carry the transfer of `B` and too small to carry the transfer of `B` with one more ear makes the
hypotheses of `EarStep` satisfiable and its conclusion unsatisfiable.

That argument is prose, not machine-checked: pinning it down needs a `GeneratedPair` over an
exactly-exhausted finite `γ`, which is a page of construction for a defect the type class
removes outright. What *is* machine-checked is that nothing below needs more than `Infinite γ`,
and the consumer instantiates `γ := ℕ`. The rule that found this is the standing one: a
hypothesis must be a statement one believes, and `EarStep` without a supply of fresh names is
not one. -/

/-- **Step 1, the common subdivision**, as an interface. -/
def CommonSubdivision (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane) : Prop :=
  ∃ (K : Graph Plane γ) (T₀ : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par₀ : γ → γ),
    K.IsTwoConnected ∧ K ≤ H ∧ IsPartialTransferOf T₀ P K Hdraw par₀

/-- **Step 3, one ear insertion**, as an interface.

The data handed to the step is exactly what `Graph.IsTwoConnected.ear_decomposition` supplies:
the current subgraph `B`, the ear `D` as a path of `H` between two distinct vertices of `B`, and
the freshness of the ear's interior — which is what makes the ear's interior lie in a single
current face, since it is connected and disjoint from the current skeleton.

Constructing an `EarStep` uses `Infinite γ` to supply fresh cell names; the predicate
itself is defined for any name type. See the section docstring above. -/
def EarStep (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane) : Prop :=
  ∀ (B : Graph Plane γ) (a b : Plane) (D : List γ), B.IsTwoConnected → B ≤ H →
    H.IsPath a D b → a ≠ b → a ∈ V(B) → b ∈ V(B) →
    (∀ y ∈ H.walkVertices a D, y ≠ a → y ≠ b → y ∉ V(B)) →
    ∀ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsPartialTransferOf T P B Hdraw par →
      ∃ (T' : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par' : γ → γ),
        IsPartialTransferOf T' P (B.union (H.pathGraphOf a D)) Hdraw par'

/-- The constructive content needed in the nontrivial branch of `EarStep`: for an ear whose
edges are genuinely new, produce the explicit split and its two realized crosscuts.  The
degenerate branch in which the proposed path was already in `B` is handled by
`earStep_of_data`. -/
def EarStepConstruction
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane)
    (_hH : IsSourceExtension P.src srcOuter srcDom H Hdraw) : Prop :=
  ∀ (B : Graph Plane γ) (a b : Plane) (D : List γ), B.IsTwoConnected → B ≤ H →
    H.IsPath a D b → a ≠ b → a ∈ V(B) → b ∈ V(B) →
    (∀ y ∈ H.walkVertices a D, y ≠ a → y ≠ b → y ∉ V(B)) →
    (∀ g ∈ D, g ∉ E(B)) →
    ∀ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsPartialTransferOf T P B Hdraw par → Nonempty (EarStepData T B H Hdraw a D)

structure SourceEarStepData (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (B H : Graph Plane γ) (Hdraw : γ → ℝ → Plane) (a : Plane) (D : List γ) where
  splitData : T.str.SplitData
  srcPos : γ → Plane
  srcDraw : γ → ℝ → Plane
  srcCrosscut : splitData.EarCrosscut T.src srcPos srcDraw
  srcEdgePolygonal : ∀ ⦃e⦄, e ∈ E(splitData.ear) → IsPolygonal (Graph.edgeArc srcDraw e)
  srcEarSet_eq : splitData.earSet srcPos srcDraw = Graph.edgesCover Hdraw D
  vertexSet_subset :
    V(B.union (H.pathGraphOf a D)) ⊆
      V((splitData.realize T.src srcPos srcDraw srcCrosscut).graph)

/-- The ambient path is injectively renamed with fresh abstract vertex and edge cells, two more
fresh names become the new faces, and the resulting abstract split is realized on the source. -/
theorem exists_sourceEarStepData [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane)
    (hH : IsSourceExtension P.src srcOuter srcDom H Hdraw) :
    ∀ (B : Graph Plane γ) (a b : Plane) (D : List γ), B.IsTwoConnected → B ≤ H →
      H.IsPath a D b → a ≠ b → a ∈ V(B) → b ∈ V(B) →
      (∀ y ∈ H.walkVertices a D, y ≠ a → y ≠ b → y ∉ V(B)) →
      (∀ g ∈ D, g ∉ E(B)) →
      ∀ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
        IsPartialTransferOf T P B Hdraw par → Nonempty (SourceEarStepData T B H Hdraw a D) := by
  classical
  intro B a b D hB hBH hpath hab haB hbB hint hnew T par hT
  obtain ⟨u, v, F, hu, hv, huv, hua, hvb, hF, hinside, huF, hvF⟩ :=
    exists_source_face_of_ear hH hBH hpath hab haB hbB hint hnew hT
  let paths := T.str_boundaryCycles.boundaryPaths F hF u v hu hv huF hvF huv
  let Q : Graph Plane γ := H.pathGraphOf a D
  have hQle : Q ≤ H := Graph.pathGraphOf_le hpath.isWalk
  have hQpath : Q.IsPathGraph a D b := hpath.isPathGraph_pathGraphOf
  have haQ : a ∈ V(Q) := Graph.mem_vertexSet_pathGraphOf_self
  have hbQ : b ∈ V(Q) := by
    rw [Graph.pathGraphOf_vertexSet]
    exact hpath.target_mem_walkVertices
  have hQfinV : V(Q).Finite := hpath.isWalk.finite_vertexSet_pathGraphOf
  have hQfinE : E(Q).Finite := hpath.isWalk.finite_edgeSet_pathGraphOf
  have huCell : u ∈ T.str.cells := T.str.mem_cells_of_mem_vertexSet hu
  have hvCell : v ∈ T.str.cells := T.str.mem_cells_of_mem_vertexSet hv
  obtain ⟨vname, vname_a, vname_b, vname_inj, vname_fresh⟩ :=
    exists_injective_pinned_avoiding T.str.finite_cells huCell hvCell huv
      hQfinV hab
  let newVertices : Set γ := vname '' (V(Q) \ {a, b})
  have hnewVertices_fin : newVertices.Finite := hQfinV.sdiff.image vname
  have hnewVertices_avoid : Disjoint newVertices T.str.cells := by
    rw [Set.disjoint_left]
    rintro z ⟨x, ⟨hxQ, hxab⟩, rfl⟩ hzCell
    exact vname_fresh x hxQ (fun h => hxab (Or.inl h)) (fun h => hxab (Or.inr h)) hzCell
  let edgeUsed : Set γ := T.str.cells ∪ newVertices
  have hedgeUsed_fin : edgeUsed.Finite := T.str.finite_cells.union hnewVertices_fin
  have : Finite E(Q) := Set.finite_coe_iff.mpr hQfinE
  obtain ⟨freshEdge, freshEdge_inj, freshEdge_avoid⟩ :=
    exists_injective_avoiding edgeUsed hedgeUsed_fin E(Q)
  let ename : γ → γ := fun e => if he : e ∈ E(Q) then freshEdge ⟨e, he⟩ else u
  have ename_apply {e : γ} (he : e ∈ E(Q)) : ename e = freshEdge ⟨e, he⟩ := by
    simp [ename, he]
  have ename_inj : InjOn ename E(Q) := by
    intro e he f hf hef
    have hsub : (⟨e, he⟩ : E(Q)) = ⟨f, hf⟩ := by
      apply freshEdge_inj
      calc
        freshEdge ⟨e, he⟩ = ename e := (ename_apply he).symm
        _ = ename f := hef
        _ = freshEdge ⟨f, hf⟩ := ename_apply hf
    exact congrArg (fun z : E(Q) => z.1) hsub
  have ename_avoid {e : γ} (he : e ∈ E(Q)) : ename e ∉ edgeUsed := by
    rw [ename_apply he]
    exact freshEdge_avoid ⟨e, he⟩
  let newEdges : Set γ := ename '' E(Q)
  have hnewEdges_fin : newEdges.Finite := hQfinE.image ename
  have hnewEdges_avoid : Disjoint newEdges edgeUsed := by
    rw [Set.disjoint_left]
    rintro z ⟨e, he, rfl⟩
    exact ename_avoid he
  let faceUsed : Set γ := edgeUsed ∪ newEdges
  have hfaceUsed_fin : faceUsed.Finite := hedgeUsed_fin.union hnewEdges_fin
  obtain ⟨freshFace, freshFace_inj, freshFace_avoid⟩ :=
    exists_injective_avoiding faceUsed hfaceUsed_fin (Fin 2)
  let face₁ : γ := freshFace 0
  let face₂ : γ := freshFace 1
  let relabelled : Graph Plane γ := Q.relabelEdges ename ename_inj
  let ear : Graph γ γ := relabelled.map vname
  have hVear : V(ear) = vname '' V(Q) := by simp [ear, relabelled]
  have hEear : E(ear) = ename '' E(Q) := by simp [ear, relabelled]
  have hearPath : ear.IsPathGraph u (D.map ename) v := by
    have hrel := hQpath.relabelEdges ename_inj
    have hmap := hrel.map (by simpa [relabelled] using vname_inj)
    simpa [ear, relabelled, vname_a, vname_b] using hmap
  have hear_disjoint : Disjoint V(ear) E(ear) := by
    rw [Set.disjoint_left]
    rintro z hzV hzE
    rw [hVear] at hzV
    rw [hEear] at hzE
    obtain ⟨x, hxQ, rfl⟩ := hzV
    obtain ⟨e, heQ, heq⟩ := hzE
    have hedgeAvoid := ename_avoid heQ
    apply hedgeAvoid
    rcases eq_or_ne x a with rfl | hxa
    · exact Or.inl (by rw [heq, vname_a]; exact huCell)
    rcases eq_or_ne x b with rfl | hxb
    · exact Or.inl (by rw [heq, vname_b]; exact hvCell)
    · exact Or.inr ⟨x, ⟨hxQ, by simp [hxa, hxb]⟩, heq.symm⟩
  have hvertex_inter : V(ear) ∩ V(T.str.skel) = {u, v} := by
    apply Set.Subset.antisymm
    · rintro z ⟨hzEar, hzOld⟩
      rw [hVear] at hzEar
      obtain ⟨x, hxQ, rfl⟩ := hzEar
      rcases eq_or_ne x a with rfl | hxa
      · simp [vname_a]
      rcases eq_or_ne x b with rfl | hxb
      · simp [vname_b]
      exfalso
      exact vname_fresh x hxQ hxa hxb
        (T.str.mem_cells_of_mem_vertexSet hzOld)
    · rintro z (rfl | rfl)
      · exact ⟨hVear ▸ ⟨a, haQ, vname_a⟩, hu⟩
      · exact ⟨hVear ▸ ⟨b, hbQ, vname_b⟩, hv⟩
  have hface₁Avoid : face₁ ∉ faceUsed := freshFace_avoid 0
  have hface₂Avoid : face₂ ∉ faceUsed := freshFace_avoid 1
  let d : T.str.SplitData := {
    face := F
    face₁ := face₁
    face₂ := face₂
    ear := ear
    source := u
    target := v
    earWalk := D.map ename
    path₁ := paths.path₁
    path₂ := paths.path₂
    isPathGraph := hearPath
    isPath₁ := paths.isPath₁
    isPath₂ := paths.isPath₂
    ear_disjoint := hear_disjoint
    source_ne_target := huv
    face_mem := hF
    vertexSet_inter := hvertex_inter
    edge_fresh := by
      intro e he
      rw [hEear] at he
      obtain ⟨f, hf, rfl⟩ := he
      exact fun hmem => ename_avoid hf (Or.inl hmem)
    vertex_fresh := by
      intro z hz hzu hzv
      rw [hVear] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      have hxa : x ≠ a := fun h => hzu (h ▸ vname_a)
      have hxb : x ≠ b := fun h => hzv (h ▸ vname_b)
      exact vname_fresh x hx hxa hxb
    face₁_notMem := fun h => hface₁Avoid (Or.inl (Or.inl h))
    face₂_notMem := fun h => hface₂Avoid (Or.inl (Or.inl h))
    face₁_notMem_ear := by
      rintro (hz | hz)
      · rw [hVear] at hz
        obtain ⟨x, hx, heq⟩ := hz
        rcases eq_or_ne x a with rfl | hxa
        · apply hface₁Avoid (Or.inl (Or.inl (show face₁ ∈ T.str.cells by
            rw [← heq, vname_a]; exact huCell)))
        rcases eq_or_ne x b with rfl | hxb
        · apply hface₁Avoid (Or.inl (Or.inl (show face₁ ∈ T.str.cells by
            rw [← heq, vname_b]; exact hvCell)))
        · exact hface₁Avoid (Or.inl (Or.inr ⟨x, ⟨hx, by simp [hxa, hxb]⟩, heq⟩))
      · rw [hEear] at hz
        exact hface₁Avoid (Or.inr hz)
    face₂_notMem_ear := by
      rintro (hz | hz)
      · rw [hVear] at hz
        obtain ⟨x, hx, heq⟩ := hz
        rcases eq_or_ne x a with rfl | hxa
        · apply hface₂Avoid (Or.inl (Or.inl (show face₂ ∈ T.str.cells by
            rw [← heq, vname_a]; exact huCell)))
        rcases eq_or_ne x b with rfl | hxb
        · apply hface₂Avoid (Or.inl (Or.inl (show face₂ ∈ T.str.cells by
            rw [← heq, vname_b]; exact hvCell)))
        · exact hface₂Avoid (Or.inl (Or.inr ⟨x, ⟨hx, by simp [hxa, hxb]⟩, heq⟩))
      · rw [hEear] at hz
        exact hface₂Avoid (Or.inr hz)
    face_ne := fun h => Fin.zero_ne_one (freshFace_inj h)
    sub_face := paths.sub_face
    paths_meet := paths.paths_meet
  }
  let srcPos : γ → Plane := Function.invFunOn vname V(Q)
  let srcDraw : γ → ℝ → Plane := Graph.relabelDrawing Q ename Hdraw
  have hQdraw : Graph.IsDrawing Q Hdraw := hH.isDrawing.mono hQle
  have hrelDraw : Graph.IsDrawing relabelled srcDraw := by
    exact hQdraw.relabelEdges ename_inj
  have hearGraph : d.earGraph srcPos = relabelled := by
    change (relabelled.map vname).map srcPos = relabelled
    simpa [srcPos, relabelled] using
      (Graph.map_map_invFunOn (G := relabelled) (f := vname)
        (by simpa [relabelled] using vname_inj))
  have hsrcSet : d.earSet srcPos srcDraw = Graph.edgesCover Hdraw D := by
    rw [CellStructure.SplitData.earSet, hearGraph, Graph.pointSet_relabelEdges ename_inj]
    simpa [Q] using hH.isDrawing.pointSet_pathGraphOf hpath.isWalk (hpath.ne_nil hab)
  have hsrcEdgeOrig := source_ear_edge_polygonal hH hpath hF hinside
  have hsrcEdgePoly : ∀ ⦃e⦄, e ∈ E(d.ear) →
      IsPolygonal (Graph.edgeArc srcDraw e) := by
    intro e he
    change e ∈ E(ear) at he
    rw [hEear] at he
    obtain ⟨f, hfQ, rfl⟩ := he
    rw [Graph.edgeArc_relabelDrawing ename_inj hfQ]
    apply hsrcEdgeOrig f
    rwa [Graph.pathGraphOf_edgeSet hpath.isWalk] at hfQ
  have hsrcPoly : IsPolygonal (d.earSet srcPos srcDraw) := by
    rw [hsrcSet]
    exact hQdraw.isPolygonal_edgesCover
      (fun f hfQ => hsrcEdgeOrig f (by rwa [Graph.pathGraphOf_edgeSet hpath.isWalk] at hfQ))
      hpath.pathGraphOf.isWalk (hpath.ne_nil hab)
  have hsrc : d.EarCrosscut T.src srcPos srcDraw := {
    pos_source := by
      change srcPos u = T.src.pos u
      rw [hua]
      change Function.invFunOn vname V(Q) u = a
      rw [← vname_a, vname_inj.leftInvOn_invFunOn haQ]
    pos_target := by
      change srcPos v = T.src.pos v
      rw [hvb]
      change Function.invFunOn vname V(Q) v = b
      rw [← vname_b, vname_inj.leftInvOn_invFunOn hbQ]
    injOn := by
      change InjOn (Function.invFunOn vname V(Q)) V(ear)
      rw [hVear]
      exact Function.invFunOn_injOn_image vname V(Q)
    isDrawing := by rw [hearGraph]; exact hrelDraw
    subset_face := by
      rw [hsrcSet]
      simpa [d, hua, hvb] using hinside
    disjoint_skeleton := T.src.disjoint_cell_skeletonSet T.src_isCellDecomposition hF
    polygonal := hsrcPoly
  }
  refine ⟨{
    splitData := d
    srcPos := srcPos
    srcDraw := srcDraw
    srcCrosscut := hsrc
    srcEdgePolygonal := hsrcEdgePoly
    srcEarSet_eq := hsrcSet
    vertexSet_subset := ?_
  }⟩
  change V(B.union (H.pathGraphOf a D)) ⊆
    V((T.str.splitFace d).skel.map (d.splitPos T.src srcPos))
  rw [hsrc.splitGraph_eq]
  intro x hx
  rcases hx with hxB | hxQ
  · exact Or.inl (hT.vertexSet_subset hxB)
  · apply Or.inr
    rw [hearGraph, Graph.vertexSet_relabelEdges]
    exact hxQ

/-- **`EarStep`, assembled from explicit constructor data.**  This is the end-to-end
bookkeeping theorem: the nontrivial branch is realized by `EarStepData.pair`; if the proposed
ear contains an old edge, `Graph.ear_edges_notMem_or_union_eq` shows that the union did not
change and the current transfer itself is the answer. -/
theorem earStep_of_data
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.src srcOuter srcDom H Hdraw)
    (hbuild : EarStepConstruction P H Hdraw hH) :
    EarStep P H Hdraw := by
  intro B a b D hB hBH hpath hab haB hbB hint T par hT
  rcases Graph.ear_edges_notMem_or_union_eq hBH hpath hab haB hbB hint with hnew | hsame
  · obtain ⟨w⟩ := hbuild B a b D hB hBH hpath hab haB hbB hint hnew T par hT
    exact ⟨w.pair, par ∘ w.splitData.parent,
      w.isPartialTransferOf_pair hH.isDrawing hpath hab hT⟩
  · refine ⟨T, par, ?_⟩
    rw [hsame]
    exact hT

/-! ### Steps 2 and 3: the induction through the ear sequence -/

/-- **Steps 2 and 3 of the proof of `thm:finite-transfer`.** By `lem:relative-ear` the new finite
2-connected graph is obtained from the old subdivided graph by a finite sequence of ears; each
ear insertion is at most two edge subdivisions plus one 2-cell split, so every intermediate stage
is a generated matched cell structure. Given step 1 and one ear, the whole extension transfers.

The invariant carried through the induction is `IsPartialTransferOf`, which does **not** mention
connectedness of the open nonboundary part: `rem:intermediate-disconnection` says an
intermediate stage may genuinely have it disconnected, and nothing here assumes otherwise. -/
theorem transfer_of_ears_of_commonSubdivision_of_earStep
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.src srcOuter srcDom H Hdraw)
    (hsub : CommonSubdivision P H Hdraw) (hstep : EarStep P H Hdraw) :
    ∃ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsPartialTransferOf T P H Hdraw par := by
  have := hH.finite
  obtain ⟨K, T₀, par₀, hK, hKH, hbase⟩ := hsub
  refine hH.isTwoConnected.ear_decomposition
    (motive := fun B => ∃ T par, IsPartialTransferOf T P B Hdraw par)
    (fun g x => hH.isDrawing.not_isLoopAt g x) hK hKH ⟨T₀, par₀, hbase⟩ ?_
  rintro B a b D hB - hBH ⟨T, par, hT⟩ hpath hab haB hbB hint
  exact hstep B a b D hB hBH hpath hab haB hbB hint T par hT

/-! ### `thm:finite-transfer`(a) -/

/-- **`thm:finite-transfer`, direction (a): transfer toward the square.**

Let `(Γ, Γ')` be a generated matched cellulation. Suppose `H` is a finite 2-connected plane graph
containing a subdivision of `Γ`, with outer cycle `C`, with every nonboundary edge polygonal, and
with `|H| ∖ C` connected. Then the common subdivision can be made on `Γ'`, and `H` can be
transferred to an admissible target realization `H'`; the resulting generated matched cellulation
refines the old one by an explicit parent map.

This compatibility form accepts both step interfaces as arguments. `earStep` discharges the
second, while `commonSubdivision` in `CommonSubdivision.lean` discharges the first. -/
theorem finite_transfer_toward_square_of_commonSubdivision_of_earStep
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.src srcOuter srcDom H Hdraw)
    (hsub : CommonSubdivision P H Hdraw) (hstep : EarStep P H Hdraw) :
    ∃ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsTransferOf T P H Hdraw par := by
  obtain ⟨T, par, hT⟩ :=
    transfer_of_ears_of_commonSubdivision_of_earStep hH hsub hstep
  -- The final source realization occupies `|H|`, so its open nonboundary part is `|H| ∖ C`,
  -- which the hypothesis on `H` says is connected. Combinatorial invariance moves that to the
  -- target, and both realizations are then admissible.
  have hconn : IsConnected T.src.nonboundary := by
    rw [T.src_nonboundary_eq, hT.skeletonSet_eq]
    exact hH.isConnected
  exact ⟨T, par, hT, T.src_isAdmissible hconn, T.tgt_isAdmissible hconn⟩

/-! ### Step 4, direction (a): the target crosscut

*In part (a), `F*` is a polygonal Jordan region in the square, by
`lem:cellulation-invariants`(vii). Every point of its boundary is polygonally accessible from its
interior. `lem:accessible-endpoints` therefore gives a polygonal crosscut `P* ⊆ closure F*` from
`v*` to `w*`.* Then: *`thm:general-crosscut` says that the crosscut splits the face into exactly
the two Jordan regions bounded by the crosscut together with those two paths.*

That whole paragraph is proved below. It is stated for a *target* face — a
member of a family of components of `Q ∖ |G|` for an ambient open region `Q` whose frontier
belongs to the skeleton — because that is the shape
`Graph.polygonal_side_accessibility_target` consumes, and it is the shape a target realization
of a generated structure has: `Q` is the open square, `|G|` the target skeleton, and the family
is the set of realized open 2-cells. -/

section TargetEar

variable {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane}
  {Q F J P A₁ A₂ : Set Plane} {cells : Set (Set Plane)} {v w : Plane}

/-- A target 2-cell is an open connected set disjoint from the skeleton. Everything the crosscut
construction needs about it, read off the presentation as a component of `Q ∖ |G|`. -/
theorem isOpen_isPreconnected_disjoint_of_target_cell [G.Finite] (h : IsDrawing G drawing)
    (hQ : IsOpen Q)
    (hcell : ∀ R ∈ cells, R ⊆ Q ∧ ∃ z, R = connectedComponentIn (Q \ pointSet G drawing) z)
    (hF : F ∈ cells) :
    IsOpen F ∧ IsPreconnected F ∧ Disjoint F (pointSet G drawing) := by
  obtain ⟨-, z, rfl⟩ := hcell F hF
  have hopen : IsOpen (Q \ pointSet G drawing) := hQ.sdiff h.isClosed_pointSet
  exact ⟨hopen.connectedComponentIn, isPreconnected_connectedComponentIn,
    Set.disjoint_left.2 fun _ hx => (connectedComponentIn_subset _ _ hx).2⟩

/-- **The target crosscut of `thm:finite-transfer`(a), step 4.** Two distinct points of a curve
`J` inside the target skeleton, both in the closure of a target 2-cell `F`, are joined by a
simple polygonal arc lying in `F` apart from its two endpoints and meeting `J` exactly there.

The three inputs are the three the blueprint names: `lem:polygonal-side-accessibility` on the
target side for the accessibility of each endpoint, and `lem:accessible-endpoints` in its
crosscut form for the join. Nothing is assumed. -/
theorem exists_target_crosscut [G.Finite] (h : IsDrawing G drawing)
    (hpoly : ∀ e ∈ E(G), IsPolygonal (edgeArc drawing e))
    (hQ : IsOpen Q) (hQK : frontier Q ⊆ pointSet G drawing)
    (hcell : ∀ R ∈ cells, R ⊆ Q ∧ ∃ z, R = connectedComponentIn (Q \ pointSet G drawing) z)
    (hF : F ∈ cells) (hJ : J ⊆ pointSet G drawing)
    (hvw : v ≠ w) (hvJ : v ∈ J) (hwJ : w ∈ J)
    (hv : v ∈ closure F) (hw : w ∈ closure F) :
    ∃ P : Set Plane, IsPolygonal P ∧ IsArcBetween P v w ∧ P \ {v, w} ⊆ F ∧ P ∩ J = {v, w} := by
  obtain ⟨hopen, hconn, hdisj⟩ :=
    isOpen_isPreconnected_disjoint_of_target_cell h hQ hcell hF
  obtain ⟨ws, -, -, -, hsub, harc, hmeet⟩ :=
    exists_crosscut_of_polyAccessible hopen hconn (hdisj.mono_right hJ) hvw hvJ hwJ
      (Graph.polygonal_side_accessibility_target h hpoly hQ hQK hcell hF hv)
      (Graph.polygonal_side_accessibility_target h hpoly hQ hQK hcell hF hw)
  exact ⟨poly ws, ⟨ws, rfl⟩, harc, hsub, hmeet⟩

/-- **Step 4 in full: the target crosscut splits the target face into exactly two Jordan
regions.** By `lem:cellulation-invariants`(vii) the target 2-cell `F` is the bounded
complementary region of the Jordan curve `J` realizing its boundary walk; the crosscut of
`Schoenflies.exists_target_crosscut` is then a crosscut of `J` in the sense of
`thm:general-crosscut`, which decomposes `F` into the two Jordan regions bounded by the crosscut
together with the two boundary paths.

The conclusion is returned in the shape assertion (i) consumes at a 2-cell split
(`Schoenflies.crosscut_cell_partition`): the old open 2-cell is the disjoint union of the two new
open 2-cells and the open crosscut, each new 2-cell is open and nonempty, and the closure of each
is that open 2-cell together with its own boundary curve. -/
theorem exists_target_crosscut_split [G.Finite] (h : IsDrawing G drawing)
    (hpoly : ∀ e ∈ E(G), IsPolygonal (edgeArc drawing e))
    (hQ : IsOpen Q) (hQK : frontier Q ⊆ pointSet G drawing)
    (hcell : ∀ R ∈ cells, R ⊆ Q ∧ ∃ z, R = connectedComponentIn (Q \ pointSet G drawing) z)
    (hF : F ∈ cells) (hJ : J ⊆ pointSet G drawing) (hJc : IsJordanCurve J) (hFJ : F = inside J)
    (hvw : v ≠ w) (hvJ : v ∈ J) (hwJ : w ∈ J)
    (hv : v ∈ closure F) (hw : w ∈ closure F) (hcut : IsCutPair J v w A₁ A₂) :
    ∃ P : Set Plane, IsPolygonal P ∧ IsArcBetween P v w ∧ P \ {v, w} ⊆ F ∧ P ∩ J = {v, w} ∧
      IsCrosscut J P v w ∧
      F = inside (A₁ ∪ P) ∪ inside (A₂ ∪ P) ∪ (P \ {v, w}) ∧
      Disjoint (inside (A₁ ∪ P)) (inside (A₂ ∪ P)) ∧
      Disjoint (inside (A₁ ∪ P)) (P \ {v, w}) ∧
      Disjoint (inside (A₂ ∪ P)) (P \ {v, w}) ∧
      IsOpen (inside (A₁ ∪ P)) ∧ IsOpen (inside (A₂ ∪ P)) ∧
      (inside (A₁ ∪ P)).Nonempty ∧ (inside (A₂ ∪ P)).Nonempty ∧
      closure (inside (A₁ ∪ P)) = inside (A₁ ∪ P) ∪ (A₁ ∪ P) ∧
      closure (inside (A₂ ∪ P)) = inside (A₂ ∪ P) ∪ (A₂ ∪ P) := by
  obtain ⟨P, hPpoly, hParc, hPsub, hPmeet⟩ :=
    exists_target_crosscut h hpoly hQ hQK hcell hF hJ hvw hvJ hwJ hv hw
  have hcross : IsCrosscut J P v w :=
    ⟨hJc, hParc, hPpoly, hvJ, hwJ, by rw [← hFJ]; exact hPsub⟩
  have hpart := crosscut_cell_partition (fun _ hS => jordan_curve_theorem hS) hcross hcut
    hcross.hasArcCollars
  exact ⟨P, hPpoly, hParc, hPsub, hPmeet, hcross, by rw [hFJ]; exact hpart.1, hpart.2.1,
    hpart.2.2.1, hpart.2.2.2.1, hpart.2.2.2.2.1, hpart.2.2.2.2.2.1, hpart.2.2.2.2.2.2.1,
    hpart.2.2.2.2.2.2.2.1, hpart.2.2.2.2.2.2.2.2.1, hpart.2.2.2.2.2.2.2.2.2⟩

end TargetEar

/-- A face and two distinct boundary vertices of a generated pair admit the target polygonal
crosscut needed by an ear insertion.  All accessibility hypotheses are discharged from the
fields maintained by `GeneratedPair`. -/
theorem GeneratedPair.exists_target_crosscut
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    {u v F : γ} (hu : u ∈ V(P.str.skel)) (hv : v ∈ V(P.str.skel))
    (huv : u ≠ v) (hF : F ∈ P.str.faces) (huF : P.str.sub u F)
    (hvF : P.str.sub v F) :
    ∃ A : Set Plane, IsPolygonal A ∧
      IsArcBetween A (P.tgt.pos u) (P.tgt.pos v) ∧
      A \ {P.tgt.pos u, P.tgt.pos v} ⊆ P.tgt.cell F ∧
      A ∩ frontier (P.tgt.cell F) = {P.tgt.pos u, P.tgt.pos v} := by
  have hucl : P.tgt.pos u ∈ closure (P.tgt.cell F) := by
    have hsub := P.tgt_isCellDecomposition.subset_closure
      (P.str.mem_cells_of_mem_vertexSet hu) (P.str.mem_cells_of_mem_faces hF) huF
    rw [P.tgt.cell_vertex hu] at hsub
    exact hsub (Set.mem_singleton _)
  have hvcl : P.tgt.pos v ∈ closure (P.tgt.cell F) := by
    have hsub := P.tgt_isCellDecomposition.subset_closure
      (P.str.mem_cells_of_mem_vertexSet hv) (P.str.mem_cells_of_mem_faces hF) hvF
    rw [P.tgt.cell_vertex hv] at hsub
    exact hsub (Set.mem_singleton _)
  have huJ : P.tgt.pos u ∈ frontier (P.tgt.cell F) := by
    rw [(P.tgt_isFaceJordan.isOpen hF).frontier_eq]
    refine ⟨hucl, ?_⟩
    exact fun hmem => Set.disjoint_left.1
      (P.tgt.disjoint_cell_skeletonSet P.tgt_isCellDecomposition hF) hmem
      (P.tgt.pos_mem_skeletonSet hu)
  have hvJ : P.tgt.pos v ∈ frontier (P.tgt.cell F) := by
    rw [(P.tgt_isFaceJordan.isOpen hF).frontier_eq]
    refine ⟨hvcl, ?_⟩
    exact fun hmem => Set.disjoint_left.1
      (P.tgt.disjoint_cell_skeletonSet P.tgt_isCellDecomposition hF) hmem
      (P.tgt.pos_mem_skeletonSet hv)
  have : (P.str.skel.map P.tgt.pos).Finite := {
    finite_vertexSet := by
      rw [Graph.vertexSet_map]
      exact P.str.finite_vertexSet.image _
    finite_edgeSet := by
      rw [Graph.edgeSet_map]
      exact P.str.finite_edgeSet
  }
  have hcell : ∀ A ∈ {A : Set Plane | ∃ T ∈ P.str.faces, A = P.tgt.cell T},
      A ⊆ tgtDom \ tgtOuter ∧
        ∃ z, A = connectedComponentIn ((tgtDom \ tgtOuter) \ P.tgt.skeletonSet) z := by
    rintro A ⟨T, hT, rfl⟩
    exact P.tgt_face_isComponent hT
  have hfaceMem : P.tgt.cell F ∈
      {A : Set Plane | ∃ T ∈ P.str.faces, A = P.tgt.cell T} := ⟨F, hF, rfl⟩
  exact Schoenflies.exists_target_crosscut P.tgt.isDrawing P.tgt_isPolygonal
    P.tgtInterior_isOpen P.tgtInterior_frontier_subset
    hcell hfaceMem
    (P.tgt_isCellDecomposition.frontier_cell_subset_skeletonSet P.tgt_isFaceJordan hF)
    (fun h => huv (P.tgt.injOn_pos hu hv h)) huJ hvJ hucl hvcl

/-! ### Completing the ear step -/

/-- **The constructive ear interface.** The source half is the freshly
renamed path supplied by `exists_sourceEarStepData`; the target half is a polygonal crosscut of
the corresponding face, divided edge-for-edge by `EarCrosscut.exists_matched_target`. -/
theorem earStepConstruction [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane)
    (hH : IsSourceExtension P.src srcOuter srcDom H Hdraw) :
    EarStepConstruction P H Hdraw hH := by
  intro B a b D hB hBH hpath hab haB hbB hint hnew T par hT
  obtain ⟨w⟩ := exists_sourceEarStepData P H Hdraw hH
    B a b D hB hBH hpath hab haB hbB hint hnew T par hT
  let d := w.splitData
  have hsourceSub : T.str.sub d.source d.face :=
    d.sub_face.2 (Or.inr (Or.inl d.source_mem_cells₁))
  have htargetSub : T.str.sub d.target d.face :=
    d.sub_face.2 (Or.inr (Or.inl d.target_mem_cells₁))
  obtain ⟨A, hApoly, hAarc, hAsub, -⟩ :=
    T.exists_target_crosscut d.source_mem_skel d.target_mem_skel d.source_ne_target
      d.face_mem hsourceSub htargetSub
  obtain ⟨tgtPos, tgtDraw, earHomeo, htgt, htgtEdgePoly⟩ :=
    w.srcCrosscut.exists_matched_target hApoly hAarc hAsub
      (T.tgt.disjoint_cell_skeletonSet T.tgt_isCellDecomposition d.face_mem)
  exact ⟨{
    splitData := d
    srcPos := w.srcPos
    srcDraw := w.srcDraw
    tgtPos := tgtPos
    tgtDraw := tgtDraw
    srcCrosscut := w.srcCrosscut
    tgtCrosscut := htgt
    earHomeo := earHomeo
    srcEdgePolygonal := w.srcEdgePolygonal
    tgtEdgePolygonal := htgtEdgePoly
    srcEarSet_eq := w.srcEarSet_eq
    vertexSet_subset := w.vertexSet_subset
  }⟩

/-- **One ear insertion, with no remaining hypothesis.** -/
theorem earStep [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane)
    (hH : IsSourceExtension P.src srcOuter srcDom H Hdraw) : EarStep P H Hdraw :=
  earStep_of_data hH (earStepConstruction P H Hdraw hH)

/-- Steps 2 and 3 of finite transfer, parametrized by the step-1 interface. -/
theorem transfer_of_ears_of_commonSubdivision [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.src srcOuter srcDom H Hdraw)
    (hsub : CommonSubdivision P H Hdraw) :
    ∃ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsPartialTransferOf T P H Hdraw par :=
  transfer_of_ears_of_commonSubdivision_of_earStep hH hsub (earStep P H Hdraw hH)

/-- **Finite transfer toward the square from an explicitly supplied common subdivision.** -/
theorem finite_transfer_toward_square_of_commonSubdivision [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.src srcOuter srcDom H Hdraw)
    (hsub : CommonSubdivision P H Hdraw) :
    ∃ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsTransferOf T P H Hdraw par :=
  finite_transfer_toward_square_of_commonSubdivision_of_earStep hH hsub
    (earStep P H Hdraw hH)

/-! ### The ear's endpoints, transferred

*Let `F*, v*, w*` be the corresponding face and endpoints in the other realization.* Under the
representation of `Schoenflies/CombinatorialInvariance.lean` there is nothing to transport: `F`
and the two endpoint 0-cells are cells of the **one** abstract structure both realizations
realize, and assertion (ix) turns "the source endpoint lies on the boundary of the source face"
into the abstract statement `a ≼ F`, which reads back in the target realization. -/

section EndpointTransfer

variable {S : CellStructure γ} {R₁ R₂ : S.Realization} {D₁ D₂ Q J A₁ A₂ : Set Plane} {a b F : γ}

/-- **The endpoints of the ear transfer to the other realization.** A 0-cell on the boundary of a
2-cell in one realization is on the boundary of the same 2-cell in the other. -/
theorem CellStructure.Realization.pos_mem_closure_cell_congr
    (h₁ : R₁.IsCellDecomposition D₁) (h₂ : R₂.IsCellDecomposition D₂)
    (ha : a ∈ V(S.skel)) (hF : F ∈ S.faces) (hmem : R₁.pos a ∈ closure (R₁.cell F)) :
    R₂.pos a ∈ closure (R₂.cell F) := by
  have := h₂.subset_closure (S.mem_cells_of_mem_vertexSet ha) (S.mem_cells_of_mem_faces hF)
    (h₁.sub_of_pos_mem_closure_cell ha hF hmem)
  rw [R₂.cell_vertex ha] at this
  exact this (Set.mem_singleton _)

/-- **The geometric half of one ear insertion, direction (a).**

The source ear lies in a current source 2-cell `F` and its two endpoints are 0-cells on the
boundary of `F` (`hacl`, `hbcl`). The target realization of `F` is a polygonal Jordan region in
the open square `Q` (`hFJ` — assertion (vii)) whose 2-cells are the components of
`Q ∖ |Γ'|` (`hcell` — assertion (i) on the target side). Then the corresponding target endpoints
are joined by a polygonal crosscut inside the closure of the target face, which splits that face
into exactly the two Jordan regions bounded by the crosscut and the two boundary paths.

This is the fourth paragraph of the blueprint's proof of `thm:finite-transfer`(a), assembled;
what is left of the induction step is the abstract-data bookkeeping around it. -/
theorem exists_target_ear (h₁ : R₁.IsCellDecomposition D₁) (h₂ : R₂.IsCellDecomposition D₂)
    (hpoly : ∀ ⦃e⦄, e ∈ E(S.skel) → IsPolygonal (edgeArc R₂.drawing e))
    (hQ : IsOpen Q) (hQK : frontier Q ⊆ R₂.skeletonSet)
    (hcell : ∀ T ∈ S.faces, R₂.cell T ⊆ Q ∧
      ∃ z, R₂.cell T = connectedComponentIn (Q \ R₂.skeletonSet) z)
    (hF : F ∈ S.faces) (hJ : J ⊆ R₂.skeletonSet) (hJc : IsJordanCurve J)
    (hFJ : R₂.cell F = inside J)
    (ha : a ∈ V(S.skel)) (hb : b ∈ V(S.skel)) (hab : R₂.pos a ≠ R₂.pos b)
    (haJ : R₂.pos a ∈ J) (hbJ : R₂.pos b ∈ J)
    (hacl : R₁.pos a ∈ closure (R₁.cell F)) (hbcl : R₁.pos b ∈ closure (R₁.cell F))
    (hcut : IsCutPair J (R₂.pos a) (R₂.pos b) A₁ A₂) :
    ∃ P : Set Plane, IsPolygonal P ∧ IsArcBetween P (R₂.pos a) (R₂.pos b) ∧
      P \ {R₂.pos a, R₂.pos b} ⊆ R₂.cell F ∧ P ∩ J = {R₂.pos a, R₂.pos b} ∧
      IsCrosscut J P (R₂.pos a) (R₂.pos b) ∧
      R₂.cell F = inside (A₁ ∪ P) ∪ inside (A₂ ∪ P) ∪ (P \ {R₂.pos a, R₂.pos b}) ∧
      Disjoint (inside (A₁ ∪ P)) (inside (A₂ ∪ P)) ∧
      Disjoint (inside (A₁ ∪ P)) (P \ {R₂.pos a, R₂.pos b}) ∧
      Disjoint (inside (A₂ ∪ P)) (P \ {R₂.pos a, R₂.pos b}) ∧
      IsOpen (inside (A₁ ∪ P)) ∧ IsOpen (inside (A₂ ∪ P)) ∧
      (inside (A₁ ∪ P)).Nonempty ∧ (inside (A₂ ∪ P)).Nonempty ∧
      closure (inside (A₁ ∪ P)) = inside (A₁ ∪ P) ∪ (A₁ ∪ P) ∧
      closure (inside (A₂ ∪ P)) = inside (A₂ ∪ P) ∪ (A₂ ∪ P) := by
  -- The family of target 2-cells, in the shape `lem:polygonal-side-accessibility` consumes.
  have hcell' : ∀ T ∈ {A : Set Plane | ∃ T ∈ S.faces, A = R₂.cell T},
      T ⊆ Q ∧ ∃ z, T = connectedComponentIn (Q \ pointSet R₂.graph R₂.drawing) z := by
    rintro T ⟨T', hT', rfl⟩
    exact hcell T' hT'
  have hpoly' : ∀ e ∈ E(R₂.graph), IsPolygonal (edgeArc R₂.drawing e) := by
    intro e he
    rw [CellStructure.Realization.edgeSet_graph] at he
    exact hpoly he
  have hdraw : IsDrawing R₂.graph R₂.drawing := R₂.isDrawing
  exact exists_target_crosscut_split hdraw hpoly' hQ hQK hcell'
    ⟨F, hF, rfl⟩ hJ hJc hFJ hab haJ hbJ
    (CellStructure.Realization.pos_mem_closure_cell_congr h₁ h₂ ha hF hacl)
    (CellStructure.Realization.pos_mem_closure_cell_congr h₁ h₂ hb hF hbcl) hcut

end EndpointTransfer

/-! ### Step 1: the overlay

*By `lem:polygonal-overlay`, using the convention of `rem:polygonal-overlay-convention`, first
overlay the proposed polygonal nonboundary edges with the old polygonal nonboundary skeleton and
subdivide at all intersections.*

`Schoenflies.polygonal_overlay` does that for a **list of segments**. What step 1 has instead is
a finite family of polygonal *arcs* — the old nonboundary edges and the proposed new ones — so
the two have to be bridged. `Schoenflies.exists_overlay_of_biUnion_finite` is that bridge, and it
is the half of step 1 that is proved here: the union of finitely many nondegenerate polygonal
sets is the point set of a finite plane graph drawn by straight segments, whose vertices are the
ends of the subdivided pieces and therefore include every intersection point.

The nondegeneracy hypothesis is necessary, not cosmetic: a one-point set is polygonal
(`poly [a] = {a}`) and is not the point set of any overlay graph, whose vertices are the ends of
nondegenerate segments.

The matching-subdivision half of step 1 is completed in `CommonSubdivision.lean`: every source
subdivision point is transported through the chosen edge parametrization to the other
realization. -/

/-- **`lem:polygonal-overlay` for a finite family of polygonal sets.** The union of finitely many
nondegenerate polygonal sets is the point set of a finite plane graph whose edges are straight
segments — the overlay, subdivided at every intersection.

This is the first half of step 1 of the proof of `thm:finite-transfer`. -/
theorem exists_overlay_of_biUnion_finite {ι : Type*} {s : Set ι} {A : ι → Set Plane}
    (hs : s.Finite) (hA : ∀ i ∈ s, IsPolygonal (A i))
    (hnd : ∀ i ∈ s, ∃ a ∈ A i, ∃ b ∈ A i, a ≠ b) :
    ∃ G : Graph Plane Piece, Graph.Finite G ∧ IsDrawing G segmentDrawing ∧
      pointSet G segmentDrawing = ⋃ i ∈ s, A i := by
  classical
  -- A vertex list for each member of the family, chosen once and for all.
  have hex : ∀ i : ι, ∃ ws : List Plane, i ∈ s → A i = poly ws := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨ws, hws⟩ := hA i hi
      exact ⟨ws, fun _ => hws⟩
    · exact ⟨[], fun h => absurd h hi⟩
  choose vsf hvsf using hex
  -- Enumerate the index set; the enumeration only feeds the list-indexed overlay.
  set l : List ι := hs.toFinset.toList with hl
  have hlmem : ∀ i, i ∈ l ↔ i ∈ s := by
    intro i; rw [hl, Finset.mem_toList, hs.mem_toFinset]
  -- A nondegenerate polygonal set is exactly what its own segments occupy.
  have hAcov : ∀ i ∈ s, cover (segsOf (vsf i)) = A i := by
    intro i hi
    obtain ⟨a, ha, b, hb, hab⟩ := hnd i hi
    rw [hvsf i hi] at ha hb ⊢
    exact cover_segsOf_eq ha hb hab
  have hcov : cover (l.flatMap fun i => segsOf (vsf i)) = ⋃ i ∈ s, A i := by
    rw [cover_flatMap_list]
    exact Set.iUnion_congr fun i => Set.iUnion_congr_Prop (hlmem i) fun hi => hAcov i hi
  have hnd' : ∀ P ∈ l.flatMap fun i => segsOf (vsf i), P.Nondeg := by
    intro P hP
    obtain ⟨i, -, hPi⟩ := List.mem_flatMap.1 hP
    exact segsOf_nondeg _ P hPi
  obtain ⟨G, hfin, hdraw, hpt⟩ := polygonal_overlay _ hnd'
  exact ⟨G, hfin, hdraw, by rw [hpt, hcov]⟩

/-! ### The interface, exercised

`thm:finite-transfer` exists to feed the recursion of the quantitative-refinement section, which
consumes a transfer only through `Realization.Refines`. This anonymous example is a
machine-checked statement that the conclusion of `finite_transfer_toward_square` delivers exactly
what that recursion reads: the source carrier refines (`lem:refinement-compatibility`(a)), the
same parent map serves both sides (part (c)), and the closed target star of a fixed source point
shrinks (`T_{n+1}(x) \subseteq T_n(x)`).

Nothing below mentions how the transfer was built. If a later change to `IsTransferOf` stopped
serving that recursion, this would break. -/
example [Nonempty γ] {S₀ : CellStructure γ} {srcOuter srcDom tgtOuter tgtDom : Set Plane}
    (h₀ : S₀.CombInvariants) (P T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane} {par : γ → γ}
    (hT : IsTransferOf T P H Hdraw par) {x : Plane} (hx : x ∈ srcDom) :
    par (T.src.carrier x) = P.src.carrier x ∧
      T.tgt.star (T.src.carrier x) ⊆ P.tgt.star (P.src.carrier x) :=
  ⟨hT.refines_src.parent_carrier P.src_isCellDecomposition T.src_isCellDecomposition hx,
    hT.refines_src.target_star_subset hT.refines_tgt (T.combInvariants h₀)
      P.src_isCellDecomposition T.src_isCellDecomposition hx⟩

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/FiniteTransfer.lean ======
