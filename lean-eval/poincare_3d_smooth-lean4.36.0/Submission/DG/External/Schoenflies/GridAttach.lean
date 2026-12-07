-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/Schoenflies/SquareMesh.lean, DifferentialGeometry/External/Schoenflies/Graph/TwoPaths.lean, DifferentialGeometry/External/Schoenflies/SquareMeshConnected.lean, DifferentialGeometry/External/Schoenflies/SquareMeshFixed.lean, DifferentialGeometry/External/Schoenflies/LocalGrid.lean, DifferentialGeometry/External/Schoenflies/GridAttach.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.External.Schoenflies.OverlayGraph
import Submission.DG.External.Schoenflies.ModelCurve
import Submission.DG.External.Schoenflies.Graph.OuterFace
import Submission.DG.External.Schoenflies.Graph.Redrawing
import Submission.DG.External.Schoenflies.Graph.PathGraph
import Submission.DG.External.Schoenflies.Graph.TwoConnected
import Submission.DG.External.Schoenflies.FaceCycles
import Submission.DG.External.Schoenflies.Line
import Submission.DG.External.Schoenflies.PolyLocal

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/Schoenflies/SquareMesh.lean ======
section


/-!
# The anchored square mesh

The geometric core of Proposition `prop:anchored-square-mesh`, in vocabulary that exists today:
Part II's cellulations, `V_boundary` and fresh points `u(𝒜)` are not built here, so the mesh is
stated as a **finite plane graph with a straight-line drawing**, with the clauses of the
proposition as separate theorems about it.

## The construction

`squareMesh δ fresh anchors` is `meshCount δ` concentric ring frames of radii
`1/N, 2/N, …, 1` inside `Q = [-1,1]²`, together with one full-length radial spoke
`[z, N⁻¹ • z]` at each fresh boundary point `z`. The list of segments is handed to
`overlayGraph` (Lemma 3.7), which subdivides at every crossing; the anchors are added to the
cut points, which is what makes each of them a vertex.

**This is not literally the blueprint's construction, and the difference is deliberate.** The
blueprint has one collar `λ ≤ ‖x‖∞ ≤ 1` plus a rectangular grid filling `λQ`. Here the collar
is repeated `N` times and there is no grid at all: the innermost square `N⁻¹ Q` is a *single*
cell, of diameter `2√2/N < δ`. That removes the "choose fine enough horizontal and vertical
coordinates, including the four corners and all the points `λ z_i`" step entirely, and makes
the whole mesh radial, so that one estimate — `‖tz - sw‖ ≤ t‖z - w‖ + |t - s|‖w‖`, the
blueprint's own — covers every cell. Nothing downstream can tell the difference: the clauses
are the interface.

The blueprint's cyclic ordering of the fresh points is likewise gone. Where it says "choose
`z_0, …, z_{m-1}` in cyclic order so that each boundary arc between consecutive ones has
diameter `< δ/4`", this module takes the order-free consequence as a hypothesis,
`FreshDense fresh δ`: *every connected subset of `S` avoiding all the fresh points has diameter
at most `δ/2`*. A set-level statement needs no ordering, and it is exactly what the blueprint's
own argument (parametrize `S` by a circle, cut it into small arcs, put one fresh point inside
each) produces.

## What is proved, and what is not

The clauses about faces, anchors, edges reaching `S` and connectedness of `|T| ∖ S` are proved
in full. Two gaps, both stated plainly:

* **The outer cycle is proved only as a point set.** `squareMesh_cover_outerEdges` says the
  edges whose segments lie on `S` occupy exactly `S`. That these edges form a **cycle** of the
  graph is *not* proved: it needs the fresh points, the anchors and the four corners put in
  cyclic order along `S`, which is precisely the ordering this construction was designed to
  avoid. A later module wanting the outer cycle must build it.
* **2-connectivity is not proved at all.** It is not present as a hypothesis either — a
  hypothesis restating the goal would be worthless. The route is the blueprint's: the innermost
  ring is a cycle, and each annulus between consecutive rings is added one rectangle at a time
  by `Graph.IsTwoConnected.union`, each added cycle sharing at least two vertices with what is
  already there. Nothing in this module obstructs it.

Connectedness of `|T| ∖ S` needs at least one fresh point (`hz₀ : z₀ ∈ fresh`): with no spokes
the rings are disjoint frames.

## Blueprint

* `ringSet`, `ringPieces`, `spokePiece`, `meshSegments` — the mesh as a list of segments.
* `meshGraph`, `squareMesh` — Proposition "Anchored square mesh", the construction itself.
* `FreshDense` — the order-free form of "consecutive fresh points bound an arc of diameter
  `< δ/4`".
* `squareMesh_face_small` — clause 1: every bounded 2-cell has diameter `< δ`, and lies in `Q`.
* `squareMesh_anchor_mem_vertexSet` — clause 2: every boundary vertex survives.
* `squareMesh_inner_edge_at_fresh`, `squareMesh_unique_inner_edge` — clauses 3 and 4: a new
  internal edge meeting `S` ends at a fresh point, and exactly one such edge is incident with
  each fresh point.
* `squareMesh_cover_outerEdges` — the point-set half of "`S` is the outer cycle" (see above).
* `squareMesh_isConnected_diff` — clause 6: `|T| ∖ S` is connected.
* `radial_diam_bound` — the blueprint's radial estimate, isolated from all graph language.
* `subdivide_covers_source`, `subdivide_end_of_mem` — two general facts about `subdivide` that
  belong in `Schoenflies/Subdivide.lean`.
-/

open Metric Set
open scoped Graph

namespace Schoenflies

/-! ### Rings: the frame of a square about the origin -/

/-- The frame of the square of radius `r` about the origin. For `r = 1` this is definitionally
`modelCurve`. -/
def ringSet (r : ℝ) : Set Plane := {x : Plane | Plane.supNorm x = r}

theorem ringSet_one : ringSet 1 = modelCurve := rfl

/-- The four sides of the square of radius `r`, as a list of pieces. -/
def ringPieces (r : ℝ) : List Piece :=
  [(Plane.mk r r, Plane.mk (-r) r),
   (Plane.mk (-r) r, Plane.mk (-r) (-r)),
   (Plane.mk (-r) (-r), Plane.mk r (-r)),
   (Plane.mk r (-r), Plane.mk r r)]

theorem segment_symm_Icc {r : ℝ} (hr : 0 ≤ r) :
    segment ℝ (-r) r = Icc (-r) r := segment_eq_Icc (by linarith)

theorem segment_symm_Icc' {r : ℝ} (hr : 0 ≤ r) :
    segment ℝ r (-r) = Icc (-r) r := by
  rw [segment_symm]; exact segment_symm_Icc hr

/-- The four sides of the square of radius `r` occupy exactly its frame. -/
theorem cover_ringPieces {r : ℝ} (hr : 0 ≤ r) : cover (ringPieces r) = ringSet r := by
  ext x
  simp only [ringPieces, cover_cons, cover_nil, union_empty, mem_union, Piece.seg,
    mem_segment_horiz, mem_segment_vert, segment_symm_Icc hr, segment_symm_Icc' hr,
    mem_Icc, ringSet, mem_ofPred_eq, Plane.supNorm]
  -- On each side one coordinate is pinned to `±r` and the other is confined to `[-r, r]`;
  -- which of the two is pinned is the only difference between the four sides.
  have hleft : ∀ u v : ℝ, |u| = r → |v| ≤ r → max |u| |v| = r := by
    intro u v hu hv; rw [hu]; exact max_eq_left hv
  have hright : ∀ u v : ℝ, |u| ≤ r → |v| = r → max |u| |v| = r := by
    intro u v hu hv; rw [hv]; exact max_eq_right hu
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact hright _ _ (abs_le.2 ⟨h2, h3⟩) (by rw [h1, abs_of_nonneg hr])
    · exact hleft _ _ (by rw [h1, abs_neg, abs_of_nonneg hr]) (abs_le.2 ⟨h2, h3⟩)
    · exact hright _ _ (abs_le.2 ⟨h2, h3⟩) (by rw [h1, abs_neg, abs_of_nonneg hr])
    · exact hleft _ _ (by rw [h1, abs_of_nonneg hr]) (abs_le.2 ⟨h2, h3⟩)
  · intro h
    have h0 : |x 0| ≤ r := h ▸ le_max_left _ _
    have h1 : |x 1| ≤ r := h ▸ le_max_right _ _
    rcases max_choice |x 0| |x 1| with hm | hm
    · rcases abs_eq hr |>.1 (hm.symm.trans h) with he | he
      · exact Or.inr (Or.inr (Or.inr ⟨he, (abs_le.1 h1).1, (abs_le.1 h1).2⟩))
      · exact Or.inr (Or.inl ⟨he, (abs_le.1 h1).1, (abs_le.1 h1).2⟩)
    · rcases abs_eq hr |>.1 (hm.symm.trans h) with he | he
      · exact Or.inl ⟨he, (abs_le.1 h0).1, (abs_le.1 h0).2⟩
      · exact Or.inr (Or.inr (Or.inl ⟨he, (abs_le.1 h0).1, (abs_le.1 h0).2⟩))

theorem mk_ne_mk_of_fst {a b c d : ℝ} (h : a ≠ c) : Plane.mk a b ≠ Plane.mk c d := fun he => by
  rw [← Plane.mk_zero a b, he, Plane.mk_zero] at h; exact h rfl

theorem mk_ne_mk_of_snd {a b c d : ℝ} (h : b ≠ d) : Plane.mk a b ≠ Plane.mk c d := fun he => by
  rw [← Plane.mk_one a b, he, Plane.mk_one] at h; exact h rfl

/-- A ring of positive radius has nondegenerate sides. -/
theorem ringPieces_nondeg {r : ℝ} (hr : 0 < r) : ∀ P ∈ ringPieces r, P.Nondeg := by
  have hne : (r : ℝ) ≠ -r := by intro h; linarith
  intro P hP
  simp only [ringPieces, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact mk_ne_mk_of_fst hne
  · exact mk_ne_mk_of_snd hne
  · exact mk_ne_mk_of_fst hne.symm
  · exact mk_ne_mk_of_snd hne.symm

/-- Scaling a ring: `t • x` has sup norm `|t|` times that of `x`. -/
theorem mem_ringSet_smul {t r : ℝ} (ht : 0 ≤ t) {x : Plane} (hx : x ∈ ringSet r) :
    t • x ∈ ringSet (t * r) := by
  change Plane.supNorm (t • x) = t * r
  rw [Plane.supNorm_smul, abs_of_nonneg ht]
  exact congrArg (fun s => t * s) hx

theorem supNorm_smul_of_mem_modelCurve {t : ℝ} (ht : 0 ≤ t) {z : Plane} (hz : z ∈ modelCurve) :
    Plane.supNorm (t • z) = t := by
  rw [Plane.supNorm_smul, abs_of_nonneg ht, show Plane.supNorm z = 1 from hz, mul_one]

theorem inv_cast_lt_one {N : ℕ} (hN : 2 ≤ N) : ((N : ℝ)⁻¹) < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two hN)

theorem inv_cast_pos {N : ℕ} (hN : 2 ≤ N) : (0 : ℝ) < (N : ℝ)⁻¹ := by
  have : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le two_pos hN
  positivity

/-! ### Radial segments

Every point of a segment between two multiples of `z` is itself a multiple of `z`, with the
coefficient running through the corresponding real segment. This is the only fact about spokes
the whole module uses: along a spoke the coefficient — equivalently, by
`supNorm_smul_of_mem_modelCurve`, the sup norm — is a faithful coordinate. -/

theorem mem_smul_segment {a b : ℝ} {z x : Plane} :
    x ∈ segment ℝ (a • z) (b • z) ↔ ∃ t ∈ segment ℝ a b, x = t • z := by
  constructor
  · rintro ⟨p, q, hp, hq, hpq, rfl⟩
    refine ⟨p * a + q * b, ⟨p, q, hp, hq, hpq, rfl⟩, ?_⟩
    module
  · rintro ⟨t, ⟨p, q, hp, hq, hpq, rfl⟩, rfl⟩
    refine ⟨p, q, hp, hq, hpq, ?_⟩
    module

/-- The radial segment from `a • z` to `b • z`, as a set of multiples of `z`. -/
theorem smul_segment_eq_image {a b : ℝ} (hab : a ≤ b) (z : Plane) :
    segment ℝ (a • z) (b • z) = (fun t : ℝ => t • z) '' Icc a b := by
  ext x
  rw [mem_smul_segment, segment_eq_Icc hab]
  simp only [mem_image]
  exact ⟨fun ⟨t, ht, hx⟩ => ⟨t, ht, hx.symm⟩, fun ⟨t, ht, hx⟩ => ⟨t, ht, hx.symm⟩⟩

/-! ### Spokes -/

/-- The radial spoke at a boundary point `z`, running from `z` inwards to `N⁻¹ • z`. -/
noncomputable def spokePiece (N : ℕ) (z : Plane) : Piece := (z, ((N : ℝ)⁻¹) • z)

/-- A spoke is the set of multiples `t • z` with `N⁻¹ ≤ t ≤ 1`. -/
theorem spokePiece_seg {N : ℕ} (hN : 2 ≤ N) (z : Plane) :
    (spokePiece N z).seg = (fun t : ℝ => t • z) '' Icc ((N : ℝ)⁻¹) 1 := by
  have key : (spokePiece N z).seg = segment ℝ (((N : ℝ)⁻¹) • z) ((1 : ℝ) • z) := by
    rw [Piece.seg, spokePiece, one_smul, segment_symm]
  rw [key, smul_segment_eq_image (inv_cast_lt_one hN).le]

/-- A spoke meets the model curve exactly at its outer end. -/
theorem spokePiece_inter_modelCurve {N : ℕ} (hN : 2 ≤ N) {z : Plane} (hz : z ∈ modelCurve) :
    (spokePiece N z).seg ∩ modelCurve = {z} := by
  ext x
  simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hx, hxS⟩
    rw [spokePiece_seg hN] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    have h0 : (0 : ℝ) ≤ t := le_trans (inv_cast_pos hN).le ht.1
    have : t = 1 := by
      have hval := supNorm_smul_of_mem_modelCurve h0 hz
      rw [show Plane.supNorm (t • z) = 1 from hxS] at hval
      exact hval.symm
    simp only [this, one_smul]
  · rintro rfl
    exact ⟨left_mem_segment ℝ _ _, hz⟩

/-- A spoke lies inside the closed square. -/
theorem spokePiece_subset_closedSquare {N : ℕ} (hN : 2 ≤ N) {z : Plane} (hz : z ∈ modelCurve) :
    (spokePiece N z).seg ⊆ Plane.closedSquare 0 1 := by
  rw [spokePiece_seg hN]
  rintro _ ⟨t, ht, rfl⟩
  have h0 : (0 : ℝ) ≤ t := le_trans (inv_cast_pos hN).le ht.1
  exact mem_closedSquare_zero_one.2 (by rw [supNorm_smul_of_mem_modelCurve h0 hz]; exact ht.2)

theorem spokePiece_nondeg {N : ℕ} (hN : 2 ≤ N) {z : Plane} (hz : z ∈ modelCurve) :
    (spokePiece N z).Nondeg := by
  intro h
  have h2 : Plane.supNorm (((N : ℝ)⁻¹) • z) = (N : ℝ)⁻¹ :=
    supNorm_smul_of_mem_modelCurve (inv_cast_pos hN).le hz
  rw [show (((N : ℝ)⁻¹) • z) = z from h.symm, show Plane.supNorm z = 1 from hz] at h2
  have := inv_cast_lt_one hN
  linarith

/-! ### Two more facts about `subdivide`

Both are general and belong beside the others in `Schoenflies/Subdivide.lean`; they are here
because that module is on `main`.

`subdivide_covers_source` refines `subdivide_cover`: a point of a *named* source piece lies on
a piece of the subdivision *inside that source*. Without the "inside that source" clause one
cannot tell, of a point where two sources cross, which of them the piece through it came from
— and the whole description of the mesh's edges is by their source.

`subdivide_end_of_mem` is the converse of `subdivide_avoids`: a cut point that lies on a source
piece is not merely absent from every interior, it is an **endpoint** of a piece inside that
source. That is what makes a prescribed point a vertex of the overlay graph. -/

theorem cover_map {α : Type*} (f : α → Piece) (l : List α) :
    cover (l.map f) = ⋃ a ∈ l, (f a).seg := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, cover_cons, ih]; simp

theorem cover_flatMap' {α : Type*} (f : α → List Piece) (l : List α) :
    cover (l.flatMap f) = ⋃ a ∈ l, cover (f a) := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, cover_append, ih]; simp

theorem mem_cover_iff {x : Plane} {l : List Piece} : x ∈ cover l ↔ ∃ P ∈ l, x ∈ P.seg := by
  simp only [cover, mem_iUnion, exists_prop]

/-- Cutting a piece at a point of it makes that point an endpoint of one of the halves. -/
theorem splitAt_end_of_mem (p : Plane) (P : Piece) (hmem : p ∈ P.seg) :
    ∃ R ∈ splitAt p P, R.seg ⊆ P.seg ∧ (p = R.1 ∨ p = R.2) := by
  classical
  by_cases hp : p ∈ P.interior
  · refine ⟨(P.1, p), by rw [splitAt, ite_eq_left hp]; simp, ?_, Or.inr rfl⟩
    exact (convex_segment P.1 P.2).segment_subset (left_mem_segment ℝ _ _) hmem
  · refine ⟨P, by rw [splitAt, ite_eq_right hp]; simp, subset_rfl, ?_⟩
    by_contra hcon
    push Not at hcon
    exact hp (mem_openSegment_of_ne_left_right (Ne.symm hcon.1) (Ne.symm hcon.2) hmem)

/-- Cutting anywhere keeps an endpoint an endpoint. -/
theorem splitAt_preserves_end (q : Plane) {p : Plane} {P : Piece} (h : p = P.1 ∨ p = P.2) :
    ∃ R ∈ splitAt q P, R.seg ⊆ P.seg ∧ (p = R.1 ∨ p = R.2) := by
  classical
  by_cases hq : q ∈ P.interior
  · have hqseg : q ∈ P.seg := openSegment_subset_segment ℝ _ _ hq
    rcases h with rfl | rfl
    · refine ⟨(P.1, q), by rw [splitAt, ite_eq_left hq]; simp, ?_, Or.inl rfl⟩
      exact (convex_segment P.1 P.2).segment_subset (left_mem_segment ℝ _ _) hqseg
    · refine ⟨(q, P.2), by rw [splitAt, ite_eq_left hq]; simp, ?_, Or.inr rfl⟩
      exact (convex_segment P.1 P.2).segment_subset hqseg (right_mem_segment ℝ _ _)
  · exact ⟨P, by rw [splitAt, ite_eq_right hq]; simp, subset_rfl, h⟩

theorem splitAllAt_preserves_end (q : Plane) {p : Plane} {P : Piece} {pieces : List Piece}
    (h : ∃ R ∈ pieces, R.seg ⊆ P.seg ∧ (p = R.1 ∨ p = R.2)) :
    ∃ R ∈ splitAllAt q pieces, R.seg ⊆ P.seg ∧ (p = R.1 ∨ p = R.2) := by
  obtain ⟨R, hR, hsub, hend⟩ := h
  obtain ⟨R', hR', hsub', hend'⟩ := splitAt_preserves_end q hend
  exact ⟨R', List.mem_flatMap.2 ⟨R, hR, hR'⟩, hsub'.trans hsub, hend'⟩

theorem subdivide_preserves_end (points : List Plane) {pieces : List Piece} {p : Plane}
    {P : Piece} (h : ∃ R ∈ pieces, R.seg ⊆ P.seg ∧ (p = R.1 ∨ p = R.2)) :
    ∃ R ∈ subdivide pieces points, R.seg ⊆ P.seg ∧ (p = R.1 ∨ p = R.2) := by
  induction points generalizing pieces with
  | nil => exact h
  | cons q qs ih => exact ih (splitAllAt_preserves_end q h)

/-- Every point of a source piece lies on a piece of the subdivision contained in that
source. -/
theorem subdivide_covers_source (points : List Plane) : ∀ (pieces : List Piece) (P : Piece),
    P ∈ pieces → ∀ x ∈ P.seg,
      ∃ Q ∈ subdivide pieces points, x ∈ Q.seg ∧ Q.seg ⊆ P.seg := by
  induction points with
  | nil => exact fun _ P hP x hx => ⟨P, hP, hx, subset_rfl⟩
  | cons q qs ih =>
    intro pieces P hP x hx
    obtain ⟨P', hP', hxP'⟩ :=
      mem_cover_iff.1 (show x ∈ cover (splitAt q P) by rw [splitAt_cover]; exact hx)
    obtain ⟨Q, hQ, hxQ, hsub⟩ :=
      ih (splitAllAt q pieces) P' (List.mem_flatMap.2 ⟨P, hP, hP'⟩) x hxP'
    exact ⟨Q, hQ, hxQ, hsub.trans (splitAt_subset q P P' hP').1⟩

/-- **A cut point on a source piece is an endpoint of a piece of the subdivision inside it.** -/
theorem subdivide_end_of_mem (points : List Plane) : ∀ (pieces : List Piece) (p : Plane),
    p ∈ points → ∀ P ∈ pieces, p ∈ P.seg →
      ∃ Q ∈ subdivide pieces points, Q.seg ⊆ P.seg ∧ (p = Q.1 ∨ p = Q.2) := by
  induction points with
  | nil => intro _ p hp; simp at hp
  | cons q qs ih =>
    intro pieces p hp P hP hmem
    rcases List.mem_cons.1 hp with rfl | hp'
    · -- the cut happens at this step, and later cuts keep the new endpoint an endpoint
      obtain ⟨R, hR, hsub, hend⟩ := splitAt_end_of_mem p P hmem
      exact subdivide_preserves_end qs ⟨R, List.mem_flatMap.2 ⟨P, hP, hR⟩, hsub, hend⟩
    · obtain ⟨P', hP', hpP'⟩ :=
        mem_cover_iff.1 (show p ∈ cover (splitAt q P) by rw [splitAt_cover]; exact hmem)
      obtain ⟨Q, hQ, hsub, hend⟩ :=
        ih (splitAllAt q pieces) p hp' P' (List.mem_flatMap.2 ⟨P, hP, hP'⟩) hpP'
      exact ⟨Q, hQ, hsub.trans (splitAt_subset q P P' hP').1, hend⟩

/-! ### Enlarging the list of cut points

Both cut-point conditions ask only that certain points *be* in the list, so both survive
adding more. That is what lets the mesh prescribe extra vertices — the anchors — on top of the
cut points the overlay itself needs. -/

theorem EndsAreCut.mono {pieces : List Piece} {points points' : List Plane}
    (h : EndsAreCut pieces points) (hsub : points ⊆ points') : EndsAreCut pieces points' :=
  fun P hP z hz => hsub (h P hP z hz)

theorem MeetsAreCut.mono {pieces : List Piece} {points points' : List Plane}
    (h : MeetsAreCut pieces points) (hsub : points ⊆ points') : MeetsAreCut pieces points' := by
  intro P hP Q hQ hPQ hne
  obtain ⟨u, v, huv, hu, hv⟩ := h P hP Q hQ hPQ hne
  exact ⟨u, v, huv, hsub hu, hsub hv⟩

/-! ### The mesh, as a list of segments

`N` concentric ring frames of radii `1/N, 2/N, …, 1`, and one full-length radial spoke at each
fresh boundary point. There is no rectangular grid: the innermost region is the square of
radius `1/N`, which is a single cell of diameter `2√2/N`, so filling it is unnecessary once `N`
is large. That is the one deviation from the blueprint's construction, and it removes the whole
"choose horizontal and vertical coordinates" step. -/

/-- The radii of the `N` concentric rings, `1/N, 2/N, …, 1`. -/
noncomputable def meshRadii (N : ℕ) : List ℝ :=
  (List.range N).map fun j : ℕ => ((j : ℝ) + 1) / (N : ℝ)

theorem mem_meshRadii {N : ℕ} {r : ℝ} :
    r ∈ meshRadii N ↔ ∃ j < N, r = ((j : ℝ) + 1) / N := by
  rw [meshRadii]
  constructor
  · intro hr
    obtain ⟨j, hj, hval⟩ := List.mem_map.1 hr
    exact ⟨j, List.mem_range.1 hj, hval.symm⟩
  · rintro ⟨j, hj, rfl⟩
    exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩

theorem meshRadii_pos {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr : r ∈ meshRadii N) : 0 < r := by
  obtain ⟨j, _, rfl⟩ := mem_meshRadii.1 hr
  have : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le two_pos hN
  positivity

theorem meshRadii_le_one {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr : r ∈ meshRadii N) : r ≤ 1 := by
  obtain ⟨j, hj, rfl⟩ := mem_meshRadii.1 hr
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le two_pos hN
  rw [div_le_one hN0]
  have : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
  linarith

theorem one_mem_meshRadii {N : ℕ} (hN : 2 ≤ N) : (1 : ℝ) ∈ meshRadii N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le two_pos hN
  refine mem_meshRadii.2 ⟨N - 1, Nat.sub_lt (by omega) one_pos, ?_⟩
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    have h1 : (1 : ℕ) ≤ N := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
  rw [hcast]
  field_simp
  ring

theorem inv_mem_meshRadii {N : ℕ} (hN : 2 ≤ N) : ((N : ℝ)⁻¹) ∈ meshRadii N := by
  refine mem_meshRadii.2 ⟨0, by omega, ?_⟩
  norm_num

/-- The mesh: the four sides of each ring, and one radial spoke at each fresh point. -/
noncomputable def meshSegments (N : ℕ) (fresh : List Plane) : List Piece :=
  (meshRadii N).flatMap ringPieces ++ fresh.map (spokePiece N)

theorem mem_meshSegments {N : ℕ} {fresh : List Plane} {P : Piece} :
    P ∈ meshSegments N fresh ↔
      (∃ r ∈ meshRadii N, P ∈ ringPieces r) ∨ ∃ z ∈ fresh, P = spokePiece N z := by
  simp only [meshSegments, List.mem_append, List.mem_flatMap, List.mem_map]
  exact or_congr Iff.rfl ⟨fun ⟨z, hz, h⟩ => ⟨z, hz, h.symm⟩, fun ⟨z, hz, h⟩ => ⟨z, hz, h.symm⟩⟩

theorem cover_meshSegments {N : ℕ} (hN : 2 ≤ N) (fresh : List Plane) :
    cover (meshSegments N fresh) =
      (⋃ r ∈ meshRadii N, ringSet r) ∪ ⋃ z ∈ fresh, (spokePiece N z).seg := by
  rw [meshSegments, cover_append, cover_flatMap', cover_map]
  congr 1
  exact iUnion₂_congr fun r hr => cover_ringPieces (meshRadii_pos hN hr).le

theorem meshSegments_nondeg {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) : ∀ P ∈ meshSegments N fresh, P.Nondeg := by
  intro P hP
  rcases mem_meshSegments.1 hP with ⟨r, hr, hPr⟩ | ⟨z, hz, rfl⟩
  · exact ringPieces_nondeg (meshRadii_pos hN hr) P hPr
  · exact spokePiece_nondeg hN (hfresh z hz)

/-- A side of a ring lies on that ring. -/
theorem ringPieces_seg_subset {r : ℝ} (hr : 0 ≤ r) {P : Piece} (hP : P ∈ ringPieces r) :
    P.seg ⊆ ringSet r := by
  rw [← cover_ringPieces hr]
  exact fun x hx => mem_cover_iff.2 ⟨P, hP, hx⟩

/-- Every mesh segment lies inside the closed square. -/
theorem meshSegments_subset_closedSquare {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) {P : Piece} (hP : P ∈ meshSegments N fresh) :
    P.seg ⊆ Plane.closedSquare 0 1 := by
  rcases mem_meshSegments.1 hP with ⟨r, hr, hPr⟩ | ⟨z, hz, rfl⟩
  · refine (ringPieces_seg_subset (meshRadii_pos hN hr).le hPr).trans ?_
    exact fun x hx => mem_closedSquare_zero_one.2 (le_of_eq_of_le hx (meshRadii_le_one hN hr))
  · exact spokePiece_subset_closedSquare hN (hfresh z hz)

/-! ### The mesh as a plane graph

The cut points are the ones `exists_cut_points` supplies for the mesh segments, *together with*
the prescribed anchors. Enlarging the list is harmless — `EndsAreCut.mono` and
`MeetsAreCut.mono` — and it is what makes each anchor a vertex. -/

open scoped Classical in
/-- Cut points for the mesh segments, as produced by `exists_cut_points`. -/
noncomputable def meshCutPoints (N : ℕ) (fresh : List Plane) : List Plane :=
  (exists_cut_points (meshSegments N fresh)).choose

theorem meshCutPoints_spec (N : ℕ) (fresh : List Plane) :
    EndsAreCut (meshSegments N fresh) (meshCutPoints N fresh) ∧
      MeetsAreCut (meshSegments N fresh) (meshCutPoints N fresh) :=
  (exists_cut_points (meshSegments N fresh)).choose_spec

/-- The cut points of the mesh: what the overlay needs, plus the prescribed anchors. -/
noncomputable def meshPoints (N : ℕ) (fresh anchors : List Plane) : List Plane :=
  anchors ++ meshCutPoints N fresh

theorem meshPoints_endsAreCut (N : ℕ) (fresh anchors : List Plane) :
    EndsAreCut (meshSegments N fresh) (meshPoints N fresh anchors) :=
  (meshCutPoints_spec N fresh).1.mono (List.subset_append_right _ _)

theorem meshPoints_meetsAreCut (N : ℕ) (fresh anchors : List Plane) :
    MeetsAreCut (meshSegments N fresh) (meshPoints N fresh anchors) :=
  (meshCutPoints_spec N fresh).2.mono (List.subset_append_right _ _)

theorem anchors_subset_meshPoints (N : ℕ) (fresh anchors : List Plane) :
    anchors ⊆ meshPoints N fresh anchors := List.subset_append_left _ _

/-- **The mesh graph.** -/
noncomputable def meshGraph (N : ℕ) (fresh anchors : List Plane) : Graph Plane Piece :=
  overlayGraph (meshSegments N fresh) (meshPoints N fresh anchors)

instance meshGraph_finite (N : ℕ) (fresh anchors : List Plane) :
    Graph.Finite (meshGraph N fresh anchors) :=
  overlayGraph_finite _ _

theorem meshGraph_isDrawing {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (anchors : List Plane) :
    Graph.IsDrawing (meshGraph N fresh anchors) segmentDrawing :=
  overlayGraph_isDrawing _ _ (meshSegments_nondeg hN hfresh)
    (meshPoints_endsAreCut N fresh anchors) (meshPoints_meetsAreCut N fresh anchors)

theorem meshGraph_pointSet (N : ℕ) (fresh anchors : List Plane) :
    Graph.pointSet (meshGraph N fresh anchors) segmentDrawing = cover (meshSegments N fresh) :=
  overlayGraph_pointSet _ _

/-- An edge of the mesh graph is a subsegment of a mesh segment. -/
theorem meshGraph_edge_source {N : ℕ} {fresh anchors : List Plane} {P : Piece}
    (hP : P ∈ E(meshGraph N fresh anchors)) :
    ∃ R ∈ meshSegments N fresh, P.seg ⊆ R.seg := by
  obtain ⟨Q, hQ, rfl⟩ := mem_overlayPieces.1 hP
  obtain ⟨R, hR, hsub, -⟩ := subdivide_subset _ _ Q hQ
  exact ⟨R, hR, by rwa [orientPiece_seg]⟩

theorem meshGraph_edge_nondeg {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) {anchors : List Plane} {P : Piece}
    (hP : P ∈ E(meshGraph N fresh anchors)) : P.Nondeg :=
  overlayPieces_nondeg _ (meshSegments_nondeg hN hfresh) P hP

theorem meshGraph_mem_vertexSet {N : ℕ} {fresh anchors : List Plane} {v : Plane} :
    v ∈ V(meshGraph N fresh anchors) ↔
      ∃ P ∈ E(meshGraph N fresh anchors), v = P.1 ∨ v = P.2 := Iff.rfl

/-- A side of the outer ring is a mesh segment. -/
theorem outer_ringPieces_mem {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane} {R : Piece}
    (hR : R ∈ ringPieces 1) : R ∈ meshSegments N fresh :=
  mem_meshSegments.2 (Or.inl ⟨1, one_mem_meshRadii hN, hR⟩)

theorem spokePiece_mem_meshSegments {N : ℕ} {fresh : List Plane} {z : Plane} (hz : z ∈ fresh) :
    spokePiece N z ∈ meshSegments N fresh := mem_meshSegments.2 (Or.inr ⟨z, hz, rfl⟩)

/-- A fresh point is a cut point: it is an endpoint of its own spoke. -/
theorem fresh_mem_meshPoints {N : ℕ} {fresh : List Plane} (anchors : List Plane) {z : Plane}
    (hz : z ∈ fresh) : z ∈ meshPoints N fresh anchors :=
  meshPoints_endsAreCut N fresh anchors _ (spokePiece_mem_meshSegments hz) z (Or.inl rfl)

/-! ### Clause 2: the anchors are vertices on `S` -/

/-- **Every prescribed anchor on `S` is a vertex of the mesh.** This is what the list of
anchors is for: `subdivide_end_of_mem` turns "is a cut point on a segment" into "is an
endpoint of a piece", and an endpoint of a piece is a vertex of the overlay graph. -/
theorem anchor_mem_vertexSet {N : ℕ} (hN : 2 ≤ N) {fresh anchors : List Plane} {p : Plane}
    (hp : p ∈ anchors) (hpS : p ∈ modelCurve) : p ∈ V(meshGraph N fresh anchors) := by
  obtain ⟨R, hR, hpR⟩ :=
    mem_cover_iff.1 (show p ∈ cover (ringPieces 1) by rw [cover_ringPieces zero_le_one]; exact hpS)
  obtain ⟨Q, hQ, -, hend⟩ := subdivide_end_of_mem (meshPoints N fresh anchors)
    (meshSegments N fresh) p (anchors_subset_meshPoints N fresh anchors hp) R
    (outer_ringPieces_mem hN hR) hpR
  exact ⟨orientPiece Q, mem_overlayPieces.2 ⟨Q, hQ, rfl⟩, (orientPiece_ends Q p).2 hend⟩

/-! ### Clause 3: the outer edges occupy exactly `S`

The blueprint asks for `S` to be the union of the edge arcs of a *cycle*. What is proved here
is the point-set half: the edges whose arcs lie on `S` occupy exactly `S`. See the module
docstring. -/

/-- The edges of the mesh that lie on the model curve. -/
def outerEdges (N : ℕ) (fresh anchors : List Plane) : Set Piece :=
  {P | P ∈ E(meshGraph N fresh anchors) ∧ P.seg ⊆ modelCurve}

/-- **The outer edges occupy exactly the model curve.** -/
theorem cover_outerEdges {N : ℕ} (hN : 2 ≤ N) (fresh anchors : List Plane) :
    ⋃ P ∈ outerEdges N fresh anchors, P.seg = modelCurve := by
  refine subset_antisymm (iUnion₂_subset fun P hP => hP.2) fun x hx => ?_
  obtain ⟨R, hR, hxR⟩ :=
    mem_cover_iff.1 (show x ∈ cover (ringPieces 1) by rw [cover_ringPieces zero_le_one]; exact hx)
  obtain ⟨Q, hQ, hxQ, hsub⟩ := subdivide_covers_source (meshPoints N fresh anchors)
    (meshSegments N fresh) R (outer_ringPieces_mem hN hR) x hxR
  refine mem_iUnion₂.2 ⟨orientPiece Q, ⟨mem_overlayPieces.2 ⟨Q, hQ, rfl⟩, ?_⟩, ?_⟩
  · rw [orientPiece_seg]
    exact hsub.trans (ringPieces_seg_subset zero_le_one hR)
  · rwa [orientPiece_seg]

/-! ### Clause 4: the edges that reach `S` from inside

An edge of the mesh that meets `S` without lying on it is a subsegment of a spoke, and it
touches `S` at that spoke's fresh point only. -/

theorem ringSet_disjoint_modelCurve {r : ℝ} (hr : r ≠ 1) : ringSet r ∩ modelCurve = ∅ := by
  ext x
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hxr hx1
  exact hr (hxr.symm.trans hx1)

theorem smul_left_inj {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) {z : Plane} (hz : z ∈ modelCurve)
    (h : t • z = s • z) : t = s := by
  rw [← supNorm_smul_of_mem_modelCurve ht hz, ← supNorm_smul_of_mem_modelCurve hs hz, h]

/-- **An edge that meets `S` but does not lie on it is a piece of a spoke**, and it meets `S`
exactly at that spoke's fresh point, which is one of its endpoints. -/
theorem meshGraph_inner_edge_at_fresh {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) {anchors : List Plane} {P : Piece}
    (hP : P ∈ E(meshGraph N fresh anchors)) (hmeet : (P.seg ∩ modelCurve).Nonempty)
    (hnot : ¬ P.seg ⊆ modelCurve) :
    ∃ z ∈ fresh, P.seg ∩ modelCurve = {z} ∧ (z = P.1 ∨ z = P.2) ∧
      P.seg ⊆ (spokePiece N z).seg := by
  obtain ⟨R, hR, hsub⟩ := meshGraph_edge_source hP
  rcases mem_meshSegments.1 hR with ⟨r, hr, hRr⟩ | ⟨z, hz, rfl⟩
  · exfalso
    have hseg : P.seg ⊆ ringSet r :=
      hsub.trans (ringPieces_seg_subset (meshRadii_pos hN hr).le hRr)
    by_cases h1 : r = 1
    · exact hnot (by rw [← ringSet_one, ← h1]; exact hseg)
    · obtain ⟨x, hxP, hxS⟩ := hmeet
      have hmem : x ∈ ringSet r ∩ modelCurve := ⟨hseg hxP, hxS⟩
      rw [ringSet_disjoint_modelCurve h1] at hmem
      exact hmem
  · have hle : P.seg ∩ modelCurve ⊆ {z} := by
      rw [← spokePiece_inter_modelCurve hN (hfresh z hz)]
      exact inter_subset_inter_left _ hsub
    obtain ⟨x, hxP, hxS⟩ := hmeet
    have hxz : x = z := hle ⟨hxP, hxS⟩
    subst hxz
    refine ⟨x, hz, subset_antisymm hle (singleton_subset_iff.2 ⟨hxP, hxS⟩), ?_, hsub⟩
    -- `x` is a cut point, so it cannot be interior to an edge
    by_contra hcon
    push Not at hcon
    exact overlayPieces_avoids (meshSegments_nondeg hN hfresh) x
      (fresh_mem_meshPoints anchors hz) P hP
      (mem_openSegment_of_ne_left_right (Ne.symm hcon.1) (Ne.symm hcon.2) hxP)

theorem mem_smul_openSegment {a b : ℝ} {z x : Plane} :
    x ∈ openSegment ℝ (a • z) (b • z) ↔ ∃ t ∈ openSegment ℝ a b, x = t • z := by
  constructor
  · rintro ⟨p, q, hp, hq, hpq, rfl⟩
    refine ⟨p * a + q * b, ⟨p, q, hp, hq, hpq, rfl⟩, ?_⟩
    module
  · rintro ⟨t, ⟨p, q, hp, hq, hpq, rfl⟩, rfl⟩
    refine ⟨p, q, hp, hq, hpq, ?_⟩
    module

theorem smul_openSegment_eq_image {a b : ℝ} (hab : a < b) (z : Plane) :
    openSegment ℝ (a • z) (b • z) = (fun t : ℝ => t • z) '' Ioo a b := by
  ext x
  rw [mem_smul_openSegment, openSegment_eq_Ioo hab]
  simp only [mem_image]
  exact ⟨fun ⟨t, ht, hx⟩ => ⟨t, ht, hx.symm⟩, fun ⟨t, ht, hx⟩ => ⟨t, ht, hx.symm⟩⟩

/-- A nondegenerate subsegment of a spoke having the spoke's outer end `z` as an endpoint runs
from `z` inwards: its interior is `{t • z : t₀ < t < 1}` for some `t₀ < 1`. This is the whole
of "only one edge leaves `S` at a fresh point" — two such edges would overlap near `z`. -/
theorem spoke_subpiece_interior {N : ℕ} (hN : 2 ≤ N) {z : Plane}
    {P : Piece} (hnd : P.Nondeg) (hsub : P.seg ⊆ (spokePiece N z).seg)
    (hend : z = P.1 ∨ z = P.2) :
    ∃ t₀ : ℝ, t₀ < 1 ∧ P.interior = (fun t : ℝ => t • z) '' Ioo t₀ 1 := by
  have key : ∀ q : Plane, q ∈ (spokePiece N z).seg → q ≠ z →
      ∃ t₀ : ℝ, t₀ < 1 ∧ openSegment ℝ z q = (fun t : ℝ => t • z) '' Ioo t₀ 1 := by
    intro q hq hne
    rw [spokePiece_seg hN] at hq
    obtain ⟨t₀, ht₀, rfl⟩ := hq
    have hlt : t₀ < 1 := lt_of_le_of_ne ht₀.2 fun h => hne (by simp [h])
    refine ⟨t₀, hlt, ?_⟩
    have hz1 : openSegment ℝ z (t₀ • z) = openSegment ℝ (t₀ • z) ((1 : ℝ) • z) := by
      rw [one_smul, openSegment_symm]
    rw [hz1, smul_openSegment_eq_image hlt]
  rcases hend with h | h
  · obtain ⟨t₀, hlt, heq⟩ :=
      key P.2 (hsub (right_mem_segment ℝ _ _)) (by rw [h]; exact Ne.symm hnd)
    exact ⟨t₀, hlt, by change openSegment ℝ P.1 P.2 = _; rw [← h, heq]⟩
  · obtain ⟨t₀, hlt, heq⟩ := key P.1 (hsub (left_mem_segment ℝ _ _)) (by rw [h]; exact hnd)
    exact ⟨t₀, hlt, by change openSegment ℝ P.1 P.2 = _; rw [openSegment_symm, ← h, heq]⟩

/-- **Existence** for clause 4: a fresh point does carry an edge leaving `S`. -/
theorem exists_inner_edge_at_fresh {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ w ∈ fresh, w ∈ modelCurve) (anchors : List Plane) {z : Plane} (hz : z ∈ fresh) :
    ∃ P ∈ E(meshGraph N fresh anchors),
      (z = P.1 ∨ z = P.2) ∧ ¬ P.seg ⊆ modelCurve ∧ P.seg ⊆ (spokePiece N z).seg := by
  obtain ⟨Q, hQ, hsub, hend⟩ := subdivide_end_of_mem (meshPoints N fresh anchors)
    (meshSegments N fresh) z (fresh_mem_meshPoints anchors hz) (spokePiece N z)
    (spokePiece_mem_meshSegments hz) (left_mem_segment ℝ _ _)
  have hnd : Q.Nondeg :=
    subdivide_ne (meshPoints N fresh anchors) (meshSegments_nondeg hN hfresh) Q hQ
  refine ⟨orientPiece Q, mem_overlayPieces.2 ⟨Q, hQ, rfl⟩, (orientPiece_ends Q z).2 hend, ?_, ?_⟩
  · rw [orientPiece_seg]
    intro hcon
    -- an edge inside `S` and inside the spoke would be inside `{z}`, hence degenerate
    have hsing : Q.seg ⊆ {z} := by
      rw [← spokePiece_inter_modelCurve hN (hfresh z hz)]
      exact subset_inter hsub hcon
    exact hnd ((hsing (left_mem_segment ℝ _ _)).trans (hsing (right_mem_segment ℝ _ _)).symm)
  · rw [orientPiece_seg]; exact hsub

/-- **Uniqueness** for clause 4: exactly one edge leaves `S` at a fresh point. -/
theorem inner_edge_at_fresh_unique {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) {anchors : List Plane} {z : Plane} (hz : z ∈ fresh)
    {P Q : Piece} (hP : P ∈ E(meshGraph N fresh anchors)) (hendP : z = P.1 ∨ z = P.2)
    (hnotP : ¬ P.seg ⊆ modelCurve) (hQ : Q ∈ E(meshGraph N fresh anchors))
    (hendQ : z = Q.1 ∨ z = Q.2) (hnotQ : ¬ Q.seg ⊆ modelCurve) : P = Q := by
  have hzS : z ∈ modelCurve := hfresh z hz
  -- each of the two edges lies on the spoke at `z`
  have spoke_of : ∀ R : Piece, R ∈ E(meshGraph N fresh anchors) → (z = R.1 ∨ z = R.2) →
      ¬ R.seg ⊆ modelCurve → R.seg ⊆ (spokePiece N z).seg := by
    intro R hR hendR hnotR
    have hzR : z ∈ R.seg := by
      rcases hendR with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
    obtain ⟨w, hw, hmeetw, -, hsubw⟩ :=
      meshGraph_inner_edge_at_fresh hN hfresh hR ⟨z, hzR, hzS⟩ hnotR
    have hzw : z = w := by
      have : z ∈ ({w} : Set Plane) := hmeetw ▸ (show z ∈ R.seg ∩ modelCurve from ⟨hzR, hzS⟩)
      exact this
    rwa [← hzw] at hsubw
  obtain ⟨tP, hltP, hintP⟩ := spoke_subpiece_interior hN
    (meshGraph_edge_nondeg hN hfresh hP) (spoke_of P hP hendP hnotP) hendP
  obtain ⟨tQ, hltQ, hintQ⟩ := spoke_subpiece_interior hN
    (meshGraph_edge_nondeg hN hfresh hQ) (spoke_of Q hQ hendQ hnotQ) hendQ
  by_contra hne
  -- both interiors contain every multiple `s • z` with `max tP tQ < s < 1`
  set s : ℝ := (max tP tQ + 1) / 2 with hs
  have hs1 : s < 1 := by
    rw [hs]
    rcases max_cases tP tQ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  have hsP : tP < s := by
    rw [hs]; have : tP ≤ max tP tQ := le_max_left _ _
    have : max tP tQ < 1 := max_lt hltP hltQ
    linarith [le_max_left tP tQ]
  have hsQ : tQ < s := by
    rw [hs]; have : max tP tQ < 1 := max_lt hltP hltQ
    linarith [le_max_right tP tQ]
  refine overlayPieces_disjoint_interiors (meshSegments_nondeg hN hfresh)
    (meshPoints_endsAreCut N fresh anchors) (meshPoints_meetsAreCut N fresh anchors) hP hQ hne
    (x := s • z) ?_ ?_
  · rw [hintP]; exact ⟨s, ⟨hsP, hs1⟩, rfl⟩
  · rw [hintQ]; exact ⟨s, ⟨hsQ, hs1⟩, rfl⟩

/-- **Clause 4.** Exactly one edge of the mesh leaves `S` at each fresh point. -/
theorem unique_inner_edge_at_fresh {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (anchors : List Plane) {z : Plane} (hz : z ∈ fresh) :
    ∃! P : Piece, P ∈ E(meshGraph N fresh anchors) ∧ (z = P.1 ∨ z = P.2) ∧
      ¬ P.seg ⊆ modelCurve := by
  obtain ⟨P, hP, hend, hnot, -⟩ := exists_inner_edge_at_fresh hN hfresh anchors hz
  exact ⟨P, ⟨hP, hend, hnot⟩, fun Q hQ =>
    inner_edge_at_fresh_unique hN hfresh hz hQ.1 hQ.2.1 hQ.2.2 hP hend hnot⟩

/-! ### Clause 1: every bounded face is small

The estimate is the blueprint's, in radial coordinates. A connected set missing the mesh
misses every ring, so its sup norm — continuous, hence with a preconnected image in `ℝ` —
stays inside one open interval `(k/N, (k+1)/N)` between consecutive ring radii. Inside the
innermost square that is already the whole bound; outside it the radial projection
`x ↦ ‖x‖∞⁻¹ • x` maps the set into `S`, connectedly, and away from every fresh point, because
a point projecting to a fresh point lies on that point's spoke. The blueprint's

  `‖x - y‖ ≤ ‖tz - tw‖ + ‖tw - sw‖ < δ/4 + δ/4 + δ/4`

is then `t‖z - w‖ + |t - s|‖w‖`, with `‖z - w‖` controlled by `FreshDense` and `|t - s|` by
one ring thickness. -/

theorem continuous_supNorm : Continuous Plane.supNorm :=
  (continuous_abs.comp (Plane.continuous_coord 0)).max
    (continuous_abs.comp (Plane.continuous_coord 1))

theorem supNorm_sub_le (x y : Plane) :
    Plane.supNorm (x - y) ≤ Plane.supNorm x + Plane.supNorm y := by
  have h := Plane.supDist_triangle x 0 y
  rw [Plane.supDist_zero, Plane.supDist_comm 0 y, Plane.supDist_zero] at h
  exact h

theorem dist_le_sqrt_two_mul_supNorm (x y : Plane) :
    dist x y ≤ Real.sqrt 2 * Plane.supNorm (x - y) := by
  rw [dist_eq_norm]; exact Plane.norm_le_sqrt_two_mul_supNorm _

/-- The fresh points are `δ`-dense on `S`: every connected piece of `S` that avoids all of them
has diameter at most `δ/2`.

This is the hypothesis the blueprint discharges by "parametrize `S` by a circle, use uniform
continuity to cut it into arcs of diameter `< δ/8`, and pick one fresh point in the relative
interior of each". Stated as a property of a *set* rather than of a cyclic order, it needs no
ordering of the fresh points along `S` — which is what makes the whole mesh order-free. -/
def FreshDense (fresh : List Plane) (δ : ℝ) : Prop :=
  ∀ A : Set Plane, A ⊆ modelCurve \ {x | x ∈ fresh} → IsPreconnected A →
    ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ δ / 2

theorem ringSet_subset_cover {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane} {r : ℝ}
    (hr : r ∈ meshRadii N) : ringSet r ⊆ cover (meshSegments N fresh) := by
  rw [cover_meshSegments hN]
  exact fun x hx => mem_union_left _ (mem_iUnion₂.2 ⟨r, hr, hx⟩)

theorem spokePiece_seg_subset_cover {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane} {z : Plane}
    (hz : z ∈ fresh) : (spokePiece N z).seg ⊆ cover (meshSegments N fresh) := by
  rw [cover_meshSegments hN]
  exact fun x hx => mem_union_right _ (mem_iUnion₂.2 ⟨z, hz, hx⟩)

/-- **The radial estimate.** A connected set missing the mesh stays inside the open square and
has diameter at most `δ/2 + √2/N`. -/
theorem radial_diam_bound {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane} {δ : ℝ}
    (hNδ : 2 * Real.sqrt 2 ≤ δ * N) (hdense : FreshDense fresh δ)
    {F : Set Plane} (hconn : IsPreconnected F)
    (hdisj : ∀ x ∈ F, x ∉ cover (meshSegments N fresh))
    {base : Plane} (hb : base ∈ F) (hbase : Plane.supNorm base < 1) :
    (∀ x ∈ F, Plane.supNorm x < 1) ∧
      ∀ x ∈ F, ∀ y ∈ F, dist x y ≤ δ / 2 + Real.sqrt 2 / N := by
  have hNR0 : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le two_pos hN
  have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  -- no point of `F` sits on a ring
  have hring : ∀ r ∈ meshRadii N, ∀ x ∈ F, Plane.supNorm x ≠ r := fun r hr x hx he =>
    hdisj x hx (ringSet_subset_cover hN hr he)
  have himg : IsPreconnected (Plane.supNorm '' F) :=
    hconn.image _ continuous_supNorm.continuousOn
  -- the ring index of the base point
  set c : ℝ := Plane.supNorm base with hc
  have hc0 : 0 ≤ c := Plane.supNorm_nonneg _
  have hcN : 0 ≤ c * (N : ℝ) := mul_nonneg hc0 hNR0.le
  set k : ℕ := ⌊c * (N : ℝ)⌋₊ with hk
  have hkle : (k : ℝ) ≤ c * N := Nat.floor_le hcN
  have hklt : c * (N : ℝ) < k + 1 := Nat.lt_floor_add_one _
  have hkN : k < N := by
    rw [hk, Nat.floor_lt hcN]
    calc c * (N : ℝ) < 1 * N := by exact mul_lt_mul_of_pos_right hbase hNR0
      _ = N := one_mul _
  set a : ℝ := (k : ℝ) / N with ha
  set b : ℝ := ((k : ℝ) + 1) / N with hbdef
  have hac : a ≤ c := by rw [ha, div_le_iff₀ hNR0]; exact hkle
  have hcb : c < b := by rw [hbdef, lt_div_iff₀ hNR0]; exact hklt
  have hbmem : b ∈ meshRadii N := mem_meshRadii.2 ⟨k, hkN, rfl⟩
  have hb1 : b ≤ 1 := meshRadii_le_one hN hbmem
  have hba : b - a = 1 / (N : ℝ) := by rw [ha, hbdef, div_sub_div_same]; ring_nf
  -- the sup norm on `F` stays inside `[a, b)`
  have hup : ∀ x ∈ F, Plane.supNorm x < b := by
    intro x hx
    by_contra hcon
    push Not at hcon
    obtain ⟨y, hy, hyb⟩ :=
      himg.Icc_subset ⟨base, hb, rfl⟩ ⟨x, hx, rfl⟩ (mem_Icc.2 ⟨hcb.le, hcon⟩)
    exact hring b hbmem y hy hyb
  have hlow : ∀ x ∈ F, a ≤ Plane.supNorm x := by
    intro x hx
    rcases Nat.eq_zero_or_pos k with hk0 | hk1
    · rw [ha, hk0]; simpa using Plane.supNorm_nonneg x
    · have hamem : a ∈ meshRadii N := by
        refine mem_meshRadii.2 ⟨k - 1, by omega, ?_⟩
        rw [ha]
        congr 1
        rw [Nat.cast_sub hk1, Nat.cast_one]
        ring
      have hac' : a < c := lt_of_le_of_ne hac fun he => hring a hamem base hb he.symm
      by_contra hcon
      push Not at hcon
      obtain ⟨y, hy, hya⟩ :=
        himg.Icc_subset ⟨x, hx, rfl⟩ ⟨base, hb, rfl⟩ (mem_Icc.2 ⟨hcon.le, hac'.le⟩)
      exact hring a hamem y hy hya
  refine ⟨fun x hx => lt_of_lt_of_le (hup x hx) hb1, ?_⟩
  -- one ring thickness is at most `δ/2`
  have hthin : Real.sqrt 2 / (N : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ hNR0 two_pos]
    linarith
  rcases Nat.eq_zero_or_pos k with hk0 | hk1
  · -- the innermost square: both points are within `1/N` of the origin
    have hsmall : ∀ x ∈ F, Plane.supNorm x < 1 / (N : ℝ) := by
      intro x hx
      have := hup x hx
      rwa [hbdef, hk0, Nat.cast_zero, zero_add] at this
    intro x hx y hy
    calc dist x y ≤ Real.sqrt 2 * Plane.supNorm (x - y) := dist_le_sqrt_two_mul_supNorm x y
      _ ≤ Real.sqrt 2 * (Plane.supNorm x + Plane.supNorm y) :=
          mul_le_mul_of_nonneg_left (supNorm_sub_le x y) hsqrt.le
      _ ≤ Real.sqrt 2 * (1 / (N : ℝ) + 1 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add (hsmall x hx).le (hsmall y hy).le) hsqrt.le
      _ = Real.sqrt 2 / N + Real.sqrt 2 / N := by ring
      _ ≤ δ / 2 + Real.sqrt 2 / N := by linarith
  · -- the annulus between two rings: project radially onto `S`
    have hainv : (N : ℝ)⁻¹ ≤ a := by
      rw [ha, inv_eq_one_div, div_le_div_iff_of_pos_right hNR0]
      exact_mod_cast hk1
    have hapos : 0 < a := lt_of_lt_of_le (by positivity) hainv
    have hpos : ∀ x ∈ F, 0 < Plane.supNorm x := fun x hx => lt_of_lt_of_le hapos (hlow x hx)
    set g : Plane → Plane := fun x => (Plane.supNorm x)⁻¹ • x with hg
    have hrecov : ∀ x ∈ F, Plane.supNorm x • g x = x := by
      intro x hx
      rw [hg]
      simp only [smul_smul]
      rw [mul_inv_cancel₀ (ne_of_gt (hpos x hx)), one_smul]
    have hgS : ∀ x ∈ F, g x ∈ modelCurve := by
      intro x hx
      change Plane.supNorm ((Plane.supNorm x)⁻¹ • x) = 1
      rw [Plane.supNorm_smul, abs_of_nonneg (inv_nonneg.2 (Plane.supNorm_nonneg x))]
      exact inv_mul_cancel₀ (ne_of_gt (hpos x hx))
    have hgcont : ContinuousOn g F :=
      ContinuousOn.smul (continuous_supNorm.continuousOn.inv₀ fun x hx => ne_of_gt (hpos x hx))
        continuousOn_id
    have hgavoid : ∀ x ∈ F, g x ∈ modelCurve \ {w : Plane | w ∈ fresh} := by
      intro x hx
      refine ⟨hgS x hx, fun hmem => hdisj x hx ?_⟩
      -- `x` lies on the spoke at `g x`
      refine spokePiece_seg_subset_cover hN hmem ?_
      rw [spokePiece_seg hN]
      exact ⟨Plane.supNorm x, ⟨le_trans hainv (hlow x hx),
        le_trans (hup x hx).le hb1⟩, hrecov x hx⟩
    have hgdist : ∀ x ∈ F, ∀ y ∈ F, dist (g x) (g y) ≤ δ / 2 := fun x hx y hy =>
      hdense (g '' F) (by rintro _ ⟨w, hw, rfl⟩; exact hgavoid w hw) (hconn.image g hgcont)
        (g x) ⟨x, hx, rfl⟩ (g y) ⟨y, hy, rfl⟩
    intro x hx y hy
    have hsplit : x - y = Plane.supNorm x • (g x - g y)
        + (Plane.supNorm x - Plane.supNorm y) • g y := by
      rw [smul_sub, sub_smul, hrecov x hx, hrecov y hy]
      abel
    have hnormy : ‖g y‖ ≤ Real.sqrt 2 := by
      have := Plane.norm_le_sqrt_two_mul_supNorm (g y)
      rwa [show Plane.supNorm (g y) = 1 from hgS y hy, mul_one] at this
    have hts : |Plane.supNorm x - Plane.supNorm y| ≤ 1 / (N : ℝ) := by
      rw [← hba]
      exact abs_le.2 ⟨by linarith [hlow x hx, hup y hy], by linarith [hup x hx, hlow y hy]⟩
    have hx1 : Plane.supNorm x ≤ 1 := le_of_lt (lt_of_lt_of_le (hup x hx) hb1)
    calc dist x y = ‖Plane.supNorm x • (g x - g y)
          + (Plane.supNorm x - Plane.supNorm y) • g y‖ := by rw [dist_eq_norm, hsplit]
      _ ≤ ‖Plane.supNorm x • (g x - g y)‖
          + ‖(Plane.supNorm x - Plane.supNorm y) • g y‖ := norm_add_le _ _
      _ = Plane.supNorm x * ‖g x - g y‖
          + |Plane.supNorm x - Plane.supNorm y| * ‖g y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (Plane.supNorm_nonneg x)]
      _ ≤ 1 * (δ / 2) + 1 / (N : ℝ) * Real.sqrt 2 := by
          refine add_le_add (mul_le_mul hx1 ?_ (norm_nonneg _) zero_le_one)
            (mul_le_mul hts hnormy (norm_nonneg _) (by positivity))
          rw [← dist_eq_norm]
          exact hgdist x hx y hy
      _ = δ / 2 + Real.sqrt 2 / N := by ring

/-- The mesh occupies a subset of the closed square. -/
theorem cover_meshSegments_subset {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) :
    cover (meshSegments N fresh) ⊆ Plane.closedSquare 0 1 := by
  intro x hx
  obtain ⟨P, hP, hxP⟩ := mem_cover_iff.1 hx
  exact meshSegments_subset_closedSquare hN hfresh hP hxP

/-- **Clause 1.** Every bounded face of the mesh lies in the open square and has diameter
`< δ`. -/
theorem meshGraph_face_small {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) {anchors : List Plane} {δ : ℝ} (hδ : 0 < δ)
    (hNδ : 2 * Real.sqrt 2 < δ * N) (hdense : FreshDense fresh δ) {base : Plane}
    (hbase : base ∈ Graph.exterior (meshGraph N fresh anchors) segmentDrawing)
    (hbdd : Bornology.IsBounded (Graph.face (meshGraph N fresh anchors) segmentDrawing base)) :
    Graph.face (meshGraph N fresh anchors) segmentDrawing base ⊆ Plane.openSquare 0 1 ∧
      Metric.diam (Graph.face (meshGraph N fresh anchors) segmentDrawing base) < δ := by
  have hNR0 : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le two_pos hN
  set F := Graph.face (meshGraph N fresh anchors) segmentDrawing base with hF
  have hpt : Graph.pointSet (meshGraph N fresh anchors) segmentDrawing
      = cover (meshSegments N fresh) := meshGraph_pointSet N fresh anchors
  have hsq : Graph.pointSet (meshGraph N fresh anchors) segmentDrawing
      ⊆ Plane.closedSquare 0 1 := by rw [hpt]; exact cover_meshSegments_subset hN hfresh
  -- the base point is inside the square: outside it the face would be the unbounded one
  have hbM : base ∉ cover (meshSegments N fresh) := by rw [← hpt]; exact hbase
  have hb1 : Plane.supNorm base < 1 := by
    rcases lt_trichotomy (Plane.supNorm base) 1 with h | h | h
    · exact h
    · exact absurd (ringSet_subset_cover hN (one_mem_meshRadii hN) h) hbM
    · exfalso
      have hmem : base ∈ Plane.beyondSquare 1 := by
        rw [Plane.beyondSquare_eq_compl]
        exact fun hc => absurd (mem_closedSquare_zero_one.1 hc) (not_le.2 h)
      exact Graph.not_isBounded_beyondSquare 1
        (hbdd.subset (Graph.beyondSquare_subset_face hsq hmem))
  have hdisj : ∀ x ∈ F, x ∉ cover (meshSegments N fresh) := by
    intro x hx
    have := Graph.face_subset_exterior _ _ _ hx
    rwa [Graph.exterior, hpt, mem_compl_iff] at this
  obtain ⟨hin, hdist⟩ := radial_diam_bound hN hNδ.le hdense
    (Graph.isConnected_face hbase).isPreconnected hdisj (Graph.mem_face hbase) hb1
  refine ⟨fun x hx => mem_openSquare_zero_one.2 (hin x hx), ?_⟩
  have hthin : Real.sqrt 2 / (N : ℝ) < δ / 2 := by
    rw [div_lt_div_iff₀ hNR0 two_pos]; linarith
  refine lt_of_le_of_lt (Metric.diam_le_of_forall_dist_le (by positivity) hdist) ?_
  linarith

/-! ### Clause 5: the mesh minus `S` is connected

The inner rings and the spokes-minus-their-outer-endpoint are each connected, every inner ring
meets every spoke, and every spoke meets the innermost ring. So a single point of the innermost
ring reaches everything, which is what `isPreconnected_of_forall` asks for. At least one fresh
point is needed: with no spokes the rings are disjoint circles. -/

/-- A spoke with its outer endpoint removed. -/
noncomputable def halfSpoke (N : ℕ) (z : Plane) : Set Plane :=
  (fun t : ℝ => t • z) '' Ico ((N : ℝ)⁻¹) 1

theorem isConnected_halfSpoke {N : ℕ} (hN : 2 ≤ N) (z : Plane) :
    IsConnected (halfSpoke N z) :=
  (isConnected_Ico (inv_cast_lt_one hN)).image _
    (Continuous.continuousOn (continuous_id.smul continuous_const))

theorem halfSpoke_subset {N : ℕ} (hN : 2 ≤ N) (z : Plane) :
    halfSpoke N z ⊆ (spokePiece N z).seg := by
  rw [halfSpoke, spokePiece_seg hN]
  exact Set.image_mono Ico_subset_Icc_self

theorem halfSpoke_disjoint_modelCurve {N : ℕ} (hN : 2 ≤ N) {z : Plane} (hz : z ∈ modelCurve) :
    ∀ x ∈ halfSpoke N z, x ∉ modelCurve := by
  rintro _ ⟨t, ht, rfl⟩ hmem
  have h0 : (0 : ℝ) ≤ t := le_trans (inv_cast_pos hN).le ht.1
  have : t = 1 := by
    have hval := supNorm_smul_of_mem_modelCurve h0 hz
    rw [show Plane.supNorm (t • z) = 1 from hmem] at hval
    exact hval.symm
  exact absurd this (ne_of_lt ht.2)

theorem smul_mem_halfSpoke {N : ℕ} {t : ℝ} (ht : (N : ℝ)⁻¹ ≤ t) (ht1 : t < 1) (z : Plane) :
    t • z ∈ halfSpoke N z := ⟨t, ⟨ht, ht1⟩, rfl⟩

/-- The frame of a square is connected: four segments in a cycle, meeting at the corners. -/
theorem isConnected_ringSet {r : ℝ} (hr : 0 ≤ r) : IsConnected (ringSet r) := by
  have hseg : ∀ u v : Plane, IsConnected (segment ℝ u v) := fun u v =>
    (convex_segment u v).isConnected ⟨u, left_mem_segment ℝ _ _⟩
  rw [← cover_ringPieces hr]
  simp only [ringPieces, cover_cons, cover_nil, union_empty]
  have hCD : IsConnected (segment ℝ (Plane.mk (-r) (-r)) (Plane.mk r (-r))
      ∪ segment ℝ (Plane.mk r (-r)) (Plane.mk r r)) :=
    (hseg _ _).union ⟨Plane.mk r (-r), right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩ (hseg _ _)
  have hBCD := (hseg (Plane.mk (-r) r) (Plane.mk (-r) (-r))).union
    ⟨Plane.mk (-r) (-r), right_mem_segment ℝ _ _, Or.inl (left_mem_segment ℝ _ _)⟩ hCD
  exact (hseg (Plane.mk r r) (Plane.mk (-r) r)).union
    ⟨Plane.mk (-r) r, right_mem_segment ℝ _ _, Or.inl (left_mem_segment ℝ _ _)⟩ hBCD

/-- **Clause 5.** The mesh with `S` removed is connected. -/
theorem isConnected_cover_diff_modelCurve {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) {z₀ : Plane} (hz₀ : z₀ ∈ fresh) :
    IsConnected (cover (meshSegments N fresh) \ modelCurve) := by
  have hinvpos := inv_cast_pos hN
  have hinvlt := inv_cast_lt_one hN
  set p : Plane := ((N : ℝ)⁻¹) • z₀ with hp
  have hpring : p ∈ ringSet ((N : ℝ)⁻¹) :=
    supNorm_smul_of_mem_modelCurve hinvpos.le (hfresh z₀ hz₀)
  have hphalf : p ∈ halfSpoke N z₀ := smul_mem_halfSpoke le_rfl hinvlt z₀
  have hinvmem : ((N : ℝ)⁻¹) ∈ meshRadii N := inv_mem_meshRadii hN
  -- the two building blocks, and the fact that they miss `S`
  have hringsub : ∀ r ∈ meshRadii N, r ≠ 1 →
      ringSet r ⊆ cover (meshSegments N fresh) \ modelCurve := by
    intro r hr hr1 x hx
    exact ⟨ringSet_subset_cover hN hr hx, fun hc => hr1 (hx.symm.trans hc)⟩
  have hhalfsub : ∀ z ∈ fresh, halfSpoke N z ⊆ cover (meshSegments N fresh) \ modelCurve := by
    intro z hz x hx
    exact ⟨spokePiece_seg_subset_cover hN hz (halfSpoke_subset hN z hx),
      halfSpoke_disjoint_modelCurve hN (hfresh z hz) x hx⟩
  refine ⟨⟨p, hhalfsub z₀ hz₀ hphalf⟩, isPreconnected_of_forall p ?_⟩
  intro y hy
  obtain ⟨hyM, hyS⟩ := hy
  rw [cover_meshSegments hN] at hyM
  rcases hyM with hyr | hyz
  · -- `y` is on a ring, which is not the outer one, and the ring meets the spoke at `z₀`
    obtain ⟨r, hr, hyr⟩ := mem_iUnion₂.1 hyr
    have hr1 : r ≠ 1 := fun h => hyS (by rw [← ringSet_one, ← h]; exact hyr)
    have hrpos : 0 < r := meshRadii_pos hN hr
    have hrlt : r < 1 := lt_of_le_of_ne (meshRadii_le_one hN hr) hr1
    have hrinv : ((N : ℝ)⁻¹) ≤ r := by
      obtain ⟨j, hj, rfl⟩ := mem_meshRadii.1 hr
      have hNR0 : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le two_pos hN
      rw [inv_eq_one_div, div_le_div_iff_of_pos_right hNR0]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    refine ⟨ringSet r ∪ halfSpoke N z₀, union_subset (hringsub r hr hr1) (hhalfsub z₀ hz₀),
      Or.inr hphalf, Or.inl hyr, ?_⟩
    exact ((isConnected_ringSet hrpos.le).union
      ⟨r • z₀, supNorm_smul_of_mem_modelCurve hrpos.le (hfresh z₀ hz₀),
        smul_mem_halfSpoke hrinv hrlt z₀⟩ (isConnected_halfSpoke hN z₀)).isPreconnected
  · -- `y` is on a spoke, below `S`, and the spoke meets the innermost ring
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 hyz
    rw [spokePiece_seg hN] at hyz
    obtain ⟨t, ht, rfl⟩ := hyz
    have h0 : (0 : ℝ) ≤ t := le_trans hinvpos.le ht.1
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h => hyS (by
      rw [← ringSet_one]
      exact (supNorm_smul_of_mem_modelCurve h0 (hfresh z hz)).trans h)
    refine ⟨halfSpoke N z ∪ ringSet ((N : ℝ)⁻¹),
      union_subset (hhalfsub z hz) (hringsub _ hinvmem (ne_of_lt hinvlt)),
      Or.inr hpring, Or.inl (smul_mem_halfSpoke ht.1 ht1 z), ?_⟩
    exact ((isConnected_halfSpoke hN z).union
      ⟨((N : ℝ)⁻¹) • z, smul_mem_halfSpoke le_rfl hinvlt z,
        supNorm_smul_of_mem_modelCurve hinvpos.le (hfresh z hz)⟩
      (isConnected_ringSet hinvpos.le)).isPreconnected

/-! ### The mesh of a given size

`meshCount δ` rings make both the innermost square and one ring thickness small compared with
`δ`; `2 √2 < δ N` is the single inequality the whole diameter estimate rests on. -/

/-- The number of concentric rings used for mesh size `δ`. -/
noncomputable def meshCount (δ : ℝ) : ℕ := max 2 (⌈2 * Real.sqrt 2 / δ⌉₊ + 1)

theorem two_le_meshCount (δ : ℝ) : 2 ≤ meshCount δ := le_max_left _ _

theorem meshCount_spec {δ : ℝ} (hδ : 0 < δ) : 2 * Real.sqrt 2 < δ * meshCount δ := by
  have h1 : 2 * Real.sqrt 2 / δ < (meshCount δ : ℝ) := by
    calc 2 * Real.sqrt 2 / δ ≤ (⌈2 * Real.sqrt 2 / δ⌉₊ : ℝ) := Nat.le_ceil _
      _ < (⌈2 * Real.sqrt 2 / δ⌉₊ : ℝ) + 1 := by linarith
      _ ≤ (meshCount δ : ℝ) := by exact_mod_cast le_max_right 2 (⌈2 * Real.sqrt 2 / δ⌉₊ + 1)
  rw [div_lt_iff₀ hδ] at h1
  linarith

/-- **The anchored square mesh**: `meshCount δ` concentric ring frames inside `Q = [-1,1]²`,
one radial spoke at each fresh boundary point, and the anchors inserted as extra vertices of
the outer ring. -/
noncomputable def squareMesh (δ : ℝ) (fresh anchors : List Plane) : Graph Plane Piece :=
  meshGraph (meshCount δ) fresh anchors

instance squareMesh_finite (δ : ℝ) (fresh anchors : List Plane) :
    Graph.Finite (squareMesh δ fresh anchors) := meshGraph_finite _ _ _

/-- The mesh is a plane graph, drawn with straight edges. -/
theorem squareMesh_isDrawing {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (δ : ℝ) (anchors : List Plane) :
    Graph.IsDrawing (squareMesh δ fresh anchors) segmentDrawing :=
  meshGraph_isDrawing (two_le_meshCount δ) hfresh anchors

theorem squareMesh_pointSet (δ : ℝ) (fresh anchors : List Plane) :
    Graph.pointSet (squareMesh δ fresh anchors) segmentDrawing
      = cover (meshSegments (meshCount δ) fresh) :=
  meshGraph_pointSet _ _ _

/-- The whole model curve is part of the mesh. -/
theorem modelCurve_subset_squareMesh_pointSet (δ : ℝ) (fresh anchors : List Plane) :
    modelCurve ⊆ Graph.pointSet (squareMesh δ fresh anchors) segmentDrawing := by
  rw [squareMesh_pointSet, ← ringSet_one]
  exact ringSet_subset_cover (two_le_meshCount δ) (one_mem_meshRadii (two_le_meshCount δ))

/-- The mesh occupies a subset of `Q`. -/
theorem squareMesh_pointSet_subset {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (δ : ℝ) (anchors : List Plane) :
    Graph.pointSet (squareMesh δ fresh anchors) segmentDrawing ⊆ Plane.closedSquare 0 1 := by
  rw [squareMesh_pointSet]
  exact cover_meshSegments_subset (two_le_meshCount δ) hfresh

/-- **Clause 1.** Every bounded face lies in the open square and has diameter `< δ`. -/
theorem squareMesh_face_small {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    {δ : ℝ} (hδ : 0 < δ) (hdense : FreshDense fresh δ) {anchors : List Plane} {base : Plane}
    (hbase : base ∈ Graph.exterior (squareMesh δ fresh anchors) segmentDrawing)
    (hbdd : Bornology.IsBounded (Graph.face (squareMesh δ fresh anchors) segmentDrawing base)) :
    Graph.face (squareMesh δ fresh anchors) segmentDrawing base ⊆ Plane.openSquare 0 1 ∧
      Metric.diam (Graph.face (squareMesh δ fresh anchors) segmentDrawing base) < δ :=
  meshGraph_face_small (two_le_meshCount δ) hfresh hδ (meshCount_spec hδ) hdense hbase hbdd

/-- **Clause 2.** Every anchor lying on `S` is a vertex. -/
theorem squareMesh_anchor_mem_vertexSet (δ : ℝ) {fresh anchors : List Plane} {p : Plane}
    (hp : p ∈ anchors) (hpS : p ∈ modelCurve) : p ∈ V(squareMesh δ fresh anchors) :=
  anchor_mem_vertexSet (two_le_meshCount δ) hp hpS

/-- **Clause 3.** The edges lying on `S` occupy exactly `S`. -/
theorem squareMesh_cover_outerEdges (δ : ℝ) (fresh anchors : List Plane) :
    ⋃ P ∈ outerEdges (meshCount δ) fresh anchors, P.seg = modelCurve :=
  cover_outerEdges (two_le_meshCount δ) fresh anchors

/-- **Clause 4, first half.** An edge meeting `S` without lying on it meets it in a single
fresh point, which is one of its endpoints. -/
theorem squareMesh_inner_edge_at_fresh {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (δ : ℝ) {anchors : List Plane} {P : Piece}
    (hP : P ∈ E(squareMesh δ fresh anchors)) (hmeet : (P.seg ∩ modelCurve).Nonempty)
    (hnot : ¬ P.seg ⊆ modelCurve) :
    ∃ z ∈ fresh, P.seg ∩ modelCurve = {z} ∧ (z = P.1 ∨ z = P.2) ∧
      P.seg ⊆ (spokePiece (meshCount δ) z).seg :=
  meshGraph_inner_edge_at_fresh (two_le_meshCount δ) hfresh hP hmeet hnot

/-- **Clause 4, second half.** Exactly one edge leaves `S` at each fresh point. -/
theorem squareMesh_unique_inner_edge {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (δ : ℝ) (anchors : List Plane) {z : Plane}
    (hz : z ∈ fresh) :
    ∃! P : Piece, P ∈ E(squareMesh δ fresh anchors) ∧ (z = P.1 ∨ z = P.2) ∧
      ¬ P.seg ⊆ modelCurve :=
  unique_inner_edge_at_fresh (two_le_meshCount δ) hfresh anchors hz

/-- **Clause 5.** The mesh minus `S` is connected. -/
theorem squareMesh_isConnected_diff {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (δ : ℝ) (anchors : List Plane) {z₀ : Plane}
    (hz₀ : z₀ ∈ fresh) :
    IsConnected
      (Graph.pointSet (squareMesh δ fresh anchors) segmentDrawing \ modelCurve) := by
  rw [squareMesh_pointSet]
  exact isConnected_cover_diff_modelCurve (two_le_meshCount δ) hfresh hz₀

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/SquareMesh.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/Graph/TwoPaths.lean ======
section


/-!
# A cycle, as two paths sharing their ends, is 2-connected

`lem:union-two-connected` says a union of two 2-connected graphs sharing two vertices is
2-connected. Its companion is the base case: a *cycle* — two internally disjoint paths with the
same two ends — is 2-connected, and neither path is 2-connected on its own, so the union lemma
cannot deliver it.

Stated for an ambient graph `K` that the two paths cover, rather than for `Graph.union`, so
that a geometric consumer never has to prove a graph equality — which is the form in which the
consumers actually arrive.

This is the general lemma extracted from a second, independent attempt at
`Schoenflies.squaresTwoConnected` (the one that landed is `Schoenflies/SquareCycle.lean`, by a
different route). It is kept because it is reusable and because at least two consumers want it:
the anchored square mesh of `prop:anchored-square-mesh`, whose collar rectangles are attached
one cycle at a time, and any later argument that has to see a subdivided closed curve as a
2-connected graph.

## Blueprint

* `Graph.isTwoConnected_of_two_paths` — the cycle base case of `lem:union-two-connected`.
-/

open Set
open scoped Graph

namespace Graph

variable {α β : Type*} {K P Q : Graph α β} {u v c : α} {W₁ W₂ : List β}

/-- **A graph covered by two paths with the same two ends, meeting only there, is
2-connected.**

Stated for an ambient graph `K` that the two paths cover, rather than for `Graph.union`, so
that a geometric consumer never has to prove a graph equality.

Deleting a vertex `c`: every surviving vertex reaches an end of its own path
(`Graph.IsPathGraph.reaches_an_end`).  If `c` is neither end, then `c` misses one of the two
paths — they share only `u` and `v` — and that whole path still joins `u` to `v`, so `u` is a
hub.  If `c` is an end, the branch reaching it is impossible (a deleted vertex is reached by
nothing) and the other end is the hub. -/
theorem isTwoConnected_of_two_paths (hPK : P ≤ K) (hQK : Q ≤ K) (hV : V(K) ⊆ V(P) ∪ V(Q))
    (hP : P.IsPathGraph u W₁ v) (hQ : Q.IsPathGraph u W₂ v) (huv : u ≠ v)
    (hmeet : ∀ x ∈ V(P), x ∈ V(Q) → x = u ∨ x = v) (h3 : K.HasThreeVertices) :
    K.IsTwoConnected where
  hasThreeVertices := h3
  connected :=
    Connected.of_two_subgraphs hPK hQK hV hP.connected hQ.connected hP.source_mem hQ.source_mem
  deleteVerts_connected := by
    intro c _
    -- Whatever is deleted, every surviving vertex reaches one of the two ends.
    have hreach : ∀ x ∈ V(K), x ≠ c →
        (K.deleteVerts {c}).Reaches x u ∨ (K.deleteVerts {c}).Reaches x v := by
      intro x hx hxc
      rcases hV hx with h | h
      · exact (hP.reaches_an_end h hxc).imp (fun hr ↦ hr.mono (deleteVerts_mono hPK _))
          fun hr ↦ hr.mono (deleteVerts_mono hPK _)
      · exact (hQ.reaches_an_end h hxc).imp (fun hr ↦ hr.mono (deleteVerts_mono hQK _))
          fun hr ↦ hr.mono (deleteVerts_mono hQK _)
    have huK : u ∈ V(K) := hPK.vertexSet_mono hP.source_mem
    have hvK : v ∈ V(K) := hPK.vertexSet_mono hP.target_mem
    by_cases hcu : c = u
    · -- The source is gone; the target is the hub, and the branch reaching the source cannot
      -- have happened.
      refine Connected.of_hub
        (mem_deleteVerts_singleton_of_ne hvK (by rw [hcu]; exact Ne.symm huv)) ?_
      intro x hx
      rw [vertexSet_deleteVerts] at hx
      have hxc : x ≠ c := fun h ↦ hx.2 (by simp [h])
      rcases hreach x hx.1 hxc with hr | hr
      · exact absurd hcu.symm (mem_deleteVerts_singleton.1 hr.right_mem).2
      · exact hr.symm
    by_cases hcv : c = v
    · refine Connected.of_hub
        (mem_deleteVerts_singleton_of_ne huK (fun h ↦ hcu h.symm)) ?_
      intro x hx
      rw [vertexSet_deleteVerts] at hx
      have hxc : x ≠ c := fun h ↦ hx.2 (by simp [h])
      rcases hreach x hx.1 hxc with hr | hr
      · exact hr.symm
      · exact absurd hcv.symm (mem_deleteVerts_singleton.1 hr.right_mem).2
    -- Otherwise one of the two paths never had `c`, and it joins the two ends.
    have hvu : (K.deleteVerts {c}).Reaches v u := by
      by_cases hcP : c ∈ V(P)
      · have hcQ : c ∉ V(Q) := fun h ↦ by
          rcases hmeet c hcP h with h' | h'
          exacts [hcu h', hcv h']
        have hr := hQ.connected.reaches hQ.target_mem hQ.source_mem
        rw [← deleteVerts_singleton_eq_self hcQ] at hr
        exact hr.mono (deleteVerts_mono hQK _)
      · have hr := hP.connected.reaches hP.target_mem hP.source_mem
        rw [← deleteVerts_singleton_eq_self hcP] at hr
        exact hr.mono (deleteVerts_mono hPK _)
    refine Connected.of_hub (mem_deleteVerts_singleton_of_ne huK (fun h ↦ hcu h.symm)) ?_
    intro x hx
    rw [vertexSet_deleteVerts] at hx
    have hxc : x ≠ c := fun h ↦ hx.2 (by simp [h])
    rcases hreach x hx.1 hxc with hr | hr
    · exact hr.symm
    · exact (hr.trans hvu).symm

end Graph
end
-- ====== end DifferentialGeometry/External/Schoenflies/Graph/TwoPaths.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/SquareMeshConnected.lean ======
section


/-!
# The inner grid of the anchored square mesh: 2-connectivity and the outer cycle

`Schoenflies/SquareMesh.lean` delivers the geometry of `prop:anchored-square-mesh` — the
diameter bound, the anchors, the inward edges at the fresh points, and connectedness of
`|T| ∖ S` — and leaves two clauses open, both of them combinatorial:

* clause 5, *the skeleton of `T` is 2-connected*, is absent;
* clause 3 is proved only as a point-set equation, never as a **cycle** of the graph.

This module supplies both for the object the blueprint's own proof of the proposition is about:
the **rectangular grid**. See "What this does and does not close" below for exactly what the
integrator still has to do.

## The grid, concretely

Two coordinate functions `xc yc : ℕ → ℝ` and two sizes `m n : ℕ` fix a grid: the vertices are
the `(m+1)(n+1)` points `gridPt xc yc i j = (xc i, yc j)`, the edges are the `m(n+1)`
horizontal steps `gridHEdge` and the `(m+1)n` vertical steps `gridVEdge`. Everything is a
`def` — an existentially quantified grid could not be refined against a second one, which is
what Part II does.

The hypotheses on the coordinates are exactly as strong as each statement needs, and no
stronger: 2-connectivity needs only that **consecutive** coordinates differ, the outer cycle
needs the coordinates **distinct** (`Set.InjOn xc (Set.Iic m)`), and only the drawing — the
clause that makes the grid a plane graph — needs them **increasing**
(`StrictMonoOn xc (Set.Iic m)`).

The graph is `pieceListGraph (gridEdges xc yc m n)`, where `pieceListGraph` is the general
"a list of straight segments, read as a graph" constructor: an edge is a `Piece`, and it links
exactly its two ends. `pieceListGraph` is `overlayGraph` without the subdivision — the vertices
are the ends of the listed segments and nothing is cut — and its point is that
`pieceListGraph l₁ ∪ pieceListGraph l₂ = pieceListGraph (l₁ ++ l₂)` **on the nose**
(`pieceListGraph_union`), so that the blueprint's "add these finitely many cycles one at a
time" is list concatenation and every union is an equation rather than an inclusion.

## 2-connectivity: two nested chains of `lem:union-two-connected`

The blueprint says "the inner grid is 2-connected by the same ear construction used for `K`".
The ear construction is replaced here by two applications of `Graph.IsTwoConnected.union`,
which is shorter and needs no ear at all:

* one **cell** — the boundary of a single rectangle of the grid — is a quadrilateral, and
  `Graph.isTwoConnected_of_quad` proves any quadrilateral 2-connected directly from the
  definition (delete a vertex; the other three are still a path);
* a **strip** (one column of cells) is the union of its cells, consecutive cells sharing the
  horizontal edge between them, hence two vertices;
* the **grid** is the union of its strips, consecutive strips sharing the whole vertical line
  between them, hence again two vertices.

Both chains need at least two vertices in common at every step, so both need `1 ≤ m` and
`1 ≤ n`: a grid with a single row of points is a path and is not 2-connected. That is the
degenerate case, and it is a hypothesis, not an oversight.

## The outer cycle

The boundary walk goes once round the four sides, `gridBoundaryEdge` and `gridBoundaryPt`
naming the `2m + 2n` edges and vertices in order by a four-way `if` on the index. Everything
about the walk is then arithmetic in `ℕ`, which `omega` decides.
`gridGraph_isCycleThrough_boundary` is a `Graph.IsCycleThrough` of the grid graph — the
distinguished outer cycle — and `edgesCover_gridBoundary` computes what it occupies: for
increasing coordinates it is exactly the frame of the bounding rectangle, and for the grid on
`[-1,1]²` that frame is `modelCurve`, i.e. `S` (`edgesCover_gridBoundary_modelCurve`,
`gridGraph_outer_cycle`). That is the cycle `thm:finite-transfer`(b) asks for, in the form it
asks for it.

The grid is also shown to be a **plane graph** (`gridGraph_isDrawing`), so the outer cycle is a
Jordan curve (`gridBoundary_isJordanCurve`) and the whole face machinery applies to it.

## What this does and does not close

**Closed.** Both clauses, for the rectangular grid, from an explicit construction, together
with the drawing that makes the grid a plane graph.

**Not closed.** Neither clause is transported to `Schoenflies.squareMesh`, and the reason is
structural, not a matter of effort: `squareMesh` is `overlayGraph` applied to a list of
segments *and an unspecified list of cut points* obtained from `exists_cut_points` by choice.
Its edges are therefore the pieces of a subdivision nobody can enumerate, so neither "the
edges on `S` form a cycle" nor "the rings are cycles glued along the spokes" is available
without first proving that the subdivision of a segment at a finite point set is a **path** —
a theorem no module on `main` has. The honest statement of the missing collar step is
`Graph.IsTwoConnected.attach_cycles` below: it takes a 2-connected hub `K` and finitely many
2-connected pieces each meeting `K` in two distinct vertices, and concludes for the union.
Instantiating it at `squareMesh` needs the collar rectangles of the mesh as cycles, which is
exactly the enumeration that is missing.

**A degenerate case that would have to be excluded.** `squareMesh δ fresh anchors` is *not*
2-connected when `fresh` has fewer than two distinct points, so the missing theorem cannot be
stated without a hypothesis. With `fresh = []` the mesh is `meshCount δ` pairwise disjoint
concentric ring frames and is not even connected. With one fresh point `z` the spoke at `z` is
the only thing joining the rings, so every vertex of that spoke is a cut vertex: deleting the
one at radius `k/N` separates the rings inside it from the rings outside. Two fresh points are
what make the rings and the two spokes a chain of quadrilaterals, which is the same picture the
grid presents here. The corresponding hypothesis for the grid is `1 ≤ m` and `1 ≤ n`, and it is
carried explicitly by every theorem below that needs it.

## Blueprint

* `prop:anchored-square-mesh`, clause 5, for the inner grid — `gridGraph_isTwoConnected`.
* `prop:anchored-square-mesh`, clause 3, as a cycle — `gridGraph_isCycleThrough_boundary`
  together with `edgesCover_gridBoundary`, `edgesCover_gridBoundary_modelCurve` and the
  packaged `gridGraph_outer_cycle`.
* `lem:polygonal-overlay`, the drawing clause, for the grid — `gridGraph_isDrawing`.
* `lem:union-two-connected` — used through `Graph.IsTwoConnected.union`; iterated here as
  `Graph.IsTwoConnected.attach_cycles`, which is the blueprint's "adding these finitely many
  cycles one at a time".
* `pieceListGraph`, `pieceListGraph_union` — the list-of-segments graph, and the fact that its
  unions are concatenations.
-/

open Metric Set
open scoped Graph

namespace Graph

variable {α β : Type*} {G : Graph α β}

/-! ### A quadrilateral is 2-connected

The base case of both chains below. The blueprint reaches it through the ear decomposition
(`lem:subdivision-ear-preserve` applied to a cycle); here it is read straight off the
definition of `Graph.IsTwoConnected`, because a four-vertex graph is small enough that
"delete one vertex and the rest is still connected" is four applications of one lemma. -/

/-- **A four-cycle is 2-connected.** No hypothesis on `G` beyond the four edges, the four
distinct vertices, and the fact that there are no other vertices. -/
theorem isTwoConnected_of_quad {e₁ e₂ e₃ e₄ : β} {a b c d : α}
    (h₁ : G.IsLink e₁ a b) (h₂ : G.IsLink e₂ b c) (h₃ : G.IsLink e₃ c d) (h₄ : G.IsLink e₄ d a)
    (hV : ∀ v ∈ V(G), v = a ∨ v = b ∨ v = c ∨ v = d)
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a) (hac : a ≠ c) (hbd : b ≠ d) :
    G.IsTwoConnected := by
  -- Deleting a vertex keeps every link neither of whose ends was the one deleted.
  have dl : ∀ {f : β} {u v x : α}, G.IsLink f u v → u ≠ x → v ≠ x →
      (G.deleteVerts {x}).IsLink f u v := by
    intro f u v x h hu hv
    exact (deleteVerts_isLink _ _).2 ⟨h, by simpa using hu, by simpa using hv⟩
  -- After a deletion the three survivors form a path `p — q — r`; `q` is the hub.
  have main : ∀ (x p q r : α) (f g : β), G.IsLink f p q → G.IsLink g q r →
      p ≠ x → q ≠ x → r ≠ x → (∀ v ∈ V(G), v = x ∨ v = p ∨ v = q ∨ v = r) →
      (G.deleteVerts {x}).Connected := by
    intro x p q r f g hf hg hp hq hr hcov
    refine Connected.of_hub (mem_deleteVerts_singleton_of_ne hf.right_mem hq) ?_
    intro v hv
    obtain ⟨hvG, hvx⟩ := mem_deleteVerts_singleton.1 hv
    rcases hcov v hvG with rfl | rfl | rfl | rfl
    · exact absurd rfl hvx
    · exact (Reaches.of_isLink (dl hf hp hq)).symm
    · exact Reaches.refl (mem_deleteVerts_singleton_of_ne hf.right_mem hq)
    · exact Reaches.of_isLink (dl hg hq hr)
  refine ⟨⟨a, h₁.left_mem, b, h₁.right_mem, c, h₂.right_mem, hab, hac, hbc⟩, ?_, ?_⟩
  · refine Connected.of_hub h₁.left_mem fun v hv ↦ ?_
    rcases hV v hv with rfl | rfl | rfl | rfl
    · exact Reaches.refl h₁.left_mem
    · exact Reaches.of_isLink h₁
    · exact (Reaches.of_isLink h₁).trans (Reaches.of_isLink h₂)
    · exact (Reaches.of_isLink h₄).symm
  · intro x _
    rcases em (x = a) with rfl | hxa
    · exact main x b c d e₂ e₃ h₂ h₃ (Ne.symm hab) (Ne.symm hac) hda
        fun v hv ↦ by rcases hV v hv with h | h | h | h <;> tauto
    rcases em (x = b) with rfl | hxb
    · exact main x c d a e₃ e₄ h₃ h₄ (Ne.symm hbc) (Ne.symm hbd) hab
        fun v hv ↦ by rcases hV v hv with h | h | h | h <;> tauto
    rcases em (x = c) with rfl | hxc
    · exact main x d a b e₄ e₁ h₄ h₁ (Ne.symm hcd) hac hbc
        fun v hv ↦ by rcases hV v hv with h | h | h | h <;> tauto
    rcases em (x = d) with rfl | hxd
    · exact main x a b c e₁ e₂ h₁ h₂ (Ne.symm hda) hbd hcd
        fun v hv ↦ by rcases hV v hv with h | h | h | h <;> tauto
    · -- Deleting a vertex the graph does not have changes nothing.
      refine Connected.deleteVerts_singleton_of_notMem ?_ fun hx ↦ ?_
      · refine Connected.of_hub h₁.left_mem fun v hv ↦ ?_
        rcases hV v hv with rfl | rfl | rfl | rfl
        · exact Reaches.refl h₁.left_mem
        · exact Reaches.of_isLink h₁
        · exact (Reaches.of_isLink h₁).trans (Reaches.of_isLink h₂)
        · exact (Reaches.of_isLink h₄).symm
      · rcases hV x hx with rfl | rfl | rfl | rfl
        exacts [hxa rfl, hxb rfl, hxc rfl, hxd rfl]

/-! ### Attaching finitely many pieces to a 2-connected hub

`prop:anchored-square-mesh`: *"The boundary of every collar rectangle is a cycle sharing with
the inner grid at least the two endpoints of its inner boundary arc. Adding these finitely many
cycles one at a time and applying `lem:union-two-connected` proves that the full mesh is
2-connected."*

`Graph.chainUnion_isTwoConnected` (`Schoenflies/OuterChain.lean`) iterates the same lemma along
a chain in which **consecutive** members meet. Here every piece meets the **hub**, which is
what the collar rectangles do — each meets the inner grid, but two collar rectangles on
opposite sides of the square meet nothing of each other. The two statements are independent;
the integrator may want them beside each other. -/

/-- The hub `K` with the pieces `Γ 0, …, Γ (m-1)` glued on, one at a time. -/
def attachUnion (K : Graph α β) (Γ : ℕ → Graph α β) : ℕ → Graph α β
  | 0 => K
  | (m + 1) => (attachUnion K Γ m).union (Γ m)

@[simp] theorem attachUnion_zero (K : Graph α β) (Γ : ℕ → Graph α β) :
    attachUnion K Γ 0 = K := rfl

@[simp] theorem attachUnion_succ (K : Graph α β) (Γ : ℕ → Graph α β) (m : ℕ) :
    attachUnion K Γ (m + 1) = (attachUnion K Γ m).union (Γ m) := rfl

theorem le_attachUnion (K : Graph α β) (Γ : ℕ → Graph α β) (m : ℕ) :
    K ≤ attachUnion K Γ m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact ih.trans (left_le_union _ _)

theorem attachUnion_le {K : Graph α β} {Γ : ℕ → Graph α β} {m : ℕ} (hK : K ≤ G)
    (hΓ : ∀ q, q < m → Γ q ≤ G) : attachUnion K Γ m ≤ G := by
  induction m with
  | zero => exact hK
  | succ m ih => exact union_le (ih fun q hq => hΓ q (by omega)) (hΓ m (by omega))

theorem piece_le_attachUnion {K : Graph α β} {Γ : ℕ → Graph α β} {m q : ℕ} (hK : K ≤ G)
    (hΓ : ∀ r, r < m → Γ r ≤ G) (hq : q < m) : Γ q ≤ attachUnion K Γ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hq with h | rfl
    · exact (ih (fun r hr => hΓ r (by omega)) h).trans (left_le_union _ _)
    · exact (Compatible.of_le_le (attachUnion_le hK fun r hr => hΓ r (by omega))
        (hΓ q (by omega))).right_le_union

/-- **`lem:union-two-connected`, iterated at a hub.** A 2-connected `K` and finitely many
2-connected pieces, each meeting `K` in two distinct vertices, have 2-connected union. -/
theorem IsTwoConnected.attach_cycles {K : Graph α β} {Γ : ℕ → Graph α β} {m : ℕ}
    (hK : K.IsTwoConnected) (hKG : K ≤ G) (hΓG : ∀ q, q < m → Γ q ≤ G)
    (hΓ : ∀ q, q < m → (Γ q).IsTwoConnected)
    (hmeet : ∀ q, q < m → ∃ a b : α, a ≠ b ∧ a ∈ V(K) ∧ a ∈ V(Γ q) ∧ b ∈ V(K) ∧ b ∈ V(Γ q)) :
    (attachUnion K Γ m).IsTwoConnected := by
  induction m with
  | zero => exact hK
  | succ m ih =>
    obtain ⟨a, b, hab, haK, haΓ, hbK, hbΓ⟩ := hmeet m (by omega)
    have hih := ih (fun q hq => hΓG q (by omega)) (fun q hq => hΓ q (by omega))
      fun q hq => hmeet q (by omega)
    have hcompat : (attachUnion K Γ m).Compatible (Γ m) :=
      Compatible.of_le_le (attachUnion_le hKG fun q hq => hΓG q (by omega)) (hΓG m (by omega))
    exact hih.union hcompat (hΓ m (by omega)) hab ((le_attachUnion K Γ m).vertexSet_mono haK)
      haΓ ((le_attachUnion K Γ m).vertexSet_mono hbK) hbΓ

/-! ### A march along indices is a path

The boundary walk of the grid is a march: vertices `p s, p (s+1), …` joined by edges
`q s, q (s+1), …`. The freshness clause of `Graph.IsPath` is then exactly the injectivity of
`p` on the index range, because an edge of the chain is incident with nothing but its own two
ends (`Graph.Inc.eq_or_eq_of_isLink`). -/

/-- **A chain of edges through pairwise distinct vertices is a path.** -/
theorem isPath_range' {p : ℕ → α} {q : ℕ → β} :
    ∀ (k s : ℕ), (∀ i, s ≤ i → i < s + k → G.IsLink (q i) (p i) (p (i + 1))) →
      (∀ i j, s ≤ i → i ≤ s + k → s ≤ j → j ≤ s + k → p i = p j → i = j) →
      p (s + k) ∈ V(G) → G.IsPath (p s) ((List.range' s k).map q) (p (s + k)) := by
  intro k
  induction k with
  | zero => exact fun s _ _ hmem => IsPath.nil hmem
  | succ k ih =>
    intro s hlink hinj hmem
    have hstep : G.IsLink (q s) (p s) (p (s + 1)) := hlink s le_rfl (by omega)
    have htail : G.IsPath (p (s + 1)) ((List.range' (s + 1) k).map q) (p (s + 1 + k)) :=
      ih (s + 1) (fun i h1 h2 => hlink i (by omega) (by omega))
        (fun i j h1 h2 h3 h4 h => hinj i j (by omega) (by omega) (by omega) (by omega) h)
        (by rw [show s + 1 + k = s + (k + 1) by omega]; exact hmem)
    have hfresh : p s ∉ G.walkVertices (p (s + 1)) ((List.range' (s + 1) k).map q) := by
      intro hmemw
      rcases mem_walkVertices_iff.1 hmemw with h | hcov
      · exact absurd (hinj s (s + 1) le_rfl (by omega) (by omega) (by omega) h) (by omega)
      · obtain ⟨-, ⟨i, hi, rfl⟩, hinc⟩ :
            ∃ e, (∃ i ∈ List.range' (s + 1) k, q i = e) ∧ G.Inc e (p s) := by
          obtain ⟨e, he, hinc⟩ := hcov
          exact ⟨e, List.mem_map.1 he, hinc⟩
        rw [List.mem_range'_1] at hi
        rcases hinc.eq_or_eq_of_isLink (hlink i (by omega) (by omega)) with h | h
        · exact absurd (hinj s i le_rfl (by omega) (by omega) (by omega) h) (by omega)
        · exact absurd (hinj s (i + 1) le_rfl (by omega) (by omega) (by omega) h) (by omega)
    rw [List.range'_succ, List.map_cons, show s + (k + 1) = s + 1 + k by omega]
    exact IsPath.cons hstep htail hfresh

end Graph

namespace Schoenflies

/-! ### The graph carried by a list of segments

`overlayGraph` subdivides; this does not. When the segments are already in general position —
which for a grid they are, by construction — no subdivision is wanted, and what is gained is
that unions are concatenations.

`Schoenflies/ArcComplement.lean` has the same construction indexed by a `Set Piece`, under the
name `segGraph`, and `pieceListGraph l` is `segGraph {P | P ∈ l}`. The two were written in
parallel and collided at merge; they are kept apart for now because this module's proofs run on
the list and the other's on the set. If a third consumer appears, hoist the set version into
`Schoenflies/OverlayGraph.lean` beside `endSet` and derive this one from it. -/

/-- The graph whose edges are the listed segments and whose vertices are their ends. -/
def pieceListGraph (edges : List Piece) : Graph Plane Piece where
  vertexSet := endSet edges
  IsLink P x y := P ∈ edges ∧ ((x = P.1 ∧ y = P.2) ∨ (x = P.2 ∧ y = P.1))
  edgeSet := {P | P ∈ edges}
  isLink_symm := fun _ _ => ⟨fun _ _ h => ⟨h.1, by tauto⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro P x y v w ⟨-, hxy⟩ ⟨-, hvw⟩
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink := by
    intro P
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun hP => ⟨P.1, P.2, hP, Or.inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, hP, _⟩ => hP⟩
  left_mem_of_isLink := by
    rintro P x y ⟨hP, h⟩
    exact ⟨P, hP, by tauto⟩

@[simp] theorem pieceListGraph_vertexSet (l : List Piece) : V(pieceListGraph l) = endSet l := rfl

@[simp] theorem pieceListGraph_mem_edgeSet {l : List Piece} {P : Piece} :
    P ∈ E(pieceListGraph l) ↔ P ∈ l := Iff.rfl

@[simp] theorem pieceListGraph_isLink {l : List Piece} {P : Piece} {x y : Plane} :
    (pieceListGraph l).IsLink P x y ↔
      P ∈ l ∧ ((x = P.1 ∧ y = P.2) ∨ (x = P.2 ∧ y = P.1)) := Iff.rfl

theorem pieceListGraph_mem_vertexSet {l : List Piece} {v : Plane} :
    v ∈ V(pieceListGraph l) ↔ ∃ P ∈ l, v = P.1 ∨ v = P.2 := Iff.rfl

/-- The canonical link of a listed segment: it joins its own two ends. -/
theorem pieceListGraph_isLink_self {l : List Piece} {P : Piece} (h : P ∈ l) :
    (pieceListGraph l).IsLink P P.1 P.2 := ⟨h, Or.inl ⟨rfl, rfl⟩⟩

theorem mem_vertexSet_pieceListGraph_left {l : List Piece} {P : Piece} (h : P ∈ l) :
    P.1 ∈ V(pieceListGraph l) := ⟨P, h, Or.inl rfl⟩

theorem mem_vertexSet_pieceListGraph_right {l : List Piece} {P : Piece} (h : P ∈ l) :
    P.2 ∈ V(pieceListGraph l) := ⟨P, h, Or.inr rfl⟩

/-- An end of a listed segment is incident with it. -/
theorem pieceListGraph_inc {l : List Piece} {P : Piece} {v : Plane} (hP : P ∈ l)
    (h : v = P.1 ∨ v = P.2) : (pieceListGraph l).Inc P v := by
  rcases h with rfl | rfl
  · exact ⟨P.2, hP, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨P.1, hP, Or.inr ⟨rfl, rfl⟩⟩

/-- Two plane points with the same coordinates are equal.

`Schoenflies.Plane.coord_ext` in `Schoenflies/JordanSeparates.lean` is the same fact in a more
general form; that module is not on this one's import path, and the integrator should collapse
the two if it ever is. -/
theorem plane_eq_of_coords {z w : Plane} (h0 : z 0 = w 0) (h1 : z 1 = w 1) : z = w := by
  ext k
  fin_cases k
  exacts [h0, h1]

theorem endSet_append (l l' : List Piece) : endSet (l ++ l') = endSet l ∪ endSet l' := by
  ext v
  simp only [endSet, Set.mem_ofPred_eq, Set.mem_union, List.mem_append]
  constructor
  · rintro ⟨P, hP | hP, h⟩
    exacts [Or.inl ⟨P, hP, h⟩, Or.inr ⟨P, hP, h⟩]
  · rintro (⟨P, hP, h⟩ | ⟨P, hP, h⟩)
    exacts [⟨P, Or.inl hP, h⟩, ⟨P, Or.inr hP, h⟩]

instance pieceListGraph_finite (l : List Piece) : Graph.Finite (pieceListGraph l) where
  finite_vertexSet := finite_endSet l
  finite_edgeSet := l.finite_toSet

/-- What a segment graph occupies is what its segments occupy: every vertex is an end of a
listed segment, so the vertices add nothing. -/
theorem pieceListGraph_pointSet (l : List Piece) :
    Graph.pointSet (pieceListGraph l) segmentDrawing = cover l := by
  ext z
  simp only [Graph.pointSet, Set.mem_union, Set.mem_iUnion, exists_prop, pieceListGraph_vertexSet,
    endSet, Set.mem_ofPred_eq, pieceListGraph_mem_edgeSet, edgeArc_segmentDrawing, cover]
  constructor
  · rintro (⟨P, hP, hzP⟩ | ⟨P, hP, hzP⟩)
    · refine ⟨P, hP, ?_⟩
      rcases hzP with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
    · exact ⟨P, hP, hzP⟩
  · rintro ⟨P, hP, hzP⟩
    exact Or.inr ⟨P, hP, hzP⟩

theorem pieceListGraph_mono {l l' : List Piece} (h : l ⊆ l') :
    pieceListGraph l ≤ pieceListGraph l' where
  vertexSet_mono := by
    rintro v ⟨P, hP, hv⟩
    exact ⟨P, h hP, hv⟩
  isLink_mono := by
    rintro P x y ⟨hP, hxy⟩
    exact ⟨h hP, hxy⟩

/-- Two segment graphs never disagree about a shared edge: an edge is its own pair of ends. -/
theorem pieceListGraph_compatible (l l' : List Piece) :
    (pieceListGraph l).Compatible (pieceListGraph l') := by
  intro P hP hP' x y
  exact ⟨fun h => ⟨hP', h.2⟩, fun h => ⟨hP, h.2⟩⟩

/-- **The union of two segment graphs is the segment graph of the concatenation.** This is the
whole reason for `pieceListGraph`: it turns "glue one more cycle on" into an equation. -/
theorem pieceListGraph_union (l l' : List Piece) :
    (pieceListGraph l).union (pieceListGraph l') = pieceListGraph (l ++ l') := by
  refine Graph.eq_of_le_of_subset_subset
    (Graph.union_le (pieceListGraph_mono (List.subset_append_left _ _))
      (pieceListGraph_mono (List.subset_append_right _ _))) ?_ ?_
  · rw [pieceListGraph_vertexSet, endSet_append, Graph.vertexSet_union]
    exact subset_rfl
  · rintro P hP
    rcases List.mem_append.1 hP with h | h
    exacts [Or.inl h, Or.inr h]

/-! ### The rectangular grid

Two coordinate functions and two sizes. Nothing here asks the coordinates to be sorted: the
combinatorics needs only that **consecutive** coordinates differ, which is exactly what makes
each cell a genuine quadrilateral. Sortedness enters only with the geometry of the outer
cycle. -/

/-- The grid point with coordinate indices `(i, j)`. -/
def gridPt (xc yc : ℕ → ℝ) (i j : ℕ) : Plane := Plane.mk (xc i) (yc j)

/-- The horizontal grid edge from `(i, j)` to `(i+1, j)`. -/
def gridHEdge (xc yc : ℕ → ℝ) (i j : ℕ) : Piece := (gridPt xc yc i j, gridPt xc yc (i + 1) j)

/-- The vertical grid edge from `(i, j)` to `(i, j+1)`. -/
def gridVEdge (xc yc : ℕ → ℝ) (i j : ℕ) : Piece := (gridPt xc yc i j, gridPt xc yc i (j + 1))

theorem gridPt_ne_of_fst {xc yc : ℕ → ℝ} {i i' j j' : ℕ} (h : xc i ≠ xc i') :
    gridPt xc yc i j ≠ gridPt xc yc i' j' := fun he => by
  have := congrArg (fun p : Plane => p 0) he
  simp only [gridPt, Plane.mk_zero] at this
  exact h this

theorem gridPt_ne_of_snd {xc yc : ℕ → ℝ} {i i' j j' : ℕ} (h : yc j ≠ yc j') :
    gridPt xc yc i j ≠ gridPt xc yc i' j' := fun he => by
  have := congrArg (fun p : Plane => p 1) he
  simp only [gridPt, Plane.mk_one] at this
  exact h this

/-- The four sides of the cell whose lower-left corner is `(i, j)`, listed bottom, right, top,
left. -/
def cellEdges (xc yc : ℕ → ℝ) (i j : ℕ) : List Piece :=
  [gridHEdge xc yc i j, gridVEdge xc yc (i + 1) j, gridHEdge xc yc i (j + 1),
    gridVEdge xc yc i j]

/-- One column of `n` cells, the cells `(i, 0), …, (i, n-1)`. -/
def stripEdges (xc yc : ℕ → ℝ) (i n : ℕ) : List Piece :=
  (List.range n).flatMap (cellEdges xc yc i)

/-- The `m × n` grid: `m` columns of `n` cells. -/
def gridEdges (xc yc : ℕ → ℝ) (m n : ℕ) : List Piece :=
  (List.range m).flatMap fun i => stripEdges xc yc i n

/-- **The grid graph**: the `m × n` rectangular grid on the coordinates `xc`, `yc`, as a plane
graph with straight edges. -/
def gridGraph (xc yc : ℕ → ℝ) (m n : ℕ) : Graph Plane Piece := pieceListGraph (gridEdges xc yc m n)

theorem stripEdges_succ (xc yc : ℕ → ℝ) (i n : ℕ) :
    stripEdges xc yc i (n + 1) = stripEdges xc yc i n ++ cellEdges xc yc i n := by
  rw [stripEdges, stripEdges, List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem stripEdges_one (xc yc : ℕ → ℝ) (i : ℕ) :
    stripEdges xc yc i 1 = cellEdges xc yc i 0 := by
  rw [stripEdges_succ]; simp [stripEdges]

theorem cellEdges_subset_stripEdges {xc yc : ℕ → ℝ} {i j n : ℕ} (h : j < n) :
    cellEdges xc yc i j ⊆ stripEdges xc yc i n :=
  fun _ hP => List.mem_flatMap.2 ⟨j, List.mem_range.2 h, hP⟩

theorem gridEdges_succ (xc yc : ℕ → ℝ) (m n : ℕ) :
    gridEdges xc yc (m + 1) n = gridEdges xc yc m n ++ stripEdges xc yc m n := by
  rw [gridEdges, gridEdges, List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem gridEdges_one (xc yc : ℕ → ℝ) (n : ℕ) :
    gridEdges xc yc 1 n = stripEdges xc yc 0 n := by
  rw [gridEdges_succ]; simp [gridEdges]

theorem stripEdges_subset_gridEdges {xc yc : ℕ → ℝ} {i m n : ℕ} (h : i < m) :
    stripEdges xc yc i n ⊆ gridEdges xc yc m n :=
  fun _ hP => List.mem_flatMap.2 ⟨i, List.mem_range.2 h, hP⟩

/-! ### The cell -/

/-- **One cell of the grid is 2-connected.** Its boundary is a quadrilateral, so this is
`Graph.isTwoConnected_of_quad` with the four corners named. Only the two consecutive-coordinate
inequalities are used. -/
theorem cellGraph_isTwoConnected {xc yc : ℕ → ℝ} {i j : ℕ} (hx : xc i ≠ xc (i + 1))
    (hy : yc j ≠ yc (j + 1)) : (pieceListGraph (cellEdges xc yc i j)).IsTwoConnected := by
  have h₁ : gridHEdge xc yc i j ∈ cellEdges xc yc i j := by simp [cellEdges]
  have h₂ : gridVEdge xc yc (i + 1) j ∈ cellEdges xc yc i j := by simp [cellEdges]
  have h₃ : gridHEdge xc yc i (j + 1) ∈ cellEdges xc yc i j := by simp [cellEdges]
  have h₄ : gridVEdge xc yc i j ∈ cellEdges xc yc i j := by simp [cellEdges]
  refine Graph.isTwoConnected_of_quad (a := gridPt xc yc i j) (b := gridPt xc yc (i + 1) j)
    (c := gridPt xc yc (i + 1) (j + 1)) (d := gridPt xc yc i (j + 1))
    (pieceListGraph_isLink_self h₁) (pieceListGraph_isLink_self h₂)
    (pieceListGraph_isLink_self h₃).symm (pieceListGraph_isLink_self h₄).symm ?_
    (gridPt_ne_of_fst hx) (gridPt_ne_of_snd hy) (gridPt_ne_of_fst (Ne.symm hx))
    (gridPt_ne_of_snd (Ne.symm hy)) (gridPt_ne_of_fst hx) (gridPt_ne_of_fst (Ne.symm hx))
  rintro v ⟨P, hP, hv⟩
  simp only [cellEdges, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl <;>
    simp only [gridHEdge, gridVEdge] <;> tauto

/-! ### The strip, then the grid

Two chains of `Graph.IsTwoConnected.union`, and the two shared vertices are in each case the
two ends of one edge that both parts contain. -/

/-- **A column of cells is 2-connected.** Consecutive cells share the horizontal edge between
them, hence its two ends. -/
theorem stripGraph_isTwoConnected {xc yc : ℕ → ℝ} {i : ℕ} (hx : xc i ≠ xc (i + 1)) :
    ∀ k : ℕ, (∀ j ≤ k, yc j ≠ yc (j + 1)) →
      (pieceListGraph (stripEdges xc yc i (k + 1))).IsTwoConnected := by
  intro k
  induction k with
  | zero =>
    intro hy
    rw [stripEdges_one]
    exact cellGraph_isTwoConnected hx (hy 0 le_rfl)
  | succ k ih =>
    intro hy
    -- The edge shared by the new cell and the previous one is the horizontal step at height
    -- `k+1`: the top of cell `(i, k)` and the bottom of cell `(i, k+1)`.
    have hold : gridHEdge xc yc i (k + 1) ∈ stripEdges xc yc i (k + 1) :=
      cellEdges_subset_stripEdges (Nat.lt_succ_self k) (by simp [cellEdges])
    have hnew : gridHEdge xc yc i (k + 1) ∈ cellEdges xc yc i (k + 1) := by simp [cellEdges]
    rw [stripEdges_succ, ← pieceListGraph_union]
    exact (ih fun j hj => hy j (by omega)).union (pieceListGraph_compatible _ _)
      (cellGraph_isTwoConnected hx (hy (k + 1) le_rfl)) (gridPt_ne_of_fst hx)
      (mem_vertexSet_pieceListGraph_left hold) (mem_vertexSet_pieceListGraph_left hnew)
      (mem_vertexSet_pieceListGraph_right hold) (mem_vertexSet_pieceListGraph_right hnew)

/-- **The grid is 2-connected.** Each new column shares with what is already there the whole
vertical line between them — in particular the two ends of its lowest edge.

The two size hypotheses are not decoration: a grid one point wide is a path, and a path is not
2-connected. -/
theorem gridGraph_isTwoConnected_aux {xc yc : ℕ → ℝ} {n : ℕ}
    (hy : ∀ j ≤ n, yc j ≠ yc (j + 1)) :
    ∀ k : ℕ, (∀ i ≤ k, xc i ≠ xc (i + 1)) →
      (pieceListGraph (gridEdges xc yc (k + 1) (n + 1))).IsTwoConnected := by
  intro k
  induction k with
  | zero =>
    intro hx
    rw [gridEdges_one]
    exact stripGraph_isTwoConnected (hx 0 le_rfl) n hy
  | succ k ih =>
    intro hx
    -- The shared edge is the lowest vertical step of the new column: the right side of cell
    -- `(k, 0)` and the left side of cell `(k+1, 0)`.
    have hold : gridVEdge xc yc (k + 1) 0 ∈ gridEdges xc yc (k + 1) (n + 1) :=
      stripEdges_subset_gridEdges (Nat.lt_succ_self k)
        (cellEdges_subset_stripEdges (Nat.succ_pos n) (by simp [cellEdges]))
    have hnew : gridVEdge xc yc (k + 1) 0 ∈ stripEdges xc yc (k + 1) (n + 1) :=
      cellEdges_subset_stripEdges (Nat.succ_pos n) (by simp [cellEdges])
    rw [gridEdges_succ, ← pieceListGraph_union]
    exact (ih fun i hi => hx i (by omega)).union (pieceListGraph_compatible _ _)
      (stripGraph_isTwoConnected (hx (k + 1) le_rfl) n hy) (gridPt_ne_of_snd (hy 0 (by omega)))
      (mem_vertexSet_pieceListGraph_left hold) (mem_vertexSet_pieceListGraph_left hnew)
      (mem_vertexSet_pieceListGraph_right hold) (mem_vertexSet_pieceListGraph_right hnew)

/-- **`prop:anchored-square-mesh`, clause 5, for the inner grid.** -/
theorem gridGraph_isTwoConnected {xc yc : ℕ → ℝ} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hx : ∀ i < m, xc i ≠ xc (i + 1)) (hy : ∀ j < n, yc j ≠ yc (j + 1)) :
    (gridGraph xc yc m n).IsTwoConnected := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
  exact gridGraph_isTwoConnected_aux (fun j hj => hy j (by omega)) k fun i hi => hx i (by omega)

/-! ### Which grid edges exist

Two membership lemmas, both by the same trick: a horizontal edge at height `n` is the *top*
of a cell rather than the bottom of one, and a vertical edge on the line `i = m` is the *right*
side of a cell rather than the left. -/

theorem gridHEdge_mem_gridEdges {xc yc : ℕ → ℝ} {i j m n : ℕ} (hi : i < m) (hj : j ≤ n)
    (hn : 1 ≤ n) : gridHEdge xc yc i j ∈ gridEdges xc yc m n := by
  rcases lt_or_ge j n with h | h
  · exact stripEdges_subset_gridEdges hi (cellEdges_subset_stripEdges h (by simp [cellEdges]))
  · obtain rfl : j = n := le_antisymm hj h
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact stripEdges_subset_gridEdges hi
      (cellEdges_subset_stripEdges (Nat.lt_succ_self k) (by simp [cellEdges]))

theorem gridVEdge_mem_gridEdges {xc yc : ℕ → ℝ} {i j m n : ℕ} (hi : i ≤ m) (hj : j < n)
    (hm : 1 ≤ m) : gridVEdge xc yc i j ∈ gridEdges xc yc m n := by
  rcases lt_or_ge i m with h | h
  · exact stripEdges_subset_gridEdges h (cellEdges_subset_stripEdges hj (by simp [cellEdges]))
  · obtain rfl : i = m := le_antisymm hi h
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact stripEdges_subset_gridEdges (Nat.lt_succ_self k)
      (cellEdges_subset_stripEdges hj (by simp [cellEdges]))

/-- **The edges of the grid, classified.** A grid edge is a horizontal step in a row, or a
vertical step in a column, and nothing else. -/
theorem mem_gridEdges_iff {xc yc : ℕ → ℝ} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {P : Piece} :
    P ∈ gridEdges xc yc m n ↔
      (∃ i < m, ∃ j ≤ n, P = gridHEdge xc yc i j) ∨
        ∃ i ≤ m, ∃ j < n, P = gridVEdge xc yc i j := by
  constructor
  · intro hP
    obtain ⟨i, hi, hPi⟩ := List.mem_flatMap.1 hP
    obtain ⟨j, hj, hPj⟩ := List.mem_flatMap.1 hPi
    rw [List.mem_range] at hi hj
    simp only [cellEdges, List.mem_cons, List.not_mem_nil, or_false] at hPj
    rcases hPj with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨i, hi, j, by omega, rfl⟩
    · exact Or.inr ⟨i + 1, by omega, j, hj, rfl⟩
    · exact Or.inl ⟨i, hi, j + 1, by omega, rfl⟩
    · exact Or.inr ⟨i, by omega, j, hj, rfl⟩
  · rintro (⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩)
    · exact gridHEdge_mem_gridEdges hi hj hn
    · exact gridVEdge_mem_gridEdges hi hj hm

/-- **The vertices of the grid are exactly the grid points.** -/
theorem mem_vertexSet_gridGraph_iff {xc yc : ℕ → ℝ} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {v : Plane} :
    v ∈ V(gridGraph xc yc m n) ↔ ∃ i ≤ m, ∃ j ≤ n, v = gridPt xc yc i j := by
  constructor
  · rintro ⟨P, hP, hv⟩
    rcases (mem_gridEdges_iff hm hn).1 hP with ⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩
    · rcases hv with rfl | rfl
      exacts [⟨i, by omega, j, hj, rfl⟩, ⟨i + 1, by omega, j, hj, rfl⟩]
    · rcases hv with rfl | rfl
      exacts [⟨i, hi, j, by omega, rfl⟩, ⟨i, hi, j + 1, by omega, rfl⟩]
  · rintro ⟨i, hi, j, hj, rfl⟩
    -- a grid point is an end of the horizontal edge on one side of it
    rcases lt_or_ge i m with h | h
    · exact mem_vertexSet_pieceListGraph_left (gridHEdge_mem_gridEdges h hj hn)
    · obtain rfl : i = m := le_antisymm hi h
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      exact mem_vertexSet_pieceListGraph_right (gridHEdge_mem_gridEdges (Nat.lt_succ_self k) hj hn)

/-! ### The outer cycle

The boundary of the grid, walked once anticlockwise from the corner `(0,0)`: `m` steps right
along the bottom, `n` up the right side, `m` back along the top, `n` down the left side. The
walk is parametrised by an index `t < 2m + 2n`, and both the vertex and the edge at index `t`
are given by a four-way `if`. Everything about the walk then reduces to arithmetic in `ℕ`,
which `omega` decides; the geometry enters only in `edgesCover_gridBoundary` at the end. -/

/-- The `x`-index of the `t`-th vertex of the boundary walk. -/
def bIdx (m n t : ℕ) : ℕ :=
  if t ≤ m then t else if t ≤ m + n then m else if t ≤ 2 * m + n then 2 * m + n - t else 0

/-- The `y`-index of the `t`-th vertex of the boundary walk. -/
def bIdy (m n t : ℕ) : ℕ :=
  if t ≤ m then 0 else if t ≤ m + n then t - m
    else if t ≤ 2 * m + n then n else 2 * m + 2 * n - t

theorem bIdx_le (m n t : ℕ) : bIdx m n t ≤ m := by unfold bIdx; split_ifs <;> omega

theorem bIdy_le {m n t : ℕ} (h : t ≤ 2 * m + 2 * n) : bIdy m n t ≤ n := by
  unfold bIdy; split_ifs <;> omega

theorem bIdx_bottom {m n t : ℕ} (h : t ≤ m) : bIdx m n t = t := by unfold bIdx; exact ite_eq_left h

theorem bIdy_bottom {m n t : ℕ} (h : t ≤ m) : bIdy m n t = 0 := by unfold bIdy; exact ite_eq_left h

theorem bIdx_right {m n t : ℕ} (h₁ : m ≤ t) (h₂ : t ≤ m + n) : bIdx m n t = m := by
  unfold bIdx; split_ifs <;> omega

theorem bIdy_right {m n t : ℕ} (h₁ : m ≤ t) (h₂ : t ≤ m + n) : bIdy m n t = t - m := by
  unfold bIdy; split_ifs <;> omega

theorem bIdx_top {m n t : ℕ} (h₁ : m + n ≤ t) (h₂ : t ≤ 2 * m + n) :
    bIdx m n t = 2 * m + n - t := by unfold bIdx; split_ifs <;> omega

theorem bIdy_top {m n t : ℕ} (h₁ : m + n ≤ t) (h₂ : t ≤ 2 * m + n) : bIdy m n t = n := by
  unfold bIdy; split_ifs <;> omega

theorem bIdx_left {m n t : ℕ} (h₁ : 2 * m + n ≤ t) (_h₂ : t ≤ 2 * m + 2 * n) :
    bIdx m n t = 0 := by unfold bIdx; split_ifs <;> omega

theorem bIdy_left {m n t : ℕ} (h₁ : 2 * m + n ≤ t) (h₂ : t ≤ 2 * m + 2 * n) :
    bIdy m n t = 2 * m + 2 * n - t := by unfold bIdy; split_ifs <;> omega

/-- **The index pair determines the position on the walk.** Pure arithmetic: the four sides
overlap only at the corners, and there the two descriptions agree.

`1 ≤ m` and `1 ≤ n` are needed and are not slack. With `n = 0` the walk goes out along the
bottom and comes back along the *same* row, so index `t` and index `2m - t` name one point;
this is the degenerate case in which the grid is a path rather than a cycle. -/
theorem bIdx_bIdy_inj {m n t s : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (ht : t < 2 * m + 2 * n)
    (hs : s < 2 * m + 2 * n) (h₁ : bIdx m n t = bIdx m n s) (h₂ : bIdy m n t = bIdy m n s) :
    t = s := by
  unfold bIdx at h₁
  unfold bIdy at h₂
  split_ifs at h₁ h₂ <;> omega

/-- The `t`-th vertex of the boundary walk. -/
def gridBoundaryPt (xc yc : ℕ → ℝ) (m n t : ℕ) : Plane :=
  gridPt xc yc (bIdx m n t) (bIdy m n t)

/-- The `t`-th edge of the boundary walk. -/
def gridBoundaryEdge (xc yc : ℕ → ℝ) (m n t : ℕ) : Piece :=
  if t < m then gridHEdge xc yc t 0
  else if t < m + n then gridVEdge xc yc m (t - m)
  else if t < 2 * m + n then gridHEdge xc yc (2 * m + n - 1 - t) n
  else gridVEdge xc yc 0 (2 * m + 2 * n - 1 - t)

/-- The walk closes up: index `2m + 2n` is the corner it started from. -/
theorem gridBoundaryPt_wrap (xc yc : ℕ → ℝ) (m n : ℕ) :
    gridBoundaryPt xc yc m n (2 * m + 2 * n) = gridBoundaryPt xc yc m n 0 := by
  have e₁ : bIdx m n (2 * m + 2 * n) = 0 := bIdx_left (by omega) (by omega)
  have e₂ : bIdy m n (2 * m + 2 * n) = 0 := by rw [bIdy_left (by omega) (by omega)]; omega
  have e₃ : bIdx m n 0 = 0 := bIdx_bottom (Nat.zero_le m)
  have e₄ : bIdy m n 0 = 0 := bIdy_bottom (Nat.zero_le m)
  rw [gridBoundaryPt, gridBoundaryPt, e₁, e₂, e₃, e₄]

/-- The vertices of the boundary walk are pairwise distinct. -/
theorem gridBoundaryPt_inj {xc yc : ℕ → ℝ} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hx : Set.InjOn xc (Set.Iic m)) (hy : Set.InjOn yc (Set.Iic n)) {t s : ℕ}
    (ht : t < 2 * m + 2 * n) (hs : s < 2 * m + 2 * n)
    (h : gridBoundaryPt xc yc m n t = gridBoundaryPt xc yc m n s) : t = s := by
  have h0 := congrArg (fun p : Plane => p 0) h
  have h1 := congrArg (fun p : Plane => p 1) h
  simp only [gridBoundaryPt, gridPt, Plane.mk_zero, Plane.mk_one] at h0 h1
  exact bIdx_bIdy_inj hm hn ht hs (hx (bIdx_le m n t) (bIdx_le m n s) h0)
    (hy (bIdy_le (by omega)) (bIdy_le (by omega)) h1)

/-- **Each step of the boundary walk is an edge of the grid**, joining the two vertices it
should. -/
theorem gridBoundary_isLink {xc yc : ℕ → ℝ} {m n t : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (ht : t < 2 * m + 2 * n) :
    (gridGraph xc yc m n).IsLink (gridBoundaryEdge xc yc m n t)
      (gridBoundaryPt xc yc m n t) (gridBoundaryPt xc yc m n (t + 1)) := by
  unfold gridBoundaryEdge gridBoundaryPt gridGraph
  rcases lt_or_ge t m with h₁ | h₁
  · -- along the bottom
    rw [ite_eq_left h₁, bIdx_bottom (by omega), bIdy_bottom (by omega), bIdx_bottom (by omega),
      bIdy_bottom (by omega)]
    exact pieceListGraph_isLink_self (gridHEdge_mem_gridEdges h₁ (Nat.zero_le n) hn)
  rcases lt_or_ge t (m + n) with h₂ | h₂
  · -- up the right side
    rw [ite_eq_right (by omega), ite_eq_left h₂, bIdx_right (by omega) (by omega),
      bIdy_right (by omega) (by omega), bIdx_right (by omega) (by omega),
      bIdy_right (by omega) (by omega), show t + 1 - m = (t - m) + 1 by omega]
    exact pieceListGraph_isLink_self (gridVEdge_mem_gridEdges le_rfl (by omega) hm)
  rcases lt_or_ge t (2 * m + n) with h₃ | h₃
  · -- back along the top, so the walk runs against the edge's own orientation
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h₃, bIdx_top (by omega) (by omega),
      bIdy_top (by omega) (by omega), bIdx_top (by omega) (by omega),
      bIdy_top (by omega) (by omega), show 2 * m + n - (t + 1) = 2 * m + n - 1 - t by omega,
      show 2 * m + n - t = 2 * m + n - 1 - t + 1 by omega]
    exact (pieceListGraph_isLink_self (gridHEdge_mem_gridEdges
      (show 2 * m + n - 1 - t < m by omega) le_rfl hn)).symm
  · -- down the left side, again against the edge's orientation
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), bIdx_left (by omega) (by omega),
      bIdy_left (by omega) (by omega), bIdx_left (by omega) (by omega),
      bIdy_left (by omega) (by omega),
      show 2 * m + 2 * n - (t + 1) = 2 * m + 2 * n - 1 - t by omega,
      show 2 * m + 2 * n - t = 2 * m + 2 * n - 1 - t + 1 by omega]
    exact (pieceListGraph_isLink_self (gridVEdge_mem_gridEdges (Nat.zero_le m)
      (show 2 * m + 2 * n - 1 - t < n by omega) hm)).symm

/-- The detour: all the boundary edges but the last. -/
def gridBoundaryDetour (xc yc : ℕ → ℝ) (m n : ℕ) : List Piece :=
  (List.range' 0 (2 * m + 2 * n - 1)).map (gridBoundaryEdge xc yc m n)

/-- The last boundary edge, which closes the cycle. -/
def gridBoundaryLast (xc yc : ℕ → ℝ) (m n : ℕ) : Piece :=
  gridBoundaryEdge xc yc m n (2 * m + 2 * n - 1)

/-- **`prop:anchored-square-mesh`, clause 3, as a cycle.** The boundary of the grid is a cycle
of the grid graph — not merely a point set. -/
theorem gridGraph_isCycleThrough_boundary {xc yc : ℕ → ℝ} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hx : Set.InjOn xc (Set.Iic m)) (hy : Set.InjOn yc (Set.Iic n)) :
    (gridGraph xc yc m n).IsCycleThrough (gridBoundaryLast xc yc m n)
      (gridBoundaryPt xc yc m n 0) (gridBoundaryPt xc yc m n (2 * m + 2 * n - 1))
      (gridBoundaryDetour xc yc m n) := by
  have hL : 4 ≤ 2 * m + 2 * n := by omega
  have hlast := gridBoundary_isLink (xc := xc) (yc := yc) hm hn
    (show 2 * m + 2 * n - 1 < 2 * m + 2 * n by omega)
  rw [show 2 * m + 2 * n - 1 + 1 = 2 * m + 2 * n by omega, gridBoundaryPt_wrap] at hlast
  refine ⟨hlast.symm, ?_, ?_⟩
  · -- the detour is a path: `Graph.isPath_range'` with the vertices of the walk
    have := Graph.isPath_range' (G := gridGraph xc yc m n) (p := gridBoundaryPt xc yc m n)
      (q := gridBoundaryEdge xc yc m n) (2 * m + 2 * n - 1) 0
      (fun i _ h => gridBoundary_isLink hm hn (by omega))
      (fun i j _ hi _ hj h => gridBoundaryPt_inj hm hn hx hy (by omega) (by omega) h)
      (by rw [Nat.zero_add]; exact hlast.left_mem)
    rwa [Nat.zero_add] at this
  · -- the closing edge is not one of the others
    intro hmem
    obtain ⟨i, hi, heq⟩ := List.mem_map.1 hmem
    rw [List.mem_range'_1] at hi
    have hli := gridBoundary_isLink (xc := xc) (yc := yc) hm hn
      (show i < 2 * m + 2 * n by omega)
    rw [heq] at hli
    -- the two links carry the same edge name, so they have the same pair of ends
    rcases hli.left_eq_or_eq hlast with h | h
    · exact absurd (gridBoundaryPt_inj hm hn hx hy (by omega) (by omega) h) (by omega)
    · -- `i` is the start, and then its successor must be the last vertex, forcing `2m+2n = 2`
      obtain rfl : i = 0 := gridBoundaryPt_inj hm hn hx hy (by omega) (by omega) h
      have hnext := hli.right_unique (h ▸ hlast.symm)
      exact absurd (gridBoundaryPt_inj hm hn hx hy (by omega) (by omega) hnext) (by omega)

/-! ### What the outer cycle occupies

Up to here nothing has been asked of the order of the coordinates. It is asked now: the union
of the boundary edges is the frame of the bounding rectangle only if the coordinates increase,
and the proof is the one-dimensional fact `Set.Icc_union_Icc_eq_Icc` transported along
`Schoenflies.mem_segment_horiz` / `mem_segment_vert`. -/

theorem gridBoundaryEdge_bottom {xc yc : ℕ → ℝ} {m n i : ℕ} (h : i < m) :
    gridBoundaryEdge xc yc m n i = gridHEdge xc yc i 0 := by
  unfold gridBoundaryEdge; rw [ite_eq_left h]

theorem gridBoundaryEdge_right {xc yc : ℕ → ℝ} {m n j : ℕ} (h : j < n) :
    gridBoundaryEdge xc yc m n (m + j) = gridVEdge xc yc m j := by
  unfold gridBoundaryEdge
  rw [ite_eq_right (by omega), ite_eq_left (by omega), show m + j - m = j by omega]

theorem gridBoundaryEdge_top {xc yc : ℕ → ℝ} {m n i : ℕ} (hn : 1 ≤ n) (h : i < m) :
    gridBoundaryEdge xc yc m n (2 * m + n - 1 - i) = gridHEdge xc yc i n := by
  unfold gridBoundaryEdge
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show 2 * m + n - 1 - (2 * m + n - 1 - i) = i by omega]

theorem gridBoundaryEdge_left {xc yc : ℕ → ℝ} {m n j : ℕ} (h : j < n) :
    gridBoundaryEdge xc yc m n (2 * m + 2 * n - 1 - j) = gridVEdge xc yc 0 j := by
  unfold gridBoundaryEdge
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    show 2 * m + 2 * n - 1 - (2 * m + 2 * n - 1 - j) = j by omega]

/-- The realisation of the cycle is the union of the boundary edges, indexed by position on
the walk. -/
theorem edgesCover_gridBoundary_eq_iUnion (xc yc : ℕ → ℝ) {m n : ℕ} (hL : 1 ≤ 2 * m + 2 * n) :
    Graph.edgesCover segmentDrawing
        (gridBoundaryLast xc yc m n :: gridBoundaryDetour xc yc m n)
      = ⋃ t ∈ Set.Iio (2 * m + 2 * n), (gridBoundaryEdge xc yc m n t).seg := by
  ext z
  simp only [Graph.mem_edgesCover_iff, List.mem_cons, gridBoundaryDetour, List.mem_map,
    edgeArc_segmentDrawing, Set.mem_iUnion, Set.mem_Iio, exists_prop]
  constructor
  · rintro ⟨P, (rfl | ⟨i, hi, rfl⟩), hzP⟩
    · exact ⟨2 * m + 2 * n - 1, by omega, hzP⟩
    · rw [List.mem_range'_1] at hi
      exact ⟨i, by omega, hzP⟩
  · rintro ⟨t, ht, hz⟩
    rcases eq_or_lt_of_le (show t ≤ 2 * m + 2 * n - 1 by omega) with rfl | hlt
    · exact ⟨_, Or.inl rfl, hz⟩
    · exact ⟨_, Or.inr ⟨t, List.mem_range'_1.2 ⟨Nat.zero_le t, by omega⟩, rfl⟩, hz⟩

/-- The boundary edges, sorted into the four sides. -/
theorem iUnion_gridBoundaryEdge (xc yc : ℕ → ℝ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (⋃ t ∈ Set.Iio (2 * m + 2 * n), (gridBoundaryEdge xc yc m n t).seg) =
      ((⋃ i ∈ Set.Iio m, (gridHEdge xc yc i 0).seg) ∪
          ⋃ j ∈ Set.Iio n, (gridVEdge xc yc m j).seg) ∪
        ((⋃ i ∈ Set.Iio m, (gridHEdge xc yc i n).seg) ∪
          ⋃ j ∈ Set.Iio n, (gridVEdge xc yc 0 j).seg) := by
  ext z
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_Iio, exists_prop]
  constructor
  · rintro ⟨t, ht, hz⟩
    rcases lt_or_ge t m with h₁ | h₁
    · exact Or.inl (Or.inl ⟨t, h₁, by rwa [← gridBoundaryEdge_bottom h₁]⟩)
    rcases lt_or_ge t (m + n) with h₂ | h₂
    · refine Or.inl (Or.inr ⟨t - m, by omega, ?_⟩)
      rwa [← gridBoundaryEdge_right (m := m) (show t - m < n by omega),
        show m + (t - m) = t by omega]
    rcases lt_or_ge t (2 * m + n) with h₃ | h₃
    · refine Or.inr (Or.inl ⟨2 * m + n - 1 - t, by omega, ?_⟩)
      rwa [← gridBoundaryEdge_top hn (show 2 * m + n - 1 - t < m by omega),
        show 2 * m + n - 1 - (2 * m + n - 1 - t) = t by omega]
    · refine Or.inr (Or.inr ⟨2 * m + 2 * n - 1 - t, by omega, ?_⟩)
      rwa [← gridBoundaryEdge_left (m := m) (show 2 * m + 2 * n - 1 - t < n by omega),
        show 2 * m + 2 * n - 1 - (2 * m + 2 * n - 1 - t) = t by omega]
  · rintro ((⟨i, hi, hz⟩ | ⟨j, hj, hz⟩) | (⟨i, hi, hz⟩ | ⟨j, hj, hz⟩))
    · exact ⟨i, by omega, by rwa [gridBoundaryEdge_bottom hi]⟩
    · exact ⟨m + j, by omega, by rwa [gridBoundaryEdge_right hj]⟩
    · exact ⟨2 * m + n - 1 - i, by omega, by rwa [gridBoundaryEdge_top hn hi]⟩
    · exact ⟨2 * m + 2 * n - 1 - j, by omega, by rwa [gridBoundaryEdge_left (m := m) hj]⟩

/-! ### Consecutive intervals -/

theorem chain_le_of_le {f : ℕ → ℝ} {m : ℕ} (h : ∀ i, i < m → f i ≤ f (i + 1)) :
    ∀ a b, a ≤ b → b ≤ m → f a ≤ f b := by
  intro a b
  induction b with
  | zero =>
    intro hab _
    obtain rfl : a = 0 := by omega
    exact le_rfl
  | succ b ih =>
    intro hab hb
    rcases Nat.lt_or_ge a (b + 1) with h₁ | h₁
    · exact (ih (by omega) (by omega)).trans (h b (by omega))
    · obtain rfl : a = b + 1 := by omega
      exact le_rfl

theorem iUnion_Icc_chain {f : ℕ → ℝ} : ∀ m : ℕ, 1 ≤ m → (∀ i, i < m → f i ≤ f (i + 1)) →
    (⋃ i ∈ Set.Iio m, Set.Icc (f i) (f (i + 1))) = Set.Icc (f 0) (f m) := by
  intro m
  induction m with
  | zero => exact fun h => absurd h (by omega)
  | succ m ih =>
    intro _ hmono
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hsplit : (⋃ i ∈ Set.Iio (m + 1), Set.Icc (f i) (f (i + 1)))
          = (⋃ i ∈ Set.Iio m, Set.Icc (f i) (f (i + 1))) ∪ Set.Icc (f m) (f (m + 1)) := by
        ext z
        simp only [Set.mem_iUnion, Set.mem_Iio, exists_prop, Set.mem_union]
        constructor
        · rintro ⟨i, hi, hz⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
          exacts [Or.inl ⟨i, h, hz⟩, Or.inr hz]
        · rintro (⟨i, hi, hz⟩ | hz)
          exacts [⟨i, by omega, hz⟩, ⟨m, by omega, hz⟩]
      rw [hsplit, ih hm fun i hi => hmono i (by omega),
        Set.Icc_union_Icc_eq_Icc (chain_le_of_le hmono 0 m (by omega) (by omega))
          (hmono m (by omega))]

/-- A run of horizontal grid edges occupies the whole horizontal segment. -/
theorem iUnion_gridHEdge_seg {xc yc : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hmono : ∀ i, i < m → xc i ≤ xc (i + 1)) (j : ℕ) :
    (⋃ i ∈ Set.Iio m, (gridHEdge xc yc i j).seg)
      = segment ℝ (gridPt xc yc 0 j) (gridPt xc yc m j) := by
  have h0m : xc 0 ≤ xc m := chain_le_of_le hmono 0 m (by omega) le_rfl
  ext z
  simp only [gridHEdge, gridPt, Piece.seg, Set.mem_iUnion, Set.mem_Iio, exists_prop,
    mem_segment_horiz]
  constructor
  · rintro ⟨i, hi, hz1, hz0⟩
    refine ⟨hz1, ?_⟩
    rw [segment_eq_Icc (hmono i hi)] at hz0
    rw [segment_eq_Icc h0m]
    exact Set.Icc_subset_Icc (chain_le_of_le hmono 0 i (by omega) (by omega))
      (chain_le_of_le hmono (i + 1) m (by omega) (by omega)) hz0
  · rintro ⟨hz1, hz0⟩
    rw [segment_eq_Icc h0m, ← iUnion_Icc_chain m hm hmono] at hz0
    simp only [Set.mem_iUnion, Set.mem_Iio, exists_prop] at hz0
    obtain ⟨i, hi, hz⟩ := hz0
    exact ⟨i, hi, hz1, by rw [segment_eq_Icc (hmono i hi)]; exact hz⟩

/-- A run of vertical grid edges occupies the whole vertical segment. -/
theorem iUnion_gridVEdge_seg {xc yc : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hmono : ∀ j, j < n → yc j ≤ yc (j + 1)) (i : ℕ) :
    (⋃ j ∈ Set.Iio n, (gridVEdge xc yc i j).seg)
      = segment ℝ (gridPt xc yc i 0) (gridPt xc yc i n) := by
  have h0n : yc 0 ≤ yc n := chain_le_of_le hmono 0 n (by omega) le_rfl
  ext z
  simp only [gridVEdge, gridPt, Piece.seg, Set.mem_iUnion, Set.mem_Iio, exists_prop,
    mem_segment_vert]
  constructor
  · rintro ⟨j, hj, hz0, hz1⟩
    refine ⟨hz0, ?_⟩
    rw [segment_eq_Icc (hmono j hj)] at hz1
    rw [segment_eq_Icc h0n]
    exact Set.Icc_subset_Icc (chain_le_of_le hmono 0 j (by omega) (by omega))
      (chain_le_of_le hmono (j + 1) n (by omega) (by omega)) hz1
  · rintro ⟨hz0, hz1⟩
    rw [segment_eq_Icc h0n, ← iUnion_Icc_chain n hn hmono] at hz1
    simp only [Set.mem_iUnion, Set.mem_Iio, exists_prop] at hz1
    obtain ⟨j, hj, hz⟩ := hz1
    exact ⟨j, hj, hz0, by rw [segment_eq_Icc (hmono j hj)]; exact hz⟩

/-- **What the outer cycle occupies**: the frame of the bounding rectangle, as the union of its
four sides. -/
theorem edgesCover_gridBoundary {xc yc : ℕ → ℝ} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hxmono : ∀ i, i < m → xc i ≤ xc (i + 1)) (hymono : ∀ j, j < n → yc j ≤ yc (j + 1)) :
    Graph.edgesCover segmentDrawing
        (gridBoundaryLast xc yc m n :: gridBoundaryDetour xc yc m n)
      = (segment ℝ (gridPt xc yc 0 0) (gridPt xc yc m 0) ∪
          segment ℝ (gridPt xc yc m 0) (gridPt xc yc m n)) ∪
        (segment ℝ (gridPt xc yc 0 n) (gridPt xc yc m n) ∪
          segment ℝ (gridPt xc yc 0 0) (gridPt xc yc 0 n)) := by
  rw [edgesCover_gridBoundary_eq_iUnion _ _ (by omega), iUnion_gridBoundaryEdge _ _ hm hn,
    iUnion_gridHEdge_seg hm hxmono 0, iUnion_gridHEdge_seg hm hxmono n,
    iUnion_gridVEdge_seg hn hymono m, iUnion_gridVEdge_seg hn hymono 0]

/-- **The outer cycle of a grid on `[-1,1]²` occupies exactly `S`.** This is the missing half of
`prop:anchored-square-mesh` clause 3: not "the edges lying on `S` cover `S`", but "`S` is the
realisation of a distinguished cycle of the graph", which is the form
`thm:finite-transfer`(b) consumes. -/
theorem edgesCover_gridBoundary_modelCurve {xc yc : ℕ → ℝ} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hxmono : ∀ i, i < m → xc i ≤ xc (i + 1)) (hymono : ∀ j, j < n → yc j ≤ yc (j + 1))
    (hx0 : xc 0 = -1) (hxm : xc m = 1) (hy0 : yc 0 = -1) (hyn : yc n = 1) :
    Graph.edgesCover segmentDrawing
        (gridBoundaryLast xc yc m n :: gridBoundaryDetour xc yc m n) = modelCurve := by
  have hcov : cover (ringPieces 1) = modelCurve := by
    rw [cover_ringPieces zero_le_one, ringSet_one]
  rw [edgesCover_gridBoundary hm hn hxmono hymono, ← hcov]
  simp only [ringPieces, cover_cons, cover_nil, Set.union_empty, Piece.seg, gridPt, hx0, hxm,
    hy0, hyn]
  rw [segment_symm ℝ (Plane.mk (1 : ℝ) (1 : ℝ)) (Plane.mk (-1 : ℝ) (1 : ℝ)),
    segment_symm ℝ (Plane.mk (-1 : ℝ) (1 : ℝ)) (Plane.mk (-1 : ℝ) (-1 : ℝ))]
  ext z
  simp only [Set.mem_union]
  tauto

/-- **The distinguished outer cycle of the grid on `[-1,1]²`**, both halves at once: it is a
cycle of the grid graph, and what it occupies is `S`. -/
theorem gridGraph_outer_cycle {xc yc : ℕ → ℝ} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hx : Set.InjOn xc (Set.Iic m)) (hy : Set.InjOn yc (Set.Iic n))
    (hxmono : ∀ i, i < m → xc i ≤ xc (i + 1)) (hymono : ∀ j, j < n → yc j ≤ yc (j + 1))
    (hx0 : xc 0 = -1) (hxm : xc m = 1) (hy0 : yc 0 = -1) (hyn : yc n = 1) :
    (gridGraph xc yc m n).IsCycleThrough (gridBoundaryLast xc yc m n)
        (gridBoundaryPt xc yc m n 0) (gridBoundaryPt xc yc m n (2 * m + 2 * n - 1))
        (gridBoundaryDetour xc yc m n) ∧
      Graph.edgesCover segmentDrawing
        (gridBoundaryLast xc yc m n :: gridBoundaryDetour xc yc m n) = modelCurve :=
  ⟨gridGraph_isCycleThrough_boundary hm hn hx hy,
    edgesCover_gridBoundary_modelCurve hm hn hxmono hymono hx0 hxm hy0 hyn⟩

/-! ### The grid is a plane graph

Sorted coordinates make the drawing clause a coordinate computation. A point of a horizontal
grid edge has the row's `y`-coordinate and an `x`-coordinate in one closed coordinate interval;
strict monotonicity turns "`xc a` lies in `[xc i, xc (i+1)]`" into "`a = i` or `a = i+1`", and
that single step settles both remaining clauses of `Graph.IsDrawing`. -/

theorem coord_le_of_idx_le {f : ℕ → ℝ} {N : ℕ} (hf : StrictMonoOn f (Set.Iic N)) {a b : ℕ}
    (ha : a ≤ N) (hb : b ≤ N) (h : a ≤ b) : f a ≤ f b := by
  rcases eq_or_lt_of_le h with rfl | h'
  · exact le_rfl
  · exact (hf ha hb h').le

theorem idx_le_of_coord_le {f : ℕ → ℝ} {N : ℕ} (hf : StrictMonoOn f (Set.Iic N)) {a b : ℕ}
    (ha : a ≤ N) (hb : b ≤ N) (h : f a ≤ f b) : a ≤ b := by
  by_contra hcon
  exact absurd (hf hb ha (by omega)) (by simpa using h)

/-- **Reading an index off a coordinate.** -/
theorem idx_of_coord_mem {f : ℕ → ℝ} {N : ℕ} (hf : StrictMonoOn f (Set.Iic N)) {a i : ℕ}
    (ha : a ≤ N) (hi : i + 1 ≤ N) (h₁ : f i ≤ f a) (h₂ : f a ≤ f (i + 1)) :
    a = i ∨ a = i + 1 := by
  have := idx_le_of_coord_le hf (by omega) ha h₁
  have := idx_le_of_coord_le hf ha hi h₂
  omega

theorem mem_gridHEdge_seg_iff {xc yc : ℕ → ℝ} {i j : ℕ} {z : Plane} :
    z ∈ (gridHEdge xc yc i j).seg ↔ z 1 = yc j ∧ z 0 ∈ segment ℝ (xc i) (xc (i + 1)) :=
  mem_segment_horiz

theorem mem_gridVEdge_seg_iff {xc yc : ℕ → ℝ} {i j : ℕ} {z : Plane} :
    z ∈ (gridVEdge xc yc i j).seg ↔ z 0 = xc i ∧ z 1 ∈ segment ℝ (yc j) (yc (j + 1)) :=
  mem_segment_vert

variable {xc yc : ℕ → ℝ} {m n : ℕ}

/-- A grid edge is nondegenerate: its two ends differ in one coordinate. -/
theorem gridEdges_nondeg (hxs : StrictMonoOn xc (Set.Iic m)) (hys : StrictMonoOn yc (Set.Iic n))
    (hm : 1 ≤ m) (hn : 1 ≤ n) {P : Piece} (hP : P ∈ gridEdges xc yc m n) : P.Nondeg := by
  rcases (mem_gridEdges_iff hm hn).1 hP with ⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩
  · exact gridPt_ne_of_fst
      (ne_of_lt (hxs (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) (by omega)))
  · exact gridPt_ne_of_snd
      (ne_of_lt (hys (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) (by omega)))

/-- A grid point on a grid edge is one of that edge's two ends. -/
theorem end_of_gridPt_mem_seg (hxs : StrictMonoOn xc (Set.Iic m))
    (hys : StrictMonoOn yc (Set.Iic n)) (hm : 1 ≤ m) (hn : 1 ≤ n) {P : Piece}
    (hP : P ∈ gridEdges xc yc m n) {a b : ℕ} (ha : a ≤ m) (hb : b ≤ n)
    (hmem : gridPt xc yc a b ∈ P.seg) : gridPt xc yc a b = P.1 ∨ gridPt xc yc a b = P.2 := by
  rcases (mem_gridEdges_iff hm hn).1 hP with ⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩
  · obtain ⟨hz1, hz0⟩ := mem_gridHEdge_seg_iff.1 hmem
    simp only [gridPt, Plane.mk_one, Plane.mk_zero] at hz1 hz0
    obtain rfl : b = j := hys.injOn hb hj hz1
    rw [segment_eq_Icc (coord_le_of_idx_le hxs (by omega) (by omega) (by omega))] at hz0
    rcases idx_of_coord_mem hxs ha (by omega) hz0.1 hz0.2 with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  · obtain ⟨hz0, hz1⟩ := mem_gridVEdge_seg_iff.1 hmem
    simp only [gridPt, Plane.mk_one, Plane.mk_zero] at hz1 hz0
    obtain rfl : a = i := hxs.injOn ha hi hz0
    rw [segment_eq_Icc (coord_le_of_idx_le hys (by omega) (by omega) (by omega))] at hz1
    rcases idx_of_coord_mem hys hb (by omega) hz1.1 hz1.2 with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]

/-- **A point on two grid edges is a grid point on both.** The heart of the drawing clause:
two grid segments cross only where a coordinate of one is pinned by the other. -/
theorem gridPt_of_mem_two_edges (hxs : StrictMonoOn xc (Set.Iic m))
    (hys : StrictMonoOn yc (Set.Iic n)) (hm : 1 ≤ m) (hn : 1 ≤ n) {P Q : Piece}
    (hP : P ∈ gridEdges xc yc m n) (hQ : Q ∈ gridEdges xc yc m n) (hPQ : P ≠ Q) {z : Plane}
    (hzP : z ∈ P.seg) (hzQ : z ∈ Q.seg) :
    ∃ a ≤ m, ∃ b ≤ n, z = gridPt xc yc a b := by
  -- an equal-direction pair: two rows or two columns, meeting at one shared coordinate
  have same : ∀ (f : ℕ → ℝ) (N i i' : ℕ), StrictMonoOn f (Set.Iic N) → i + 1 ≤ N → i' + 1 ≤ N →
      i ≠ i' → ∀ c : ℝ, c ∈ segment ℝ (f i) (f (i + 1)) → c ∈ segment ℝ (f i') (f (i' + 1)) →
      ∃ k ≤ N, c = f k := by
    intro f N i i' hf hi hi' hne c hc hc'
    rw [segment_eq_Icc (coord_le_of_idx_le hf (by omega) (by omega) (by omega))] at hc
    rw [segment_eq_Icc (coord_le_of_idx_le hf (by omega) (by omega) (by omega))] at hc'
    rcases lt_or_gt_of_ne hne with h | h
    · -- `i` is to the left: the two intervals can only touch at `f (i+1)`
      refine ⟨i + 1, hi, le_antisymm hc.2 ?_⟩
      exact le_trans (coord_le_of_idx_le hf (by omega) (by omega) (by omega)) hc'.1
    · refine ⟨i, by omega, le_antisymm ?_ hc.1⟩
      exact le_trans hc'.2 (coord_le_of_idx_le hf (by omega) (by omega) (by omega))
  rcases (mem_gridEdges_iff hm hn).1 hP with ⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩ <;>
    rcases (mem_gridEdges_iff hm hn).1 hQ with ⟨i', hi', j', hj', rfl⟩ | ⟨i', hi', j', hj', rfl⟩
  · obtain ⟨hz1, hz0⟩ := mem_gridHEdge_seg_iff.1 hzP
    obtain ⟨hz1', hz0'⟩ := mem_gridHEdge_seg_iff.1 hzQ
    obtain rfl : j = j' := hys.injOn hj hj' (hz1 ▸ hz1')
    have hii : i ≠ i' := by rintro rfl; exact hPQ rfl
    obtain ⟨k, hk, hck⟩ := same xc m i i' hxs (by omega) (by omega) hii _ hz0 hz0'
    exact ⟨k, hk, j, hj, plane_eq_of_coords (by simpa [gridPt] using hck)
      (by simpa [gridPt] using hz1)⟩
  · obtain ⟨hz1, hz0⟩ := mem_gridHEdge_seg_iff.1 hzP
    obtain ⟨hz0', hz1'⟩ := mem_gridVEdge_seg_iff.1 hzQ
    exact ⟨i', hi', j, hj, plane_eq_of_coords (by simpa [gridPt] using hz0')
      (by simpa [gridPt] using hz1)⟩
  · obtain ⟨hz0, hz1⟩ := mem_gridVEdge_seg_iff.1 hzP
    obtain ⟨hz1', hz0'⟩ := mem_gridHEdge_seg_iff.1 hzQ
    exact ⟨i, hi, j', hj', plane_eq_of_coords (by simpa [gridPt] using hz0)
      (by simpa [gridPt] using hz1')⟩
  · obtain ⟨hz0, hz1⟩ := mem_gridVEdge_seg_iff.1 hzP
    obtain ⟨hz0', hz1'⟩ := mem_gridVEdge_seg_iff.1 hzQ
    obtain rfl : i = i' := hxs.injOn hi hi' (hz0 ▸ hz0')
    have hjj : j ≠ j' := by rintro rfl; exact hPQ rfl
    obtain ⟨k, hk, hck⟩ := same yc n j j' hys (by omega) (by omega) hjj _ hz1 hz1'
    exact ⟨i, hi, k, hk, plane_eq_of_coords (by simpa [gridPt] using hz0)
      (by simpa [gridPt] using hck)⟩

/-- **The grid is a plane graph**, drawn with straight edges. -/
theorem gridGraph_isDrawing (hxs : StrictMonoOn xc (Set.Iic m))
    (hys : StrictMonoOn yc (Set.Iic n)) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Graph.IsDrawing (gridGraph xc yc m n) segmentDrawing := by
  refine ⟨?_, ?_, ?_⟩
  · intro P hP
    have hne : P.Nondeg := gridEdges_nondeg hxs hys hm hn hP
    refine ⟨AffineMap.lineMap_continuous.continuousOn, injOn_lineMap hne, ?_⟩
    have h0 : segmentDrawing P 0 = P.1 := by simp [segmentDrawing]
    have h1 : segmentDrawing P 1 = P.2 := by simp [segmentDrawing]
    rw [h0, h1]
    exact pieceListGraph_isLink_self hP
  · rintro P x y v ⟨hP, hxy⟩ hv hvarc
    rw [edgeArc_segmentDrawing] at hvarc
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_vertexSet_gridGraph_iff hm hn).1 hv
    have hend := end_of_gridPt_mem_seg hxs hys hm hn hP ha hb hvarc
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hend
    · exact hend.symm
  · intro P Q hP hQ hPQ p hpP hpQ
    rw [edgeArc_segmentDrawing] at hpP hpQ
    obtain ⟨a, ha, b, hb, rfl⟩ := gridPt_of_mem_two_edges hxs hys hm hn hP hQ hPQ hpP hpQ
    have hvert : gridPt xc yc a b ∈ V(gridGraph xc yc m n) :=
      (mem_vertexSet_gridGraph_iff hm hn).2 ⟨a, ha, b, hb, rfl⟩
    exact ⟨hvert, pieceListGraph_inc hP (end_of_gridPt_mem_seg hxs hys hm hn hP ha hb hpP),
      pieceListGraph_inc hQ (end_of_gridPt_mem_seg hxs hys hm hn hQ ha hb hpQ)⟩

/-- **The outer cycle is a Jordan curve.** Now that the grid is a plane graph this is
`Graph.IsDrawing.cycle_isJordanCurve` applied to the boundary cycle. -/
theorem gridBoundary_isJordanCurve (hxs : StrictMonoOn xc (Set.Iic m))
    (hys : StrictMonoOn yc (Set.Iic n)) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    IsJordanCurve (Graph.edgesCover segmentDrawing
      (gridBoundaryLast xc yc m n :: gridBoundaryDetour xc yc m n)) :=
  (gridGraph_isDrawing hxs hys hm hn).cycle_isJordanCurve
    (gridGraph_isCycleThrough_boundary hm hn hxs.injOn hys.injOn)

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/SquareMeshConnected.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/SquareMeshFixed.lean ======
section


/-!
# The anchored square mesh: the three gaps an audit found

`Schoenflies/SquareMesh.lean` and `Schoenflies/SquareMeshConnected.lean` deliver
`prop:anchored-square-mesh` between them. An adversarial audit of the second found three real
gaps; this module closes what can be closed and states, as explicit hypotheses, what cannot.

## Gap 3 — the dropped subdivision step

The blueprint proves the inner grid 2-connected "by the same ear construction used for `K`,
together with `lem:subdivision-ear-preserve`". `SquareMeshConnected.gridGraph_isTwoConnected`
supplies the ear half (as a chain of `Graph.IsTwoConnected.union`s) and **drops the
subdivision half entirely** — yet the mesh subdivides the grid, at the four corners of the
inner square, at every point `λ zᵢ`, and at every crossing the overlay finds. A grid that is
2-connected before subdivision and unproved after it is of no use to the proposition.

`pieceListGraph_subdivide_isTwoConnected` is the missing half, in the vocabulary of
`Schoenflies/Subdivide.lean`: subdividing a list of segments whose graph is 2-connected, at
any list of points that cut it *cleanly* (`CleanCut`: each point interior to at most one
segment, and interior to none once it is an end of one), leaves the graph 2-connected. It is
`Graph.IsTwoConnected.replace_edge_by_path` — `lem:subdivision-ear-preserve` (a) — iterated,
with the two-edge replacement path built by `isPathGraph_pair`.

For a grid the cleanliness hypothesis is **free**: two distinct grid edges meet only at a grid
point, and a grid point interior to a grid edge does not exist. So
`gridGraph_subdivide_isTwoConnected` has no hypothesis on the points at all.

## Gap 2 — the outer cycle was instantiated at the wrong square

`SquareMeshConnected.edgesCover_gridBoundary_modelCurve` pins the grid to `xc 0 = -1`,
`xc m = 1`, `yc 0 = -1`, `yc n = 1`: a grid spanning **all** of `Q`, whose boundary cycle is
`S`. The audit says such a grid cannot be the mesh, and it is right. The obstruction is
`gridGraph_full_square_aligned_ends` below: for `0 < i < m` the two grid points `(xc i, -1)`
and `(xc i, 1)` both lie on `S` and both carry an internal edge — the vertical edges at the
bottom and top of the column `i` — neither of which lies on `S`. Clause 3 of the proposition
then demands that *both* be fresh points of `u(𝒜)`, and clause 2 demands a grid line through
every old boundary vertex, which manufactures such a pair on the opposite side. Nothing about
`u(𝒜)` supplies pairs of points with a common coordinate: it is merely dense. The theorem is
true; the *instantiation* is wrong.

The blueprint's grid fills the **inner** square `λQ`, `λ < 1`, which touches `S` nowhere;
`edgesCover_gridBoundary_ringSet` is the corrected statement — the boundary cycle of a grid on
`[-r, r]²` occupies `ringSet r` — and `gridGraph_inner_cycle` packages it with the
disjointness from `S` that makes the freshness clauses vacuous for the grid.

## Gap 1 — nothing was proved about `squareMesh` itself

`squareMesh δ fresh anchors` is `overlayGraph` applied to the mesh segments and to a list of
cut points obtained from `exists_cut_points` **by choice**. Its edges are the pieces of a
subdivision nobody can enumerate, so no clause about *its* combinatorics follows from the grid
results, which are about a different graph.

One general fact about `overlayGraph` is missing, and it is stated here as the explicit
hypothesis `SubdividesToPath`: *the overlay edges lying inside a source segment are exactly the
edges of a path of the overlay from one end of that segment to the other.* That is a statement
about `Schoenflies.overlayGraph` and `Schoenflies.subdivide` alone — believed, and
dischargeable, since the pieces of the subdivision of a segment have pairwise disjoint interiors
and cover it, so the distance from one end orders them into a chain. It is not a restatement of
any goal here: the whole content below is the *assembly*, which the hypothesis does not contain.

From it:

* `meshGraph_outer_cycle` / `squareMesh_outer_cycle_of_subdividesToPath` — clause 3 **as a
  cycle**, for the mesh
  itself. The four sides of the outer ring are four overlay paths; three concatenations
  (`Graph.IsPath.append_of_disjoint`) glue them into one path once round `S`, and the first step
  of the *reversed* fourth side is peeled off to close the cycle. The result is a
  `Graph.IsLongCycle` of the mesh whose edges occupy exactly `modelCurve`.
* `squareMesh_outer_cycleGraph_isTwoConnected_of_subdividesToPath` — hence the outer ring is a
  2-connected subgraph
  of the mesh, which is the first step of the blueprint's assembly of clause 5.

**Full 2-connectivity of `squareMesh` is NOT proved here, and is not assumed either.** What
remains is the rest of that assembly: the inner rings as cycles (the same argument, with
`ringPieces r` in place of `ringPieces 1`), the crossing points `r • z` as vertices (which needs
the `MeetsAreCut` clause of `meshPoints`), and then each spoke segment between consecutive rings
attached as an ear — for which one also needs the two arcs of an already-built cycle between two
of its vertices. None of that is short.

The degeneracy the audit asked about is settled, with a proof rather than an assertion:
`not_isTwoConnected_squareMesh_of_fresh_nil`. With no fresh point the mesh is
`meshCount δ ≥ 2` disjoint concentric frames and is not even connected, so clause 5 is **false**
as stated for `squareMesh δ [] anchors`. With exactly one fresh point it is connected but every
interior vertex of the single spoke is a cut vertex; that case is discussed in the section
docstring and not formalised. Every statement of clause 5 for the mesh must therefore carry a
hypothesis giving two distinct fresh points.

## Blueprint

* `lem:subdivision-ear-preserve` — `isPathGraph_pair`, `pieceListGraph_splitAllAt_eq`,
  `pieceListGraph_splitAllAt_isTwoConnected`, `pieceListGraph_subdivide_isTwoConnected`.
* `prop:anchored-square-mesh`, clause 5 for the inner grid, **after** subdivision —
  `gridGraph_subdivide_isTwoConnected`.
* `prop:anchored-square-mesh`, clause 3 for the inner grid at the right radius —
  `edgesCover_gridBoundary_ringSet`, `gridGraph_inner_cycle`.
* `prop:anchored-square-mesh`, clauses 3 and 4, the obstruction to a grid on all of `Q` —
  `gridGraph_full_square_aligned_ends`.
* `prop:anchored-square-mesh`, clause 3 as a cycle, for the mesh — `SubdividesToPath`,
  `meshGraph_outer_cycle`, `squareMesh_outer_cycle_of_subdividesToPath`.
* `prop:anchored-square-mesh`, clause 5, the first step for the mesh and the degenerate case —
  `squareMesh_outer_cycleGraph_isTwoConnected_of_subdividesToPath`,
  `not_isTwoConnected_squareMesh_of_fresh_nil`.
* `lem:union-two-connected` is *not* used here; the assembly that would use it is the part left
  open.
-/

open Metric Set
open scoped Graph

namespace Schoenflies

/-! ### A two-edge path graph

The replacement path of a single subdivision: one new vertex `q` between the two ends of the
segment being cut. `Graph.IsTwoConnected.replace_edge_by_path` takes a path of any length, so
this is the only shape needed. -/

theorem pieceListGraph_inc_iff {l : List Piece} {P : Piece} {v : Plane} :
    (pieceListGraph l).Inc P v ↔ P ∈ l ∧ (v = P.1 ∨ v = P.2) := by
  constructor
  · rintro ⟨y, hP, h⟩
    exact ⟨hP, by tauto⟩
  · rintro ⟨hP, h⟩
    exact pieceListGraph_inc hP h

theorem endSet_pair (a q b : Plane) : endSet [((a, q) : Piece), (q, b)] = {a, q, b} := by
  ext x
  simp only [endSet, mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨P, hP, hx⟩
    rcases hP with rfl | rfl <;> simp only [] at hx <;> tauto
  · intro hx
    rcases hx with hx | hx | hx
    exacts [⟨(a, q), Or.inl rfl, Or.inl hx⟩, ⟨(a, q), Or.inl rfl, Or.inr hx⟩,
      ⟨(q, b), Or.inr rfl, Or.inr hx⟩]

theorem coveredVertices_pair (a q b : Plane) :
    (pieceListGraph [((a, q) : Piece), (q, b)]).coveredVertices [((a, q) : Piece), (q, b)]
      = {a, q, b} := by
  ext x
  simp only [Graph.mem_coveredVertices_iff, List.mem_cons, List.not_mem_nil, or_false,
    mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨e, he, hinc⟩
    obtain ⟨-, hx⟩ := pieceListGraph_inc_iff.1 hinc
    rcases he with rfl | rfl <;> simp only [] at hx <;> tauto
  · intro hx
    have h₁ : ((a, q) : Piece) ∈ [((a, q) : Piece), (q, b)] := by simp
    have h₂ : ((q, b) : Piece) ∈ [((a, q) : Piece), (q, b)] := by simp
    rcases hx with hx | hx | hx
    exacts [⟨(a, q), Or.inl rfl, pieceListGraph_inc h₁ (Or.inl hx)⟩,
      ⟨(a, q), Or.inl rfl, pieceListGraph_inc h₁ (Or.inr hx)⟩,
      ⟨(q, b), Or.inr rfl, pieceListGraph_inc h₂ (Or.inr hx)⟩]

/-- **The two halves of a cut segment form a path graph.** -/
theorem isPathGraph_pair {a q b : Plane} (haq : a ≠ q) (hqb : q ≠ b) (hab : a ≠ b) :
    (pieceListGraph [(a, q), (q, b)]).IsPathGraph a [(a, q), (q, b)] b := by
  have h₁ : ((a, q) : Piece) ∈ [((a, q) : Piece), (q, b)] := by simp
  have h₂ : ((q, b) : Piece) ∈ [((a, q) : Piece), (q, b)] := by simp
  have hlink₁ := pieceListGraph_isLink_self h₁
  have hlink₂ := pieceListGraph_isLink_self h₂
  -- the vertices the second step visits are exactly `q` and `b`
  have hcov : (pieceListGraph [((a, q) : Piece), (q, b)]).coveredVertices [((q, b) : Piece)]
      = {q, b} := by
    ext x
    simp only [Graph.mem_coveredVertices_iff, List.mem_singleton, mem_insert_iff,
      mem_singleton_iff]
    constructor
    · rintro ⟨e, rfl, hinc⟩
      obtain ⟨-, hx⟩ := pieceListGraph_inc_iff.1 hinc
      simpa only [] using hx
    · intro hx
      rcases hx with hx | hx
      exacts [⟨(q, b), rfl, pieceListGraph_inc h₂ (Or.inl hx)⟩,
        ⟨(q, b), rfl, pieceListGraph_inc h₂ (Or.inr hx)⟩]
  have hpath : (pieceListGraph [((a, q) : Piece), (q, b)]).IsPath a [(a, q), (q, b)] b := by
    refine Graph.IsPath.cons hlink₁ (Graph.IsPath.single hlink₂ hqb) ?_
    rw [Graph.walkVertices, hcov]
    simp only [mem_insert_iff, mem_singleton_iff]
    push Not
    exact ⟨haq, haq, hab⟩
  refine ⟨hpath, rfl, ?_⟩
  rw [pieceListGraph_vertexSet, endSet_pair, Graph.walkVertices, coveredVertices_pair]
  simp

/-! ### Cutting a list of segments cleanly

`splitAllAt q l` cuts **every** piece of `l` that has `q` in its interior. To read the result
as one subdivision of one edge — which is what `lem:subdivision-ear-preserve` is about — the
point must be interior to at most one piece; and to keep the replacement path's middle vertex
new, the point must not already be an end. A point that is interior to no piece cuts nothing
at all, and is harmless. -/

/-- `q` cuts the list `l` cleanly: it is interior to at most one piece, and either it is
interior to none or it is an end of none.

Both branches of the disjunction occur in the intended use: a point of the cut list that has
already been cut out is interior to nothing, and a point not yet used is an end of nothing. -/
def CleanCut (l : List Piece) (q : Plane) : Prop :=
  (∀ R ∈ l, ∀ S ∈ l, q ∈ R.interior → q ∈ S.interior → R = S) ∧
    ((∀ R ∈ l, q ∉ R.interior) ∨ q ∉ endSet l)

theorem CleanCut.of_no_interior {l : List Piece} {q : Plane} (h : ∀ R ∈ l, q ∉ R.interior) :
    CleanCut l q :=
  ⟨fun R hR _ _ hq _ => absurd hq (h R hR), Or.inl h⟩

/-- **The two halves of a cut segment have disjoint interiors.** The distance from the left
end is a faithful coordinate along the segment (`Schoenflies/SegmentOrder.lean`), and it is
`< dist a p` on one half and `> dist a p` on the other. -/
theorem openSegment_halves_disjoint {a b p x : Plane} (hab : a ≠ b)
    (hp : p ∈ openSegment ℝ a b) (h₁ : x ∈ openSegment ℝ a p) (h₂ : x ∈ openSegment ℝ p b) :
    False := by
  have hpseg : p ∈ segment ℝ a b := openSegment_subset_segment ℝ _ _ hp
  have hap : a ≠ p := by
    rintro rfl
    exact hab (left_mem_openSegment_iff.1 hp)
  have hpb : p ≠ b := by
    rintro rfl
    exact hab (right_mem_openSegment_iff.1 hp)
  have hle : dist a p ≤ dist a b :=
    (dist_le_of_mem_segment hab (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
      (by simp) hpseg).2
  have hlt₁ := dist_lt_of_mem_openSegment hab (left_mem_segment ℝ a b) hpseg hap (by simp) h₁
  have hlt₂ :=
    dist_lt_of_mem_openSegment hab hpseg (right_mem_segment ℝ a b) hpb hle h₂
  linarith [hlt₁.2, hlt₂.1]

/-- Splitting at a point that is interior to nothing changes the list not at all. -/
theorem splitAllAt_eq_self {l : List Piece} {q : Plane} (h : ∀ R ∈ l, q ∉ R.interior) :
    splitAllAt q l = l := by
  induction l with
  | nil => rfl
  | cons R l ih =>
    rw [splitAllAt, List.flatMap_cons, splitAt, ite_eq_right (h R (List.mem_cons_self ..))]
    rw [show l.flatMap (splitAt q) = splitAllAt q l from rfl,
      ih fun S hS => h S (List.mem_cons_of_mem _ hS)]
    rfl

/-- The members of a split list: everything but the cut piece, and the cut piece's two
halves. -/
theorem mem_splitAllAt_iff {l : List Piece} {P R : Piece} {q : Plane} (hP : P ∈ l)
    (hq : q ∈ P.interior) (huniq : ∀ S ∈ l, q ∈ S.interior → S = P) :
    R ∈ splitAllAt q l ↔ (R ∈ l ∧ R ≠ P) ∨ R ∈ [((P.1, q) : Piece), (q, P.2)] := by
  classical
  constructor
  · intro hR
    obtain ⟨S, hS, hRS⟩ := List.mem_flatMap.1 hR
    by_cases hqS : q ∈ S.interior
    · obtain rfl := huniq S hS hqS
      rw [splitAt, ite_eq_left hqS] at hRS
      exact Or.inr hRS
    · rw [splitAt, ite_eq_right hqS] at hRS
      obtain rfl : R = S := List.mem_singleton.1 hRS
      exact Or.inl ⟨hS, fun h => hqS (h ▸ hq)⟩
  · rintro (⟨hR, hRP⟩ | hR)
    · have hqR : q ∉ R.interior := fun h => hRP (huniq R hR h)
      exact List.mem_flatMap.2 ⟨R, hR, by rw [splitAt, ite_eq_right hqR]; simp⟩
    · exact List.mem_flatMap.2 ⟨P, hP, by rw [splitAt, ite_eq_left hq]; exact hR⟩

/-- The ends of a split list: the old ends and the cut point. -/
theorem endSet_splitAllAt {l : List Piece} {P : Piece} {q : Plane} (hP : P ∈ l)
    (hq : q ∈ P.interior) (huniq : ∀ S ∈ l, q ∈ S.interior → S = P) :
    endSet (splitAllAt q l) = endSet l ∪ {q} := by
  ext v
  simp only [endSet, mem_ofPred_eq, mem_union, mem_singleton_iff]
  constructor
  · rintro ⟨R, hR, hv⟩
    rcases (mem_splitAllAt_iff hP hq huniq).1 hR with ⟨hRl, -⟩ | hR2
    · exact Or.inl ⟨R, hRl, hv⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hR2
      rcases hR2 with rfl | rfl <;> rcases hv with rfl | rfl
      exacts [Or.inl ⟨P, hP, Or.inl rfl⟩, Or.inr rfl, Or.inr rfl, Or.inl ⟨P, hP, Or.inr rfl⟩]
  · have hleft : ((P.1, q) : Piece) ∈ splitAllAt q l :=
      (mem_splitAllAt_iff hP hq huniq).2 (Or.inr (by simp))
    have hright : ((q, P.2) : Piece) ∈ splitAllAt q l :=
      (mem_splitAllAt_iff hP hq huniq).2 (Or.inr (by simp))
    rintro (⟨R, hR, hv⟩ | hvq)
    · by_cases hRP : R = P
      · subst hRP
        rcases hv with rfl | rfl
        exacts [⟨(R.1, q), hleft, Or.inl rfl⟩, ⟨(q, R.2), hright, Or.inr rfl⟩]
      · exact ⟨R, (mem_splitAllAt_iff hP hq huniq).2 (Or.inl ⟨hR, hRP⟩), hv⟩
    · exact ⟨(P.1, q), hleft, Or.inr hvq⟩

/-- **One cut, as a replacement of one edge by a two-edge path.** -/
theorem pieceListGraph_splitAllAt_eq {l : List Piece} {P : Piece} {q : Plane} (hP : P ∈ l)
    (hq : q ∈ P.interior) (huniq : ∀ S ∈ l, q ∈ S.interior → S = P) :
    pieceListGraph (splitAllAt q l)
      = ((pieceListGraph l).deleteEdges {P}).union (pieceListGraph [(P.1, q), (q, P.2)]) := by
  have hVsplit : endSet (splitAllAt q l) = endSet l ∪ {q} := endSet_splitAllAt hP hq huniq
  have hqmem : q ∈ endSet (splitAllAt q l) := by rw [hVsplit]; exact Or.inr rfl
  refine (Graph.eq_of_le_of_subset_subset (Graph.union_le ?_ ?_) ?_ ?_).symm
  · -- the untouched edges
    refine ⟨?_, ?_⟩
    · intro v hv
      rw [Graph.vertexSet_deleteEdges, pieceListGraph_vertexSet] at hv
      rw [pieceListGraph_vertexSet, hVsplit]
      exact mem_union_left _ hv
    · intro R x y hlink
      obtain ⟨⟨hRl, hends⟩, hRP⟩ :
          ((R ∈ l ∧ ((x = R.1 ∧ y = R.2) ∨ (x = R.2 ∧ y = R.1))) ∧ R ∉ ({P} : Set Piece)) := hlink
      exact ⟨(mem_splitAllAt_iff hP hq huniq).2
        (Or.inl ⟨hRl, by simpa using hRP⟩), hends⟩
  · exact pieceListGraph_mono fun R hR => (mem_splitAllAt_iff hP hq huniq).2 (Or.inr hR)
  · intro v hv
    rw [pieceListGraph_vertexSet, hVsplit] at hv
    rw [Graph.vertexSet_union, Graph.vertexSet_deleteEdges, pieceListGraph_vertexSet,
      pieceListGraph_vertexSet]
    rcases hv with hv | hv
    · exact Or.inl hv
    · exact Or.inr ⟨(P.1, q), by simp, Or.inr hv⟩
  · intro R hR
    rw [pieceListGraph_mem_edgeSet] at hR
    rcases (mem_splitAllAt_iff hP hq huniq).1 hR with ⟨hRl, hRP⟩ | hR2
    · exact Or.inl (Graph.mem_edgeSet_deleteEdges_iff.2 ⟨hRl, by simpa using hRP⟩)
    · exact Or.inr hR2

/-- **`lem:subdivision-ear-preserve`, one cut.** Cutting one segment of a 2-connected list of
segments at an interior point that is interior to no other segment and is an end of none
leaves the graph 2-connected. -/
theorem pieceListGraph_splitAllAt_isTwoConnected {l : List Piece} {P : Piece} {q : Plane}
    (hP : P ∈ l) (hnd : P.Nondeg) (hq : q ∈ P.interior)
    (huniq : ∀ S ∈ l, q ∈ S.interior → S = P) (hnew : q ∉ endSet l)
    (h2 : (pieceListGraph l).IsTwoConnected) :
    (pieceListGraph (splitAllAt q l)).IsTwoConnected := by
  have h1q : P.1 ≠ q := by
    intro h
    rw [← h] at hq
    exact hnd (left_mem_openSegment_iff.1 hq)
  have hq2 : q ≠ P.2 := by
    intro h
    rw [h] at hq
    exact hnd (right_mem_openSegment_iff.1 hq)
  rw [pieceListGraph_splitAllAt_eq hP hq huniq]
  refine h2.replace_edge_by_path (pieceListGraph_isLink_self hP) hnd ?_
    (isPathGraph_pair h1q hq2 hnd) ?_
  · -- no edge is shared: a half of `P` has `q` as an end, and `q` is an end of nothing in `l`
    intro R hR hR' x y
    exfalso
    simp only [pieceListGraph_mem_edgeSet, List.mem_cons, List.not_mem_nil, or_false] at hR'
    rw [Graph.mem_edgeSet_deleteEdges_iff, pieceListGraph_mem_edgeSet] at hR
    rcases hR' with rfl | rfl
    exacts [hnew ⟨_, hR.1, Or.inr rfl⟩, hnew ⟨_, hR.1, Or.inl rfl⟩]
  · rintro x ⟨R, hR, hx⟩ hx1 hx2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl <;> rcases hx with rfl | rfl
    exacts [absurd rfl hx1, hnew, hnew, absurd rfl hx2]

/-- Cleanliness survives a cut: interiors only shrink, and the only new end is the cut
point — which, after its own cut, is interior to nothing. -/
theorem CleanCut.splitAllAt {l : List Piece} {q q' : Plane} (hnd : ∀ R ∈ l, R.Nondeg)
    (hq : CleanCut l q) (hq' : CleanCut l q') : CleanCut (splitAllAt q' l) q := by
  classical
  by_cases hsame : q = q'
  · subst hsame
    exact CleanCut.of_no_interior (Schoenflies.splitAllAt_avoids q hnd)
  refine ⟨?_, ?_⟩
  · -- two pieces of the split list with `q` inside come from one piece of `l` …
    intro R hR S hS hqR hqS
    obtain ⟨R₀, hR₀, hRR₀⟩ := List.mem_flatMap.1 hR
    obtain ⟨S₀, hS₀, hSS₀⟩ := List.mem_flatMap.1 hS
    obtain rfl : R₀ = S₀ :=
      hq.1 R₀ hR₀ S₀ hS₀ (splitAt_interior_subset q' R₀ R hRR₀ hqR)
        (splitAt_interior_subset q' S₀ S hSS₀ hqS)
    -- … and the two halves of one piece have disjoint interiors
    by_cases hq'R : q' ∈ R₀.interior
    · rw [splitAt, ite_eq_left hq'R] at hRR₀ hSS₀
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hRR₀ hSS₀
      have hnd₀ : R₀.Nondeg := hnd R₀ hR₀
      rcases hRR₀ with rfl | rfl <;> rcases hSS₀ with rfl | rfl
      · rfl
      · exact absurd (openSegment_halves_disjoint hnd₀ hq'R hqR hqS) not_false
      · exact absurd (openSegment_halves_disjoint hnd₀ hq'R hqS hqR) not_false
      · rfl
    · rw [splitAt, ite_eq_right hq'R] at hRR₀ hSS₀
      rw [List.mem_singleton.1 hRR₀, List.mem_singleton.1 hSS₀]
  · rcases hq.2 with hnone | hend
    · exact Or.inl fun R hR => by
        obtain ⟨R₀, hR₀, hRR₀⟩ := List.mem_flatMap.1 hR
        exact fun hmem => hnone R₀ hR₀ (splitAt_interior_subset q' R₀ R hRR₀ hmem)
    · refine Or.inr fun hmem => ?_
      obtain ⟨R, hR, hv⟩ := hmem
      obtain ⟨R₀, hR₀, hRR₀⟩ := List.mem_flatMap.1 hR
      rcases splitAt_ends q' R₀ R hRR₀ q hv with h | h
      exacts [hsame h, hend ⟨R₀, hR₀, h⟩]

/-- **`lem:subdivision-ear-preserve`, the whole subdivision.** A list of segments whose graph
is 2-connected, subdivided at any list of points that cut it cleanly, still has a 2-connected
graph.

This is the half of the blueprint's inner-grid argument that `Schoenflies/SquareMeshConnected.lean`
dropped. -/
theorem pieceListGraph_subdivide_isTwoConnected : ∀ (points : List Plane) (l : List Piece),
    (∀ P ∈ l, P.Nondeg) → (∀ q ∈ points, CleanCut l q) →
      (pieceListGraph l).IsTwoConnected →
      (pieceListGraph (subdivide l points)).IsTwoConnected := by
  classical
  intro points
  induction points with
  | nil => exact fun l _ _ h2 => h2
  | cons q qs ih =>
    intro l hnd hclean h2
    rw [subdivide_cons]
    refine ih (splitAllAt q l) (splitAllAt_ne q hnd) ?_ ?_
    · exact fun q' hq' => (hclean q' (List.mem_cons_of_mem _ hq')).splitAllAt hnd
        (hclean q (List.mem_cons_self ..))
    · obtain ⟨huniq, hor⟩ := hclean q (List.mem_cons_self ..)
      rcases hor with hnone | hend
      · rw [splitAllAt_eq_self hnone]; exact h2
      · by_cases hex : ∃ P ∈ l, q ∈ P.interior
        · obtain ⟨P, hP, hqP⟩ := hex
          exact pieceListGraph_splitAllAt_isTwoConnected hP (hnd P hP) hqP
            (fun S hS hqS => huniq S hS P hP hqS hqP) hend h2
        · push Not at hex
          rw [splitAllAt_eq_self hex]; exact h2

/-! ### The inner grid, subdivided

For a grid the cleanliness hypothesis costs nothing. Two distinct grid edges meet only at a
grid point (`gridPt_of_mem_two_edges`), a grid point on a grid edge is an end of it
(`end_of_gridPt_mem_seg`), and an end of a nondegenerate segment is not interior to it. So
*every* point cuts the grid cleanly, and the subdivision theorem applies with no hypothesis on
the cut points at all. -/

/-- An end of a nondegenerate segment is not interior to it. -/
theorem notMem_interior_of_end {R : Piece} (hnd : R.Nondeg) {q : Plane} (h : q = R.1 ∨ q = R.2) :
    q ∉ R.interior := by
  rcases h with rfl | rfl
  · exact fun hmem => hnd (left_mem_openSegment_iff.1 hmem)
  · exact fun hmem => hnd (right_mem_openSegment_iff.1 hmem)

variable {xc yc : ℕ → ℝ} {m n : ℕ}

/-- **Every point cuts the grid cleanly.** -/
theorem cleanCut_gridEdges (hxs : StrictMonoOn xc (Set.Iic m))
    (hys : StrictMonoOn yc (Set.Iic n)) (hm : 1 ≤ m) (hn : 1 ≤ n) (q : Plane) :
    CleanCut (gridEdges xc yc m n) q := by
  have hnd : ∀ P ∈ gridEdges xc yc m n, P.Nondeg :=
    fun P hP => gridEdges_nondeg hxs hys hm hn hP
  -- a point interior to a grid edge is not a grid point
  have hgrid : ∀ R ∈ gridEdges xc yc m n, q ∈ R.interior →
      ∀ a ≤ m, ∀ b ≤ n, q ≠ gridPt xc yc a b := by
    intro R hR hqR a ha b hb hab
    refine notMem_interior_of_end (hnd R hR) ?_ hqR
    rw [hab]
    exact end_of_gridPt_mem_seg hxs hys hm hn hR ha hb
      (hab ▸ openSegment_subset_segment ℝ _ _ hqR)
  refine ⟨fun R hR S hS hqR hqS => ?_, ?_⟩
  · by_contra hRS
    obtain ⟨a, ha, b, hb, hq⟩ := gridPt_of_mem_two_edges hxs hys hm hn hR hS hRS
      (openSegment_subset_segment ℝ _ _ hqR) (openSegment_subset_segment ℝ _ _ hqS)
    exact hgrid R hR hqR a ha b hb hq
  · by_cases hq : q ∈ endSet (gridEdges xc yc m n)
    · refine Or.inl fun R hR hqR => ?_
      obtain ⟨a, ha, b, hb, hab⟩ := (mem_vertexSet_gridGraph_iff hm hn).1 hq
      exact hgrid R hR hqR a ha b hb hab
    · exact Or.inr hq

/-- **`prop:anchored-square-mesh`, clause 5 for the inner grid, after subdivision.** This is
the half of the blueprint's argument — `lem:subdivision-ear-preserve` — that
`Schoenflies/SquareMeshConnected.lean` dropped. It needs nothing of the cut points: the grid is
in general position with itself, so any list of points cuts it cleanly. -/
theorem gridGraph_subdivide_isTwoConnected (hxs : StrictMonoOn xc (Set.Iic m))
    (hys : StrictMonoOn yc (Set.Iic n)) (hm : 1 ≤ m) (hn : 1 ≤ n) (points : List Plane) :
    (pieceListGraph (subdivide (gridEdges xc yc m n) points)).IsTwoConnected := by
  refine pieceListGraph_subdivide_isTwoConnected points _
    (fun P hP => gridEdges_nondeg hxs hys hm hn hP)
    (fun q _ => cleanCut_gridEdges hxs hys hm hn q) ?_
  exact gridGraph_isTwoConnected hm hn
    (fun i hi => ne_of_lt (hxs (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) (by omega)))
    (fun j hj => ne_of_lt (hys (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) (by omega)))

/-! ### The outer cycle of the inner grid, at the right radius

`SquareMeshConnected.edgesCover_gridBoundary_modelCurve` is the `r = 1` case of the theorem
below, and `r = 1` is exactly the case the mesh cannot use. See the module docstring, and
`gridGraph_full_square_aligned_ends` for the obstruction made explicit. -/

/-- **What the grid's outer cycle occupies, at any radius.** For a grid on `[-r, r]²` the
boundary cycle occupies the frame `ringSet r`. The blueprint's inner grid is the case
`r = λ < 1`, and then the cycle misses `S` entirely. -/
theorem edgesCover_gridBoundary_ringSet {r : ℝ} (hr : 0 ≤ r) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hxmono : ∀ i, i < m → xc i ≤ xc (i + 1)) (hymono : ∀ j, j < n → yc j ≤ yc (j + 1))
    (hx0 : xc 0 = -r) (hxm : xc m = r) (hy0 : yc 0 = -r) (hyn : yc n = r) :
    Graph.edgesCover segmentDrawing
        (gridBoundaryLast xc yc m n :: gridBoundaryDetour xc yc m n) = ringSet r := by
  rw [edgesCover_gridBoundary hm hn hxmono hymono, ← cover_ringPieces hr]
  simp only [ringPieces, cover_cons, cover_nil, Set.union_empty, Piece.seg, gridPt, hx0, hxm,
    hy0, hyn]
  rw [segment_symm ℝ (Plane.mk r r) (Plane.mk (-r) r),
    segment_symm ℝ (Plane.mk (-r) r) (Plane.mk (-r) (-r))]
  ext z
  simp only [Set.mem_union]
  tauto

/-- **The distinguished cycle of the blueprint's inner grid.** The grid fills `λQ` for some
`0 ≤ λ < 1`; its boundary is a cycle of the grid graph, occupies the frame of `λQ`, and misses
`S`. The last clause is why the inner grid is exempt from the mesh's freshness clauses 3 and 4:
no edge of it reaches `S` at all. -/
theorem gridGraph_inner_cycle {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≠ 1) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hxs : StrictMonoOn xc (Set.Iic m)) (hys : StrictMonoOn yc (Set.Iic n))
    (hx0 : xc 0 = -r) (hxm : xc m = r) (hy0 : yc 0 = -r) (hyn : yc n = r) :
    (gridGraph xc yc m n).IsCycleThrough (gridBoundaryLast xc yc m n)
        (gridBoundaryPt xc yc m n 0) (gridBoundaryPt xc yc m n (2 * m + 2 * n - 1))
        (gridBoundaryDetour xc yc m n) ∧
      Graph.edgesCover segmentDrawing
          (gridBoundaryLast xc yc m n :: gridBoundaryDetour xc yc m n) = ringSet r ∧
      Graph.edgesCover segmentDrawing
          (gridBoundaryLast xc yc m n :: gridBoundaryDetour xc yc m n) ∩ modelCurve = ∅ := by
  have hcov := edgesCover_gridBoundary_ringSet (xc := xc) (yc := yc) hr hm hn
    (fun i hi => (coord_le_of_idx_le hxs (by omega) (by omega) (by omega)))
    (fun j hj => (coord_le_of_idx_le hys (by omega) (by omega) (by omega))) hx0 hxm hy0 hyn
  exact ⟨gridGraph_isCycleThrough_boundary hm hn hxs.injOn hys.injOn, hcov,
    by rw [hcov]; exact ringSet_disjoint_modelCurve hr1⟩

/-! ### Why the grid may not span all of `Q`

The audit's second finding, made explicit. -/

theorem mem_modelCurve_of_supNorm {z : Plane} (h : Plane.supNorm z = 1) : z ∈ modelCurve := h

theorem supNorm_mk (a b : ℝ) : Plane.supNorm (Plane.mk a b) = max |a| |b| := rfl

/-- A vertical grid edge inside the open strip `|x| < 1` and inside `|y| ≤ 1` does not lie on
`S`: its midpoint has sup norm `< 1`. -/
theorem gridVEdge_not_subset_modelCurve {i j : ℕ} (hxi : |xc i| < 1) (h1 : -1 ≤ yc j)
    (h2 : yc (j + 1) ≤ 1) (hlt : yc j < yc (j + 1)) :
    ¬ (gridVEdge xc yc i j).seg ⊆ modelCurve := by
  intro hsub
  set t : ℝ := (yc j + yc (j + 1)) / 2 with ht
  have hmem : Plane.mk (xc i) t ∈ (gridVEdge xc yc i j).seg := by
    refine mem_gridVEdge_seg_iff.2 ⟨Plane.mk_zero _ _, ?_⟩
    rw [Plane.mk_one, segment_eq_Icc hlt.le]
    constructor <;> (rw [ht]; linarith)
  have hone : Plane.supNorm (Plane.mk (xc i) t) = 1 := hsub hmem
  rw [supNorm_mk] at hone
  have habs : |t| < 1 := by
    rw [abs_lt]
    constructor <;> (rw [ht]; linarith)
  rcases max_cases |xc i| |t| with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at hone <;> linarith

/-- **The obstruction to a grid spanning all of `Q`.** For a strictly increasing grid on
`[-1,1]²` and any interior column `0 < i < m`, the two grid points `(xc i, -1)` and
`(xc i, 1)` both lie on `S`, they share their first coordinate, and each is an end of a grid
edge that does *not* lie on `S`.

Clause 3 of `prop:anchored-square-mesh` says every internal edge meeting `S` ends at a fresh
point of `u(𝒜)`. Applied to such a grid it therefore demands that `u(𝒜)` contain **both**
points of a vertically aligned pair, for every interior column — and, by the same argument on
rows, for every interior row. Density of `u(𝒜)` in `S` supplies no aligned pair, and clause 2
makes the demand unavoidable: an old boundary vertex on the bottom side forces a coordinate
`xc i`, and that coordinate forces the point `(xc i, 1)` opposite it.

The blueprint's grid therefore fills the *inner* square `λQ` with `λ < 1`, where the clauses
are vacuous by `gridGraph_inner_cycle`; the collar between `λQ` and `S`, not the grid, carries
the fresh points and their single spokes. -/
theorem gridGraph_full_square_aligned_ends (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hxs : StrictMonoOn xc (Set.Iic m)) (hys : StrictMonoOn yc (Set.Iic n))
    (hx0 : xc 0 = -1) (hxm : xc m = 1) (hy0 : yc 0 = -1) (hyn : yc n = 1)
    {i : ℕ} (hi0 : 0 < i) (him : i < m) :
    gridPt xc yc i 0 ∈ modelCurve ∧ gridPt xc yc i n ∈ modelCurve ∧
      gridPt xc yc i 0 0 = gridPt xc yc i n 0 ∧
      (∃ P ∈ E(gridGraph xc yc m n),
        (gridPt xc yc i 0 = P.1 ∨ gridPt xc yc i 0 = P.2) ∧ ¬ P.seg ⊆ modelCurve) ∧
      (∃ P ∈ E(gridGraph xc yc m n),
        (gridPt xc yc i n = P.1 ∨ gridPt xc yc i n = P.2) ∧ ¬ P.seg ⊆ modelCurve) := by
  have hxi_lo : -1 < xc i := by
    rw [← hx0]; exact hxs (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) (by omega)
  have hxi_hi : xc i < 1 := by
    rw [← hxm]; exact hxs (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) (by omega)
  have hxi : |xc i| < 1 := abs_lt.2 ⟨hxi_lo, hxi_hi⟩
  have hymono : ∀ a b : ℕ, a ≤ b → b ≤ n → yc a ≤ yc b := fun a b hab hb =>
    coord_le_of_idx_le hys (by omega) (Set.mem_Iic.2 hb) hab
  -- the two boundary points, on `S`
  have hbot : gridPt xc yc i 0 ∈ modelCurve := by
    refine mem_modelCurve_of_supNorm ?_
    rw [gridPt, supNorm_mk, hy0]
    simp only [abs_neg, abs_one]
    exact max_eq_right hxi.le
  have htop : gridPt xc yc i n ∈ modelCurve := by
    refine mem_modelCurve_of_supNorm ?_
    rw [gridPt, supNorm_mk, hyn, abs_one]
    exact max_eq_right hxi.le
  refine ⟨hbot, htop, by simp only [gridPt, Plane.mk_zero], ?_, ?_⟩
  · -- the bottom of column `i`
    refine ⟨gridVEdge xc yc i 0, gridVEdge_mem_gridEdges (by omega) (by omega) hm,
      Or.inl rfl, ?_⟩
    refine gridVEdge_not_subset_modelCurve hxi (by rw [hy0]) ?_ ?_
    · rw [← hyn]; exact hymono 1 n (by omega) le_rfl
    · exact hys (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) (by omega)
  · -- the top of column `i`
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    refine ⟨gridVEdge xc yc i k, gridVEdge_mem_gridEdges (by omega) (by omega) hm,
      Or.inr rfl, ?_⟩
    refine gridVEdge_not_subset_modelCurve hxi ?_ (by rw [hyn]) ?_
    · rw [← hy0]; exact hymono 0 k (by omega) (by omega)
    · exact hys (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) (by omega)

/-! ### The mesh needs at least two fresh points

The audit asks whether the plan for clause 5 is false when the fresh set is small. It is, and
this section proves the extreme case rather than asserting it: with no fresh point there is no
spoke, the mesh is `meshCount δ ≥ 2` pairwise disjoint concentric frames, and the graph is not
even connected.

The invariant is the sup norm. Every mesh segment other than a spoke lies on one ring, so with
`fresh = []` both ends of every edge have the same sup norm and a walk cannot change it. The
corner of the outer ring has sup norm `1`, the corner of the innermost ring has `N⁻¹ ≠ 1`.

**With exactly one fresh point `z` the mesh is connected but still not 2-connected**: the spoke
at `z` is the only thing joining the rings, so each of its interior vertices — the crossing
points `(k/N) • z` for `0 < k < N` — is a cut vertex, separating the rings inside it from the
rings outside. That case is *not* formalised here; it needs the crossing points to be vertices,
which needs the `MeetsAreCut` clause of the mesh's cut points, and then a separation argument.
It is recorded so that no consumer states clause 5 for `squareMesh` without a hypothesis
guaranteeing two distinct fresh points. -/

/-- An end of a source segment of the mesh is a vertex of the mesh graph. -/
theorem end_mem_vertexSet_meshGraph {N : ℕ} {fresh anchors : List Plane} {R : Piece}
    (hR : R ∈ meshSegments N fresh) {z : Plane} (hz : z = R.1 ∨ z = R.2) :
    z ∈ V(meshGraph N fresh anchors) := by
  obtain ⟨Q, hQ, -, hend⟩ :=
    subdivide_preserves_end (meshPoints N fresh anchors) ⟨R, hR, subset_rfl, hz⟩
  exact ⟨orientPiece Q, mem_overlayPieces.2 ⟨Q, hQ, rfl⟩, (orientPiece_ends Q z).2 hend⟩

/-- With no spoke, every edge of the mesh keeps the sup norm: it is a subsegment of a side of
one ring. -/
theorem supNorm_eq_of_isLink_of_fresh_nil {N : ℕ} (hN : 2 ≤ N) {anchors : List Plane}
    {P : Piece} {x y : Plane} (h : (meshGraph N [] anchors).IsLink P x y) :
    Plane.supNorm x = Plane.supNorm y := by
  obtain ⟨R, hR, hsub⟩ := meshGraph_edge_source h.1
  rcases mem_meshSegments.1 hR with ⟨r, hr, hRr⟩ | ⟨z, hz, -⟩
  · have hring : P.seg ⊆ ringSet r :=
      hsub.trans (ringPieces_seg_subset (meshRadii_pos hN hr).le hRr)
    have h1 : Plane.supNorm P.1 = r := hring (left_mem_segment ℝ _ _)
    have h2 : Plane.supNorm P.2 = r := hring (right_mem_segment ℝ _ _)
    rcases h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h1.trans h2.symm, h2.trans h1.symm]
  · exact absurd hz (by simp)

/-- **With no fresh point the mesh is disconnected.** -/
theorem not_connected_meshGraph_of_fresh_nil {N : ℕ} (hN : 2 ≤ N) (anchors : List Plane) :
    ¬ (meshGraph N [] anchors).Connected := by
  intro hconn
  have hinv : ∀ {u v : Plane}, (meshGraph N [] anchors).Reaches u v →
      Plane.supNorm u = Plane.supNorm v := by
    rintro u v ⟨W, hW⟩
    induction hW with
    | nil => rfl
    | cons hl _ ih => exact (supNorm_eq_of_isLink_of_fresh_nil hN hl).trans ih
  -- the outer corner and the innermost corner, at sup norms `1` and `N⁻¹`
  have houter : (Plane.mk 1 1 : Plane) ∈ V(meshGraph N [] anchors) :=
    end_mem_vertexSet_meshGraph (R := (Plane.mk 1 1, Plane.mk (-1) 1))
      (outer_ringPieces_mem hN (by simp [ringPieces])) (Or.inl rfl)
  have hinner : (Plane.mk ((N : ℝ)⁻¹) ((N : ℝ)⁻¹) : Plane) ∈ V(meshGraph N [] anchors) :=
    end_mem_vertexSet_meshGraph
      (R := (Plane.mk ((N : ℝ)⁻¹) ((N : ℝ)⁻¹), Plane.mk (-(N : ℝ)⁻¹) ((N : ℝ)⁻¹)))
      (mem_meshSegments.2 (Or.inl ⟨(N : ℝ)⁻¹, inv_mem_meshRadii hN, by simp [ringPieces]⟩))
      (Or.inl rfl)
  have heq := hinv (hconn.reaches houter hinner)
  rw [supNorm_mk, supNorm_mk, abs_one, max_self, abs_of_nonneg (inv_cast_pos hN).le,
    max_self] at heq
  exact absurd heq.symm (ne_of_lt (inv_cast_lt_one hN))

/-- **`prop:anchored-square-mesh` clause 5 is false for a mesh with no fresh point.** Every
statement of 2-connectivity for `squareMesh` must therefore carry a hypothesis on `fresh`; see
the section docstring for the one-fresh-point case, which is connected but has a cut vertex. -/
theorem not_isTwoConnected_squareMesh_of_fresh_nil (δ : ℝ) (anchors : List Plane) :
    ¬ (squareMesh δ [] anchors).IsTwoConnected := fun h =>
  not_connected_meshGraph_of_fresh_nil (two_le_meshCount δ) anchors h.connected

end Schoenflies

/-! ### Concatenating two paths

`Schoenflies/Graph/Walk.lean` has `Graph.IsWalk.append` and no path analogue, because nothing
before this needed one. The general lemma is here; the integrator should hoist it. -/

namespace Graph

variable {α β : Type*} {G : Graph α β}

/-- **Two paths that meet only at the vertex they share concatenate to a path.** -/
theorem IsPath.append_of_disjoint : ∀ {u v : α} {W₁ : List β}, G.IsPath u W₁ v →
    ∀ {w : α} {W₂ : List β}, G.IsPath v W₂ w →
      (∀ x ∈ G.walkVertices u W₁, x ∈ G.walkVertices v W₂ → x = v) →
      G.IsPath u (W₁ ++ W₂) w := by
  intro u v W₁ h₁
  induction h₁ with
  | nil hx => intro w W₂ h₂ _; simpa using h₂
  | @cons u₀ w₀ v₀ e W hl hW hfresh ih =>
    intro w W₂ h₂ hdisj
    refine IsPath.cons hl (ih h₂ fun x hx hx2 =>
      hdisj x (mem_walkVertices_cons_of_mem hl hx) hx2) ?_
    intro hmem
    rw [walkVertices] at hmem
    simp only [List.append_eq, coveredVertices_append, Set.mem_insert_iff,
      Set.mem_union] at hmem
    rcases hmem with hu | hcov
    · exact hfresh (hu ▸ mem_walkVertices_self)
    rcases hcov with hcov | hcov
    · exact hfresh (mem_walkVertices_of_mem_covered hcov)
    · -- the second path returns to the source of the first, so the first path is closed
      have : u₀ = v₀ :=
        hdisj u₀ mem_walkVertices_self (mem_walkVertices_of_mem_covered hcov)
      exact absurd (IsPath.eq_nil_of_eq (this ▸ IsPath.cons hl hW hfresh)) (by simp)

/-- Reading a path off its first step. `cases` on `Graph.IsPath` needs the edge list to be a
literal cons before it can discard the `nil` constructor; this packages that. -/
theorem IsPath.cons_cases {u v : α} {e : β} {W : List β} (h : G.IsPath u (e :: W) v) :
    ∃ w, G.IsLink e u w ∧ G.IsPath w W v ∧ u ∉ G.walkVertices w W := by
  cases h with
  | cons hl hW hfresh => exact ⟨_, hl, hW, hfresh⟩

end Graph

namespace Schoenflies

/-! ### The subdivision hypothesis

The one general fact about `overlayGraph` that `Schoenflies/SquareMeshConnected.lean` names as
missing, stated as a `Prop` so that the axiom audit stays a real guarantee and the defect shows
up at the consumer. It is *believed*: the pieces of the subdivision of a nondegenerate segment
have pairwise disjoint interiors and cover it, so the distance from `P.1` orders them into a
chain running from `P.1` to `P.2`. Nothing about the mesh appears in it. -/

/-- **The overlay subdivides each source segment into a path.** For each nondegenerate source
segment `P` there is an ordering `W` of *exactly* the overlay edges lying inside `P` which is a
path of the overlay from `P.1` to `P.2`. -/
def SubdividesToPath (pieces : List Piece) (points : List Plane) : Prop :=
  ∀ P ∈ pieces, P.Nondeg → ∃ W : List Piece,
    (overlayGraph pieces points).IsPath P.1 W P.2 ∧
      ∀ Q, Q ∈ W ↔ (Q ∈ E(overlayGraph pieces points) ∧ Q.seg ⊆ P.seg)

/-- A vertex an overlay walk visits lies wherever its source and its edges lie. -/
theorem walkVertices_subset_of_edges {pieces : List Piece} {points : List Plane}
    {A : Set Plane} {u : Plane} {W : List Piece} (hu : u ∈ A) (hW : ∀ Q ∈ W, Q.seg ⊆ A)
    {x : Plane} (hx : x ∈ (overlayGraph pieces points).walkVertices u W) : x ∈ A := by
  rcases Graph.mem_walkVertices_iff.1 hx with rfl | ⟨Q, hQ, hinc⟩
  · exact hu
  · obtain ⟨y, -, hends⟩ := hinc
    rcases hends with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [hW Q hQ (left_mem_segment ℝ _ _), hW Q hQ (right_mem_segment ℝ _ _)]

/-- The edges of an overlay path along `P` occupy all of `P`. -/
theorem edgesCover_eq_seg {pieces : List Piece} {points : List Plane} {P : Piece}
    (hP : P ∈ pieces) {W : List Piece}
    (hW : ∀ Q, Q ∈ W ↔ (Q ∈ E(overlayGraph pieces points) ∧ Q.seg ⊆ P.seg)) :
    Graph.edgesCover segmentDrawing W = P.seg := by
  refine subset_antisymm ?_ ?_
  · intro z hz
    obtain ⟨Q, hQ, hzQ⟩ := Graph.mem_edgesCover_iff.1 hz
    rw [edgeArc_segmentDrawing] at hzQ
    exact ((hW Q).1 hQ).2 hzQ
  · intro z hz
    obtain ⟨Q, hQ, hzQ, hsub⟩ := subdivide_covers_source points pieces P hP z hz
    refine Graph.mem_edgesCover ((hW (orientPiece Q)).2
      ⟨mem_overlayPieces.2 ⟨Q, hQ, rfl⟩, by rwa [orientPiece_seg]⟩) ?_
    rw [edgeArc_segmentDrawing, orientPiece_seg]
    exact hzQ

/-! ### The four sides of the outer ring

Names for the four sides of `ringPieces 1` and the six pairwise intersections. Two opposite
sides are disjoint; two adjacent ones meet in their common corner. Everything is
`mem_segment_horiz` / `mem_segment_vert` and `plane_eq_of_coords`. -/

/-- The top side of `S`, from the north-east corner to the north-west one. -/
def sideT : Piece := (Plane.mk 1 1, Plane.mk (-1) 1)

/-- The left side of `S`. -/
def sideL : Piece := (Plane.mk (-1) 1, Plane.mk (-1) (-1))

/-- The bottom side of `S`. -/
def sideB : Piece := (Plane.mk (-1) (-1), Plane.mk 1 (-1))

/-- The right side of `S`, from the south-east corner back to the north-east one. -/
def sideR : Piece := (Plane.mk 1 (-1), Plane.mk 1 1)

theorem sideT_mem_ringPieces : sideT ∈ ringPieces 1 := by simp [ringPieces, sideT]
theorem sideL_mem_ringPieces : sideL ∈ ringPieces 1 := by simp [ringPieces, sideL]
theorem sideB_mem_ringPieces : sideB ∈ ringPieces 1 := by simp [ringPieces, sideB]
theorem sideR_mem_ringPieces : sideR ∈ ringPieces 1 := by simp [ringPieces, sideR]

theorem mem_sideT {x : Plane} (h : x ∈ sideT.seg) : x 1 = 1 := (mem_segment_horiz.1 h).1
theorem mem_sideB {x : Plane} (h : x ∈ sideB.seg) : x 1 = -1 := (mem_segment_horiz.1 h).1
theorem mem_sideL {x : Plane} (h : x ∈ sideL.seg) : x 0 = -1 := (mem_segment_vert.1 h).1
theorem mem_sideR {x : Plane} (h : x ∈ sideR.seg) : x 0 = 1 := (mem_segment_vert.1 h).1

theorem sideT_inter_sideL {x : Plane} (h : x ∈ sideT.seg) (h' : x ∈ sideL.seg) :
    x = Plane.mk (-1) 1 :=
  plane_eq_of_coords (by rw [mem_sideL h', Plane.mk_zero]) (by rw [mem_sideT h, Plane.mk_one])

theorem sideL_inter_sideB {x : Plane} (h : x ∈ sideL.seg) (h' : x ∈ sideB.seg) :
    x = Plane.mk (-1) (-1) :=
  plane_eq_of_coords (by rw [mem_sideL h, Plane.mk_zero]) (by rw [mem_sideB h', Plane.mk_one])

theorem sideB_inter_sideR {x : Plane} (h : x ∈ sideB.seg) (h' : x ∈ sideR.seg) :
    x = Plane.mk 1 (-1) :=
  plane_eq_of_coords (by rw [mem_sideR h', Plane.mk_zero]) (by rw [mem_sideB h, Plane.mk_one])

theorem sideT_inter_sideR {x : Plane} (h : x ∈ sideT.seg) (h' : x ∈ sideR.seg) :
    x = Plane.mk 1 1 :=
  plane_eq_of_coords (by rw [mem_sideR h', Plane.mk_zero]) (by rw [mem_sideT h, Plane.mk_one])

theorem sideT_disjoint_sideB {x : Plane} (h : x ∈ sideT.seg) (h' : x ∈ sideB.seg) : False := by
  have := (mem_sideT h).symm.trans (mem_sideB h'); norm_num at this

theorem sideL_disjoint_sideR {x : Plane} (h : x ∈ sideL.seg) (h' : x ∈ sideR.seg) : False := by
  have := (mem_sideL h).symm.trans (mem_sideR h'); norm_num at this

/-- The four sides occupy `S`. -/
theorem sides_cover : sideT.seg ∪ sideL.seg ∪ sideB.seg ∪ sideR.seg = modelCurve := by
  rw [← ringSet_one, ← cover_ringPieces zero_le_one]
  simp only [ringPieces, cover_cons, cover_nil, Set.union_empty, sideT, sideL, sideB, sideR]
  ext z
  simp only [Set.mem_union]
  tauto

theorem side_seg_subset_modelCurve {P : Piece}
    (h : P = sideT ∨ P = sideL ∨ P = sideB ∨ P = sideR) : P.seg ⊆ modelCurve := by
  rw [← sides_cover]
  rcases h with rfl | rfl | rfl | rfl
  exacts [fun x hx => Or.inl (Or.inl (Or.inl hx)), fun x hx => Or.inl (Or.inl (Or.inr hx)),
    fun x hx => Or.inl (Or.inr hx), fun x hx => Or.inr hx]

/-! ### The outer cycle of the mesh

The four sides of the outer ring are four overlay paths; three concatenations glue them into
one path once round `S`, and the last edge of the fourth is peeled off to close the cycle.
Peeling is why the fourth side is reversed: `Graph.IsPath` is built at the *source* end, so its
first step is the one that can be split off, and the first step of the reversed side is the
last edge of the side. -/

/-- **`prop:anchored-square-mesh`, clause 3 as a cycle, for the mesh graph itself.** The edges
of the mesh lying on `S` form a cycle of the mesh graph, and they occupy exactly `S`.

`Schoenflies.cover_outerEdges` proves only the point-set half of this, and
`SquareMeshConnected.gridGraph_outer_cycle` proves the cycle for a *different* graph. This is
the statement for `Schoenflies.meshGraph`.

The conclusion is existential because the hypothesis `SubdividesToPath` is: nothing here can
name the edge list of a side without choosing it. Once that hypothesis is discharged by a
theorem exporting the chain as a `def`, this should be restated with the cycle as data. -/
theorem meshGraph_outer_cycle {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (anchors : List Plane)
    (hsub : SubdividesToPath (meshSegments N fresh) (meshPoints N fresh anchors)) :
    ∃ (e : Piece) (u v x : Plane) (D : List Piece),
      (meshGraph N fresh anchors).IsLongCycle e u v D x ∧
        (∀ Q ∈ e :: D, Q.seg ⊆ modelCurve) ∧
        Graph.edgesCover segmentDrawing (e :: D) = modelCurve := by
  have hmemT := outer_ringPieces_mem (fresh := fresh) hN sideT_mem_ringPieces
  have hmemL := outer_ringPieces_mem (fresh := fresh) hN sideL_mem_ringPieces
  have hmemB := outer_ringPieces_mem (fresh := fresh) hN sideB_mem_ringPieces
  have hmemR := outer_ringPieces_mem (fresh := fresh) hN sideR_mem_ringPieces
  obtain ⟨WT, hpT, hcT⟩ := hsub _ hmemT (ringPieces_nondeg one_pos _ sideT_mem_ringPieces)
  obtain ⟨WL, hpL, hcL⟩ := hsub _ hmemL (ringPieces_nondeg one_pos _ sideL_mem_ringPieces)
  obtain ⟨WB, hpB, hcB⟩ := hsub _ hmemB (ringPieces_nondeg one_pos _ sideB_mem_ringPieces)
  obtain ⟨WR, hpR, hcR⟩ := hsub _ hmemR (ringPieces_nondeg one_pos _ sideR_mem_ringPieces)
  have hsegT : ∀ Q ∈ WT, Q.seg ⊆ sideT.seg := fun Q hQ => ((hcT Q).1 hQ).2
  have hsegL : ∀ Q ∈ WL, Q.seg ⊆ sideL.seg := fun Q hQ => ((hcL Q).1 hQ).2
  have hsegB : ∀ Q ∈ WB, Q.seg ⊆ sideB.seg := fun Q hQ => ((hcB Q).1 hQ).2
  have hsegR : ∀ Q ∈ WR, Q.seg ⊆ sideR.seg := fun Q hQ => ((hcR Q).1 hQ).2
  -- the vertices each side path visits stay on that side
  have hVT : ∀ x ∈ (overlayGraph (meshSegments N fresh)
      (meshPoints N fresh anchors)).walkVertices sideT.1 WT, x ∈ sideT.seg := fun x hx =>
    walkVertices_subset_of_edges (left_mem_segment ℝ _ _) hsegT hx
  have hVL : ∀ x ∈ (overlayGraph (meshSegments N fresh)
      (meshPoints N fresh anchors)).walkVertices sideL.1 WL, x ∈ sideL.seg := fun x hx =>
    walkVertices_subset_of_edges (left_mem_segment ℝ _ _) hsegL hx
  have hVB : ∀ x ∈ (overlayGraph (meshSegments N fresh)
      (meshPoints N fresh anchors)).walkVertices sideB.1 WB, x ∈ sideB.seg := fun x hx =>
    walkVertices_subset_of_edges (left_mem_segment ℝ _ _) hsegB hx
  -- top, then left
  have hp1 : (overlayGraph (meshSegments N fresh) (meshPoints N fresh anchors)).IsPath
      sideT.1 (WT ++ WL) sideL.2 :=
    hpT.append_of_disjoint hpL fun x hx hx2 => sideT_inter_sideL (hVT x hx) (hVL x hx2)
  have hV1 : ∀ x ∈ (overlayGraph (meshSegments N fresh) (meshPoints N fresh anchors)).walkVertices
      sideT.1 (WT ++ WL), x ∈ sideT.seg ∪ sideL.seg := by
    refine fun x hx => walkVertices_subset_of_edges (Or.inl (left_mem_segment ℝ _ _))
      (fun Q hQ => ?_) hx
    rcases List.mem_append.1 hQ with h | h
    exacts [(hsegT Q h).trans Set.subset_union_left, (hsegL Q h).trans Set.subset_union_right]
  -- … then the bottom
  have hp2 : (overlayGraph (meshSegments N fresh) (meshPoints N fresh anchors)).IsPath
      sideT.1 ((WT ++ WL) ++ WB) sideB.2 := by
    refine hp1.append_of_disjoint hpB fun x hx hx2 => ?_
    rcases hV1 x hx with h | h
    · exact absurd (sideT_disjoint_sideB h (hVB x hx2)) not_false
    · exact sideL_inter_sideB h (hVB x hx2)
  have hV2 : ∀ x ∈ (overlayGraph (meshSegments N fresh) (meshPoints N fresh anchors)).walkVertices
      sideT.1 ((WT ++ WL) ++ WB), x ∈ sideT.seg ∪ sideL.seg ∪ sideB.seg := by
    refine fun x hx => walkVertices_subset_of_edges
      (Or.inl (Or.inl (left_mem_segment ℝ _ _))) (fun Q hQ => ?_) hx
    rcases List.mem_append.1 hQ with h | h
    · rcases List.mem_append.1 h with h' | h'
      exacts [(hsegT Q h').trans (Set.subset_union_left.trans Set.subset_union_left),
        (hsegL Q h').trans (Set.subset_union_right.trans Set.subset_union_left)]
    · exact (hsegB Q h).trans Set.subset_union_right
  -- the right side, read backwards, so that its last edge is its first step
  have hRne : sideR.1 ≠ sideR.2 := ringPieces_nondeg one_pos _ sideR_mem_ringPieces
  have hWRne : WR ≠ [] := by
    rintro rfl
    exact hRne hpR.isWalk.eq_of_nil
  obtain ⟨eR, L, hL⟩ := List.exists_cons_of_ne_nil
    (show WR.reverse ≠ [] by simpa using hWRne)
  have hpRrev := hpR.reverse
  rw [hL] at hpRrev
  obtain ⟨w, hlink, htail, hfr⟩ := hpRrev.cons_cases
  have heRmem : eR ∈ WR := by
    rw [← List.mem_reverse, hL]; exact List.mem_cons_self ..
  have hLmem : ∀ Q ∈ L, Q ∈ WR := fun Q hQ => by
    rw [← List.mem_reverse, hL]; exact List.mem_cons_of_mem _ hQ
  have hwR : w ∈ sideR.seg := by
    rcases hlink.2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [hsegR eR heRmem (right_mem_segment ℝ _ _),
      hsegR eR heRmem (left_mem_segment ℝ _ _)]
  have hVRtail : ∀ x ∈ (overlayGraph (meshSegments N fresh)
      (meshPoints N fresh anchors)).walkVertices w L, x ∈ sideR.seg := fun x hx =>
    walkVertices_subset_of_edges hwR (fun Q hQ => hsegR Q (hLmem Q hQ)) hx
  have hrevV : (overlayGraph (meshSegments N fresh)
        (meshPoints N fresh anchors)).walkVertices sideB.2 L.reverse
      = (overlayGraph (meshSegments N fresh) (meshPoints N fresh anchors)).walkVertices w L :=
    htail.isWalk.reverse_walkVertices
  -- the fourth append: what is left of the right side, from the south-east corner
  have hp3 : (overlayGraph (meshSegments N fresh) (meshPoints N fresh anchors)).IsPath
      sideT.1 (((WT ++ WL) ++ WB) ++ L.reverse) w := by
    refine hp2.append_of_disjoint htail.reverse fun x hx hx2 => ?_
    rw [hrevV] at hx2
    have hxR : x ∈ sideR.seg := hVRtail x hx2
    rcases hV2 x hx with (h | h) | h
    · refine absurd (show sideR.2 ∈ (overlayGraph (meshSegments N fresh)
        (meshPoints N fresh anchors)).walkVertices w L from ?_) hfr
      rwa [show sideR.2 = x from (sideT_inter_sideR h hxR).symm]
    · exact absurd (sideL_disjoint_sideR h hxR) not_false
    · exact sideB_inter_sideR h hxR
  -- the closing edge is not one of the others
  have hnondegR : eR.Nondeg :=
    meshGraph_edge_nondeg (anchors := anchors) hN hfresh ((hcR eR).1 heRmem).1
  have hnotT : eR ∉ WT := fun hmem => hnondegR (by
    have h1 := sideT_inter_sideR (hsegT eR hmem (left_mem_segment ℝ _ _))
      (hsegR eR heRmem (left_mem_segment ℝ _ _))
    have h2 := sideT_inter_sideR (hsegT eR hmem (right_mem_segment ℝ _ _))
      (hsegR eR heRmem (right_mem_segment ℝ _ _))
    exact h1.trans h2.symm)
  have hnotL : eR ∉ WL := fun hmem =>
    sideL_disjoint_sideR (hsegL eR hmem (left_mem_segment ℝ _ _))
      (hsegR eR heRmem (left_mem_segment ℝ _ _))
  have hnotB : eR ∉ WB := fun hmem => hnondegR (by
    have h1 := sideB_inter_sideR (hsegB eR hmem (left_mem_segment ℝ _ _))
      (hsegR eR heRmem (left_mem_segment ℝ _ _))
    have h2 := sideB_inter_sideR (hsegB eR hmem (right_mem_segment ℝ _ _))
      (hsegR eR heRmem (right_mem_segment ℝ _ _))
    exact h1.trans h2.symm)
  have hnotLrev : eR ∉ L.reverse := by
    have hnodup : (eR :: L).Nodup := hL ▸ hpR.reverse.nodup
    rw [List.mem_reverse]
    exact (List.nodup_cons.1 hnodup).1
  have hnotD : eR ∉ ((WT ++ WL) ++ WB) ++ L.reverse := by
    intro hmem
    rcases List.mem_append.1 hmem with h | h
    · rcases List.mem_append.1 h with h' | h'
      · rcases List.mem_append.1 h' with h'' | h''
        exacts [hnotT h'', hnotL h'']
      · exact hnotB h'
    · exact hnotLrev h
  -- every edge of the cycle lies on `S`
  have hmT : sideT.seg ⊆ modelCurve := side_seg_subset_modelCurve (Or.inl rfl)
  have hmL : sideL.seg ⊆ modelCurve := side_seg_subset_modelCurve (Or.inr (Or.inl rfl))
  have hmB : sideB.seg ⊆ modelCurve := side_seg_subset_modelCurve (Or.inr (Or.inr (Or.inl rfl)))
  have hmR : sideR.seg ⊆ modelCurve := side_seg_subset_modelCurve (Or.inr (Or.inr (Or.inr rfl)))
  have hsegsAll : ∀ Q ∈ eR :: (((WT ++ WL) ++ WB) ++ L.reverse), Q.seg ⊆ modelCurve := by
    intro Q hQ
    rcases List.mem_cons.1 hQ with rfl | h
    · exact (hsegR Q heRmem).trans hmR
    rcases List.mem_append.1 h with h' | h'
    · rcases List.mem_append.1 h' with h'' | h''
      · rcases List.mem_append.1 h'' with h3 | h3
        exacts [(hsegT Q h3).trans hmT, (hsegL Q h3).trans hmL]
      · exact (hsegB Q h'').trans hmB
    · exact (hsegR Q (hLmem Q (List.mem_reverse.1 h'))).trans hmR
  -- a third vertex on the cycle: the north-west corner, where the top side meets the left one
  have hthird : sideT.2 ∈ (overlayGraph (meshSegments N fresh)
      (meshPoints N fresh anchors)).walkVertices sideT.1 (((WT ++ WL) ++ WB) ++ L.reverse) :=
    Graph.walkVertices_mono
      (List.Subset.trans (List.subset_append_left _ _)
        (List.Subset.trans (List.subset_append_left _ _) (List.subset_append_left _ _)))
      hpT.isWalk.target_mem_walkVertices
  have hne₁ : sideT.2 ≠ sideT.1 := mk_ne_mk_of_fst (by norm_num)
  have hne₂ : sideT.2 ≠ w := by
    intro h
    have := mem_sideR (h ▸ hwR)
    rw [sideT, Plane.mk_zero] at this
    norm_num at this
  refine ⟨eR, sideT.1, w, sideT.2, ((WT ++ WL) ++ WB) ++ L.reverse,
    ⟨⟨hlink, hp3, hnotD⟩, hthird, hne₁, hne₂⟩, hsegsAll, ?_⟩
  have hcovT : Graph.edgesCover segmentDrawing WT = sideT.seg := edgesCover_eq_seg hmemT hcT
  have hcovL : Graph.edgesCover segmentDrawing WL = sideL.seg := edgesCover_eq_seg hmemL hcL
  have hcovB : Graph.edgesCover segmentDrawing WB = sideB.seg := edgesCover_eq_seg hmemB hcB
  have hcovR : Graph.edgesCover segmentDrawing WR = sideR.seg := edgesCover_eq_seg hmemR hcR
  refine subset_antisymm (fun z hz => ?_) (fun z hz => ?_)
  · obtain ⟨Q, hQ, hzQ⟩ := Graph.mem_edgesCover_iff.1 hz
    rw [edgeArc_segmentDrawing] at hzQ
    exact hsegsAll Q hQ hzQ
  · rw [← sides_cover] at hz
    rcases hz with ((hz | hz) | hz) | hz
    · rw [← hcovT] at hz
      obtain ⟨Q, hQ, hzQ⟩ := Graph.mem_edgesCover_iff.1 hz
      exact Graph.mem_edgesCover (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hQ)))) hzQ
    · rw [← hcovL] at hz
      obtain ⟨Q, hQ, hzQ⟩ := Graph.mem_edgesCover_iff.1 hz
      exact Graph.mem_edgesCover (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hQ)))) hzQ
    · rw [← hcovB] at hz
      obtain ⟨Q, hQ, hzQ⟩ := Graph.mem_edgesCover_iff.1 hz
      exact Graph.mem_edgesCover (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_append_right _ hQ))) hzQ
    · rw [← hcovR] at hz
      obtain ⟨Q, hQ, hzQ⟩ := Graph.mem_edgesCover_iff.1 hz
      rw [← List.mem_reverse, hL] at hQ
      rcases List.mem_cons.1 hQ with rfl | hQ'
      · exact Graph.mem_edgesCover List.mem_cons_self hzQ
      · exact Graph.mem_edgesCover (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_reverse.2 hQ'))) hzQ

/-- **`prop:anchored-square-mesh`, clause 3 as a cycle, for `squareMesh`.** -/
theorem squareMesh_outer_cycle_of_subdividesToPath {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (δ : ℝ) (anchors : List Plane)
    (hsub : SubdividesToPath (meshSegments (meshCount δ) fresh)
      (meshPoints (meshCount δ) fresh anchors)) :
    ∃ (e : Piece) (u v x : Plane) (D : List Piece),
      (squareMesh δ fresh anchors).IsLongCycle e u v D x ∧
        (∀ Q ∈ e :: D, Q.seg ⊆ modelCurve) ∧
        Graph.edgesCover segmentDrawing (e :: D) = modelCurve :=
  meshGraph_outer_cycle (two_le_meshCount δ) hfresh anchors hsub


/-- **The outer ring of the mesh is a 2-connected subgraph of the mesh.** The first step of the
blueprint's assembly of clause 5, for `squareMesh` itself: the cycle carrying `S` is 2-connected
by `lem:face-cycles`'s `Graph.IsLongCycle.isTwoConnected`. What is still missing is the rest of
the assembly — the inner rings as cycles, and the spokes attached as ears at their crossings
with each ring. -/
theorem squareMesh_outer_cycleGraph_isTwoConnected_of_subdividesToPath {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (δ : ℝ) (anchors : List Plane)
    (hsub : SubdividesToPath (meshSegments (meshCount δ) fresh)
      (meshPoints (meshCount δ) fresh anchors)) :
    ∃ (e : Piece) (u : Plane) (D : List Piece),
      ((squareMesh δ fresh anchors).cycleGraph u e D).IsTwoConnected ∧
        Graph.edgesCover segmentDrawing (e :: D) = modelCurve := by
  obtain ⟨e, u, v, x, D, hlc, -, hcov⟩ :=
    squareMesh_outer_cycle_of_subdividesToPath hfresh δ anchors hsub
  exact ⟨e, u, D, Graph.IsLongCycle.isTwoConnected hlc, hcov⟩

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/SquareMeshFixed.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/LocalGrid.lean ======
section


/-!
# The local source grid, and the missing hypothesis of the anchored square mesh

Two things, and the second is the more important.

## 1. `prop:anchored-square-mesh` clause 5 — which hypothesis repairs it

`docs/ROADMAP.md` records clause 5, *the skeleton of `T` is 2-connected*, as **false** for
`Schoenflies.squareMesh` when the fresh-point set is too small, and names
`Schoenflies.FreshDense` as "the shape the missing hypothesis should take". The first section
of this module checks that, and the answer is **no: `FreshDense` alone does not repair
clause 5.**

* `Schoenflies.freshDense_of_four_sqrt_two_le` — for `4√2 ≤ δ`, `FreshDense fresh δ` holds for
  **every** list `fresh`, the empty one included, because `S` itself has diameter `2√2`. So
  `FreshDense fresh δ` is vacuous at large `δ` and excludes nothing.
* `Schoenflies.freshDense_not_isTwoConnected` — the counterexample made formal: at
  `δ = 4√2` the hypotheses `0 < δ` and `FreshDense [] δ` both hold and
  `squareMesh δ [] anchors` is still not 2-connected.

What does repair it is `FreshDense` **together with a bound on `δ`**:

* `Schoenflies.exists_two_distinct_fresh_of_freshDense` — `FreshDense fresh δ` and `δ < 4`
  force two distinct fresh points. (`4` is not the sharp constant — `4√2` is — but it is the
  one a side of `S`, whose two ends are `2` apart, gives with no work. The blueprint's own
  `δ = ε_n = 2^{-n}` is far below either.)

and two distinct fresh points is exactly the right amount, because *fewer* is always fatal:

* `Schoenflies.not_isTwoConnected_meshGraph_of_fresh_subsingleton` — a mesh whose fresh points
  are not two distinct points is **never** 2-connected. This closes the case
  `SquareMeshFixed.lean` left open in prose: with exactly one fresh point `z` the mesh is
  connected, but `z` is a cut vertex, because the spoke at `z` is the only edge of the mesh
  that changes the sup norm and every other edge preserves it.

So the correct statement of clause 5 carries the hypothesis `∃ z ∈ fresh, ∃ w ∈ fresh, z ≠ w`,
which `FreshDense fresh δ ∧ δ < 4` supplies, and which is necessary as well as sufficient in
the degenerate range.

## 2. `prop:local-grid-attachment` — the grid

The blueprint's proof begins: *"Choose sufficiently fine finite horizontal and vertical
coordinate sets in `W`, with at least two intervals in each direction. Begin with the outer
rectangle of the resulting grid `K` … By `lem:subdivision-ear-preserve`, `K` is 2-connected."*

`Schoenflies.localGrid` is that `K`, as a `def`: the uniform `k × k` grid on the closed square
`W` of centre `p` and radius `s`. `Schoenflies/SquareMeshConnected.lean` and
`Schoenflies/SquareMeshFixed.lean` supply everything combinatorial about a grid, so what is
added here is the *quantitative* clause the proposition needs — every closed grid rectangle has
diameter `< ε` — together with the instantiation of the general grid lemmas at these
coordinates.

The rest of `prop:local-grid-attachment` — the overlay of `K` with the polygonal nonboundary
skeleton of `Γ`, the three cases, and the component-joining loop — is **not** here; see the
report.

## Blueprint

* `prop:anchored-square-mesh`, clause 5 — `freshDense_of_four_sqrt_two_le`,
  `freshDense_not_isTwoConnected`, `exists_two_distinct_fresh_of_freshDense`,
  `not_isTwoConnected_meshGraph_of_fresh_subsingleton`,
  `not_isTwoConnected_squareMesh_of_fresh_subsingleton`.
* `prop:local-grid-attachment`, the grid `K` — `localGrid`, `localGrid_isTwoConnected`,
  `localGrid_subdivide_isTwoConnected`, `localGrid_isDrawing`, `localGrid_outer_cycle`.
* `prop:local-grid-attachment`, clause 3 — `dist_le_of_mem_localGridCell` (the closed grid
  rectangle), `dist_lt_of_avoiding_localGrid` (a connected subset of `W` missing the grid),
  `localGridCount`, `localGridCount_spec`, `localGrid_fine`.
* `lem:union-two-connected` — used through `Graph.IsTwoConnected.union` and
  `Graph.IsTwoConnected.ear`; `Graph.IsTwoConnected.of_le_of_vertexSet_subset` is the
  "spanning 2-connected subgraph" form the assembly needs.
-/

open Metric Set
open scoped Graph

namespace Schoenflies

/-! ### The diameter of `S`

`S = modelCurve` is the frame of `[-1,1]²`, so any two of its points are at sup distance at
most `2` and hence at Euclidean distance at most `2√2`. That single bound is what makes
`FreshDense fresh δ` vacuous once `δ ≥ 4√2`. -/

/-- The sup distance is at most the Euclidean distance. -/
theorem supDist_le_dist (x y : Plane) : Plane.supDist x y ≤ dist x y := by
  rw [dist_eq_norm]
  exact Plane.supNorm_le_norm _

/-- **Any two points of `S` are within `2√2`.** -/
theorem dist_le_of_mem_modelCurve {x y : Plane} (hx : x ∈ modelCurve) (hy : y ∈ modelCurve) :
    dist x y ≤ 2 * Real.sqrt 2 := by
  have hsq : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  calc dist x y ≤ Real.sqrt 2 * Plane.supNorm (x - y) := dist_le_sqrt_two_mul_supNorm x y
    _ ≤ Real.sqrt 2 * (Plane.supNorm x + Plane.supNorm y) :=
        mul_le_mul_of_nonneg_left (supNorm_sub_le x y) hsq.le
    _ = 2 * Real.sqrt 2 := by
        rw [show Plane.supNorm x = 1 from hx, show Plane.supNorm y = 1 from hy]; ring

/-- **`FreshDense` is vacuous at large `δ`.** For `δ ≥ 4√2` *every* list of fresh points is
`δ`-dense, the empty one included: the whole of `S` has diameter `2√2 ≤ δ/2`.

This is the first half of the finding: `FreshDense` alone cannot be the missing hypothesis of
`prop:anchored-square-mesh` clause 5, because it does not exclude `fresh = []`. -/
theorem freshDense_of_four_sqrt_two_le {fresh : List Plane} {δ : ℝ}
    (hδ : 4 * Real.sqrt 2 ≤ δ) : FreshDense fresh δ := by
  intro A hA _ x hx y hy
  have := dist_le_of_mem_modelCurve (hA hx).1 (hA hy).1
  linarith

/-- **The counterexample, formally.** There is a positive `δ` for which `FreshDense [] δ`
holds and the mesh is still not 2-connected. So clause 5 is not repaired by adding
`FreshDense` alone. -/
theorem freshDense_not_isTwoConnected (anchors : List Plane) :
    ∃ δ : ℝ, 0 < δ ∧ FreshDense [] δ ∧ ¬ (squareMesh δ [] anchors).IsTwoConnected := by
  have hsq : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  exact ⟨4 * Real.sqrt 2, by linarith, freshDense_of_four_sqrt_two_le le_rfl,
    not_isTwoConnected_squareMesh_of_fresh_nil _ _⟩

/-! ### What does repair clause 5

A side of `S` is a connected subset of `S` whose two ends are `2` apart. If no two fresh points
are distinct then some side avoids all of them — a single point cannot lie on both the top and
the bottom side — and `FreshDense fresh δ` applied to that side forces `4 ≤ δ`. -/

/-- The two ends of the top or the bottom side of `S` are at distance at least `2`. -/
theorem two_le_dist_side {P : Piece} (h : P = sideT ∨ P = sideB) : (2 : ℝ) ≤ dist P.1 P.2 := by
  refine le_trans (le_of_eq ?_) (supDist_le_dist P.1 P.2)
  rcases h with rfl | rfl <;>
    · simp only [sideT, sideB, Plane.supDist, Plane.supNorm, Plane.sub_apply]
      norm_num

/-- A single point cannot lie on both horizontal sides of `S`, so one of them avoids a
one-point set. -/
theorem exists_side_avoiding (fresh : List Plane) (hsub : ∀ z ∈ fresh, ∀ w ∈ fresh, z = w) :
    ∃ P : Piece, (P = sideT ∨ P = sideB) ∧ ∀ z ∈ fresh, z ∉ P.seg := by
  by_cases hex : ∃ z, z ∈ fresh
  · obtain ⟨z, hz⟩ := hex
    by_cases hzT : z ∈ sideT.seg
    · refine ⟨sideB, Or.inr rfl, fun w hw hwB => ?_⟩
      have : w = z := hsub w hw z hz
      subst this
      exact sideT_disjoint_sideB hzT hwB
    · exact ⟨sideT, Or.inl rfl, fun w hw hwT => hzT (by rwa [← hsub w hw z hz])⟩
  · push Not at hex
    exact ⟨sideT, Or.inl rfl, fun z hz _ => absurd hz (hex z)⟩

/-- **`FreshDense` with a small `δ` gives two distinct fresh points.** This is the hypothesis
`prop:anchored-square-mesh` clause 5 actually needs, and the blueprint supplies it: its
`δ = ε_n = 2^{-n}` is well below `4`. -/
theorem exists_two_distinct_fresh_of_freshDense {fresh : List Plane} {δ : ℝ}
    (hdense : FreshDense fresh δ) (hδ : δ < 4) : ∃ z ∈ fresh, ∃ w ∈ fresh, z ≠ w := by
  by_contra hcon
  push Not at hcon
  obtain ⟨P, hP, havoid⟩ := exists_side_avoiding fresh hcon
  have hseg : P.seg ⊆ modelCurve \ {x | x ∈ fresh} := by
    intro x hx
    refine ⟨side_seg_subset_modelCurve ?_ hx, fun hmem => havoid x hmem hx⟩
    rcases hP with rfl | rfl
    exacts [Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))]
  have := hdense P.seg hseg (convex_segment P.1 P.2).isPreconnected
    P.1 (left_mem_segment ℝ _ _) P.2 (right_mem_segment ℝ _ _)
  have := two_le_dist_side hP
  linarith

/-! ### Fewer than two distinct fresh points is always fatal

`SquareMeshFixed.not_isTwoConnected_squareMesh_of_fresh_nil` settles `fresh = []` by showing
the mesh disconnected. The remaining degenerate case — exactly one fresh point — is settled
here, and by the same invariant.

Every edge of the mesh is a subsegment of a source segment, and a source segment is either a
side of a ring, on which the sup norm is constant, or the spoke at a fresh point `z`, along
which the only point of sup norm `1` is `z` itself. So once `z` is deleted, **no** edge of the
mesh joins a vertex of sup norm `1` to a vertex of smaller sup norm: `z` is a cut vertex. -/

/-- Along an edge of the mesh whose ends are both different from the one fresh point `z`, the
predicate "sup norm is `1`" is constant. -/
theorem supNorm_eq_one_iff_of_isLink {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ u ∈ fresh, u ∈ modelCurve) (hsub : ∀ u ∈ fresh, ∀ w ∈ fresh, u = w)
    {anchors : List Plane} {z : Plane} (hz : z ∈ fresh) {P : Piece} {x y : Plane}
    (h : (meshGraph N fresh anchors).IsLink P x y) (hx : x ≠ z) (hy : y ≠ z) :
    (Plane.supNorm x = 1 ↔ Plane.supNorm y = 1) := by
  obtain ⟨R, hR, hRsub⟩ := meshGraph_edge_source h.1
  -- the ends of `P`, in whichever order the link presents them
  have hends : (x = P.1 ∧ y = P.2) ∨ (x = P.2 ∧ y = P.1) := h.2
  rcases mem_meshSegments.1 hR with ⟨r, hr, hRr⟩ | ⟨u, hu, rfl⟩
  · -- a side of a ring: both ends have sup norm `r`
    have hring : P.seg ⊆ ringSet r :=
      hRsub.trans (ringPieces_seg_subset (meshRadii_pos hN hr).le hRr)
    have h1 : Plane.supNorm P.1 = r := hring (left_mem_segment ℝ _ _)
    have h2 : Plane.supNorm P.2 = r := hring (right_mem_segment ℝ _ _)
    rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [by rw [h1, h2], by rw [h1, h2]]
  · -- the spoke at the single fresh point: sup norm `1` only at its outer end
    rw [hsub u hu z hz] at hRsub
    have hspoke : ∀ q ∈ (spokePiece N z).seg, Plane.supNorm q = 1 → q = z := by
      intro q hq hq1
      have : q ∈ (spokePiece N z).seg ∩ modelCurve := ⟨hq, hq1⟩
      rwa [spokePiece_inter_modelCurve hN (hfresh z hz)] at this
    have hne : ∀ q, (q = P.1 ∨ q = P.2) → q ≠ z → Plane.supNorm q ≠ 1 := by
      rintro q (rfl | rfl) hqz hq1
      exacts [hqz (hspoke _ (hRsub (left_mem_segment ℝ _ _)) hq1),
        hqz (hspoke _ (hRsub (right_mem_segment ℝ _ _)) hq1)]
    rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun hc => absurd hc (hne _ (Or.inl rfl) hx),
        fun hc => absurd hc (hne _ (Or.inr rfl) hy)⟩
    · exact ⟨fun hc => absurd hc (hne _ (Or.inr rfl) hx),
        fun hc => absurd hc (hne _ (Or.inl rfl) hy)⟩

/-- An end of a side of the outer ring is a vertex of the mesh. -/
theorem corner_mem_vertexSet_meshGraph {N : ℕ} (hN : 2 ≤ N) {fresh anchors : List Plane}
    {R : Piece} (hR : R ∈ ringPieces 1) : R.1 ∈ V(meshGraph N fresh anchors) :=
  end_mem_vertexSet_meshGraph (outer_ringPieces_mem hN hR) (Or.inl rfl)

theorem supNorm_corner_pp : Plane.supNorm (Plane.mk (1 : ℝ) (1 : ℝ)) = 1 := by
  simp [Plane.supNorm]

theorem supNorm_corner_mm : Plane.supNorm (Plane.mk (-1 : ℝ) (-1 : ℝ)) = 1 := by
  simp [Plane.supNorm]

/-- Whichever point `z` is, one of the two corners `(1,1)`, `(-1,-1)` differs from it and is a
vertex of the mesh of sup norm `1`. -/
theorem exists_outer_vertex_ne {N : ℕ} (hN : 2 ≤ N) {fresh anchors : List Plane} (z : Plane) :
    ∃ c : Plane, c ∈ V(meshGraph N fresh anchors) ∧ Plane.supNorm c = 1 ∧ c ≠ z := by
  by_cases h : (Plane.mk (1 : ℝ) (1 : ℝ)) = z
  · refine ⟨Plane.mk (-1 : ℝ) (-1 : ℝ), corner_mem_vertexSet_meshGraph (fresh := fresh)
      (anchors := anchors) hN (R := (Plane.mk (-1) (-1), Plane.mk 1 (-1))) (by simp [ringPieces]),
      supNorm_corner_mm, ?_⟩
    rw [← h]
    exact mk_ne_mk_of_fst (by norm_num)
  · exact ⟨Plane.mk (1 : ℝ) (1 : ℝ), corner_mem_vertexSet_meshGraph (fresh := fresh)
      (anchors := anchors) hN (R := (Plane.mk 1 1, Plane.mk (-1) 1)) (by simp [ringPieces]),
      supNorm_corner_pp, h⟩

/-- The corner of the innermost ring is a vertex of the mesh, and its sup norm is not `1`. -/
theorem exists_inner_vertex {N : ℕ} (hN : 2 ≤ N) {fresh anchors : List Plane} :
    ∃ c : Plane, c ∈ V(meshGraph N fresh anchors) ∧ Plane.supNorm c ≠ 1 := by
  refine ⟨Plane.mk ((N : ℝ)⁻¹) ((N : ℝ)⁻¹),
    end_mem_vertexSet_meshGraph
      (R := (Plane.mk ((N : ℝ)⁻¹) ((N : ℝ)⁻¹), Plane.mk (-(N : ℝ)⁻¹) ((N : ℝ)⁻¹)))
      (mem_meshSegments.2 (Or.inl ⟨(N : ℝ)⁻¹, inv_mem_meshRadii hN, by simp [ringPieces]⟩))
      (Or.inl rfl), ?_⟩
  rw [supNorm_mk, abs_of_nonneg (inv_cast_pos hN).le, max_self]
  exact ne_of_lt (inv_cast_lt_one hN)

/-- **A mesh whose fresh points are not two distinct points is never 2-connected.** With none
the mesh is disconnected (`not_connected_meshGraph_of_fresh_nil`); with one, `z`, the point `z`
is a cut vertex.

This is the second half of the finding: two distinct fresh points is not merely a convenient
hypothesis for clause 5, it is a *necessary* one. -/
theorem not_isTwoConnected_meshGraph_of_fresh_subsingleton {N : ℕ} (hN : 2 ≤ N)
    {fresh : List Plane} (hfresh : ∀ u ∈ fresh, u ∈ modelCurve)
    (hsub : ∀ u ∈ fresh, ∀ w ∈ fresh, u = w) (anchors : List Plane) :
    ¬ (meshGraph N fresh anchors).IsTwoConnected := by
  by_cases hex : ∃ z, z ∈ fresh
  swap
  · push Not at hex
    obtain rfl : fresh = [] := List.eq_nil_iff_forall_not_mem.2 hex
    exact fun h => not_connected_meshGraph_of_fresh_nil hN anchors h.connected
  obtain ⟨z, hz⟩ := hex
  intro h2
  -- after deleting `z`, no edge changes the truth of "the sup norm is `1`"
  have hinv : ∀ {u v : Plane}, ((meshGraph N fresh anchors).deleteVerts {z}).Reaches u v →
      (Plane.supNorm u = 1 ↔ Plane.supNorm v = 1) := by
    rintro u v ⟨W, hW⟩
    induction hW with
    | nil => exact Iff.rfl
    | @cons a b c e W hl _ ih =>
      rw [Graph.deleteVerts_isLink] at hl
      exact (supNorm_eq_one_iff_of_isLink hN hfresh hsub hz hl.1
        (by simpa using hl.2.1) (by simpa using hl.2.2)).trans ih
  obtain ⟨c, hcV, hc1, hcz⟩ := exists_outer_vertex_ne (fresh := fresh) (anchors := anchors) hN z
  obtain ⟨d, hdV, hd1⟩ := exists_inner_vertex (fresh := fresh) (anchors := anchors) hN
  have hdz : d ≠ z := by
    rintro rfl
    exact hd1 (hfresh d hz)
  have := hinv ((h2.deleteVerts_connected' z).reaches
    (Graph.mem_deleteVerts_singleton_of_ne hcV hcz)
    (Graph.mem_deleteVerts_singleton_of_ne hdV hdz))
  exact hd1 (this.1 hc1)

/-- **`prop:anchored-square-mesh` clause 5 needs two distinct fresh points**, for
`Schoenflies.squareMesh` itself. -/
theorem not_isTwoConnected_squareMesh_of_fresh_subsingleton {fresh : List Plane}
    (hfresh : ∀ u ∈ fresh, u ∈ modelCurve) (hsub : ∀ u ∈ fresh, ∀ w ∈ fresh, u = w)
    (δ : ℝ) (anchors : List Plane) : ¬ (squareMesh δ fresh anchors).IsTwoConnected :=
  not_isTwoConnected_meshGraph_of_fresh_subsingleton (two_le_meshCount δ) hfresh hsub anchors

end Schoenflies

/-! ### A spanning 2-connected subgraph makes the whole graph 2-connected

The form in which every assembly out of `lem:union-two-connected` is finished: a chain of
unions produces *some* graph, and what the consumer wants is 2-connectivity of the graph it
started from. As long as the assembled graph is a subgraph that misses no vertex, the two
coincide — extra edges can only help connectivity. -/

namespace Graph

variable {α β : Type*} {H K : Graph α β}

/-- Connectedness passes up to a graph with the same vertices. -/
theorem Connected.of_spanning_le (hH : H.Connected) (hHK : H ≤ K) (hV : V(K) ⊆ V(H)) :
    K.Connected := by
  obtain ⟨u, hu⟩ := hH.nonempty
  exact Connected.of_hub (hHK.vertexSet_mono hu) fun x hx => (hH.reaches hu (hV hx)).mono hHK

/-- **2-connectivity passes up to a graph with the same vertices.** -/
theorem IsTwoConnected.of_le_of_vertexSet_subset (hH : H.IsTwoConnected) (hHK : H ≤ K)
    (hV : V(K) ⊆ V(H)) : K.IsTwoConnected where
  hasThreeVertices := hH.hasThreeVertices.mono hHK.vertexSet_mono
  connected := hH.connected.of_spanning_le hHK hV
  deleteVerts_connected := fun x _ =>
    (hH.deleteVerts_connected' x).of_spanning_le (deleteVerts_mono hHK _) (by
      simp only [vertexSet_deleteVerts]
      exact Set.sdiff_subset_sdiff_left hV)

end Graph

namespace Schoenflies

/-! ### Uniform coordinates

`prop:local-grid-attachment` asks for "sufficiently fine finite horizontal and vertical
coordinate sets in `W`, with at least two intervals in each direction". Equally spaced ones
serve, and they make the fineness a single division. -/

/-- The `i`-th of the equally spaced coordinates starting at `a` with step `h`. -/
noncomputable def uniformCoord (a h : ℝ) (i : ℕ) : ℝ := a + i * h

@[simp] theorem uniformCoord_zero (a h : ℝ) : uniformCoord a h 0 = a := by
  simp [uniformCoord]

theorem uniformCoord_strictMono {h : ℝ} (hh : 0 < h) (a : ℝ) :
    StrictMono (uniformCoord a h) := by
  intro i j hij
  have hlt : (i : ℝ) < j := by exact_mod_cast hij
  have := mul_lt_mul_of_pos_right hlt hh
  simp only [uniformCoord]
  linarith

theorem uniformCoord_le {h : ℝ} (hh : 0 < h) (a : ℝ) {i j : ℕ} (hij : i ≤ j) :
    uniformCoord a h i ≤ uniformCoord a h j := (uniformCoord_strictMono hh a).monotone hij

/-- **A preconnected set of reals inside `[a, a + k·h]` that avoids every coordinate
`a + i·h` has diameter less than `h`.** Two of its points more than `h` apart would straddle
one of the coordinates, and a preconnected subset of `ℝ` contains the interval between any two
of its points. -/
theorem abs_sub_lt_of_avoiding {a h : ℝ} (hh : 0 < h) {k : ℕ} {I : Set ℝ}
    (hI : IsPreconnected I) (hIsub : I ⊆ Set.Icc a (a + k * h))
    (havoid : ∀ i ≤ k, uniformCoord a h i ∉ I) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    |x - y| < h := by
  -- one direction suffices, and the other is the same with `x` and `y` exchanged
  have key : ∀ u ∈ I, ∀ v ∈ I, u ≤ v → v - u < h := by
    intro u hu v hv huv
    by_contra hcon
    push Not at hcon
    have hua : a ≤ u := (hIsub hu).1
    have hq0 : 0 ≤ (u - a) / h := div_nonneg (by linarith) hh.le
    set i : ℕ := ⌈(u - a) / h⌉₊ with hi
    have hile : (u - a) / h ≤ (i : ℝ) := Nat.le_ceil _
    have hilt : (i : ℝ) < (u - a) / h + 1 := Nat.ceil_lt_add_one hq0
    have hcu : u ≤ uniformCoord a h i := by
      have := (div_le_iff₀ hh).1 hile
      simp only [uniformCoord]; linarith
    have hcv : uniformCoord a h i ≤ v := by
      have : (i : ℝ) * h < (u - a) + h := by
        have := mul_lt_mul_of_pos_right hilt hh
        rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hh), one_mul] at this
        linarith
      simp only [uniformCoord]; linarith
    have hik : i ≤ k := by
      have hvk : v ≤ a + k * h := (hIsub hv).2
      have : (i : ℝ) * h ≤ (k : ℝ) * h := by
        simp only [uniformCoord] at hcv; linarith
      have : (i : ℝ) ≤ (k : ℝ) := le_of_mul_le_mul_right this hh
      exact_mod_cast this
    exact havoid i hik (hI.Icc_subset hu hv (Set.mem_Icc.2 ⟨hcu, hcv⟩))
  rcases le_total x y with hxy | hxy
  · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact key x hx y hy hxy
  · rw [abs_of_nonneg (by linarith)]
    exact key y hy x hx hxy

/-! ### The local grid

`prop:local-grid-attachment` clauses 2 and 3: a rectangular grid on the window `W`, all of
whose closed rectangles are smaller than `ε`. Everything combinatorial about it — that it is
2-connected, that it stays 2-connected after subdivision, that it is a plane graph and that its
boundary is a distinguished cycle — comes from `Schoenflies/SquareMeshConnected.lean` and
`Schoenflies/SquareMeshFixed.lean`; the content added here is the fineness. -/

variable {p : Plane} {s ε : ℝ} {k : ℕ}

/-- The `x`-coordinates of the local grid on the closed square of centre `p` and radius `s`,
cut into `k` intervals. -/
noncomputable def localGridX (p : Plane) (s : ℝ) (k : ℕ) : ℕ → ℝ :=
  uniformCoord (p 0 - s) (2 * s / k)

/-- The `y`-coordinates of the local grid. -/
noncomputable def localGridY (p : Plane) (s : ℝ) (k : ℕ) : ℕ → ℝ :=
  uniformCoord (p 1 - s) (2 * s / k)

/-- The edges of the local grid, as a list of segments. -/
noncomputable def localGridEdges (p : Plane) (s : ℝ) (k : ℕ) : List Piece :=
  gridEdges (localGridX p s k) (localGridY p s k) k k

/-- **The local grid** of `prop:local-grid-attachment`: the uniform `k × k` rectangular grid on
the closed square `W` of centre `p` and radius `s`. -/
noncomputable def localGrid (p : Plane) (s : ℝ) (k : ℕ) : Graph Plane Piece :=
  gridGraph (localGridX p s k) (localGridY p s k) k k

theorem localGrid_eq (p : Plane) (s : ℝ) (k : ℕ) :
    localGrid p s k = pieceListGraph (localGridEdges p s k) := rfl

theorem localGrid_step_pos (hs : 0 < s) (hk : 1 ≤ k) : 0 < 2 * s / (k : ℝ) := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  positivity

theorem localGridX_strictMono (hs : 0 < s) (hk : 1 ≤ k) :
    StrictMono (localGridX p s k) := uniformCoord_strictMono (localGrid_step_pos hs hk) _

theorem localGridY_strictMono (hs : 0 < s) (hk : 1 ≤ k) :
    StrictMono (localGridY p s k) := uniformCoord_strictMono (localGrid_step_pos hs hk) _

@[simp] theorem localGridX_zero (p : Plane) (s : ℝ) (k : ℕ) :
    localGridX p s k 0 = p 0 - s := uniformCoord_zero _ _

@[simp] theorem localGridY_zero (p : Plane) (s : ℝ) (k : ℕ) :
    localGridY p s k 0 = p 1 - s := uniformCoord_zero _ _

theorem localGridX_last (hk : 1 ≤ k) : localGridX p s k k = p 0 + s := by
  have hkR : (k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    exact ne_of_gt this
  simp only [localGridX, uniformCoord]
  field_simp
  ring

theorem localGridY_last (hk : 1 ≤ k) : localGridY p s k k = p 1 + s := by
  have hkR : (k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    exact ne_of_gt this
  simp only [localGridY, uniformCoord]
  field_simp
  ring

/-- **`prop:local-grid-attachment`: the grid `K` is 2-connected.** -/
theorem localGrid_isTwoConnected (hs : 0 < s) (hk : 1 ≤ k) :
    (localGrid p s k).IsTwoConnected :=
  gridGraph_isTwoConnected hk hk
    (fun i _ => ne_of_lt ((localGridX_strictMono hs hk) (Nat.lt_succ_self i)))
    (fun j _ => ne_of_lt ((localGridY_strictMono hs hk) (Nat.lt_succ_self j)))

/-- **The grid stays 2-connected after subdivision** — the `lem:subdivision-ear-preserve` half
of the blueprint's argument, at these coordinates. The overlay of `K` with the skeleton of `Γ`
subdivides `K` at the crossing points, and no hypothesis on those points is needed. -/
theorem localGrid_subdivide_isTwoConnected (hs : 0 < s) (hk : 1 ≤ k) (points : List Plane) :
    (pieceListGraph (subdivide (localGridEdges p s k) points)).IsTwoConnected :=
  gridGraph_subdivide_isTwoConnected ((localGridX_strictMono hs hk).strictMonoOn _)
    ((localGridY_strictMono hs hk).strictMonoOn _) hk hk points

/-- **The grid is a plane graph**, drawn with straight edges. -/
theorem localGrid_isDrawing (hs : 0 < s) (hk : 1 ≤ k) :
    Graph.IsDrawing (localGrid p s k) segmentDrawing :=
  gridGraph_isDrawing ((localGridX_strictMono hs hk).strictMonoOn _)
    ((localGridY_strictMono hs hk).strictMonoOn _) hk hk

/-- **The outer boundary of the local grid is a cycle**, and it occupies the frame of `W`. -/
theorem localGrid_outer_cycle (hs : 0 < s) (hk : 1 ≤ k) :
    (localGrid p s k).IsCycleThrough
        (gridBoundaryLast (localGridX p s k) (localGridY p s k) k k)
        (gridBoundaryPt (localGridX p s k) (localGridY p s k) k k 0)
        (gridBoundaryPt (localGridX p s k) (localGridY p s k) k k (2 * k + 2 * k - 1))
        (gridBoundaryDetour (localGridX p s k) (localGridY p s k) k k) ∧
      Graph.edgesCover segmentDrawing
          (gridBoundaryLast (localGridX p s k) (localGridY p s k) k k ::
            gridBoundaryDetour (localGridX p s k) (localGridY p s k) k k)
        = (segment ℝ (Plane.mk (p 0 - s) (p 1 - s)) (Plane.mk (p 0 + s) (p 1 - s)) ∪
            segment ℝ (Plane.mk (p 0 + s) (p 1 - s)) (Plane.mk (p 0 + s) (p 1 + s))) ∪
          (segment ℝ (Plane.mk (p 0 - s) (p 1 + s)) (Plane.mk (p 0 + s) (p 1 + s)) ∪
            segment ℝ (Plane.mk (p 0 - s) (p 1 - s)) (Plane.mk (p 0 - s) (p 1 + s))) := by
  have hxmono : ∀ i, i < k → localGridX p s k i ≤ localGridX p s k (i + 1) :=
    fun i _ => (localGridX_strictMono hs hk).monotone (Nat.le_succ i)
  have hymono : ∀ j, j < k → localGridY p s k j ≤ localGridY p s k (j + 1) :=
    fun j _ => (localGridY_strictMono hs hk).monotone (Nat.le_succ j)
  refine ⟨gridGraph_isCycleThrough_boundary hk hk
    (((localGridX_strictMono hs hk).strictMonoOn _).injOn)
    (((localGridY_strictMono hs hk).strictMonoOn _).injOn), ?_⟩
  rw [edgesCover_gridBoundary hk hk hxmono hymono]
  simp only [gridPt, localGridX_zero, localGridY_zero, localGridX_last hk, localGridY_last hk]

/-! ### Fineness

The one quantitative clause: every closed grid rectangle is smaller than `ε`. Stated twice —
for the closed rectangle itself, which is the blueprint's wording, and for any connected subset
of `W` that avoids the grid, which is the form a face of the overlay arrives in. -/

/-- The closed grid rectangle with lower-left index `(i, j)`. -/
def localGridCell (p : Plane) (s : ℝ) (k i j : ℕ) : Set Plane :=
  {z | z 0 ∈ Set.Icc (localGridX p s k i) (localGridX p s k (i + 1)) ∧
    z 1 ∈ Set.Icc (localGridY p s k j) (localGridY p s k (j + 1))}

theorem dist_le_of_supNorm_bounds {x y : Plane} {c : ℝ} (h0 : |x 0 - y 0| ≤ c)
    (h1 : |x 1 - y 1| ≤ c) : dist x y ≤ Real.sqrt 2 * c := by
  have hsq : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  refine le_trans (dist_le_sqrt_two_mul_supNorm x y) (mul_le_mul_of_nonneg_left ?_ hsq.le)
  simp only [Plane.supNorm, Plane.sub_apply]
  exact max_le h0 h1

theorem dist_lt_of_supNorm_bounds {x y : Plane} {c : ℝ} (h0 : |x 0 - y 0| < c)
    (h1 : |x 1 - y 1| < c) : dist x y < Real.sqrt 2 * c := by
  have hsq : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  refine lt_of_le_of_lt (dist_le_sqrt_two_mul_supNorm x y) (mul_lt_mul_of_pos_left ?_ hsq)
  simp only [Plane.supNorm, Plane.sub_apply]
  exact max_lt h0 h1

/-- **`prop:local-grid-attachment` clause 3.** Every closed grid rectangle has diameter at most
`√2 · (2s/k)`. -/
theorem dist_le_of_mem_localGridCell {i j : ℕ} {x y : Plane}
    (hx : x ∈ localGridCell p s k i j) (hy : y ∈ localGridCell p s k i j) :
    dist x y ≤ Real.sqrt 2 * (2 * s / k) := by
  have hstep : localGridX p s k (i + 1) - localGridX p s k i = 2 * s / k := by
    simp only [localGridX, uniformCoord]; push_cast; ring
  have hstep' : localGridY p s k (j + 1) - localGridY p s k j = 2 * s / k := by
    simp only [localGridY, uniformCoord]; push_cast; ring
  refine dist_le_of_supNorm_bounds ?_ ?_
  · rw [abs_le]
    constructor <;> [linarith [hx.1.1, hy.1.2]; linarith [hx.1.2, hy.1.1]]
  · rw [abs_le]
    constructor <;> [linarith [hx.2.1, hy.2.2]; linarith [hx.2.2, hy.2.1]]

/-- The grid line at index `i` is part of the grid: a point of `W` whose first coordinate is a
grid coordinate lies on the grid. -/
theorem mem_cover_of_coord_eq (hs : 0 < s) (hk : 1 ≤ k) {z : Plane} {i : ℕ} (hi : i ≤ k)
    (hz : z ∈ Plane.closedSquare p s) (hz0 : z 0 = localGridX p s k i) :
    z ∈ cover (localGridEdges p s k) := by
  have hymono : ∀ j, j < k → localGridY p s k j ≤ localGridY p s k (j + 1) :=
    fun j _ => (localGridY_strictMono hs hk).monotone (Nat.le_succ j)
  have hbounds := Plane.closedSquare_eq_inter p s ▸ hz
  obtain ⟨-, h3, h4⟩ : _ ∧ (p 1 - s ≤ z 1) ∧ (z 1 ≤ p 1 + s) := hbounds
  have hmem : z ∈ segment ℝ (gridPt (localGridX p s k) (localGridY p s k) i 0)
      (gridPt (localGridX p s k) (localGridY p s k) i k) := by
    refine mem_segment_vert.2 ⟨hz0, ?_⟩
    rw [segment_eq_Icc ((localGridY_strictMono hs hk).monotone (Nat.zero_le k))]
    rw [localGridY_zero, localGridY_last hk]
    exact ⟨h3, h4⟩
  rw [← iUnion_gridVEdge_seg hk hymono i] at hmem
  simp only [Set.mem_iUnion, Set.mem_Iio, exists_prop] at hmem
  obtain ⟨j, hj, hzj⟩ := hmem
  exact mem_cover_iff.2 ⟨_, gridVEdge_mem_gridEdges hi hj hk, hzj⟩

/-- The same for the second coordinate. -/
theorem mem_cover_of_coord_eq' (hs : 0 < s) (hk : 1 ≤ k) {z : Plane} {j : ℕ} (hj : j ≤ k)
    (hz : z ∈ Plane.closedSquare p s) (hz1 : z 1 = localGridY p s k j) :
    z ∈ cover (localGridEdges p s k) := by
  have hxmono : ∀ i, i < k → localGridX p s k i ≤ localGridX p s k (i + 1) :=
    fun i _ => (localGridX_strictMono hs hk).monotone (Nat.le_succ i)
  have hbounds := Plane.closedSquare_eq_inter p s ▸ hz
  obtain ⟨⟨h1, h2⟩, -⟩ : ((p 0 - s ≤ z 0) ∧ (z 0 ≤ p 0 + s)) ∧ _ := hbounds
  have hmem : z ∈ segment ℝ (gridPt (localGridX p s k) (localGridY p s k) 0 j)
      (gridPt (localGridX p s k) (localGridY p s k) k j) := by
    refine mem_segment_horiz.2 ⟨hz1, ?_⟩
    rw [segment_eq_Icc ((localGridX_strictMono hs hk).monotone (Nat.zero_le k))]
    rw [localGridX_zero, localGridX_last hk]
    exact ⟨h1, h2⟩
  rw [← iUnion_gridHEdge_seg hk hxmono j] at hmem
  simp only [Set.mem_iUnion, Set.mem_Iio, exists_prop] at hmem
  obtain ⟨i, hi, hzi⟩ := hmem
  exact mem_cover_iff.2 ⟨_, gridHEdge_mem_gridEdges hi hj hk, hzi⟩

/-- **`prop:local-grid-attachment` clause 3, in the form the overlay consumes.** A connected
subset of the window `W` that avoids the grid has diameter less than `√2 · (2s/k)`: it is
trapped inside one open grid rectangle, coordinate by coordinate. -/
theorem dist_lt_of_avoiding_localGrid (hs : 0 < s) (hk : 1 ≤ k) {F : Set Plane}
    (hF : IsPreconnected F) (hFW : F ⊆ Plane.closedSquare p s)
    (havoid : ∀ z ∈ F, z ∉ cover (localGridEdges p s k)) {x y : Plane}
    (hx : x ∈ F) (hy : y ∈ F) : dist x y < Real.sqrt 2 * (2 * s / k) := by
  have hstep := localGrid_step_pos hs hk
  have hcoord : ∀ (m : Fin 2) (a : ℝ), (∀ i ≤ k, uniformCoord a (2 * s / k) i ∉
      ((fun z : Plane => z m) '' F)) →
      (∀ z ∈ F, a ≤ z m ∧ z m ≤ a + k * (2 * s / k)) →
      |x m - y m| < 2 * s / k := by
    intro m a havd hbd
    refine abs_sub_lt_of_avoiding hstep (hF.image _ (Plane.continuous_coord m).continuousOn)
      ?_ havd ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    exact Set.mem_Icc.2 (hbd z hz)
  have hbdX : ∀ z ∈ F, (p 0 - s) ≤ z 0 ∧ z 0 ≤ (p 0 - s) + k * (2 * s / k) := by
    intro z hz
    have hbounds := Plane.closedSquare_eq_inter p s ▸ hFW hz
    obtain ⟨⟨h1, h2⟩, -⟩ : ((p 0 - s ≤ z 0) ∧ (z 0 ≤ p 0 + s)) ∧ _ := hbounds
    refine ⟨h1, ?_⟩
    have := localGridX_last (p := p) (s := s) hk
    simp only [localGridX, uniformCoord] at this
    linarith
  have hbdY : ∀ z ∈ F, (p 1 - s) ≤ z 1 ∧ z 1 ≤ (p 1 - s) + k * (2 * s / k) := by
    intro z hz
    have hbounds := Plane.closedSquare_eq_inter p s ▸ hFW hz
    obtain ⟨-, h3, h4⟩ : _ ∧ (p 1 - s ≤ z 1) ∧ (z 1 ≤ p 1 + s) := hbounds
    refine ⟨h3, ?_⟩
    have := localGridY_last (p := p) (s := s) hk
    simp only [localGridY, uniformCoord] at this
    linarith
  refine dist_lt_of_supNorm_bounds (hcoord 0 (p 0 - s) ?_ hbdX) (hcoord 1 (p 1 - s) ?_ hbdY)
  · rintro i hi ⟨z, hz, hzeq⟩
    exact havoid z hz (mem_cover_of_coord_eq hs hk hi (hFW hz)
      (by simpa [localGridX] using hzeq))
  · rintro j hj ⟨z, hz, hzeq⟩
    exact havoid z hz (mem_cover_of_coord_eq' hs hk hj (hFW hz)
      (by simpa [localGridY] using hzeq))

/-! ### Choosing the mesh

`prop:local-grid-attachment` clause 3 asks for rectangles of diameter `< ε`. -/

/-- The number of intervals per side of `W` that makes every grid rectangle smaller than
`ε`. -/
noncomputable def localGridCount (s ε : ℝ) : ℕ := max 1 (⌈2 * Real.sqrt 2 * s / ε⌉₊ + 1)

theorem one_le_localGridCount (s ε : ℝ) : 1 ≤ localGridCount s ε := le_max_left _ _

theorem localGridCount_spec (hε : 0 < ε) :
    Real.sqrt 2 * (2 * s / (localGridCount s ε : ℕ)) < ε := by
  have hN : (1 : ℝ) ≤ (localGridCount s ε : ℕ) := by
    exact_mod_cast one_le_localGridCount s ε
  have hN0 : (0 : ℝ) < (localGridCount s ε : ℕ) := by linarith
  have h1 : 2 * Real.sqrt 2 * s / ε < ((localGridCount s ε : ℕ) : ℝ) := by
    calc 2 * Real.sqrt 2 * s / ε ≤ (⌈2 * Real.sqrt 2 * s / ε⌉₊ : ℝ) := Nat.le_ceil _
      _ < (⌈2 * Real.sqrt 2 * s / ε⌉₊ : ℝ) + 1 := by linarith
      _ ≤ ((localGridCount s ε : ℕ) : ℝ) := by
          exact_mod_cast le_max_right 1 (⌈2 * Real.sqrt 2 * s / ε⌉₊ + 1)
  rw [div_lt_iff₀ hε] at h1
  rw [mul_div_assoc', div_lt_iff₀ hN0]
  linarith

/-- **`prop:local-grid-attachment` clauses 2 and 3, packaged.** On the window `W` of centre `p`
and radius `s` there is a rectangular grid — 2-connected, still 2-connected after any
subdivision, a plane graph — every closed rectangle of which has diameter `< ε`. -/
theorem localGrid_fine (hs : 0 < s) (hε : 0 < ε) :
    (localGrid p s (localGridCount s ε)).IsTwoConnected ∧
      Graph.IsDrawing (localGrid p s (localGridCount s ε)) segmentDrawing ∧
      ∀ i j : ℕ, ∀ x ∈ localGridCell p s (localGridCount s ε) i j,
        ∀ y ∈ localGridCell p s (localGridCount s ε) i j, dist x y < ε := by
  have hk := one_le_localGridCount s ε
  refine ⟨localGrid_isTwoConnected hs hk, localGrid_isDrawing hs hk, fun i j x hx y hy => ?_⟩
  exact lt_of_le_of_lt (dist_le_of_mem_localGridCell hx hy) (localGridCount_spec hε)

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/LocalGrid.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/GridAttach.lean ======
section


/-!
# Attaching a local source grid — `prop:local-grid-attachment`

`Schoenflies/LocalGrid.lean` built the grid `K` itself and its quantitative clause 3. This
module is the *rest* of the proposition: the overlay of `K` with the polygonal nonboundary
skeleton of `Γ`, the three cases of the union argument, and the component-joining loop.

## Blueprint

* `lem:polygonal-overlay`, with the convention of `rem:polygonal-overlay-convention` —
  `Schoenflies.attachPoints`, `Schoenflies.attachGraph`, `Schoenflies.attachGraph_isDrawing`,
  `Schoenflies.attachGraph_pointSet`.
* `lem:subdivision-ear-preserve` — `Graph.SameLinks` and
  `Schoenflies.overlayGraph_isTwoConnected`, the bridge that lets the raw-subdivision
  2-connectivity of `Schoenflies/SquareMeshFixed.lean` reach an overlay graph at all (see the
  next section); `Schoenflies.pieceListGraph_append_crosscut`, the single-ear step.
* `lem:union-two-connected` — `Schoenflies.overlayGraph_append_isTwoConnected` and
  `Schoenflies.attachGraph_isTwoConnected`, the blueprint's three cases in one statement.
* the auxiliary crosscut `E` of the two degenerate cases — `Schoenflies.exists_crosscut`,
  `Schoenflies.frontier_face_subset_pointSet`, `Schoenflies.seg_subset_crosscut`
  ("since `E` contains `J`") and `Schoenflies.two_common_of_crosscut`.
* the component-joining loop — `Schoenflies.isConnected_union_joins` and its cover form
  `Schoenflies.isConnected_cover_diff_of_joins`.
* `prop:local-grid-attachment` itself — `Schoenflies.gridAttachPieces`,
  `Schoenflies.gridAttachGraph`, with clause 1 `gridAttachGraph_isConnected_diff`, clause 2
  `localGrid_subset_gridAttachGraph`, clause 3 `attachGraph_localGridCell_diam`, and
  2-connectivity `gridAttachGraph_isTwoConnected`.

## The bridge that was missing: 2-connectivity of an overlay graph

`Schoenflies/SquareMeshFixed.lean` proves `pieceListGraph_subdivide_isTwoConnected`: the graph
of a **raw** subdivided piece list is 2-connected. `Schoenflies/OverlayGraph.lean` builds the
overlay as `overlayGraph pieces points`, whose edges are the subdivided pieces *oriented and
deduplicated*. Nothing on `main` connects the two, so no overlay graph anywhere in the
development was known to be 2-connected — including `Schoenflies.squareMesh`, whose clause 5
is the subject of the first half of `LocalGrid.lean`.

Orienting renames an edge `(a, b)` to `(b, a)` and deduplication drops repeats, so the two
graphs are not equal and are not isomorphic by an identity on edges. But 2-connectivity does
not see edge *names*: it is a statement about which pairs of vertices are joined. That is what
`Graph.SameLinks` isolates — same vertex set, same joined pairs — and it transfers `Connected`,
`deleteVerts`, and hence `IsTwoConnected` in both directions.

## What is a hypothesis here, and why

Three things the blueprint's proof uses are hypotheses of the assembled theorems rather than
lemmas of this module, and all three are statements about `Γ`, never about the grid.

* `hΓ` of `gridAttachGraph_isTwoConnected` — the skeleton of `Γ`, with the case's crosscut and
  the loop's joining arcs appended and everything subdivided at the crossing points, is still
  2-connected. `Γ` itself is 2-connected by hypothesis of the proposition; the subdivision is
  `lem:subdivision-ear-preserve` (a), which is `pieceListGraph_subdivide_isTwoConnected` for the
  polygonal part and `Graph.IsTwoConnected.replace_edge_by_path` for the arcs of `C`; the ears
  are `lem:subdivision-ear-preserve` (b), which is `Graph.IsTwoConnected.ear`, and
  `pieceListGraph_append_crosscut` is that step for one straight crosscut. It is not proved here
  because this module never sees `Γ`'s drawing — `C` is not drawn by segments, so `Γ` is not a
  `pieceListGraph` and the union argument has to stay combinatorial.
* `hcov` of `gridAttachGraph_isConnected_diff` — that finitely many representatives meet every
  component of `|L| ∖ C`. This is the blueprint's *"since there are only finitely many
  components"*, and it is where the loop's termination lives. Nothing on `main` proves finiteness
  of a component count for a plane set.
* the joining arcs themselves — supplied to `gridAttachGraph_isConnected_diff` as the family
  `Jarc`, with the four properties `lem:polygonal-connected` gives them
  (`Schoenflies.exists_simple_poly_of_isPreconnected` in `Schoenflies/PolygonalCarrier.lean`
  produces a polygonal path inside the open connected `D`, and `D ∩ C = ∅` gives `hJC`).


Neither is a restatement of a goal of this module, and both are true.
-/

open Metric Set
open scoped Graph

/-! ## Graphs that join the same pairs

2-connectivity is invariant under renaming edges, merging parallel edges, and dropping an edge
that duplicates another — none of which a `Graph` isomorphism captures, since the edge type is
fixed. `SameLinks` is the equivalence that does capture them, and it is exactly what the
overlay's orient-and-dedup step needs.

This is general graph theory and belongs in `Schoenflies/Graph/Walk.lean` beside `IsWalk.mono`;
it is here only because it was needed here first. -/

namespace Graph

variable {α β : Type*} {G H : Graph α β} {u v x y : α} {e : β} {X : Set α}

/-- Two graphs with the same vertices which join the same pairs of vertices. Edge names,
multiplicities and parallel edges are all invisible to it. -/
def SameLinks (G H : Graph α β) : Prop :=
  V(G) = V(H) ∧ ∀ x y, (∃ e, G.IsLink e x y) ↔ (∃ e, H.IsLink e x y)

namespace SameLinks

@[refl] theorem refl (G : Graph α β) : SameLinks G G := ⟨rfl, fun _ _ => Iff.rfl⟩

theorem symm (h : SameLinks G H) : SameLinks H G := ⟨h.1.symm, fun x y => (h.2 x y).symm⟩

theorem vertexSet (h : SameLinks G H) : V(G) = V(H) := h.1

/-- Deleting the same vertices from both sides preserves the relation: the deleted graph's
links are the old links between surviving vertices. -/
theorem deleteVerts (h : SameLinks G H) (X : Set α) :
    SameLinks (G.deleteVerts X) (H.deleteVerts X) := by
  refine ⟨by rw [vertexSet_deleteVerts, vertexSet_deleteVerts, h.1], fun x y => ?_⟩
  constructor
  · rintro ⟨e, he⟩
    rw [deleteVerts_isLink _ _] at he
    obtain ⟨f, hf⟩ := (h.2 x y).1 ⟨e, he.1⟩
    exact ⟨f, (deleteVerts_isLink _ _).2 ⟨hf, he.2.1, he.2.2⟩⟩
  · rintro ⟨e, he⟩
    rw [deleteVerts_isLink _ _] at he
    obtain ⟨f, hf⟩ := (h.2 x y).2 ⟨e, he.1⟩
    exact ⟨f, (deleteVerts_isLink _ _).2 ⟨hf, he.2.1, he.2.2⟩⟩

end SameLinks

/-- Reachability only sees which pairs are joined. -/
theorem Reaches.sameLinks (h : SameLinks G H) (hr : G.Reaches u v) : H.Reaches u v := by
  obtain ⟨W, hW⟩ := hr
  induction hW with
  | nil hz => exact Reaches.refl (h.1 ▸ hz)
  | @cons p w q g R hl _ ih =>
    obtain ⟨f, hf⟩ := (h.2 p w).1 ⟨g, hl⟩
    exact (Reaches.of_isLink hf).trans ih

theorem Connected.sameLinks (h : SameLinks G H) (hG : G.Connected) : H.Connected := by
  obtain ⟨z, hz⟩ := hG.nonempty
  exact Connected.of_hub (h.1 ▸ hz) fun w hw =>
    (hG.reaches hz (h.1 ▸ hw : w ∈ V(G))).sameLinks h

theorem HasThreeVertices.sameLinks (h : SameLinks G H) (hG : G.HasThreeVertices) :
    H.HasThreeVertices := hG.mono (le_of_eq h.1)

/-- **2-connectivity does not see edge names.** -/
theorem IsTwoConnected.sameLinks (h : SameLinks G H) (hG : G.IsTwoConnected) :
    H.IsTwoConnected where
  hasThreeVertices := hG.hasThreeVertices.sameLinks h
  connected := hG.connected.sameLinks h
  deleteVerts_connected := fun z _ =>
    (hG.deleteVerts_connected' z).sameLinks (h.deleteVerts {z})

end Graph

namespace Schoenflies

/-! ## The overlay graph is a piece-list graph

`overlayGraph pieces points` and `pieceListGraph (overlayPieces pieces points)` are the same
structure with the same fields, so the equation is `rfl`. Saying it once lets every lemma of
`Schoenflies/SquareMeshConnected.lean` about `pieceListGraph` — in particular
`pieceListGraph_union`, which turns "glue on another family of segments" into a list append —
apply to overlays. -/

/-- The overlay graph is the piece-list graph of its own edges. -/
theorem overlayGraph_eq_pieceListGraph (pieces : List Piece) (points : List Plane) :
    overlayGraph pieces points = pieceListGraph (overlayPieces pieces points) := rfl

/-! ### Orienting and deduplicating do not change which pairs are joined -/

/-- The two ends of a piece, as an unordered pair, are what a link records. -/
theorem orientPiece_link_iff (P : Piece) (x y : Plane) :
    ((x = (orientPiece P).1 ∧ y = (orientPiece P).2) ∨
        (x = (orientPiece P).2 ∧ y = (orientPiece P).1)) ↔
      ((x = P.1 ∧ y = P.2) ∨ (x = P.2 ∧ y = P.1)) := by
  by_cases h : Precedes P.1 P.2
  · rw [orientPiece_of_precedes h]
  · rw [orientPiece_of_not_precedes h]; exact or_comm

/-- **The subdivided list and the overlay's edge list join the same pairs.** This is the bridge
between `pieceListGraph_subdivide_isTwoConnected`, which knows about the raw subdivision, and
`overlayGraph`, which is what every plane consumer holds. -/
theorem sameLinks_overlayGraph (pieces : List Piece) (points : List Plane) :
    Graph.SameLinks (pieceListGraph (subdivide pieces points)) (overlayGraph pieces points) := by
  constructor
  · ext v
    simp only [pieceListGraph_vertexSet, overlayGraph_vertexSet, endSet, mem_ofPred_eq]
    constructor
    · rintro ⟨P, hP, hv⟩
      exact ⟨orientPiece P, mem_overlayPieces.2 ⟨P, hP, rfl⟩, (orientPiece_ends P v).2 hv⟩
    · rintro ⟨P, hP, hv⟩
      obtain ⟨Q, hQ, rfl⟩ := mem_overlayPieces.1 hP
      exact ⟨Q, hQ, (orientPiece_ends Q v).1 hv⟩
  · intro x y
    simp only [pieceListGraph_isLink, overlayGraph_isLink]
    constructor
    · rintro ⟨P, hP, hxy⟩
      exact ⟨orientPiece P, mem_overlayPieces.2 ⟨P, hP, rfl⟩,
        (orientPiece_link_iff P x y).2 hxy⟩
    · rintro ⟨P, hP, hxy⟩
      obtain ⟨Q, hQ, rfl⟩ := mem_overlayPieces.1 hP
      exact ⟨Q, hQ, (orientPiece_link_iff Q x y).1 hxy⟩

/-- **`lem:subdivision-ear-preserve` for an overlay.** If the raw subdivision of the piece list
has a 2-connected graph, so does the overlay graph built from it.

Without this the development had no 2-connected overlay at all: every 2-connectivity result
about segment families is stated for `pieceListGraph`, and every plane result — drawing, faces,
outer face — is stated for `overlayGraph`. -/
theorem overlayGraph_isTwoConnected {pieces : List Piece} {points : List Plane}
    (h : (pieceListGraph (subdivide pieces points)).IsTwoConnected) :
    (overlayGraph pieces points).IsTwoConnected :=
  h.sameLinks (sameLinks_overlayGraph pieces points)

/-- The same, from the hypotheses `pieceListGraph_subdivide_isTwoConnected` actually needs. -/
theorem overlayGraph_isTwoConnected_of_cleanCut {pieces : List Piece} {points : List Plane}
    (hnd : ∀ P ∈ pieces, P.Nondeg) (hclean : ∀ q ∈ points, CleanCut pieces q)
    (h : (pieceListGraph pieces).IsTwoConnected) :
    (overlayGraph pieces points).IsTwoConnected :=
  overlayGraph_isTwoConnected (pieceListGraph_subdivide_isTwoConnected points pieces hnd hclean h)

/-! ## Subdividing an append

The blueprint's `Γ ∪ K` is, at the level of segment lists, a list append, and
`pieceListGraph_union` turns the graph union into that append. Subdivision has to commute with
it, which it does because a subdivision is a `flatMap`. -/

theorem splitAllAt_append (q : Plane) (l l' : List Piece) :
    splitAllAt q (l ++ l') = splitAllAt q l ++ splitAllAt q l' := by
  simp [splitAllAt, List.flatMap_append]

theorem subdivide_append (points : List Plane) : ∀ l l' : List Piece,
    subdivide (l ++ l') points = subdivide l points ++ subdivide l' points := by
  induction points with
  | nil => intro l l'; rfl
  | cons q qs ih => intro l l'; rw [subdivide_cons, splitAllAt_append, ih, subdivide_cons,
      subdivide_cons]

theorem endSet_subset_append_left {l l' : List Piece} : endSet l ⊆ endSet (l ++ l') := by
  rintro v ⟨P, hP, hv⟩
  exact ⟨P, List.mem_append_left _ hP, hv⟩

/-! ### A cut point on the drawing is a vertex

`Schoenflies/SimpleArc.lean` proves this for `overlayGraph`; the union argument runs on the raw
subdivision, where the same two facts — `subdivide_cover` and `subdivide_avoids` — give it. -/

/-- **A cut point lying on the pieces is an end of some subpiece.** -/
theorem mem_endSet_subdivide_of_mem_cover {pieces : List Piece} {points : List Plane}
    (hnd : ∀ P ∈ pieces, P.Nondeg) {x : Plane} (hxp : x ∈ points) (hx : x ∈ cover pieces) :
    x ∈ endSet (subdivide pieces points) := by
  rw [← subdivide_cover pieces points] at hx
  obtain ⟨P, hP, hxP⟩ := mem_cover_iff.1 hx
  refine ⟨P, hP, ?_⟩
  by_contra hcon
  push Not at hcon
  exact subdivide_avoids points hnd x hxp P hP
    (mem_openSegment_of_ne_left_right (Ne.symm hcon.1) (Ne.symm hcon.2) hxP)

/-! ## The union: the case "at least two common vertices"

`lem:union-two-connected`, in the form `prop:local-grid-attachment` uses it. The two families of
segments are overlaid together — one list append, one list of cut points — and the two distinct
common points are supplied as points that lie on *both* families and are cut. -/

/-- **`prop:local-grid-attachment`, the main case.** Two families of segments, each of which is
2-connected after subdivision, overlay to a 2-connected graph as soon as two distinct cut points
lie on both families.

This is `lem:union-two-connected` composed with `lem:subdivision-ear-preserve` and with the
orient-and-dedup bridge: the conclusion is about `overlayGraph`, which is what the plane layer
(drawing, faces, outer face) is stated for. -/
theorem overlayGraph_append_isTwoConnected {l l' : List Piece} {points : List Plane}
    (hnd : ∀ P ∈ l, P.Nondeg) (hnd' : ∀ P ∈ l', P.Nondeg)
    (hl : (pieceListGraph (subdivide l points)).IsTwoConnected)
    (hl' : (pieceListGraph (subdivide l' points)).IsTwoConnected)
    {a b : Plane} (hab : a ≠ b) (ha : a ∈ points) (hb : b ∈ points)
    (hal : a ∈ cover l) (hbl : b ∈ cover l) (hal' : a ∈ cover l') (hbl' : b ∈ cover l') :
    (overlayGraph (l ++ l') points).IsTwoConnected := by
  refine overlayGraph_isTwoConnected ?_
  rw [subdivide_append, ← pieceListGraph_union]
  exact hl.union (pieceListGraph_compatible _ _) hl' hab
    (mem_endSet_subdivide_of_mem_cover hnd ha hal)
    (mem_endSet_subdivide_of_mem_cover hnd' ha hal')
    (mem_endSet_subdivide_of_mem_cover hnd hb hbl)
    (mem_endSet_subdivide_of_mem_cover hnd' hb hbl')

/-! ## The crosscut of a face

The two degenerate cases of `prop:local-grid-attachment` — no common vertex, and exactly one —
both build an auxiliary crosscut `E` of a face `F` of `Γ`: *"the component of `ℓ ∩ F` containing
the relative interior of `J` is a bounded open interval in `ℓ`; its closure `E` is a line segment
with two distinct endpoints on `∂F` and interior in `F`. Hence `E` is an ear for `Γ`."*

`Schoenflies.Plane.exists_openSegment_eq_connectedComponentIn` is exactly that component, with
its two endpoints already placed on `frontier F`. What is added here is the clause the blueprint
needs next — *"since `E` contains `J`"* — in the form that makes it usable: **every** connected
piece of `ℓ ∩ F` through the chosen point is swallowed by the crosscut, because a connected
subset of a set lies inside one component of it. -/

variable {F : Set Plane} {a b y : Plane}

/-- **The crosscut of a face along a line.** A face `F` (open, bounded) met by a line `ℓ` at `y`
supplies a segment `[q₀, q₁]` with distinct ends on `∂F`, open part inside `F`, containing `y` —
and containing every connected subset of `ℓ ∩ F` through `y`, which is how the blueprint's chosen
grid edge `J` ends up inside the crosscut. -/
theorem exists_crosscut (hab : a ≠ b) (hFopen : IsOpen F) (hFbdd : Bornology.IsBounded F)
    (hy : y ∈ Plane.line a b ∩ F) :
    ∃ q₀ q₁ : Plane, q₀ ≠ q₁ ∧ q₀ ∈ frontier F ∧ q₁ ∈ frontier F ∧
      openSegment ℝ q₀ q₁ ⊆ F ∧ y ∈ openSegment ℝ q₀ q₁ ∧
      ∀ S : Set Plane, IsPreconnected S → S ⊆ Plane.line a b ∩ F → y ∈ S →
        S ⊆ openSegment ℝ q₀ q₁ := by
  obtain ⟨q₀, q₁, hne, -, -, hcomp, -, h0, h1⟩ :=
    Plane.exists_openSegment_eq_connectedComponentIn hab hFopen hFbdd hy
  refine ⟨q₀, q₁, hne, h0, h1, ?_, ?_, ?_⟩
  · rw [← hcomp]
    exact fun z hz => (connectedComponentIn_subset _ _ hz).2
  · rw [← hcomp]
    exact mem_connectedComponentIn hy
  · intro S hS hSsub hyS
    rw [← hcomp]
    exact hS.subset_connectedComponentIn hyS hSsub

/-- The frontier of a face lies on the graph — which is what makes the crosscut's two endpoints
points of `Γ`, and hence (after subdivision) vertices of it. -/
theorem frontier_face_subset_pointSet {β : Type*} {G : Graph Plane β} [G.Finite]
    {drawing : β → ℝ → Plane} (h : Graph.IsDrawing G drawing) (base : Plane) :
    frontier (Graph.face G drawing base) ⊆ Graph.pointSet G drawing :=
  Plane.frontier_connectedComponentIn_compl_subset h.isClosed_pointSet base

/-! ## Attaching the crosscut as an ear

`lem:subdivision-ear-preserve` (b) with the ear a single straight edge: once the crosscut's two
endpoints are vertices — which they are, being cut points of the overlay lying on `Γ` — the
segment joining them is a path graph of length one. -/

/-- A single nondegenerate segment is a path graph between its two ends. -/
theorem isPathGraph_single {q₀ q₁ : Plane} (hne : q₀ ≠ q₁) :
    (pieceListGraph [(q₀, q₁)]).IsPathGraph q₀ [(q₀, q₁)] q₁ where
  isPath := .single (pieceListGraph_isLink_self (by simp)) hne
  edgeSet_eq := rfl
  vertexSet_eq := by
    have hmem : ((q₀, q₁) : Piece) ∈ [((q₀, q₁) : Piece)] := List.mem_singleton_self _
    ext x
    constructor
    · rintro ⟨P, hP, hx⟩
      rw [List.mem_singleton] at hP
      subst hP
      simp only [Graph.walkVertices, mem_insert_iff, Graph.coveredVertices, mem_ofPred_eq]
      rcases hx with h | h
      · exact Or.inl h
      · exact Or.inr ⟨(q₀, q₁), hmem, pieceListGraph_inc hmem (Or.inr h)⟩
    · intro hx
      simp only [Graph.walkVertices, mem_insert_iff, Graph.coveredVertices, mem_ofPred_eq] at hx
      rcases hx with h | ⟨e, he, hinc⟩
      · exact ⟨(q₀, q₁), hmem, Or.inl h⟩
      · rw [List.mem_singleton] at he
        subst he
        obtain ⟨-, hx'⟩ := pieceListGraph_inc_iff.1 hinc
        exact ⟨(q₀, q₁), hmem, hx'⟩

/-- **A crosscut is an ear.** Adding to a 2-connected family of segments one further segment
whose two ends are already ends of the family keeps it 2-connected. -/
theorem pieceListGraph_append_crosscut {l : List Piece} {q₀ q₁ : Plane}
    (hl : (pieceListGraph l).IsTwoConnected) (hne : q₀ ≠ q₁)
    (h0 : q₀ ∈ endSet l) (h1 : q₁ ∈ endSet l) :
    (pieceListGraph (l ++ [(q₀, q₁)])).IsTwoConnected := by
  rw [← pieceListGraph_union]
  exact hl.ear (pieceListGraph_compatible _ _) (isPathGraph_single hne) hne h0 h1

/-! ## The component-joining loop

*"If `|L| ∖ C` has more than one component, choose points in two of its components and join them
by a simple polygonal arc in `D` … Each round therefore strictly decreases the number of
components. Since there are only finitely many components, finitely many repetitions produce a
2-connected graph `H_n` for which `|H_n| ∖ C` is connected."*

Counting components and decrementing is one way to run that loop; picking one representative per
component and joining each to a fixed one is another, and it is the one that survives
formalisation, because it replaces "strictly decreases" by a single induction-free statement. The
finiteness the blueprint spends is what supplies the finite list `reps`. -/

/-- **The joining loop.** If every point of `A` is joined inside `A` to one of finitely many
representatives, and each representative is joined to a fixed `r₀ ∈ A` by a connected set `T r`,
then `A` together with all the `T r` is connected.

The `T r` are the blueprint's joining arcs; nothing is assumed about how they meet `A` beyond
containing their two ends, so an arc that crosses `A` many times is no harder than one that does
not. -/
theorem isConnected_union_joins {A : Set Plane} {r₀ : Plane} (hr₀ : r₀ ∈ A)
    {reps : List Plane} {T : Plane → Set Plane}
    (hTconn : ∀ r ∈ reps, IsPreconnected (T r))
    (hThub : ∀ r ∈ reps, r₀ ∈ T r) (hTrep : ∀ r ∈ reps, r ∈ T r)
    (hcover : ∀ z ∈ A, ∃ r ∈ reps, ∃ S : Set Plane,
      S ⊆ A ∧ IsPreconnected S ∧ z ∈ S ∧ r ∈ S) :
    IsConnected (A ∪ ⋃ r ∈ reps, T r) := by
  have hmem : r₀ ∈ A ∪ ⋃ r ∈ reps, T r := Or.inl hr₀
  refine ⟨⟨r₀, hmem⟩, isPreconnected_of_forall r₀ ?_⟩
  rintro z (hz | hz)
  · -- inside `A`: walk to a representative, then along its joining set to the hub
    obtain ⟨r, hr, S, hSA, hSconn, hzS, hrS⟩ := hcover z hz
    refine ⟨S ∪ T r, ?_, Or.inr (hThub r hr), Or.inl hzS,
      hSconn.union' ⟨r, hrS, hTrep r hr⟩ (hTconn r hr)⟩
    exact union_subset (hSA.trans subset_union_left)
      (fun w hw => Or.inr (Set.mem_iUnion₂_of_mem hr hw))
  · -- on a joining set: it already contains the hub
    simp only [mem_iUnion, exists_prop] at hz
    obtain ⟨r, hr, hzT⟩ := hz
    exact ⟨T r, fun w hw => Or.inr (Set.mem_iUnion₂_of_mem hr hw), hThub r hr, hzT, hTconn r hr⟩

/-! ## The construction

`prop:local-grid-attachment` is an existence statement, but its consumer —
`thm:finite-transfer`(a) — reads the graph, its drawing and its 2-connectivity by name. So the
graph is a `def` and every clause is a theorem about it. -/

/-- Cut points for a family of segments, together with prescribed extra points that are to
become vertices whatever else happens. Enlarging the list produced by `exists_cut_points` is
harmless (`EndsAreCut.mono`, `MeetsAreCut.mono`) and is what makes the two common vertices of
`lem:union-two-connected` available. -/
noncomputable def attachPoints (pieces : List Piece) (extra : List Plane) : List Plane :=
  extra ++ (exists_cut_points pieces).choose

theorem mem_attachPoints_of_mem {pieces : List Piece} {extra : List Plane} {x : Plane}
    (hx : x ∈ extra) : x ∈ attachPoints pieces extra := List.mem_append_left _ hx

theorem attachPoints_endsAreCut (pieces : List Piece) (extra : List Plane) :
    EndsAreCut pieces (attachPoints pieces extra) :=
  (exists_cut_points pieces).choose_spec.1.mono (List.subset_append_right _ _)

theorem attachPoints_meetsAreCut (pieces : List Piece) (extra : List Plane) :
    MeetsAreCut pieces (attachPoints pieces extra) :=
  (exists_cut_points pieces).choose_spec.2.mono (List.subset_append_right _ _)

/-- **The overlay of `lem:polygonal-overlay`, with the convention of
`rem:polygonal-overlay-convention`**: every intersection of the listed segments is a vertex, and
so is every prescribed extra point. -/
noncomputable def attachGraph (pieces : List Piece) (extra : List Plane) : Graph Plane Piece :=
  overlayGraph pieces (attachPoints pieces extra)

instance attachGraph_finite (pieces : List Piece) (extra : List Plane) :
    Graph.Finite (attachGraph pieces extra) := overlayGraph_finite _ _

theorem attachGraph_isDrawing {pieces : List Piece} (hnd : ∀ P ∈ pieces, P.Nondeg)
    (extra : List Plane) : Graph.IsDrawing (attachGraph pieces extra) segmentDrawing :=
  overlayGraph_isDrawing _ _ hnd (attachPoints_endsAreCut _ _) (attachPoints_meetsAreCut _ _)

@[simp] theorem attachGraph_pointSet (pieces : List Piece) (extra : List Plane) :
    Graph.pointSet (attachGraph pieces extra) segmentDrawing = cover pieces :=
  overlayGraph_pointSet _ _

/-- **The three cases of `prop:local-grid-attachment`, in one statement.** The `Γ`-side list `l`
carries whatever the case needed — the bare skeleton in the main case, the skeleton together with
the auxiliary crosscut in the two degenerate ones — and the two distinct common points `a`, `b`
are the ones that case produced. -/
theorem attachGraph_isTwoConnected {l l' : List Piece} {extra : List Plane}
    (hnd : ∀ P ∈ l, P.Nondeg) (hnd' : ∀ P ∈ l', P.Nondeg)
    (hl : (pieceListGraph (subdivide l (attachPoints (l ++ l') extra))).IsTwoConnected)
    (hl' : (pieceListGraph (subdivide l' (attachPoints (l ++ l') extra))).IsTwoConnected)
    {a b : Plane} (hab : a ≠ b) (ha : a ∈ extra) (hb : b ∈ extra)
    (hal : a ∈ cover l) (hbl : b ∈ cover l) (hal' : a ∈ cover l') (hbl' : b ∈ cover l') :
    (attachGraph (l ++ l') extra).IsTwoConnected :=
  overlayGraph_append_isTwoConnected hnd hnd' hl hl' hab
    (mem_attachPoints_of_mem ha) (mem_attachPoints_of_mem hb) hal hbl hal' hbl'

/-! ### Clause 1: the open nonboundary part is connected

The joining loop, transported from sets to the graph. What the graph occupies is
`cover pieces` (`attachGraph_pointSet`), so the whole statement is about covers. -/

/-- **`prop:local-grid-attachment` clause 1.** Adding to a family of segments the joining arcs
of the loop makes what it occupies, minus `C`, connected. Each joining arc must miss `C` — the
blueprint's *"because the joining arc lies in `D`"* — and that is the only thing asked of it. -/
theorem isConnected_cover_diff_of_joins {l : List Piece} {C : Set Plane} {r₀ : Plane}
    {reps : List Plane} {J : Plane → List Piece} (hr₀ : r₀ ∈ cover l \ C)
    (hJconn : ∀ r ∈ reps, IsPreconnected (cover (J r)))
    (hJhub : ∀ r ∈ reps, r₀ ∈ cover (J r)) (hJrep : ∀ r ∈ reps, r ∈ cover (J r))
    (hJC : ∀ r ∈ reps, ∀ z ∈ cover (J r), z ∉ C)
    (hcov : ∀ z ∈ cover l \ C, ∃ r ∈ reps, ∃ S : Set Plane,
      S ⊆ cover l \ C ∧ IsPreconnected S ∧ z ∈ S ∧ r ∈ S) :
    IsConnected (cover (l ++ reps.flatMap J) \ C) := by
  have hEq : cover (l ++ reps.flatMap J) \ C = (cover l \ C) ∪ ⋃ r ∈ reps, cover (J r) := by
    rw [cover_append, cover_flatMap']
    ext z
    simp only [Set.mem_sdiff, mem_union, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hz | ⟨r, hr, hz⟩, hzC⟩
      · exact Or.inl ⟨hz, hzC⟩
      · exact Or.inr ⟨r, hr, hz⟩
    · rintro (⟨hz, hzC⟩ | ⟨r, hr, hz⟩)
      · exact ⟨Or.inl hz, hzC⟩
      · exact ⟨Or.inr ⟨r, hr, hz⟩, hJC r hr z hz⟩
  rw [hEq]
  exact isConnected_union_joins hr₀ hJconn hJhub hJrep hcov

/-! ### Clause 2: the graph contains the grid, and clause 3: the grid is fine -/

theorem localGridEdges_nondeg {p : Plane} {s : ℝ} {k : ℕ} (hs : 0 < s) (hk : 1 ≤ k) :
    ∀ P ∈ localGridEdges p s k, P.Nondeg := fun _ hP =>
  gridEdges_nondeg ((localGridX_strictMono hs hk).strictMonoOn _)
    ((localGridY_strictMono hs hk).strictMonoOn _) hk hk hP

/-- **`prop:local-grid-attachment` clause 2.** The assembled graph contains the whole local
grid: overlaying only cuts, it never removes. -/
theorem localGrid_subset_attachGraph_pointSet {p : Plane} {s : ℝ} {k : ℕ} (l : List Piece)
    (extra : List Plane) :
    cover (localGridEdges p s k) ⊆
      Graph.pointSet (attachGraph (l ++ localGridEdges p s k) extra) segmentDrawing := by
  rw [attachGraph_pointSet, cover_append]
  exact subset_union_right

/-- **`prop:local-grid-attachment` clause 3**, restated for the assembled graph: at the mesh
`localGridCount s ε` every closed grid rectangle has diameter `< ε`. -/
theorem attachGraph_localGridCell_diam {p : Plane} {s ε : ℝ} (hε : 0 < ε) (i j : ℕ)
    {x y : Plane} (hx : x ∈ localGridCell p s (localGridCount s ε) i j)
    (hy : y ∈ localGridCell p s (localGridCount s ε) i j) : dist x y < ε :=
  lt_of_le_of_lt (dist_le_of_mem_localGridCell hx hy) (localGridCount_spec hε)

/-! ### From the crosscut to two common vertices

*"Since `E` contains `J`, after subdivision `Γ ∪ E` and `K` have at least two common
vertices."* — the step that turns each degenerate case into the main one. Its content is the
swallowing clause of `exists_crosscut`: the grid edge's relative interior is a connected subset
of `ℓ ∩ F` through the chosen point, hence lies inside the crosscut's open part, hence the whole
closed grid edge lies inside the closed crosscut. -/

/-- **The crosscut contains the chosen grid edge.** -/
theorem seg_subset_crosscut {q₀ q₁ : Plane} {J : Piece}
    (hswallow : ∀ S : Set Plane, IsPreconnected S → S ⊆ Plane.line a b ∩ F → y ∈ S →
      S ⊆ openSegment ℝ q₀ q₁)
    (hJline : J.interior ⊆ Plane.line a b ∩ F) (hy : y ∈ J.interior) :
    J.seg ⊆ segment ℝ q₀ q₁ := by
  have h1 : J.interior ⊆ openSegment ℝ q₀ q₁ :=
    hswallow _ (convex_openSegment _ _).isPreconnected hJline hy
  calc J.seg = closure J.interior := (closure_openSegment _ _).symm
    _ ⊆ closure (openSegment ℝ q₀ q₁) := closure_mono h1
    _ = segment ℝ q₀ q₁ := closure_openSegment _ _

/-- A point of the crosscut lies on the `Γ`-side family once the crosscut has been appended
to it. -/
theorem mem_cover_append_crosscut {l : List Piece} {q₀ q₁ z : Plane}
    (hz : z ∈ segment ℝ q₀ q₁) : z ∈ cover (l ++ [(q₀, q₁)]) := by
  rw [cover_append]
  exact Or.inr (mem_cover_iff.2 ⟨(q₀, q₁), List.mem_singleton_self _, hz⟩)

/-- An end of a listed piece lies on what the list covers. -/
theorem left_mem_cover {l : List Piece} {P : Piece} (hP : P ∈ l) : P.1 ∈ cover l :=
  mem_cover_iff.2 ⟨P, hP, left_mem_segment ℝ _ _⟩

theorem right_mem_cover {l : List Piece} {P : Piece} (hP : P ∈ l) : P.2 ∈ cover l :=
  mem_cover_iff.2 ⟨P, hP, right_mem_segment ℝ _ _⟩

/-- **The degenerate cases, reduced to the main one.** With the crosscut `(q₀, q₁)` appended to
the `Γ`-side family, the two ends of the chosen grid edge `J` are two distinct points lying on
both families — which is exactly what `attachGraph_isTwoConnected` asks for.

Note what is *not* assumed: nothing about how many vertices `Γ` and `K` had in common. The case
split of the blueprint is a device for choosing `J` and the line `ℓ`; once they are chosen, the
three cases run the same argument. -/
theorem two_common_of_crosscut {l l' : List Piece} {q₀ q₁ : Plane} {J : Piece}
    (hJ : J ∈ l') (hJnd : J.Nondeg)
    (hswallow : ∀ S : Set Plane, IsPreconnected S → S ⊆ Plane.line a b ∩ F → y ∈ S →
      S ⊆ openSegment ℝ q₀ q₁)
    (hJline : J.interior ⊆ Plane.line a b ∩ F) (hy : y ∈ J.interior) :
    J.1 ≠ J.2 ∧ J.1 ∈ cover (l ++ [(q₀, q₁)]) ∧ J.2 ∈ cover (l ++ [(q₀, q₁)]) ∧
      J.1 ∈ cover l' ∧ J.2 ∈ cover l' := by
  have hsub := seg_subset_crosscut hswallow hJline hy
  exact ⟨hJnd, mem_cover_append_crosscut (hsub (left_mem_segment ℝ _ _)),
    mem_cover_append_crosscut (hsub (right_mem_segment ℝ _ _)),
    left_mem_cover hJ, right_mem_cover hJ⟩

/-! ## `prop:local-grid-attachment`, assembled

One graph, and each clause of the proposition a theorem about it. The graph is a `def` and not
an existential: `thm:finite-transfer`(a) takes `H` as an input and reads its drawing, its
2-connectivity and its point set separately. -/

theorem cover_swap (l₁ l₂ l₃ : List Piece) :
    cover ((l₁ ++ l₂) ++ l₃) = cover ((l₁ ++ l₃) ++ l₂) := by
  simp only [cover_append]
  ac_rfl

/-- The segments of the assembled extension: the polygonal nonboundary skeleton of `Γ` — with
whatever auxiliary crosscut the case needed already appended to it — then the joining arcs of the
loop, then the local grid on `W`. -/
noncomputable def gridAttachPieces (gsegs : List Piece) (reps : List Plane)
    (Jarc : Plane → List Piece) (p : Plane) (s ε : ℝ) : List Piece :=
  (gsegs ++ reps.flatMap Jarc) ++ localGridEdges p s (localGridCount s ε)

/-- **The extension `H_n` of `prop:local-grid-attachment`.** -/
noncomputable def gridAttachGraph (gsegs : List Piece) (reps : List Plane)
    (Jarc : Plane → List Piece) (p : Plane) (s ε : ℝ) (extra : List Plane) : Graph Plane Piece :=
  attachGraph (gridAttachPieces gsegs reps Jarc p s ε) extra

variable {gsegs : List Piece} {reps : List Plane} {Jarc : Plane → List Piece} {p : Plane}
  {s ε : ℝ} {extra : List Plane} {C : Set Plane} {r₀ : Plane}

instance gridAttachGraph_finite (gsegs : List Piece) (reps : List Plane)
    (Jarc : Plane → List Piece) (p : Plane) (s ε : ℝ) (extra : List Plane) :
    Graph.Finite (gridAttachGraph gsegs reps Jarc p s ε extra) := attachGraph_finite _ _

/-- The nondegeneracy of every segment in play, which is what `lem:polygonal-overlay` needs. -/
theorem gridAttachPieces_nondeg (hs : 0 < s)
    (hg : ∀ P ∈ gsegs, P.Nondeg) (hj : ∀ P ∈ reps.flatMap Jarc, P.Nondeg) :
    ∀ P ∈ gridAttachPieces gsegs reps Jarc p s ε, P.Nondeg := by
  intro P hP
  rcases List.mem_append.1 hP with hP' | hP'
  · rcases List.mem_append.1 hP' with hP'' | hP''
    exacts [hg P hP'', hj P hP'']
  · exact localGridEdges_nondeg hs (one_le_localGridCount s ε) P hP'

/-- **The extension is a plane graph**, drawn with straight edges — `lem:polygonal-overlay`. -/
theorem gridAttachGraph_isDrawing (hs : 0 < s)
    (hg : ∀ P ∈ gsegs, P.Nondeg) (hj : ∀ P ∈ reps.flatMap Jarc, P.Nondeg) :
    Graph.IsDrawing (gridAttachGraph gsegs reps Jarc p s ε extra) segmentDrawing :=
  attachGraph_isDrawing (gridAttachPieces_nondeg hs hg hj) extra

@[simp] theorem gridAttachGraph_pointSet :
    Graph.pointSet (gridAttachGraph gsegs reps Jarc p s ε extra) segmentDrawing =
      cover (gridAttachPieces gsegs reps Jarc p s ε) := attachGraph_pointSet _ _

/-- **Clause 2.** The extension contains the whole local grid on `W`. -/
theorem localGrid_subset_gridAttachGraph :
    cover (localGridEdges p s (localGridCount s ε)) ⊆
      Graph.pointSet (gridAttachGraph gsegs reps Jarc p s ε extra) segmentDrawing := by
  rw [gridAttachGraph_pointSet, gridAttachPieces, cover_append]
  exact subset_union_right

/-- **The extension is 2-connected** — the three cases of the blueprint, all of which end in
`lem:union-two-connected` applied to two distinct points lying on both families.

`hΓ` is the `Γ`-side hypothesis this module cannot discharge: the skeleton of `Γ`, with the
crosscut and the joining arcs appended and everything subdivided at the crossing points, is still
2-connected. For the polygonal part it is `pieceListGraph_subdivide_isTwoConnected`; for the arcs
of `C` and for the ears it is `Graph.IsTwoConnected.replace_edge_by_path` and
`Graph.IsTwoConnected.ear` iterated (`pieceListGraph_append_crosscut` above is the single ear
step, for a straight crosscut). -/
theorem gridAttachGraph_isTwoConnected (hs : 0 < s)
    (hg : ∀ P ∈ gsegs, P.Nondeg) (hj : ∀ P ∈ reps.flatMap Jarc, P.Nondeg)
    (hΓ : (pieceListGraph (subdivide (gsegs ++ reps.flatMap Jarc)
      (attachPoints (gridAttachPieces gsegs reps Jarc p s ε) extra))).IsTwoConnected)
    (hK : (pieceListGraph (subdivide (localGridEdges p s (localGridCount s ε))
      (attachPoints (gridAttachPieces gsegs reps Jarc p s ε) extra))).IsTwoConnected)
    {a b : Plane} (hab : a ≠ b) (ha : a ∈ extra) (hb : b ∈ extra)
    (haΓ : a ∈ cover (gsegs ++ reps.flatMap Jarc))
    (hbΓ : b ∈ cover (gsegs ++ reps.flatMap Jarc))
    (haK : a ∈ cover (localGridEdges p s (localGridCount s ε)))
    (hbK : b ∈ cover (localGridEdges p s (localGridCount s ε))) :
    (gridAttachGraph gsegs reps Jarc p s ε extra).IsTwoConnected := by
  refine attachGraph_isTwoConnected (fun P hP => ?_)
    (localGridEdges_nondeg hs (one_le_localGridCount s ε)) hΓ hK hab ha hb haΓ hbΓ haK hbK
  rcases List.mem_append.1 hP with hP' | hP'
  exacts [hg P hP', hj P hP']

/-- **Clause 1.** `|H| ∖ C` is connected — the component-joining loop, run once for each
representative. Nothing is asked of a joining arc except that it be connected, run from the hub
`r₀` to its representative, and miss `C`; the blueprint's *"because the joining arc lies in `D`"*
is the last of these. -/
theorem gridAttachGraph_isConnected_diff
    (hr₀ : r₀ ∈ cover (gsegs ++ localGridEdges p s (localGridCount s ε)) \ C)
    (hJconn : ∀ r ∈ reps, IsPreconnected (cover (Jarc r)))
    (hJhub : ∀ r ∈ reps, r₀ ∈ cover (Jarc r)) (hJrep : ∀ r ∈ reps, r ∈ cover (Jarc r))
    (hJC : ∀ r ∈ reps, ∀ z ∈ cover (Jarc r), z ∉ C)
    (hcov : ∀ z ∈ cover (gsegs ++ localGridEdges p s (localGridCount s ε)) \ C,
      ∃ r ∈ reps, ∃ S : Set Plane, S ⊆ cover (gsegs ++ localGridEdges p s (localGridCount s ε)) \ C
        ∧ IsPreconnected S ∧ z ∈ S ∧ r ∈ S) :
    IsConnected
      (Graph.pointSet (gridAttachGraph gsegs reps Jarc p s ε extra) segmentDrawing \ C) := by
  rw [gridAttachGraph_pointSet, gridAttachPieces, cover_swap]
  exact isConnected_cover_diff_of_joins hr₀ hJconn hJhub hJrep hJC hcov

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/GridAttach.lean ======
