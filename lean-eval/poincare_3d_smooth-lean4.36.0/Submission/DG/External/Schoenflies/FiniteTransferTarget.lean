-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/Schoenflies/FreshAccess.lean, DifferentialGeometry/External/Schoenflies/ArcMonotone.lean, DifferentialGeometry/External/Schoenflies/RealizeSubdivHomeo.lean, DifferentialGeometry/External/Schoenflies/CommonSubdivision.lean, DifferentialGeometry/External/Schoenflies/FiniteTransferTarget.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.External.Schoenflies.AccessibleJoin
import Submission.DG.External.Schoenflies.FiniteTransfer
import Submission.DG.External.Schoenflies.Subarc
import Submission.DG.External.Schoenflies.RealizeSubdiv
import Submission.DG.External.Schoenflies.SquareCycle
import Submission.DG.External.Schoenflies.Graph.VertexSquares

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/Schoenflies/FreshAccess.lean ======
section


/-!
# Access from a fresh anchor, for `thm:finite-transfer`(b)

Direction (b) of `thm:finite-transfer` transfers a target refinement back to the source. Every
step of its induction is the same as direction (a)'s except one: when the target ear starts at
a point of `S`, that point is by hypothesis a fresh image `u(a)` of an anchor `a ∈ 𝒜`, and the
*source* endpoint `a` lies on the wild curve `C`, where no polygonal skeleton reaches it and
`lem:polygonal-side-accessibility` says nothing. The blueprint's paragraph is:

> The union `K` of all old closed nonboundary edges and the finitely many source ears already
> inserted is compact and does not contain `a`. By `lem:tangent-cone`, a tangent disk at `a`
> contains an open cone of access segments. By `lem:compact-separation`(c), shrink that cone
> until it misses `K`. Its punctured part is connected, lies in the complement of the current
> skeleton, and accumulates at `a`; therefore it lies in the unique current source 2-cell just
> identified. It supplies the required access arc.

That paragraph is proved here, end to end, as `Schoenflies.polyAccessible_of_stronglyAccessible`.

## The three facts about the cone that the paragraph needs

`Schoenflies.accessCone` is on `main` (`Schoenflies/Accessible.lean`) with its openness, its
truncation, and `StronglyAccessible.exists_cone` — a cone of *any* radius below the radius of
the tangent disk lies in the domain, which is exactly the shrinking the paragraph performs.
What was missing is the three properties that make it usable as the connected set of
`lem:cellulation-invariants`(i):

* it is **convex**, hence preconnected (`convex_accessCone`, `isPreconnected_accessCone`) —
  the condition `‖x - p‖/2 < ⟪v, x - p⟫` is the superlevel set of a concave function and the
  truncation is a ball;
* the apex is in its **closure** (`mem_closure_accessCone`) — this is "accumulates at `a`",
  and it is what identifies the cell;
* it contains a straight **access segment** from the apex (`polyAccessible_accessCone`), which
  is `Schoenflies.PolyAccessible` in the shape `lem:accessible-endpoints` consumes.

Note that no *puncturing* is needed: `Schoenflies.notMem_accessCone` says the apex is not in the
cone to begin with, so the blueprint's "its punctured part" is the cone itself.

## Which 2-cell, and why that is a hypothesis

"Therefore it lies in the unique current source 2-cell just identified" has two halves. That the
cone lies in *some* 2-cell is proved here, from `Schoenflies.CellsAbsorb` — the same single
hypothesis `Schoenflies/SkeletonAccess.lean` carries, discharged by
`Schoenflies.cellsAbsorb_of_isComponent` or `.cellsAbsorb_of_isComponent_in` — together with a
covering clause. That the cell is the *prescribed* one is the separate combinatorial paragraph
of the blueprint ("each of the resulting outer subedges is incident with exactly one source
2-cell … hence exactly one descendant 2-cell remains incident with `a`"), an induction over the
ear sequence, and it enters here as the hypothesis `hunique`: *the only cell whose closure
contains `a` is `F`*. That is a statement about the ear induction, not about the geometry of the
cone, and the induction is what will discharge it.

## Blueprint

* `Schoenflies.convex_accessCone`, `Schoenflies.isPreconnected_accessCone`,
  `Schoenflies.mem_closure_accessCone`, `Schoenflies.polyAccessible_accessCone` — the three
  properties of the cone of `lem:tangent-cone` that `thm:finite-transfer`(b) uses.
* `Schoenflies.exists_accessCone_disjoint` — "by `lem:compact-separation`(c), shrink that cone
  until it misses `K`", combining `lem:tangent-cone` with `lem:compact-separation`(c).
* `Schoenflies.accessCone_subset_cell` — "its punctured part is connected, lies in the
  complement of the current skeleton, and accumulates at `a`; therefore it lies in the unique
  current source 2-cell", from `lem:cellulation-invariants`(i) in the `CellsAbsorb` reading.
* `Schoenflies.CellsAbsorbIn`, `Schoenflies.accessCone_subset_cell_in` — the domain-restricted
  form actually used in direction (b): the access cone already lies in the Jordan domain, so
  absorption is needed only for connected subsets of that domain.
* `Schoenflies.polyAccessible_of_stronglyAccessible` — the whole paragraph: a strongly
  accessible point of the wild curve is polygonally accessible from the current source 2-cell
  incident with it. This is the one input direction (b) needs beyond direction (a).
* `Schoenflies.polyAccessible_of_stronglyAccessible_in` — the same conclusion from the
  domain-restricted absorption interface.
-/

open Metric Set

namespace Schoenflies

variable {D K F N : Set Plane} {cells : Set (Set Plane)} {p v a z : Plane} {r s t ε : ℝ}

/-! ### The cone is convex

`accessCone p v s` is cut out of the ball `B(p, s)` by `‖x - p‖/2 < ⟪v, x - p⟫`. Both halves
are convex — the second because `y ↦ ⟪v, y⟫ - ‖y‖/2` is concave — so the cone is, and in
particular it is connected, which is what `lem:cellulation-invariants`(i) asks of it. -/

/-- The truncated access cone is convex. -/
theorem convex_accessCone (p v : Plane) (s : ℝ) : Convex ℝ (accessCone p v s) := by
  rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ α β hα hβ hαβ
  have hβ' : β = 1 - α := by linarith
  subst hβ'
  -- Abbreviations for the two distances and the two inner products.
  set A := ‖x - p‖ with hA
  set B := ‖y - p‖ with hB
  set Ix := inner ℝ v (x - p) with hIx
  set Iy := inner ℝ v (y - p) with hIy
  -- Everything happens in the translated coordinates.
  have hshift : α • x + (1 - α) • y - p = α • (x - p) + (1 - α) • (y - p) := by module
  have hnorm : ‖α • x + (1 - α) • y - p‖ ≤ α * A + (1 - α) * B := by
    rw [hshift]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hα,
      abs_of_nonneg hβ]
  have hinner : inner ℝ v (α • x + (1 - α) • y - p) = α * Ix + (1 - α) * Iy := by
    rw [hshift, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  -- A convex combination lies between the minimum and the maximum of its two arguments.
  have hcomb : ∀ c d : ℝ, min c d ≤ α * c + (1 - α) * d ∧ α * c + (1 - α) * d ≤ max c d := by
    intro c d
    have h1 : α * min c d ≤ α * c := mul_le_mul_of_nonneg_left (min_le_left _ _) hα
    have h2 : (1 - α) * min c d ≤ (1 - α) * d := mul_le_mul_of_nonneg_left (min_le_right _ _) hβ
    have h3 : α * c ≤ α * max c d := mul_le_mul_of_nonneg_left (le_max_left _ _) hα
    have h4 : (1 - α) * d ≤ (1 - α) * max c d := mul_le_mul_of_nonneg_left (le_max_right _ _) hβ
    constructor <;> nlinarith
  refine ⟨hnorm.trans_lt (lt_of_le_of_lt (hcomb A B).2 (max_lt hx1 hy1)), ?_⟩
  -- The cone defect `⟪v, z⟫ - ‖z‖/2` is at least the minimum of the two defects, so positive.
  rw [hinner]
  have hdef : min (Ix - A / 2) (Iy - B / 2) ≤ α * (Ix - A / 2) + (1 - α) * (Iy - B / 2) :=
    (hcomb (Ix - A / 2) (Iy - B / 2)).1
  have hminpos : 0 < min (Ix - A / 2) (Iy - B / 2) :=
    lt_min (by linarith) (by linarith)
  nlinarith

/-- The truncated access cone is preconnected: it is convex. -/
theorem isPreconnected_accessCone (p v : Plane) (s : ℝ) :
    IsPreconnected (accessCone p v s) := (convex_accessCone p v s).isPreconnected

/-! ### The cone accumulates at its apex

`Schoenflies.notMem_accessCone` says the apex is *not* a point of the cone; this says it is a
limit of points of it. That is the blueprint's "accumulates at `a`", and it is what turns
"the cone lies in some 2-cell" into "the cone lies in a 2-cell incident with `a`". -/

/-- The inner product of a unit vector with itself clears the cone condition. Used three times
below, always to point the access segment along the axis of the cone. -/
private theorem half_lt_inner_self (hv : ‖v‖ = 1) : 1 / 2 < inner ℝ v v := by
  rw [real_inner_self_eq_norm_sq, hv]
  norm_num

/-- The distance from the apex to a point of the axis. -/
private theorem dist_apex_axis (hv : ‖v‖ = 1) (ht : 0 < t) : dist p (p + t • v) = t := by
  have hshift : p + t • v - p = t • v := by module
  rw [dist_comm, dist_eq_norm, hshift, norm_smul, Real.norm_eq_abs, abs_of_pos ht, hv, mul_one]

/-- The apex lies in the closure of its own access cone. -/
theorem mem_closure_accessCone (hv : ‖v‖ = 1) (hs : 0 < s) : p ∈ closure (accessCone p v s) := by
  refine Metric.mem_closure_iff.2 fun ε hε => ⟨p + (min ε s / 2) • v, ?_, ?_⟩
  · have hpos : 0 < min ε s / 2 := by positivity
    have hlt : min ε s / 2 < s := by
      have := min_le_right ε s
      linarith
    exact mem_accessCone hv (half_lt_inner_self hv) hpos hlt
  · have hpos : 0 < min ε s / 2 := by positivity
    rw [dist_apex_axis hv hpos]
    have := min_le_left ε s
    linarith

/-- **The straight access segment.** The cone contains an open segment leaving the apex, so the
apex is polygonally accessible from anything containing the cone. This is `PolyAccessible` in
the shape `lem:accessible-endpoints` consumes. -/
theorem polyAccessible_accessCone (hv : ‖v‖ = 1) (hs : 0 < s) (hsub : accessCone p v s ⊆ N) :
    PolyAccessible N p := by
  have hhalf : (0:ℝ) < s / 2 := by linarith
  have hmono : accessCone p v (s / 2) ⊆ accessCone p v s := accessCone_mono (by linarith)
  have hz : p + (s / 2) • v ∈ accessCone p v s :=
    mem_accessCone hv (half_lt_inner_self hv) hhalf (by linarith)
  refine PolyAccessible.of_openSegment (hsub hz) ?_
  exact ((openSegment_subset_accessCone hv (half_lt_inner_self hv) hhalf).trans hmono).trans hsub

/-! ### Shrinking the cone off the compact part already built -/

/-- **"Shrink that cone until it misses `K`."** A strongly accessible point off a compact set
has an access cone into the domain that is disjoint from that set. `lem:tangent-cone` supplies
the cone and `lem:compact-separation`(c) the radius. -/
theorem exists_accessCone_disjoint (h : StronglyAccessible D a) (hK : IsCompact K) (ha : a ∉ K) :
    ∃ (v : Plane) (s : ℝ), ‖v‖ = 1 ∧ 0 < s ∧ accessCone a v s ⊆ D ∧
      Disjoint (accessCone a v s) K := by
  obtain ⟨v, hv, r, hr, hcone⟩ := h.exists_cone
  obtain ⟨ρ, hρ, hball⟩ := Plane.exists_ball_subset_diff isOpen_univ hK ⟨mem_univ a, ha⟩
  refine ⟨v, min r ρ, hv, lt_min hr hρ, hcone _ (min_le_left _ _), ?_⟩
  refine Set.disjoint_left.2 fun x hx hxK => ?_
  exact (hball (accessCone_subset_ball_self (accessCone_mono (min_le_right r ρ) hx))).2 hxK

/-! ### Which cell the cone lies in -/

/-- Absorption by cells for connected sets already known to lie in an ambient domain.  This is
the precise form needed for a tangent cone inside a Jordan domain when `K` contains only the
closed nonboundary edges and not the wild boundary itself. -/
def CellsAbsorbIn (D K : Set Plane) (cells : Set (Set Plane)) : Prop :=
  ∀ N : Set Plane, N ⊆ D → IsPreconnected N → Disjoint N K →
    ∀ R ∈ cells, (N ∩ R).Nonempty → N ⊆ R

/-- Global absorption implies its domain-restricted form. -/
theorem CellsAbsorb.cellsAbsorbIn (h : CellsAbsorb K cells) : CellsAbsorbIn D K cells :=
  fun N _ hN hdisj R hR hmeet => h N hN hdisj R hR hmeet

/-- **"Therefore it lies in the unique current source 2-cell just identified."** A connected set
disjoint from the current skeleton, contained in a region the cells cover, lies in a single
cell; the closure clause then names it.

`hcover` is the covering half of `lem:cellulation-invariants`(i) — every point of the region off
the skeleton is in an open cell — and `habs` is the absorption half, `Schoenflies.CellsAbsorb`.
`hunique` is the combinatorial paragraph of `thm:finite-transfer`(b), not a geometric fact: it
says that exactly one current 2-cell is incident with `a`. -/
theorem accessCone_subset_cell (habs : CellsAbsorb K cells)
    (hcover : ∀ x ∈ D, x ∉ K → ∃ R ∈ cells, x ∈ R)
    (hunique : ∀ R ∈ cells, a ∈ closure R → R = F)
    (hv : ‖v‖ = 1) (hs : 0 < s) (hD : accessCone a v s ⊆ D)
    (hdisj : Disjoint (accessCone a v s) K) :
    accessCone a v s ⊆ F := by
  -- Some point of the cone lies in some cell, and absorption carries the whole cone into it.
  obtain ⟨x, hx⟩ := accessCone_nonempty hv hs
  obtain ⟨R, hR, hxR⟩ := hcover x (hD hx) (Set.disjoint_left.1 hdisj hx)
  have hsub : accessCone a v s ⊆ R :=
    habs _ (isPreconnected_accessCone a v s) hdisj R hR ⟨x, hx, hxR⟩
  -- The cone accumulates at `a`, so `R` is incident with `a`, so `R` is the prescribed cell.
  rw [← hunique R hR (closure_mono hsub (mem_closure_accessCone hv hs))]
  exact hsub

/-- The unique-cell argument with absorption required only inside the ambient domain. -/
theorem accessCone_subset_cell_in (habs : CellsAbsorbIn D K cells)
    (hcover : ∀ x ∈ D, x ∉ K → ∃ R ∈ cells, x ∈ R)
    (hunique : ∀ R ∈ cells, a ∈ closure R → R = F)
    (hv : ‖v‖ = 1) (hs : 0 < s) (hD : accessCone a v s ⊆ D)
    (hdisj : Disjoint (accessCone a v s) K) :
    accessCone a v s ⊆ F := by
  obtain ⟨x, hx⟩ := accessCone_nonempty hv hs
  obtain ⟨R, hR, hxR⟩ := hcover x (hD hx) (Set.disjoint_left.1 hdisj hx)
  have hsub : accessCone a v s ⊆ R :=
    habs _ hD (isPreconnected_accessCone a v s) hdisj R hR ⟨x, hx, hxR⟩
  rw [← hunique R hR (closure_mono hsub (mem_closure_accessCone hv hs))]
  exact hsub

/-! ### The paragraph -/

/-- **The source access arc at a fresh anchor** — the one input `thm:finite-transfer`(b) needs
beyond direction (a).

A strongly accessible point `a` of the wild curve, off the compact set `K` of everything already
drawn, is polygonally accessible from the current source 2-cell `F` incident with it. Compare
`lem:polygonal-side-accessibility`, which does the same job at every point *off* `C` and is
useless here precisely because `a ∈ C`.

`lem:accessible-endpoints` (`Schoenflies.exists_crosscut_of_polyAccessible`) turns this, together
with the accessibility of the other endpoint, into the polygonal crosscut the ear needs. -/
theorem polyAccessible_of_stronglyAccessible (h : StronglyAccessible D a) (hK : IsCompact K)
    (ha : a ∉ K) (habs : CellsAbsorb K cells)
    (hcover : ∀ x ∈ D, x ∉ K → ∃ R ∈ cells, x ∈ R)
    (hunique : ∀ R ∈ cells, a ∈ closure R → R = F) :
    PolyAccessible F a := by
  obtain ⟨v, s, hv, hs, hD, hdisj⟩ := exists_accessCone_disjoint h hK ha
  exact polyAccessible_accessCone hv hs
    (accessCone_subset_cell habs hcover hunique hv hs hD hdisj)

/-- The fresh-anchor paragraph with the absorption invariant stated only inside the Jordan
domain, where the tangent cone is already known to lie. -/
theorem polyAccessible_of_stronglyAccessible_in (h : StronglyAccessible D a)
    (hK : IsCompact K) (ha : a ∉ K) (habs : CellsAbsorbIn D K cells)
    (hcover : ∀ x ∈ D, x ∉ K → ∃ R ∈ cells, x ∈ R)
    (hunique : ∀ R ∈ cells, a ∈ closure R → R = F) :
    PolyAccessible F a := by
  obtain ⟨v, s, hv, hs, hD, hdisj⟩ := exists_accessCone_disjoint h hK ha
  exact polyAccessible_accessCone hv hs
    (accessCone_subset_cell_in habs hcover hunique hv hs hD hdisj)

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/FreshAccess.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/ArcMonotone.lean ======
section


/-!
# A continuous injection between two arcs is monotone

Two parametrizations `f` and `f'` of two arcs, and a continuous injection `g` carrying the
first arc onto the second. Then `g` respects the order in which the two parametrizations
traverse their arcs: the composite parameter map

  `s ↦ (the parameter at which f' sits at g (f s))`

is strictly monotone on `[0, 1]` — increasing or decreasing according to whether `g` matches
the two parametrizations' starting points or swaps them. Consequently `g` carries a subarc of
the first arc onto a subarc of the second, with the *corresponding* parameters.

That last sentence is what every consumer wants, and it is `ArcMatch.image_image_uIcc`:

  `g '' (f '' uIcc s u) = f' '' uIcc (transferParam f f' g s) (transferParam f f' g u)`.

Stated over `uIcc`, it is **orientation-free**: `uIcc` is unordered, so the identity holds
whether the transfer map increases or decreases, and a consumer that does not know which way
round its two parametrizations run does not have to find out. Only the two corollaries about
*initial* and *terminal* subarcs (`image_initial`, `image_terminal`) need the matching-endpoint
hypothesis, and they take it explicitly.

## How the parameter map is built

No inverse parametrization is constructed as a continuous map. `arcParam f' p` picks, by choice,
*a* parameter in `[0, 1]` sitting at `p`; injectivity of `f'` makes it *the* parameter, and its
continuity along the composite is proved by hand from `Schoenflies.exists_ball_inter_subset_image`
— the statement, already on `main`, that a parametrization is an open map onto its arc. That is
exactly the continuity of the inverse, in the only form needed here, and it avoids constructing a
homeomorphism `↥I ≃ₜ ↥A` and pushing it through subtype coercions.

With the composite continuous and injective on `[0, 1]`, Mathlib's
`ContinuousOn.strictMonoOn_of_injOn_Icc'` supplies the monotone-or-antitone dichotomy.

## Blueprint

There is **no blueprint statement for this**. The manuscript uses it silently, in two places:

* `def:matched-pair`, clause 3 — "on each corresponding pair of edges, `g` restricts to a fixed
  chosen homeomorphism between them, matching endpoints". When an edge is subdivided, the two
  halves of that homeomorphism have to be the chosen homeomorphisms of the two new edges; that
  they *are* half-arc-to-half-arc, rather than merely arc-to-arc, is this file.
* `def:generated-structure`, operation 1 (edge subdivision) — "the corresponding point is
  inserted into the corresponding edge using the edge parametrization". "Corresponding" is the
  transfer map below, and the sentence's content is that inserting corresponding points splits
  the edge homeomorphism into two edge homeomorphisms.

Declarations:

* `Schoenflies.arcParam` — the parameter of a point on a parametrized arc.
* `Schoenflies.ArcMatch` — the hypothesis bundle: two parametrized arcs and a continuous
  injection of the first onto the second.
* `Schoenflies.transferParam` — the induced map on parameters.
* `Schoenflies.ArcMatch.continuousOn_param`, `…injOn_param`,
  `…strictMonoOn_or_strictAntiOn_param` — the monotonicity.
* `Schoenflies.ArcMatch.image_image_uIcc`, `…image_subarc` — the orientation-free conclusion.
* `Schoenflies.ArcMatch.image_initial`, `…image_terminal` — initial and terminal subarcs, given
  matching endpoints.
-/

open Set unitInterval

namespace Schoenflies

/-! ### The parameter of a point on a parametrized arc -/

open scoped Classical in
/-- The parameter in `[0, 1]` at which `f` sits at `p`, chosen; junk (`0`) when there is none.

Only ever used under an injectivity hypothesis, which makes the choice unique
(`arcParam_eq_of_apply`). -/
noncomputable def arcParam (f : ℝ → Plane) (p : Plane) : ℝ :=
  if h : ∃ s, s ∈ I ∧ f s = p then h.choose else 0

variable {f f' : ℝ → Plane} {g : Plane → Plane} {p : Plane} {s u : ℝ}

theorem arcParam_spec (hp : p ∈ f '' I) : arcParam f p ∈ I ∧ f (arcParam f p) = p := by
  have h : ∃ s, s ∈ I ∧ f s = p := by
    obtain ⟨s, hs, rfl⟩ := hp
    exact ⟨s, hs, rfl⟩
  rw [arcParam, dite_eq_left h]
  exact h.choose_spec

theorem arcParam_mem_I (hp : p ∈ f '' I) : arcParam f p ∈ I := (arcParam_spec hp).1

theorem apply_arcParam (hp : p ∈ f '' I) : f (arcParam f p) = p := (arcParam_spec hp).2

/-- Under injectivity the chosen parameter is the only one. -/
theorem arcParam_eq_of_apply (hi : InjOn f I) (hs : s ∈ I) (hfs : f s = p) : arcParam f p = s :=
  hi (arcParam_mem_I ⟨s, hs, hfs⟩) hs ((apply_arcParam ⟨s, hs, hfs⟩).trans hfs.symm)

/-! ### The hypothesis bundle -/

/-- Two parametrized arcs and a continuous injection of the first onto the second.

A `Prop`-valued bundle rather than seven separate hypotheses: every theorem below needs most of
them, and a consumer assembles it once. -/
structure ArcMatch (f f' : ℝ → Plane) (g : Plane → Plane) : Prop where
  /-- The source parametrization is continuous. -/
  continuousOn_src : ContinuousOn f I
  /-- …and injective. -/
  injOn_src : InjOn f I
  /-- The target parametrization is continuous. -/
  continuousOn_tgt : ContinuousOn f' I
  /-- …and injective. -/
  injOn_tgt : InjOn f' I
  /-- The map is continuous on the source arc. -/
  continuousOn_map : ContinuousOn g (f '' I)
  /-- …and injective on it. -/
  injOn_map : InjOn g (f '' I)
  /-- …and carries the source arc onto the target arc. -/
  image_eq : g '' (f '' I) = f' '' I

/-- The map `g` induces on parameters: send `s` to the parameter at which `f'` sits at
`g (f s)`.

A plain `def`, not depending on the `ArcMatch` proof, so that a consumer can name the target
parameter before it has assembled the hypotheses — which is exactly what
`Schoenflies/RealizeSubdivHomeo.lean` does. -/
noncomputable def transferParam (f f' : ℝ → Plane) (g : Plane → Plane) : ℝ → ℝ :=
  fun s => arcParam f' (g (f s))

namespace ArcMatch

variable (h : ArcMatch f f' g)
include h

theorem mem_image_map (hs : s ∈ I) : g (f s) ∈ f' '' I := by
  rw [← h.image_eq]
  exact ⟨f s, ⟨s, hs, rfl⟩, rfl⟩

theorem param_mem_I (hs : s ∈ I) : transferParam f f' g s ∈ I :=
  arcParam_mem_I (h.mem_image_map hs)

/-- **The defining property**: the target parametrization at the transferred parameter is the
image of the source parametrization. -/
theorem apply_param (hs : s ∈ I) : f' (transferParam f f' g s) = g (f s) :=
  apply_arcParam (h.mem_image_map hs)

/-- The transferred parameter is characterized, not merely chosen. -/
theorem param_eq (hu : u ∈ I) (heq : f' u = g (f s)) : transferParam f f' g s = u :=
  arcParam_eq_of_apply h.injOn_tgt hu heq

theorem injOn_param : InjOn (transferParam f f' g) I := by
  intro s hs u hu hsu
  -- Equal transferred parameters give equal images, and both maps are injective.
  have : g (f s) = g (f u) := by
    rw [← h.apply_param hs, ← h.apply_param hu, hsu]
  exact h.injOn_src hs hu (h.injOn_map ⟨s, hs, rfl⟩ ⟨u, hu, rfl⟩ this)

/-- **The transfer map is continuous.** This is the continuity of the inverse parametrization
`f'⁻¹`, in the only form needed, and it is proved from the fact that a parametrization is an open
map onto its arc: a prescribed parameter window around `transferParam f f' g s` pulls back to a
ball around `g (f s)`, and continuity of `g ∘ f` turns that into a parameter window around `s`. -/
theorem continuousOn_param : ContinuousOn (transferParam f f' g) I := by
  intro s hs
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set u₀ := transferParam f f' g s with hu₀
  have hu₀I : u₀ ∈ I := h.param_mem_I hs
  have hval : f' u₀ = g (f s) := h.apply_param hs
  -- The point `g (f s)` is the image of the parameter window `Ioo (u₀ - ε) (u₀ + ε)`.
  have hx : g (f s) ∈ f' '' (Ioo (u₀ - ε) (u₀ + ε) ∩ I) :=
    ⟨u₀, ⟨⟨by linarith, by linarith⟩, hu₀I⟩, hval⟩
  obtain ⟨r, hr, hball⟩ :=
    exists_ball_inter_subset_image h.continuousOn_tgt h.injOn_tgt isOpen_Ioo hx
  -- `g ∘ f` is continuous within the parameter interval at `s`.
  have hcomp : ContinuousWithinAt (fun x => g (f x)) I s :=
    (h.continuousOn_map (f s) ⟨s, hs, rfl⟩).comp (h.continuousOn_src s hs) (mapsTo_image f I)
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp hcomp r hr
  refine ⟨δ, hδ, fun {x} hxI hxs => ?_⟩
  have hin : g (f x) ∈ Metric.ball (g (f s)) r ∩ f' '' I :=
    ⟨Metric.mem_ball.mpr (hclose hxI hxs), h.mem_image_map hxI⟩
  obtain ⟨v, ⟨hvw, hvI⟩, hveq⟩ := hball hin
  -- Injectivity of `f'` identifies that parameter with the transferred one.
  have : transferParam f f' g x = v :=
    h.injOn_tgt (h.param_mem_I hxI) hvI ((h.apply_param hxI).trans hveq.symm)
  rw [Real.dist_eq, this, abs_lt]
  exact ⟨by linarith [hvw.1], by linarith [hvw.2]⟩

/-- **The transfer map is strictly monotone**, in one direction or the other. Which one is
decided by the endpoints; every conclusion below that does not mention an endpoint holds in
both cases. -/
theorem strictMonoOn_or_strictAntiOn_param :
    StrictMonoOn (transferParam f f' g) I ∨ StrictAntiOn (transferParam f f' g) I :=
  ContinuousOn.strictMonoOn_of_injOn_Icc' zero_le_one h.continuousOn_param h.injOn_param

/-- **Every target parameter is hit.** `g` is onto the target arc and `f'` parametrizes it, so
the transfer map is onto `[0, 1]` — this is where `image_eq` earns its keep. -/
theorem surjOn_param : I ⊆ transferParam f f' g '' I := by
  intro v hv
  have hmem : f' v ∈ g '' (f '' I) := by rw [h.image_eq]; exact ⟨v, hv, rfl⟩
  obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := hmem
  exact ⟨x, hx, h.param_eq hv hy.symm⟩

/-- The transfer map is a bijection of the parameter interval. -/
theorem image_param_I : transferParam f f' g '' I = I :=
  subset_antisymm (by rintro _ ⟨x, hx, rfl⟩; exact h.param_mem_I hx) h.surjOn_param

/-! ### The image of a parameter interval -/

theorem param_mem_uIcc (hs : s ∈ I) (hu : u ∈ I) {x : ℝ} (hx : x ∈ uIcc s u) :
    transferParam f f' g x ∈ uIcc (transferParam f f' g s) (transferParam f f' g u) := by
  have hxI : x ∈ I := uIcc_subset_I hs hu hx
  rw [mem_uIcc] at hx ⊢
  rcases h.strictMonoOn_or_strictAntiOn_param with hm | hm
  · rcases hx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨hm.monotoneOn hs hxI h₁, hm.monotoneOn hxI hu h₂⟩
    · exact Or.inr ⟨hm.monotoneOn hu hxI h₁, hm.monotoneOn hxI hs h₂⟩
  · rcases hx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inr ⟨hm.antitoneOn hxI hu h₂, hm.antitoneOn hs hxI h₁⟩
    · exact Or.inl ⟨hm.antitoneOn hxI hs h₂, hm.antitoneOn hu hxI h₁⟩

/-- **The transfer map carries a parameter interval onto the corresponding one.** Stated over
`uIcc`, so it is indifferent to the direction of either traversal. -/
theorem image_param_uIcc (hs : s ∈ I) (hu : u ∈ I) :
    transferParam f f' g '' uIcc s u =
      uIcc (transferParam f f' g s) (transferParam f f' g u) := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact h.param_mem_uIcc hs hu hx
  · -- The reverse inclusion is the intermediate value theorem; no monotonicity needed.
    exact intermediate_value_uIcc (h.continuousOn_param.mono (uIcc_subset_I hs hu))

/-- **The map carries a subarc onto the corresponding subarc.** The form every consumer wants,
and the reason for this file. -/
theorem image_image_uIcc (hs : s ∈ I) (hu : u ∈ I) :
    g '' (f '' uIcc s u) =
      f' '' uIcc (transferParam f f' g s) (transferParam f f' g u) := by
  rw [← h.image_param_uIcc hs hu, ← image_comp, ← image_comp]
  refine image_congr fun x hx => ?_
  exact (h.apply_param (uIcc_subset_I hs hu hx)).symm

/-- The same in the vocabulary of `Schoenflies/Subarc.lean`. -/
theorem image_subarc (hs : s ∈ I) (hu : u ∈ I) :
    g '' (subarc f s u '' I) =
      subarc f' (transferParam f f' g s) (transferParam f f' g u) '' I := by
  rw [subarc_image, subarc_image, h.image_image_uIcc hs hu]

/-! ### Matching endpoints -/

section Endpoints

variable (h0 : g (f 0) = f' 0)
include h0

theorem param_zero : transferParam f f' g 0 = 0 := h.param_eq zero_mem_I h0.symm

/-- With the starting points matched the transfer map increases. If it decreased, the whole
interval would map below `transferParam f f' g 0 = 0`, which is impossible since transferred
parameters lie in `[0, 1]`. -/
theorem strictMonoOn_param : StrictMonoOn (transferParam f f' g) I := by
  rcases h.strictMonoOn_or_strictAntiOn_param with hm | hm
  · exact hm
  · exact absurd (hm zero_mem_I one_mem_I zero_lt_one)
      (by rw [h.param_zero h0]; exact not_lt.2 (h.param_mem_I one_mem_I).1)

theorem param_one : transferParam f f' g 1 = 1 := by
  -- The parameter `1` is attained somewhere, and the transfer map is largest at `1`.
  obtain ⟨x, hx, hxv⟩ := h.surjOn_param one_mem_I
  have hge := (h.strictMonoOn_param h0).monotoneOn hx one_mem_I hx.2
  rw [hxv] at hge
  exact le_antisymm (h.param_mem_I one_mem_I).2 hge

/-- **Initial subarcs correspond.** -/
theorem image_initial (hu : u ∈ I) :
    g '' (f '' Icc 0 u) = f' '' Icc 0 (transferParam f f' g u) := by
  have := h.image_image_uIcc zero_mem_I hu
  rwa [uIcc_of_le hu.1, h.param_zero h0, uIcc_of_le (h.param_mem_I hu).1] at this

/-- **Terminal subarcs correspond.** -/
theorem image_terminal (hu : u ∈ I) :
    g '' (f '' Icc u 1) = f' '' Icc (transferParam f f' g u) 1 := by
  have := h.image_image_uIcc hu one_mem_I
  rwa [uIcc_of_le hu.2, h.param_one h0, uIcc_of_le (h.param_mem_I hu).2] at this

/-- An interior parameter transfers to an interior parameter. -/
theorem param_mem_Ioo (hu : u ∈ Ioo (0 : ℝ) 1) : transferParam f f' g u ∈ Ioo (0 : ℝ) 1 := by
  have hm := h.strictMonoOn_param h0
  refine ⟨?_, ?_⟩
  · rw [← h.param_zero h0]
    exact hm zero_mem_I (Ioo_subset_Icc_self hu) hu.1
  · rw [← h.param_one h0]
    exact hm (Ioo_subset_Icc_self hu) one_mem_I hu.2

end Endpoints

/-- An interior parameter transfers to an interior parameter, without assuming which way the two
parametrizations run: the two endpoints go to the two endpoints in one order or the other, and
strict monotonicity keeps the inside inside. -/
theorem param_mem_Ioo_of_ends (hends : (transferParam f f' g 0 = 0 ∧ transferParam f f' g 1 = 1) ∨
    (transferParam f f' g 0 = 1 ∧ transferParam f f' g 1 = 0)) (hu : u ∈ Ioo (0 : ℝ) 1) :
    transferParam f f' g u ∈ Ioo (0 : ℝ) 1 := by
  have huI : u ∈ I := Ioo_subset_Icc_self hu
  rcases h.strictMonoOn_or_strictAntiOn_param with hm | hm
  · rcases hends with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · have hlo := hm zero_mem_I huI hu.1
      have hhi := hm huI one_mem_I hu.2
      rw [e0] at hlo
      rw [e1] at hhi
      exact ⟨hlo, hhi⟩
    · -- Increasing yet sending `0` above `1`: impossible.
      have := hm zero_mem_I one_mem_I zero_lt_one
      rw [e0, e1] at this
      linarith
  · rcases hends with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · have := hm zero_mem_I one_mem_I zero_lt_one
      rw [e0, e1] at this
      linarith
    · have hlo := hm huI one_mem_I hu.2
      have hhi := hm zero_mem_I huI hu.1
      rw [e1] at hlo
      rw [e0] at hhi
      exact ⟨hlo, hhi⟩

end ArcMatch

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/ArcMonotone.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/RealizeSubdivHomeo.lean ======
section


/-!
# Transporting a skeleton homeomorphism across an edge subdivision

`Schoenflies/RealizeSubdiv.lean` builds `SubdivData.realize`, the realization of a subdivided
cell structure, and closes with the observation that it does **not** move the realized
1-skeleton (`SubdivData.skeletonSet_realize`). It also names what was missing: a
`CellStructure.SkeletonHomeo` between two realizations does not, by itself, carry the *half*
arcs of a subdivided edge onto each other. That gap is what `Schoenflies/ArcMonotone.lean`
fills, and this module spends.

`SubdivData.realizeHomeo` is the transported homeomorphism. As a point map it is *unchanged* —
`realizeHomeo_toFun` is `rfl` — which is exactly what `CellStructure.LimitTower.skelHomeo_succ`
in `Schoenflies/LimitMap.lean` asks for ("an edge subdivision leaves the skeleton map unchanged
as a point map"), and through it `Schoenflies.StageSequence`.

## The target parameter, and the two orientations

Subdividing at parameter `t` on the source side means subdividing at the parameter on the
target side where `R₂.drawing d.edge` sits at `g.toFun (R₁.drawing d.edge t)`. That is
`SubdivData.targetParam`, a plain `def` built from `Schoenflies.transferParam`; a caller never
has to guess it, and `SubdivData.drawing_targetParam` is its defining property.

`RealizeSubdiv.lean` warns that `IsDrawing.edge_param` is orientation-free, so `drawing e 0` may
be either end of `e`, and reads the orientation off with `SubdivData.leftParam`. The same issue
arises here on the `R₂` side, **and it is not forced**: the two realizations are independent
data, so nothing prevents `R₁` from drawing `d.edge` from `d.left` and `R₂` from drawing it from
`d.right`. This module does not assume otherwise. It does not need a second case distinction
either, because the transfer map handles it:

  `SubdivData.targetParam_leftParam` : `targetParam (leftParam R₁) = leftParam R₂`

holds whatever the two orientations are — `g` carries `R₁.pos d.left` to `R₂.pos d.left`, and
`leftParam R₂` is by definition the parameter sitting there. Correspondingly the arc identity
imported from `ArcMonotone` is stated over `uIcc`, which is unordered, so the two halves match
up without either orientation ever being named. The one place the orientations do surface is
`SubdivData.targetParam_ends`, which records that the pair `(targetParam 0, targetParam 1)` is
`(0, 1)` or `(1, 0)` — the input `ArcMonotone.param_mem_Ioo_of_ends` needs to know the new
target parameter is interior.

## Blueprint

* `def:matched-pair`, clause 3 — the transported `edgeArc_image` at the two new 1-cells is
  precisely "on each corresponding pair of edges, `g` restricts to a chosen homeomorphism
  between them, matching endpoints", propagated through operation 1.
* `def:generated-structure`, operation 1 (edge subdivision) — "the corresponding point is
  inserted into the corresponding edge"; `SubdivData.targetParam` is "corresponding".

Declarations:

* `Schoenflies.CellStructure.SubdivData.arcMatch_edge` — the drawn subdivided edge, its image,
  and `g` between them, as an `ArcMatch`.
* `Schoenflies.CellStructure.SubdivData.targetParam` — the corresponding parameter on the target
  side, with `drawing_targetParam`, `targetParam_leftParam`, `targetParam_rightParam`,
  `targetParam_ends`, `targetParam_mem_Ioo`.
* `Schoenflies.CellStructure.SubdivData.realizeHomeo` — the transported skeleton homeomorphism,
  with `realizeHomeo_toFun` / `realizeHomeo_invFun` / `realizeHomeo_eqOn`.
-/

open Set unitInterval
open scoped Graph

namespace Schoenflies

open Graph

namespace CellStructure

namespace SubdivData

variable {γ : Type*} {S : CellStructure γ} {R₁ R₂ : S.Realization}
  (d : S.SubdivData) (g : SkeletonHomeo R₁ R₂) {t : ℝ}

/-! ### The drawn subdivided edge, on both sides -/

theorem edgeArc_subset_skeletonSet (R : S.Realization) :
    R.drawing d.edge '' I ⊆ R.skeletonSet :=
  edgeArc_subset_pointSet (d.edge_mem_edgeSet_graph R)

/-- **The subdivided edge is drawn on both sides, and `g` carries one drawing onto the other.**
Everything the arc-monotonicity machinery needs, assembled from fields of `R₁`, `R₂` and `g`;
no new hypothesis. -/
theorem arcMatch_edge : ArcMatch (R₁.drawing d.edge) (R₂.drawing d.edge) g.toFun where
  continuousOn_src := d.continuousOn_drawing_edge R₁
  injOn_src := d.injOn_drawing_edge R₁
  continuousOn_tgt := d.continuousOn_drawing_edge R₂
  injOn_tgt := d.injOn_drawing_edge R₂
  continuousOn_map := g.continuousOn_toFun.mono (d.edgeArc_subset_skeletonSet R₁)
  injOn_map := g.injOn.mono (d.edgeArc_subset_skeletonSet R₁)
  image_eq := g.edgeArc_image d.edge_mem_edgeSet

/-! ### The corresponding parameter on the target side -/

/-- **The parameter at which the target drawing sits at the image of the source point.**

A `def`, not an existential: the subdivided target realization is `d.realize R₂ (d.targetParam g
t) _`, and every lemma below refers to it by name. -/
noncomputable def targetParam (d : S.SubdivData) (g : SkeletonHomeo R₁ R₂) (t : ℝ) : ℝ :=
  transferParam (R₁.drawing d.edge) (R₂.drawing d.edge) g.toFun t

theorem targetParam_mem_I (ht : t ∈ I) : d.targetParam g t ∈ I :=
  (d.arcMatch_edge g).param_mem_I ht

/-- **The defining property of the target parameter.** -/
theorem drawing_targetParam (ht : t ∈ I) :
    R₂.drawing d.edge (d.targetParam g t) = g.toFun (R₁.drawing d.edge t) :=
  (d.arcMatch_edge g).apply_param ht

/-- The endpoint of the subdivided edge at `d.left` corresponds to the endpoint at `d.left`,
whichever way round either realization happens to draw the edge. -/
theorem targetParam_leftParam : d.targetParam g (d.leftParam R₁) = d.leftParam R₂ := by
  refine (d.arcMatch_edge g).param_eq (d.leftParam_mem_I R₂) ?_
  rw [d.drawing_leftParam R₂, d.drawing_leftParam R₁]
  exact (g.pos_apply d.isLink.left_mem).symm

/-- …and likewise at `d.right`. -/
theorem targetParam_rightParam : d.targetParam g (d.rightParam R₁) = d.rightParam R₂ := by
  refine (d.arcMatch_edge g).param_eq (d.rightParam_mem_I R₂) ?_
  rw [d.drawing_rightParam R₂, d.drawing_rightParam R₁]
  exact (g.pos_apply d.isLink.right_mem).symm

/-- **The two endpoint parameters go to the two endpoint parameters**, in one order or the
other. This is the only statement in the file that mentions the orientations at all, and it is
here only because interiority of the new target parameter needs it. -/
theorem targetParam_ends :
    (d.targetParam g 0 = 0 ∧ d.targetParam g 1 = 1) ∨
      (d.targetParam g 0 = 1 ∧ d.targetParam g 1 = 0) := by
  have hL := d.targetParam_leftParam g
  have hR := d.targetParam_rightParam g
  rw [rightParam, rightParam] at hR
  rcases d.leftParam_eq_zero_or_one R₁ with h1 | h1 <;>
      rcases d.leftParam_eq_zero_or_one R₂ with h2 | h2 <;>
      simp only [h1, h2, sub_zero, sub_self] at hL hR
  · exact Or.inl ⟨hL, hR⟩
  · exact Or.inr ⟨hL, hR⟩
  · exact Or.inr ⟨hR, hL⟩
  · exact Or.inl ⟨hR, hL⟩

/-- **An interior source parameter has an interior target parameter** — so the target
realization can be subdivided at it. -/
theorem targetParam_mem_Ioo (ht : t ∈ Ioo (0 : ℝ) 1) : d.targetParam g t ∈ Ioo (0 : ℝ) 1 :=
  (d.arcMatch_edge g).param_mem_Ioo_of_ends (d.targetParam_ends g) ht

/-- **`g` carries a piece of the drawn edge onto the corresponding piece.** The whole content of
`Schoenflies/ArcMonotone.lean`, specialized to the subdivided edge. -/
theorem image_edge_uIcc {s u : ℝ} (hs : s ∈ I) (hu : u ∈ I) :
    g.toFun '' (R₁.drawing d.edge '' uIcc s u) =
      R₂.drawing d.edge '' uIcc (d.targetParam g s) (d.targetParam g u) :=
  (d.arcMatch_edge g).image_image_uIcc hs hu

/-! ### The transported skeleton homeomorphism -/

/-- **The skeleton homeomorphism, transported across an edge subdivision.**

The point map is untouched: a subdivision does not move the realized 1-skeleton
(`skeletonSet_realize`), so six of the eight fields are the old ones read through that equality.
The two that are not — `pos_apply` at the new 0-cell and `edgeArc_image` at the two new 1-cells
— are `drawing_targetParam` and `image_edge_uIcc`. -/
noncomputable def realizeHomeo (d : S.SubdivData) (g : SkeletonHomeo R₁ R₂) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    SkeletonHomeo (d.realize R₁ t ht)
      (d.realize R₂ (d.targetParam g t) (d.targetParam_mem_Ioo g ht)) where
  toFun := g.toFun
  invFun := g.invFun
  continuousOn_toFun := by
    rw [skeletonSet_realize ht]; exact g.continuousOn_toFun
  continuousOn_invFun := by
    rw [skeletonSet_realize (d.targetParam_mem_Ioo g ht)]; exact g.continuousOn_invFun
  leftInvOn := by
    rw [skeletonSet_realize ht]; exact g.leftInvOn
  rightInvOn := by
    rw [skeletonSet_realize (d.targetParam_mem_Ioo g ht)]; exact g.rightInvOn
  pos_apply := by
    intro v hv
    rw [subdivideEdge_skel, d.skeleton_vertexSet, mem_insert_iff] at hv
    simp only [realize_pos]
    rcases hv with rfl | hv
    · rw [realizePos_newVertex, realizePos_newVertex]
      exact (d.drawing_targetParam g (Ioo_subset_Icc_self ht)).symm
    · rw [realizePos_of_mem_vertexSet hv, realizePos_of_mem_vertexSet hv]
      exact g.pos_apply hv
  edgeArc_image := by
    intro e he
    rw [subdivideEdge_skel, d.skeleton_edgeSet] at he
    simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff] at he
    simp only [realize_drawing]
    rcases he with rfl | rfl | ⟨heS, hee⟩
    · -- The first new edge: the half from `d.left` to the new point, on both sides.
      rw [edgeArc_newEdge₁, edgeArc_newEdge₁,
        d.image_edge_uIcc g (d.leftParam_mem_I R₁) (Ioo_subset_Icc_self ht),
        d.targetParam_leftParam g]
    · -- The second new edge: the half from the new point to `d.right`.
      rw [edgeArc_newEdge₂, edgeArc_newEdge₂,
        d.image_edge_uIcc g (Ioo_subset_Icc_self ht) (d.rightParam_mem_I R₁),
        d.targetParam_rightParam g]
    · -- An untouched edge: both drawings are the old ones.
      have hc := S.mem_cells_of_mem_edgeSet heS
      rw [edgeArc_of_ne (d.ne_newEdge₁_of_mem_cells hc) (d.ne_newEdge₂_of_mem_cells hc),
        edgeArc_of_ne (d.ne_newEdge₁_of_mem_cells hc) (d.ne_newEdge₂_of_mem_cells hc)]
      exact g.edgeArc_image heS

@[simp] theorem realizeHomeo_toFun (ht : t ∈ Ioo (0 : ℝ) 1) :
    (d.realizeHomeo g ht).toFun = g.toFun := rfl

@[simp] theorem realizeHomeo_invFun (ht : t ∈ Ioo (0 : ℝ) 1) :
    (d.realizeHomeo g ht).invFun = g.invFun := rfl

/-- **The transported map is the old one as a point map** — the form
`CellStructure.LimitTower.skelHomeo_succ` consumes. -/
theorem realizeHomeo_eqOn (ht : t ∈ Ioo (0 : ℝ) 1) {A : Set Plane} :
    EqOn (d.realizeHomeo g ht).toFun g.toFun A := fun _ _ => rfl

end SubdivData

end CellStructure

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/RealizeSubdivHomeo.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/CommonSubdivision.lean ======
section


/-!
# Common subdivision for finite transfer

This module proves step 1 of finite transfer.  The part of the extension graph supported on the
old source skeleton is extracted as a trace graph.  It is a subdivision of the old skeleton and
remains 2-connected.  Its finitely many vertices are then inserted, one at a time, into both
realizations of the generated pair.  `CellStructure.SubdivData.realizeHomeo` transports every
source subdivision parameter to the matching target edge.

The resulting theorem `Schoenflies.commonSubdivision` discharges the former
`Schoenflies.CommonSubdivision` interface under the same infinite name-supply assumption used by
the ear construction.

## Blueprint

* `Schoenflies.commonSubdivision` — the common-subdivision part of step 1 in the proof of
  `thm:finite-transfer`(a).
* `Schoenflies.finite_transfer_toward_square` — `thm:finite-transfer`(a).
* `Schoenflies.IsPlaneSubdivisionExtension.trace_isTwoConnected` — the trace theorem for two
  arbitrary plane drawings, used when assembling target/mesh overlays.
-/

open Set
open scoped Graph

namespace Graph

open Schoenflies

variable {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane}
  {e : β} {x y : Plane}

/-- A finite plane graph with nonempty, preconnected point set is combinatorially connected. -/
theorem connected_of_isPreconnected_pointSet [G.Finite]
    (hdraw : IsDrawing G drawing) (hconn : IsPreconnected (pointSet G drawing))
    (hne : V(G).Nonempty) : G.Connected := by
  refine ⟨hne, fun x hx y hy => ?_⟩
  by_contra hxy
  let A : Graph Plane β := G.induce (G.component x)
  let B : Graph Plane β := G.induce (V(G) \ G.component x)
  have hAle : A ≤ G := G.induce_le component_subset_vertexSet
  have hBle : B ≤ G := G.induce_le Set.sdiff_subset
  let : A.Finite := Graph.Finite.of_le hAle
  let : B.Finite := Graph.Finite.of_le hBle
  have hAclosed : IsClosed (pointSet A drawing) := (hdraw.mono hAle).isClosed_pointSet
  have hBclosed : IsClosed (pointSet B drawing) := (hdraw.mono hBle).isClosed_pointSet
  have hcover : pointSet G drawing ⊆ pointSet A drawing ∪ pointSet B drawing := by
    intro z hz
    rcases hz with hzV | hzE
    · by_cases hzC : z ∈ G.component x
      · exact Or.inl (Or.inl hzC)
      · exact Or.inr (Or.inl ⟨hzV, hzC⟩)
    · obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 hzE
      obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet he
      by_cases huC : u ∈ G.component x
      · have hvC : v ∈ G.component x := mem_component_of_isLink huC huv
        exact Or.inl (Or.inr (Set.mem_iUnion₂_of_mem
          (show e ∈ E(A) by
            rw [edgeSet_eq_setOfPred_exists_isLink]
            exact ⟨u, v, huv, huC, hvC⟩) hze))
      · have hvC : v ∉ G.component x := by
          intro hvC
          exact huC (mem_component_of_isLink hvC huv.symm)
        exact Or.inr (Or.inr (Set.mem_iUnion₂_of_mem
          (show e ∈ E(B) by
            rw [edgeSet_eq_setOfPred_exists_isLink]
            exact ⟨u, v, huv, ⟨huv.left_mem, huC⟩, ⟨huv.right_mem, hvC⟩⟩) hze))
  have hAB : Disjoint (pointSet A drawing) (pointSet B drawing) := by
    rw [Set.disjoint_left]
    intro z hzA hzB
    rcases hzA with hzAV | hzAE <;> rcases hzB with hzBV | hzBE
    · exact hzBV.2 hzAV
    · obtain ⟨e, heB, hze⟩ := Set.mem_iUnion₂.1 hzBE
      rw [edgeSet_eq_setOfPred_exists_isLink] at heB
      obtain ⟨u, v, huv, huB, hvB⟩ := heB
      have hzinc := hdraw.vertex_mem_edgeArc huv (component_subset_vertexSet hzAV) hze
      rcases hzinc with rfl | rfl
      exacts [huB.2 hzAV, hvB.2 hzAV]
    · obtain ⟨e, heA, hze⟩ := Set.mem_iUnion₂.1 hzAE
      rw [edgeSet_eq_setOfPred_exists_isLink] at heA
      obtain ⟨u, v, huv, huA, hvA⟩ := heA
      have hzinc := hdraw.vertex_mem_edgeArc huv hzBV.1 hze
      rcases hzinc with rfl | rfl
      exacts [hzBV.2 huA, hzBV.2 hvA]
    · obtain ⟨e, heA, hzeA⟩ := Set.mem_iUnion₂.1 hzAE
      obtain ⟨f, hfB, hzfB⟩ := Set.mem_iUnion₂.1 hzBE
      have heG : e ∈ E(G) := hAle.edgeSet_mono heA
      have hfG : f ∈ E(G) := hBle.edgeSet_mono hfB
      have hef : e ≠ f := by
        intro hef
        subst f
        rw [edgeSet_eq_setOfPred_exists_isLink] at heA hfB
        obtain ⟨u, v, huv, huA, -⟩ := heA
        obtain ⟨u', v', huv', huB, hvB⟩ := hfB
        rcases huv.left_eq_or_eq huv' with h | h
        · exact huB.2 (h ▸ huA)
        · exact hvB.2 (h ▸ huA)
      obtain ⟨hzV, ⟨u, heu⟩, ⟨v, hfv⟩⟩ :=
        hdraw.edge_inter heG hfG hef hzeA hzfB
      rw [edgeSet_eq_setOfPred_exists_isLink] at heA hfB
      obtain ⟨a, b, hab, haA, hbA⟩ := heA
      obtain ⟨c, d, hcd, hcB, hdB⟩ := hfB
      rcases heu.left_eq_or_eq hab with rfl | rfl <;>
        rcases hfv.left_eq_or_eq hcd with rfl | rfl
      all_goals first | exact hcB.2 haA | exact hdB.2 haA | exact hcB.2 hbA | exact hdB.2 hbA
  have hdisj : pointSet G drawing ∩ (pointSet A drawing ∩ pointSet B drawing) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨-, hzA, hzB⟩
    exact Set.disjoint_left.1 hAB hzA hzB
  rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hconn
      _ _ hAclosed hBclosed hcover hdisj) with hsub | hsub
  · have hyB : y ∈ pointSet B drawing := Or.inl ⟨hy, hxy⟩
    exact Set.disjoint_left.1 hAB (hsub (Or.inl hy)) hyB
  · have hxA : x ∈ pointSet A drawing := Or.inl (mem_component_self hx)
    exact Set.disjoint_left.1 hAB hxA (hsub (Or.inl hx))

/-- The part of a drawn graph supported on a prescribed set. -/
def traceGraph (G : Graph Plane β) (drawing : β → ℝ → Plane) (A : Set Plane) :
    Graph Plane β :=
  (G.restrict {e | edgeArc drawing e ⊆ A}).induce (V(G) ∩ A)

/-- The vertices retained by a trace graph. -/
@[simp] theorem traceGraph_vertexSet (A : Set Plane) :
    V(traceGraph G drawing A) = V(G) ∩ A := rfl

/-- A trace edge is exactly an ambient edge whose full arc and endpoints lie in the support. -/
@[simp] theorem traceGraph_isLink (A : Set Plane) :
    (traceGraph G drawing A).IsLink e x y ↔
      edgeArc drawing e ⊆ A ∧ G.IsLink e x y ∧ x ∈ A ∧ y ∈ A := by
  simp only [traceGraph, induce_isLink, restrict_isLink, Set.mem_ofPred_eq,
    Set.mem_inter_iff]
  constructor
  · rintro ⟨⟨hsub, hlink⟩, ⟨-, hxA⟩, ⟨-, hyA⟩⟩
    exact ⟨hsub, hlink, hxA, hyA⟩
  · rintro ⟨hsub, hlink, hxA, hyA⟩
    exact ⟨⟨hsub, hlink⟩, ⟨hlink.left_mem, hxA⟩, ⟨hlink.right_mem, hyA⟩⟩

/-- A trace graph is a subgraph of its ambient graph. -/
theorem traceGraph_le (A : Set Plane) : traceGraph G drawing A ≤ G :=
  le_trans (induce_le Set.inter_subset_left) restrict_le

/-- Enlarging the support enlarges the trace graph. -/
theorem traceGraph_mono {A B : Set Plane} (hAB : A ⊆ B) :
    traceGraph G drawing A ≤ traceGraph G drawing B where
  vertexSet_mono := by
    rw [traceGraph_vertexSet, traceGraph_vertexSet]
    exact Set.inter_subset_inter_right _ hAB
  isLink_mono := by
    intro e x y hlink
    rw [traceGraph_isLink] at hlink ⊢
    exact ⟨hlink.1.trans hAB, hlink.2.1, hAB hlink.2.2.1, hAB hlink.2.2.2⟩

/-- The trace graph occupies only its prescribed support. -/
theorem pointSet_traceGraph_subset (A : Set Plane) :
    pointSet (traceGraph G drawing A) drawing ⊆ A := by
  rintro z (hz | hz)
  · exact hz.2
  · obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 hz
    rw [edgeSet_eq_setOfPred_exists_isLink] at he
    obtain ⟨x, y, hxy⟩ := he
    exact (traceGraph_isLink A).1 hxy |>.1 hze

/-- An absorbed subset of a finite drawing is exactly the point set of its trace graph. -/
theorem pointSet_traceGraph_eq (hdraw : IsDrawing G drawing) (A : Set Plane)
    (hsub : A ⊆ pointSet G drawing)
    (habsorb : ∀ ⦃e⦄, e ∈ E(G) →
      (edgeArc drawing e ∩ (A \ V(G))).Nonempty → edgeArc drawing e ⊆ A) :
    pointSet (traceGraph G drawing A) drawing = A := by
  apply Set.Subset.antisymm (pointSet_traceGraph_subset A)
  intro z hzA
  rcases hsub hzA with hzV | hzE
  · exact Or.inl ⟨hzV, hzA⟩
  · obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 hzE
    by_cases hzVG : z ∈ V(G)
    · exact Or.inl ⟨hzVG, hzA⟩
    · have heA : edgeArc drawing e ⊆ A :=
        habsorb he ⟨z, ⟨hze, hzA, hzVG⟩⟩
      exact Or.inr (Set.mem_iUnion₂_of_mem
        (show e ∈ E(traceGraph G drawing A) by
          rw [edgeSet_eq_setOfPred_exists_isLink]
          obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
          have harc := hdraw.edge_isArcBetween hxy
          exact ⟨x, y, (traceGraph_isLink A).2
            ⟨heA, hxy, heA harc.left_mem, heA harc.right_mem⟩⟩)
        hze)

/-- A graph vertex lying on a drawn walk is one of the walk's combinatorial vertices. -/
theorem IsDrawing.mem_walkVertices_of_mem_edgesCover_walk (hdraw : IsDrawing G drawing)
    {u v z : Plane} {W : List β} (hW : G.IsWalk u W v)
    (hzV : z ∈ V(G)) (hz : z ∈ edgesCover drawing W) : z ∈ G.walkVertices u W := by
  obtain ⟨e, heW, hze⟩ := mem_edgesCover_iff.1 hz
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet (hW.edge_mem heW)
  rcases hdraw.vertex_mem_edgeArc hxy hzV hze with rfl | rfl
  · exact mem_walkVertices_of_mem_covered ⟨e, heW, hxy.inc_left⟩
  · exact mem_walkVertices_of_mem_covered ⟨e, heW, hxy.inc_right⟩

/-- Adding edges without adding vertices preserves 2-connectivity. -/
theorem IsTwoConnected.spanning_mono {α δ : Type*} {A B : Graph α δ}
    (hA : A.IsTwoConnected) (hAB : A ≤ B) (hV : V(B) ⊆ V(A)) :
    B.IsTwoConnected where
  hasThreeVertices := hA.hasThreeVertices.mono hAB.vertexSet_mono
  connected := by
    obtain ⟨u, hu⟩ := hA.connected.nonempty
    exact Connected.of_hub (hAB.vertexSet_mono hu) fun x hx =>
      (hA.connected.reaches hu (hV hx)).mono hAB
  deleteVerts_connected := by
    intro x _
    have hdel := deleteVerts_mono hAB ({x} : Set α)
    obtain ⟨u, hu⟩ := (hA.deleteVerts_connected' x).nonempty
    exact Connected.of_hub (hdel.vertexSet_mono hu) fun y hy =>
      ((hA.deleteVerts_connected' x).reaches hu (by
        rw [vertexSet_deleteVerts] at hy ⊢
        exact ⟨hV hy.1, hy.2⟩)).mono hdel

end Graph

namespace Schoenflies

open Graph

variable {γ : Type*} {S : CellStructure γ} {R : S.Realization}
  {outer dom : Set Plane} {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}

/-- An extension edge meeting the interior of the old skeleton is absorbed by that skeleton. -/
theorem trace_absorb (hH : IsSourceExtension R outer dom H Hdraw) :
    ∀ ⦃f⦄, f ∈ E(H) →
      (edgeArc Hdraw f ∩ (R.skeletonSet \ V(H))).Nonempty →
      edgeArc Hdraw f ⊆ R.skeletonSet := by
  intro f hf hmeet
  obtain ⟨z, hzf, hzskel, hznotH⟩ := hmeet
  rcases hzskel with hzV | hzE
  · exact absurd (hH.vertexSet_subset hzV) hznotH
  · obtain ⟨e, heR, hze⟩ := Set.mem_iUnion₂.1 hzE
    have heS : e ∈ E(S.skel) := by rwa [R.edgeSet_graph] at heR
    obtain ⟨a, b, hab⟩ := S.skel.exists_isLink_of_mem_edgeSet heS
    have hza : z ≠ R.pos a := by
      intro h
      apply hznotH
      rw [h]
      exact hH.vertexSet_subset (by
        rw [R.vertexSet_graph]
        exact ⟨a, hab.left_mem, rfl⟩)
    have hzb : z ≠ R.pos b := by
      intro h
      apply hznotH
      rw [h]
      exact hH.vertexSet_subset (by
        rw [R.vertexSet_graph]
        exact ⟨b, hab.right_mem, rfl⟩)
    exact (hH.edge_subset heS hf ⟨z, hzf, by
      rw [R.cell_edge hab]
      exact ⟨hze, by simp [hza, hzb]⟩, hznotH⟩).trans
        (Graph.edgeArc_subset_pointSet heR)

/-- The extension trace on the old skeleton occupies exactly the old skeleton. -/
theorem trace_pointSet (hH : IsSourceExtension R outer dom H Hdraw) :
    Graph.pointSet (Graph.traceGraph H Hdraw R.skeletonSet) Hdraw = R.skeletonSet :=
  Graph.pointSet_traceGraph_eq hH.isDrawing R.skeletonSet hH.skeletonSet_subset
    (trace_absorb hH)

/-- The trace supported on one old edge occupies that entire edge arc. -/
theorem edge_trace_pointSet (hH : IsSourceExtension R outer dom H Hdraw)
    {e : γ} (he : e ∈ E(S.skel)) :
    Graph.pointSet (Graph.traceGraph H Hdraw (edgeArc R.drawing e)) Hdraw =
      edgeArc R.drawing e := by
  have heR : e ∈ E(R.graph) := by rwa [R.edgeSet_graph]
  refine Graph.pointSet_traceGraph_eq hH.isDrawing _
    ((Graph.edgeArc_subset_pointSet heR).trans hH.skeletonSet_subset) ?_
  intro f hf hmeet
  obtain ⟨z, hzf, hze, hznotH⟩ := hmeet
  obtain ⟨a, b, hab⟩ := S.skel.exists_isLink_of_mem_edgeSet he
  have hza : z ≠ R.pos a := by
    intro h
    apply hznotH
    rw [h]
    exact hH.vertexSet_subset (by
      rw [R.vertexSet_graph]
      exact ⟨a, hab.left_mem, rfl⟩)
  have hzb : z ≠ R.pos b := by
    intro h
    apply hznotH
    rw [h]
    exact hH.vertexSet_subset (by
      rw [R.vertexSet_graph]
      exact ⟨b, hab.right_mem, rfl⟩)
  exact hH.edge_subset he hf ⟨z, hzf, by
    rw [R.cell_edge hab]
    exact ⟨hze, by simp [hza, hzb]⟩, hznotH⟩

/-- Every old edge is the drawn carrier of a path in the extension graph. -/
theorem exists_edge_trace (hH : IsSourceExtension R outer dom H Hdraw)
    {e a b : γ} (hab : S.skel.IsLink e a b) :
    ∃ D : List γ, H.IsPath (R.pos a) D (R.pos b) ∧
      Graph.edgesCover Hdraw D = edgeArc R.drawing e := by
  let K := Graph.traceGraph H Hdraw (edgeArc R.drawing e)
  have hKle : K ≤ H := Graph.traceGraph_le _
  let : H.Finite := hH.finite
  let : K.Finite := Graph.Finite.of_le hKle
  have hpoint : pointSet K Hdraw = edgeArc R.drawing e :=
    edge_trace_pointSet hH hab.edge_mem
  have haH : R.pos a ∈ V(H) := hH.vertexSet_subset (by
    rw [R.vertexSet_graph]
    exact ⟨a, hab.left_mem, rfl⟩)
  have hbH : R.pos b ∈ V(H) := hH.vertexSet_subset (by
    rw [R.vertexSet_graph]
    exact ⟨b, hab.right_mem, rfl⟩)
  have hOldArc := R.isDrawing.edge_isArcBetween (hab.map R.pos)
  have haK : R.pos a ∈ V(K) := by
    rw [Graph.traceGraph_vertexSet]
    exact ⟨haH, hOldArc.left_mem⟩
  have hbK : R.pos b ∈ V(K) := by
    rw [Graph.traceGraph_vertexSet]
    exact ⟨hbH, hOldArc.right_mem⟩
  have hKconn : K.Connected := Graph.connected_of_isPreconnected_pointSet
    (hH.isDrawing.mono hKle) (hpoint.symm ▸ hOldArc.isArc.isConnected.isPreconnected)
    ⟨R.pos a, haK⟩
  obtain ⟨D, hD⟩ := (hKconn.reaches haK hbK).exists_isPath
  have hDH : H.IsPath (R.pos a) D (R.pos b) := hD.mono hKle
  have hne : R.pos a ≠ R.pos b := R.isDrawing.ne_of_isLink (hab.map R.pos)
  have hPathArc : IsArcBetween (Graph.edgesCover Hdraw D) (R.pos a) (R.pos b) :=
    hH.isDrawing.path_isArcBetween hDH (hDH.ne_nil hne)
  have hcoverSub : Graph.edgesCover Hdraw D ⊆ edgeArc R.drawing e := by
    rw [← hpoint]
    exact Graph.edgesCover_subset_pointSet fun g hg => hD.edge_mem hg
  exact ⟨D, hDH, hPathArc.eq_of_subset_arc hOldArc hOldArc hcoverSub
    (Set.Subset.rfl)⟩

/-- The path tracing an old edge is contained in the trace supported on that edge. -/
theorem pathGraph_edge_trace_le (hH : IsSourceExtension R outer dom H Hdraw)
    {e a b : γ} (hab : S.skel.IsLink e a b) {D : List γ}
    (hD : H.IsPath (R.pos a) D (R.pos b))
    (hcover : Graph.edgesCover Hdraw D = edgeArc R.drawing e) :
    H.pathGraphOf (R.pos a) D ≤
      Graph.traceGraph H Hdraw (edgeArc R.drawing e) := by
  have hne : R.pos a ≠ R.pos b := R.isDrawing.ne_of_isLink (hab.map R.pos)
  have hPpoint : pointSet (H.pathGraphOf (R.pos a) D) Hdraw =
      Graph.edgesCover Hdraw D :=
    hH.isDrawing.pointSet_pathGraphOf hD.isWalk (hD.ne_nil hne)
  have hPle : H.pathGraphOf (R.pos a) D ≤ H := Graph.pathGraphOf_le hD.isWalk
  refine ⟨?_, ?_⟩
  · intro z hz
    rw [Graph.traceGraph_vertexSet]
    exact ⟨hPle.vertexSet_mono hz, hcover ▸ hPpoint ▸ (Or.inl hz)⟩
  · intro f x y hlink
    have hfP : f ∈ E(H.pathGraphOf (R.pos a) D) := hlink.edge_mem
    have hfD : f ∈ D := by
      rwa [Graph.pathGraphOf_edgeSet hD.isWalk] at hfP
    have hlinkH : H.IsLink f x y := hPle.isLink_mono hlink
    have hsub : edgeArc Hdraw f ⊆ edgeArc R.drawing e := by
      rw [← hcover]
      exact fun z hz => Graph.mem_edgesCover hfD hz
    have harc := hH.isDrawing.edge_isArcBetween hlinkH
    exact (Graph.traceGraph_isLink _).2
      ⟨hsub, hlinkH, hsub harc.left_mem, hsub harc.right_mem⟩

/-- Every old skeleton vertex belongs to the full skeleton trace. -/
theorem old_vertex_mem_trace (hH : IsSourceExtension R outer dom H Hdraw)
    {a : γ} (ha : a ∈ V(S.skel)) :
    R.pos a ∈ V(Graph.traceGraph H Hdraw R.skeletonSet) := by
  rw [Graph.traceGraph_vertexSet]
  exact ⟨hH.vertexSet_subset (by rw [R.vertexSet_graph]; exact ⟨a, ha, rfl⟩),
    R.pos_mem_skeletonSet ha⟩

/-- An old skeleton walk expands to a reachability witness in the extension trace. -/
theorem reaches_trace_of_isWalk (hH : IsSourceExtension R outer dom H Hdraw)
    {a b : γ} {W : List γ} (hW : S.skel.IsWalk a W b) :
    (Graph.traceGraph H Hdraw R.skeletonSet).Reaches (R.pos a) (R.pos b) := by
  induction hW with
  | nil ha => exact .refl (old_vertex_mem_trace hH ha)
  | @cons a w b e W hlink htail ih =>
    obtain ⟨D, hD, hcover⟩ := exists_edge_trace hH hlink
    have hPle : H.pathGraphOf (R.pos a) D ≤
        Graph.traceGraph H Hdraw R.skeletonSet :=
      (pathGraph_edge_trace_le hH hlink hD hcover).trans
        (Graph.traceGraph_mono (Graph.edgeArc_subset_pointSet
          (by rw [R.edgeSet_graph]; exact hlink.edge_mem)))
    have hreach : (H.pathGraphOf (R.pos a) D).Reaches (R.pos a) (R.pos w) :=
      ⟨D, hD.pathGraphOf.isWalk⟩
    exact (hreach.mono hPle).trans ih

/-- Any two old vertices are joined inside the extension trace. -/
theorem old_vertices_reach_trace (hH : IsSourceExtension R outer dom H Hdraw)
    (hR2 : R.graph.IsTwoConnected) {a b : γ}
    (ha : a ∈ V(S.skel)) (hb : b ∈ V(S.skel)) :
    (Graph.traceGraph H Hdraw R.skeletonSet).Reaches (R.pos a) (R.pos b) := by
  have hS2 : S.skel.IsTwoConnected :=
    (Graph.isTwoConnected_map_iff R.injOn_pos).1 hR2
  obtain ⟨W, hW⟩ := hS2.connected.reaches ha hb
  exact reaches_trace_of_isWalk hH hW

/-- Every trace vertex reaches an old skeleton vertex. -/
theorem exists_reaches_old_vertex (hH : IsSourceExtension R outer dom H Hdraw)
    {x : Plane} (hx : x ∈ V(Graph.traceGraph H Hdraw R.skeletonSet)) :
    ∃ a ∈ V(S.skel),
      (Graph.traceGraph H Hdraw R.skeletonSet).Reaches x (R.pos a) := by
  rw [Graph.traceGraph_vertexSet] at hx
  by_cases hxold : x ∈ V(R.graph)
  · rw [R.vertexSet_graph] at hxold
    obtain ⟨a, ha, rfl⟩ := hxold
    exact ⟨a, ha, .refl (old_vertex_mem_trace hH ha)⟩
  · rcases hx.2 with hxV | hxE
    · exact absurd hxV hxold
    · obtain ⟨e, heR, hxe⟩ := Set.mem_iUnion₂.1 hxE
      have heS : e ∈ E(S.skel) := by rwa [R.edgeSet_graph] at heR
      obtain ⟨a, b, hab⟩ := S.skel.exists_isLink_of_mem_edgeSet heS
      obtain ⟨D, hD, hcover⟩ := exists_edge_trace hH hab
      have hxwalk : x ∈ H.walkVertices (R.pos a) D :=
        hH.isDrawing.mem_walkVertices_of_mem_edgesCover_walk hD.isWalk hx.1 (hcover ▸ hxe)
      have hxP : x ∈ V(H.pathGraphOf (R.pos a) D) := by
        rw [Graph.pathGraphOf_vertexSet]
        exact hxwalk
      have hPle : H.pathGraphOf (R.pos a) D ≤
          Graph.traceGraph H Hdraw R.skeletonSet :=
        (pathGraph_edge_trace_le hH hab hD hcover).trans
          (Graph.traceGraph_mono (Graph.edgeArc_subset_pointSet heR))
      have haP : R.pos a ∈ V(H.pathGraphOf (R.pos a) D) :=
        Graph.mem_vertexSet_pathGraphOf_self
      exact ⟨a, hab.left_mem,
        ((hD.isPathGraph_pathGraphOf.connected.reaches hxP haP).mono hPle)⟩

/-- After deleting a distinct trace vertex, every remaining vertex still reaches an old one. -/
theorem exists_reaches_old_vertex_delete
    (hH : IsSourceExtension R outer dom H Hdraw) {c x : Plane}
    (hx : x ∈ V(Graph.traceGraph H Hdraw R.skeletonSet)) (hxc : x ≠ c) :
    ∃ a ∈ V(S.skel),
      ((Graph.traceGraph H Hdraw R.skeletonSet).deleteVerts {c}).Reaches x (R.pos a) := by
  rw [Graph.traceGraph_vertexSet] at hx
  by_cases hxold : x ∈ V(R.graph)
  · rw [R.vertexSet_graph] at hxold
    obtain ⟨a, ha, rfl⟩ := hxold
    exact ⟨a, ha, .refl (Graph.mem_deleteVerts_singleton_of_ne
      (old_vertex_mem_trace hH ha) hxc)⟩
  · rcases hx.2 with hxV | hxE
    · exact absurd hxV hxold
    · obtain ⟨e, heR, hxe⟩ := Set.mem_iUnion₂.1 hxE
      have heS : e ∈ E(S.skel) := by rwa [R.edgeSet_graph] at heR
      obtain ⟨a, b, hab⟩ := S.skel.exists_isLink_of_mem_edgeSet heS
      obtain ⟨D, hD, hcover⟩ := exists_edge_trace hH hab
      have hxwalk : x ∈ H.walkVertices (R.pos a) D :=
        hH.isDrawing.mem_walkVertices_of_mem_edgesCover_walk hD.isWalk hx.1 (hcover ▸ hxe)
      have hxP : x ∈ V(H.pathGraphOf (R.pos a) D) := by
        rw [Graph.pathGraphOf_vertexSet]
        exact hxwalk
      have hPle : H.pathGraphOf (R.pos a) D ≤
          Graph.traceGraph H Hdraw R.skeletonSet :=
        (pathGraph_edge_trace_le hH hab hD hcover).trans
          (Graph.traceGraph_mono (Graph.edgeArc_subset_pointSet heR))
      rcases hD.isPathGraph_pathGraphOf.reaches_an_end hxP hxc with hreach | hreach
      · exact ⟨a, hab.left_mem, hreach.mono (Graph.deleteVerts_mono hPle _)⟩
      · exact ⟨b, hab.right_mem, hreach.mono (Graph.deleteVerts_mono hPle _)⟩

/-- An old walk avoiding a vertex expands to a trace walk avoiding its realized point. -/
theorem reaches_trace_delete_of_deleteVerts_isWalk
    (hH : IsSourceExtension R outer dom H Hdraw)
    {z a b : γ} {W : List γ}
    (hzS : z ∈ V(S.skel))
    (hW : (S.skel.deleteVerts {z}).IsWalk a W b) :
    ((Graph.traceGraph H Hdraw R.skeletonSet).deleteVerts {R.pos z}).Reaches
      (R.pos a) (R.pos b) := by
  induction hW with
  | nil ha =>
      rw [Graph.mem_deleteVerts_singleton] at ha
      exact .refl (Graph.mem_deleteVerts_singleton_of_ne
        (old_vertex_mem_trace hH ha.1) (fun h => ha.2 (by
          simpa using R.injOn_pos ha.1 hzS h)))
  | @cons a w b e W hlink htail ih =>
    rw [Graph.deleteVerts_isLink] at hlink
    have hlinkS := hlink.1
    obtain ⟨D, hD, hcover⟩ := exists_edge_trace hH hlinkS
    have hne : R.pos a ≠ R.pos w := R.isDrawing.ne_of_isLink (hlinkS.map R.pos)
    have hPpoint : pointSet (H.pathGraphOf (R.pos a) D) Hdraw =
        Graph.edgesCover Hdraw D :=
      hH.isDrawing.pointSet_pathGraphOf hD.isWalk (hD.ne_nil hne)
    have hznot : R.pos z ∉ H.walkVertices (R.pos a) D := by
      intro hz
      have hzarc : R.pos z ∈ edgeArc R.drawing e := by
        rw [← hcover, ← hPpoint]
        exact Or.inl (by rwa [Graph.pathGraphOf_vertexSet])
      have hzV : R.pos z ∈ V(R.graph) := by
        rw [R.vertexSet_graph]
        exact ⟨z, hzS, rfl⟩
      rcases R.isDrawing.vertex_mem_edgeArc (hlinkS.map R.pos) hzV hzarc with hza | hzw
      · have haz : a ≠ z := by simpa using hlink.2.1
        exact haz (R.injOn_pos hlinkS.left_mem hzS hza.symm)
      · have hwz : w ≠ z := by simpa using hlink.2.2
        exact hwz (R.injOn_pos hlinkS.right_mem hzS hzw.symm)
    have hPle : H.pathGraphOf (R.pos a) D ≤
        Graph.traceGraph H Hdraw R.skeletonSet :=
      (pathGraph_edge_trace_le hH hlinkS hD hcover).trans
        (Graph.traceGraph_mono (Graph.edgeArc_subset_pointSet
          (by rw [R.edgeSet_graph]; exact hlinkS.edge_mem)))
    have hreach : ((H.pathGraphOf (R.pos a) D).deleteVerts {R.pos z}).Reaches
        (R.pos a) (R.pos w) :=
      ⟨D, hD.pathGraphOf.isWalk.deleteVerts_singleton (by
        rw [Graph.walkVertices_pathGraphOf]
        exact hznot)⟩
    exact (hreach.mono (Graph.deleteVerts_mono hPle _)).trans ih

/-- An old walk avoiding an edge expands to a trace walk avoiding an interior point of it. -/
theorem reaches_trace_delete_of_deleteEdges_isWalk
    (hH : IsSourceExtension R outer dom H Hdraw)
    {c : Plane} (hcold : c ∉ V(R.graph))
    {e₀ : γ} (he₀ : e₀ ∈ E(S.skel)) (hce₀ : c ∈ edgeArc R.drawing e₀)
    {a b : γ} {W : List γ}
    (hW : (S.skel.deleteEdges {e₀}).IsWalk a W b) :
    ((Graph.traceGraph H Hdraw R.skeletonSet).deleteVerts {c}).Reaches
      (R.pos a) (R.pos b) := by
  induction hW with
  | @nil x hx =>
      exact .refl (Graph.mem_deleteVerts_singleton_of_ne
        (old_vertex_mem_trace hH (by simpa using hx)) (fun h => hcold (by
          rw [R.vertexSet_graph]
          exact ⟨x, by simpa using hx, h⟩)))
  | @cons a w b e W hlink htail ih =>
    change S.skel.IsLink e a w ∧ e ∉ ({e₀} : Set γ) at hlink
    have hlinkS := hlink.1
    have hee₀ : e ≠ e₀ := by simpa using hlink.2
    obtain ⟨D, hD, hcover⟩ := exists_edge_trace hH hlinkS
    have hne : R.pos a ≠ R.pos w := R.isDrawing.ne_of_isLink (hlinkS.map R.pos)
    have hPpoint : pointSet (H.pathGraphOf (R.pos a) D) Hdraw =
        Graph.edgesCover Hdraw D :=
      hH.isDrawing.pointSet_pathGraphOf hD.isWalk (hD.ne_nil hne)
    have hcnot : c ∉ H.walkVertices (R.pos a) D := by
      intro hc
      have hce : c ∈ edgeArc R.drawing e := by
        rw [← hcover, ← hPpoint]
        exact Or.inl (by rwa [Graph.pathGraphOf_vertexSet])
      exact hcold (R.isDrawing.edge_inter he₀ hlinkS.edge_mem (Ne.symm hee₀)
        hce₀ hce |>.1)
    have hPle : H.pathGraphOf (R.pos a) D ≤
        Graph.traceGraph H Hdraw R.skeletonSet :=
      (pathGraph_edge_trace_le hH hlinkS hD hcover).trans
        (Graph.traceGraph_mono (Graph.edgeArc_subset_pointSet
          (by rw [R.edgeSet_graph]; exact hlinkS.edge_mem)))
    have hreach : ((H.pathGraphOf (R.pos a) D).deleteVerts {c}).Reaches
        (R.pos a) (R.pos w) :=
      ⟨D, hD.pathGraphOf.isWalk.deleteVerts_singleton (by
        rw [Graph.walkVertices_pathGraphOf]
        exact hcnot)⟩
    exact (hreach.mono (Graph.deleteVerts_mono hPle _)).trans ih

/-- The part of an extension graph supported on a 2-connected old skeleton is 2-connected. -/
theorem trace_isTwoConnected
    (hH : IsSourceExtension R outer dom H Hdraw)
    (hR2 : R.graph.IsTwoConnected) :
    (Graph.traceGraph H Hdraw R.skeletonSet).IsTwoConnected := by
  let K := Graph.traceGraph H Hdraw R.skeletonSet
  have hS2 : S.skel.IsTwoConnected :=
    (Graph.isTwoConnected_map_iff R.injOn_pos).1 hR2
  have hVold : V(R.graph) ⊆ V(K) := by
    rw [R.vertexSet_graph]
    rintro x ⟨a, ha, rfl⟩
    exact old_vertex_mem_trace hH ha
  refine {
    hasThreeVertices := hR2.hasThreeVertices.mono hVold
    connected := ?_
    deleteVerts_connected := ?_
  }
  · obtain ⟨a, ha⟩ := hS2.connected.nonempty
    refine Graph.Connected.of_hub (old_vertex_mem_trace hH ha) ?_
    intro x hx
    obtain ⟨b, hb, hxb⟩ := exists_reaches_old_vertex hH hx
    exact (old_vertices_reach_trace hH hR2 ha hb).trans hxb.symm
  · intro c hcK
    obtain ⟨p, hpR, hpc, -⟩ := hR2.hasThreeVertices.exists_ne_ne c c
    have hpK : p ∈ V(K) := hVold hpR
    have hpDel : p ∈ V(K.deleteVerts {c}) :=
      Graph.mem_deleteVerts_singleton_of_ne hpK hpc
    refine Graph.Connected.of_hub hpDel ?_
    intro x hx
    rw [Graph.mem_deleteVerts_singleton] at hx
    obtain ⟨a, ha, hxa⟩ := exists_reaches_old_vertex_delete hH hx.1 hx.2
    obtain ⟨b, hb, hpb⟩ := exists_reaches_old_vertex_delete hH hpK hpc
    have habReach : (K.deleteVerts {c}).Reaches (R.pos a) (R.pos b) := by
      by_cases hcold : c ∈ V(R.graph)
      · rw [R.vertexSet_graph] at hcold
        obtain ⟨z, hzS, hzc⟩ := hcold
        have haDel := hxa.right_mem
        have hbDel := hpb.right_mem
        rw [Graph.mem_deleteVerts_singleton] at haDel hbDel
        have haz : a ≠ z := by
          intro h
          apply haDel.2
          rw [h, hzc]
        have hbz : b ≠ z := by
          intro h
          apply hbDel.2
          rw [h, hzc]
        have haSdel : a ∈ V(S.skel.deleteVerts {z}) :=
          Graph.mem_deleteVerts_singleton_of_ne ha haz
        have hbSdel : b ∈ V(S.skel.deleteVerts {z}) :=
          Graph.mem_deleteVerts_singleton_of_ne hb hbz
        obtain ⟨W, hW⟩ := (hS2.deleteVerts_connected hzS).reaches haSdel hbSdel
        simpa [hzc] using reaches_trace_delete_of_deleteVerts_isWalk hH hzS hW
      · have hcskel : c ∈ R.skeletonSet := by
          rw [Graph.traceGraph_vertexSet] at hcK
          exact hcK.2
        rcases hcskel with hcV | hcE
        · exact absurd hcV hcold
        · obtain ⟨e₀, he₀R, hce₀⟩ := Set.mem_iUnion₂.1 hcE
          have he₀ : e₀ ∈ E(S.skel) := by rwa [R.edgeSet_graph] at he₀R
          obtain ⟨u, v, huv⟩ := S.skel.exists_isLink_of_mem_edgeSet he₀
          have hcyc : S.skel.LiesOnCycle e₀ :=
            (Graph.liesOnCycle_iff_deleteEdges_reaches huv).2 (hS2.no_bridge huv)
          have hdel : (S.skel.deleteEdges {e₀}).Connected :=
            hS2.connected.deleteEdges_singleton hcyc
          have haDel : a ∈ V(S.skel.deleteEdges {e₀}) := by simpa using ha
          have hbDel : b ∈ V(S.skel.deleteEdges {e₀}) := by simpa using hb
          obtain ⟨W, hW⟩ := hdel.reaches haDel hbDel
          exact reaches_trace_delete_of_deleteEdges_isWalk hH hcold he₀ hce₀ hW
    exact hpb.trans (habReach.symm.trans hxa.symm)

/-! ## Traces of arbitrary plane subdivisions

The preceding result is phrased for a realized cell structure because that is the interface
used by finite transfer.  Overlay assembly also needs the same fact for an ordinary plane
graph, notably the anchored square mesh.  The proof only uses the local subdivision data
recorded below; in particular it does not use 2-connectivity of the ambient graph. -/

variable {β δ : Type*} {G : Graph Plane β} {Gdraw : β → ℝ → Plane}
  {K : Graph Plane δ} {Kdraw : δ → ℝ → Plane}

/-- The local data saying that `K` contains an edge subdivision of the drawn plane graph `G`.
Crossings with other parts of `K` are allowed at vertices of `K`. -/
structure IsPlaneSubdivisionExtension (G : Graph Plane β) (Gdraw : β → ℝ → Plane)
    (K : Graph Plane δ) (Kdraw : δ → ℝ → Plane) : Prop where
  /-- The ambient graph is finite. -/
  finite : K.Finite
  /-- The old graph is drawn in the plane. -/
  oldIsDrawing : G.IsDrawing Gdraw
  /-- The ambient graph is drawn in the plane. -/
  isDrawing : K.IsDrawing Kdraw
  /-- Every old vertex is an ambient vertex. -/
  vertexSet_subset : V(G) ⊆ V(K)
  /-- The old carrier lies in the ambient carrier. -/
  pointSet_subset : pointSet G Gdraw ⊆ pointSet K Kdraw
  /-- An ambient edge meeting an old edge away from ambient vertices is contained in that old
  edge. -/
  edge_subset : ∀ ⦃e⦄, e ∈ E(G) → ∀ ⦃f⦄, f ∈ E(K) →
    (edgeArc Kdraw f ∩ (edgeArc Gdraw e \ V(K))).Nonempty →
      edgeArc Kdraw f ⊆ edgeArc Gdraw e

namespace IsPlaneSubdivisionExtension

/-- An ambient edge meeting the old carrier away from ambient vertices is absorbed by it. -/
theorem trace_absorb (h : IsPlaneSubdivisionExtension G Gdraw K Kdraw) :
    ∀ ⦃f⦄, f ∈ E(K) →
      (edgeArc Kdraw f ∩ (pointSet G Gdraw \ V(K))).Nonempty →
      edgeArc Kdraw f ⊆ pointSet G Gdraw := by
  intro f hf hmeet
  obtain ⟨z, hzf, hzold, hznotK⟩ := hmeet
  rcases hzold with hzV | hzE
  · exact absurd (h.vertexSet_subset hzV) hznotK
  · obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 hzE
    exact (h.edge_subset he hf ⟨z, hzf, hze, hznotK⟩).trans
      (Graph.edgeArc_subset_pointSet he)

/-- The trace on the old carrier occupies exactly that carrier. -/
theorem trace_pointSet (h : IsPlaneSubdivisionExtension G Gdraw K Kdraw) :
    pointSet (Graph.traceGraph K Kdraw (pointSet G Gdraw)) Kdraw = pointSet G Gdraw :=
  Graph.pointSet_traceGraph_eq h.isDrawing _ h.pointSet_subset h.trace_absorb

/-- The trace supported on one old edge occupies the entire old edge. -/
theorem edge_trace_pointSet (h : IsPlaneSubdivisionExtension G Gdraw K Kdraw)
    {e : β} (he : e ∈ E(G)) :
    pointSet (Graph.traceGraph K Kdraw (edgeArc Gdraw e)) Kdraw = edgeArc Gdraw e := by
  refine Graph.pointSet_traceGraph_eq h.isDrawing _
    ((Graph.edgeArc_subset_pointSet he).trans h.pointSet_subset) ?_
  intro f hf hmeet
  exact h.edge_subset he hf hmeet

/-- Every old edge is the carrier of an ambient path. -/
theorem exists_edge_trace (h : IsPlaneSubdivisionExtension G Gdraw K Kdraw)
    {e : β} {a b : Plane} (hab : G.IsLink e a b) :
    ∃ D : List δ, K.IsPath a D b ∧ edgesCover Kdraw D = edgeArc Gdraw e := by
  let T := Graph.traceGraph K Kdraw (edgeArc Gdraw e)
  have hTK : T ≤ K := Graph.traceGraph_le _
  let : K.Finite := h.finite
  let : T.Finite := Graph.Finite.of_le hTK
  have hpoint : pointSet T Kdraw = edgeArc Gdraw e := h.edge_trace_pointSet hab.edge_mem
  have haK : a ∈ V(K) := h.vertexSet_subset hab.left_mem
  have hbK : b ∈ V(K) := h.vertexSet_subset hab.right_mem
  have hOldArc := h.oldIsDrawing.edge_isArcBetween hab
  have haT : a ∈ V(T) := by
    rw [Graph.traceGraph_vertexSet]
    exact ⟨haK, hOldArc.left_mem⟩
  have hbT : b ∈ V(T) := by
    rw [Graph.traceGraph_vertexSet]
    exact ⟨hbK, hOldArc.right_mem⟩
  have hTconn : T.Connected := Graph.connected_of_isPreconnected_pointSet
    (h.isDrawing.mono hTK) (hpoint.symm ▸ hOldArc.isArc.isConnected.isPreconnected) ⟨a, haT⟩
  obtain ⟨D, hD⟩ := (hTconn.reaches haT hbT).exists_isPath
  have hDK : K.IsPath a D b := hD.mono hTK
  have hne : a ≠ b := h.oldIsDrawing.ne_of_isLink hab
  have hPathArc : IsArcBetween (edgesCover Kdraw D) a b :=
    h.isDrawing.path_isArcBetween hDK (hDK.ne_nil hne)
  have hcoverSub : edgesCover Kdraw D ⊆ edgeArc Gdraw e := by
    rw [← hpoint]
    exact Graph.edgesCover_subset_pointSet fun g hg => hD.edge_mem hg
  exact ⟨D, hDK, hPathArc.eq_of_subset_arc hOldArc hOldArc hcoverSub Set.Subset.rfl⟩

/-- The path tracing an old edge lies in the trace supported on that edge. -/
theorem pathGraph_edge_trace_le (h : IsPlaneSubdivisionExtension G Gdraw K Kdraw)
    {e : β} {a b : Plane} (hab : G.IsLink e a b) {D : List δ}
    (hD : K.IsPath a D b) (hcover : edgesCover Kdraw D = edgeArc Gdraw e) :
    K.pathGraphOf a D ≤ Graph.traceGraph K Kdraw (edgeArc Gdraw e) := by
  have hne : a ≠ b := h.oldIsDrawing.ne_of_isLink hab
  have hPpoint : pointSet (K.pathGraphOf a D) Kdraw = edgesCover Kdraw D :=
    h.isDrawing.pointSet_pathGraphOf hD.isWalk (hD.ne_nil hne)
  have hPK : K.pathGraphOf a D ≤ K := Graph.pathGraphOf_le hD.isWalk
  refine ⟨?_, ?_⟩
  · intro z hz
    rw [Graph.traceGraph_vertexSet]
    exact ⟨hPK.vertexSet_mono hz, hcover ▸ hPpoint ▸ Or.inl hz⟩
  · intro f x y hlink
    have hfP : f ∈ E(K.pathGraphOf a D) := hlink.edge_mem
    have hfD : f ∈ D := by
      rwa [Graph.pathGraphOf_edgeSet hD.isWalk] at hfP
    have hlinkK : K.IsLink f x y := hPK.isLink_mono hlink
    have hsub : edgeArc Kdraw f ⊆ edgeArc Gdraw e := by
      rw [← hcover]
      exact fun z hz => Graph.mem_edgesCover hfD hz
    have harc := h.isDrawing.edge_isArcBetween hlinkK
    exact (Graph.traceGraph_isLink _).2
      ⟨hsub, hlinkK, hsub harc.left_mem, hsub harc.right_mem⟩

/-- Every old vertex belongs to the full old-carrier trace. -/
theorem old_vertex_mem_trace (h : IsPlaneSubdivisionExtension G Gdraw K Kdraw)
    {a : Plane} (ha : a ∈ V(G)) :
    a ∈ V(Graph.traceGraph K Kdraw (pointSet G Gdraw)) := by
  rw [Graph.traceGraph_vertexSet]
  exact ⟨h.vertexSet_subset ha, Or.inl ha⟩

/-- An old walk expands to reachability in the ambient trace. -/
theorem reaches_trace_of_isWalk (h : IsPlaneSubdivisionExtension G Gdraw K Kdraw)
    {a b : Plane} {W : List β} (hW : G.IsWalk a W b) :
    (Graph.traceGraph K Kdraw (pointSet G Gdraw)).Reaches a b := by
  induction hW with
  | nil ha => exact .refl (h.old_vertex_mem_trace ha)
  | @cons a w b e W hlink htail ih =>
    obtain ⟨D, hD, hcover⟩ := h.exists_edge_trace hlink
    have hPle : K.pathGraphOf a D ≤ Graph.traceGraph K Kdraw (pointSet G Gdraw) :=
      (h.pathGraph_edge_trace_le hlink hD hcover).trans
        (Graph.traceGraph_mono (Graph.edgeArc_subset_pointSet hlink.edge_mem))
    have hreach : (K.pathGraphOf a D).Reaches a w := ⟨D, hD.pathGraphOf.isWalk⟩
    exact (hreach.mono hPle).trans ih

/-- Any two old vertices are joined inside the ambient trace. -/
theorem old_vertices_reach_trace (h : IsPlaneSubdivisionExtension G Gdraw K Kdraw)
    (hG2 : G.IsTwoConnected) {a b : Plane} (ha : a ∈ V(G)) (hb : b ∈ V(G)) :
    (Graph.traceGraph K Kdraw (pointSet G Gdraw)).Reaches a b := by
  obtain ⟨W, hW⟩ := hG2.connected.reaches ha hb
  exact h.reaches_trace_of_isWalk hW

/-- Every trace vertex reaches an old vertex. -/
theorem exists_reaches_old_vertex (h : IsPlaneSubdivisionExtension G Gdraw K Kdraw)
    {x : Plane} (hx : x ∈ V(Graph.traceGraph K Kdraw (pointSet G Gdraw))) :
    ∃ a ∈ V(G), (Graph.traceGraph K Kdraw (pointSet G Gdraw)).Reaches x a := by
  rw [Graph.traceGraph_vertexSet] at hx
  by_cases hxold : x ∈ V(G)
  · exact ⟨x, hxold, .refl (h.old_vertex_mem_trace hxold)⟩
  · rcases hx.2 with hxV | hxE
    · exact absurd hxV hxold
    · obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.1 hxE
      obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet he
      obtain ⟨D, hD, hcover⟩ := h.exists_edge_trace hab
      have hxwalk : x ∈ K.walkVertices a D :=
        h.isDrawing.mem_walkVertices_of_mem_edgesCover_walk hD.isWalk hx.1 (hcover ▸ hxe)
      have hxP : x ∈ V(K.pathGraphOf a D) := by
        rw [Graph.pathGraphOf_vertexSet]
        exact hxwalk
      have hPle : K.pathGraphOf a D ≤ Graph.traceGraph K Kdraw (pointSet G Gdraw) :=
        (h.pathGraph_edge_trace_le hab hD hcover).trans
          (Graph.traceGraph_mono (Graph.edgeArc_subset_pointSet he))
      have haP : a ∈ V(K.pathGraphOf a D) := Graph.mem_vertexSet_pathGraphOf_self
      exact ⟨a, hab.left_mem,
        (hD.isPathGraph_pathGraphOf.connected.reaches hxP haP).mono hPle⟩

/-- After deleting a distinct trace vertex, every remaining vertex still reaches an old one. -/
theorem exists_reaches_old_vertex_delete
    (h : IsPlaneSubdivisionExtension G Gdraw K Kdraw) {c x : Plane}
    (hx : x ∈ V(Graph.traceGraph K Kdraw (pointSet G Gdraw))) (hxc : x ≠ c) :
    ∃ a ∈ V(G),
      ((Graph.traceGraph K Kdraw (pointSet G Gdraw)).deleteVerts {c}).Reaches x a := by
  rw [Graph.traceGraph_vertexSet] at hx
  by_cases hxold : x ∈ V(G)
  · exact ⟨x, hxold, .refl (Graph.mem_deleteVerts_singleton_of_ne
      (h.old_vertex_mem_trace hxold) hxc)⟩
  · rcases hx.2 with hxV | hxE
    · exact absurd hxV hxold
    · obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.1 hxE
      obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet he
      obtain ⟨D, hD, hcover⟩ := h.exists_edge_trace hab
      have hxwalk : x ∈ K.walkVertices a D :=
        h.isDrawing.mem_walkVertices_of_mem_edgesCover_walk hD.isWalk hx.1 (hcover ▸ hxe)
      have hxP : x ∈ V(K.pathGraphOf a D) := by
        rw [Graph.pathGraphOf_vertexSet]
        exact hxwalk
      have hPle : K.pathGraphOf a D ≤ Graph.traceGraph K Kdraw (pointSet G Gdraw) :=
        (h.pathGraph_edge_trace_le hab hD hcover).trans
          (Graph.traceGraph_mono (Graph.edgeArc_subset_pointSet he))
      rcases hD.isPathGraph_pathGraphOf.reaches_an_end hxP hxc with hreach | hreach
      · exact ⟨a, hab.left_mem, hreach.mono (Graph.deleteVerts_mono hPle _)⟩
      · exact ⟨b, hab.right_mem, hreach.mono (Graph.deleteVerts_mono hPle _)⟩

/-- An old walk avoiding a vertex expands to a trace walk avoiding that vertex. -/
theorem reaches_trace_delete_of_deleteVerts_isWalk
    (h : IsPlaneSubdivisionExtension G Gdraw K Kdraw)
    {z a b : Plane} {W : List β} (hzG : z ∈ V(G))
    (hW : (G.deleteVerts {z}).IsWalk a W b) :
    ((Graph.traceGraph K Kdraw (pointSet G Gdraw)).deleteVerts {z}).Reaches a b := by
  induction hW with
  | nil ha =>
      rw [Graph.mem_deleteVerts_singleton] at ha
      exact .refl (Graph.mem_deleteVerts_singleton_of_ne
        (h.old_vertex_mem_trace ha.1) ha.2)
  | @cons a w b e W hlink htail ih =>
    rw [Graph.deleteVerts_isLink] at hlink
    have hlinkG := hlink.1
    obtain ⟨D, hD, hcover⟩ := h.exists_edge_trace hlinkG
    have hne : a ≠ w := h.oldIsDrawing.ne_of_isLink hlinkG
    have hPpoint : pointSet (K.pathGraphOf a D) Kdraw = edgesCover Kdraw D :=
      h.isDrawing.pointSet_pathGraphOf hD.isWalk (hD.ne_nil hne)
    have hznot : z ∉ K.walkVertices a D := by
      intro hz
      have hzarc : z ∈ edgeArc Gdraw e := by
        rw [← hcover, ← hPpoint]
        exact Or.inl (by rwa [Graph.pathGraphOf_vertexSet])
      rcases h.oldIsDrawing.vertex_mem_edgeArc hlinkG hzG hzarc with hza | hzw
      · exact hlink.2.1 hza.symm
      · exact hlink.2.2 hzw.symm
    have hPle : K.pathGraphOf a D ≤ Graph.traceGraph K Kdraw (pointSet G Gdraw) :=
      (h.pathGraph_edge_trace_le hlinkG hD hcover).trans
        (Graph.traceGraph_mono (Graph.edgeArc_subset_pointSet hlinkG.edge_mem))
    have hreach : ((K.pathGraphOf a D).deleteVerts {z}).Reaches a w :=
      ⟨D, hD.pathGraphOf.isWalk.deleteVerts_singleton (by
        rw [Graph.walkVertices_pathGraphOf]
        exact hznot)⟩
    exact (hreach.mono (Graph.deleteVerts_mono hPle _)).trans ih

/-- An old walk avoiding an edge expands to a trace walk avoiding an interior point of it. -/
theorem reaches_trace_delete_of_deleteEdges_isWalk
    (h : IsPlaneSubdivisionExtension G Gdraw K Kdraw)
    {c : Plane} (hcold : c ∉ V(G)) {e₀ : β} (he₀ : e₀ ∈ E(G))
    (hce₀ : c ∈ edgeArc Gdraw e₀) {a b : Plane} {W : List β}
    (hW : (G.deleteEdges {e₀}).IsWalk a W b) :
    ((Graph.traceGraph K Kdraw (pointSet G Gdraw)).deleteVerts {c}).Reaches a b := by
  induction hW with
  | @nil x hx =>
      exact .refl (Graph.mem_deleteVerts_singleton_of_ne
        (h.old_vertex_mem_trace (by simpa using hx)) (fun hxc => hcold (hxc ▸ by simpa using hx)))
  | @cons a w b e W hlink htail ih =>
    change G.IsLink e a w ∧ e ∉ ({e₀} : Set β) at hlink
    have hlinkG := hlink.1
    have hee₀ : e ≠ e₀ := by simpa using hlink.2
    obtain ⟨D, hD, hcover⟩ := h.exists_edge_trace hlinkG
    have hne : a ≠ w := h.oldIsDrawing.ne_of_isLink hlinkG
    have hPpoint : pointSet (K.pathGraphOf a D) Kdraw = edgesCover Kdraw D :=
      h.isDrawing.pointSet_pathGraphOf hD.isWalk (hD.ne_nil hne)
    have hcnot : c ∉ K.walkVertices a D := by
      intro hc
      have hce : c ∈ edgeArc Gdraw e := by
        rw [← hcover, ← hPpoint]
        exact Or.inl (by rwa [Graph.pathGraphOf_vertexSet])
      exact hcold (h.oldIsDrawing.edge_inter he₀ hlinkG.edge_mem (Ne.symm hee₀)
        hce₀ hce |>.1)
    have hPle : K.pathGraphOf a D ≤ Graph.traceGraph K Kdraw (pointSet G Gdraw) :=
      (h.pathGraph_edge_trace_le hlinkG hD hcover).trans
        (Graph.traceGraph_mono (Graph.edgeArc_subset_pointSet hlinkG.edge_mem))
    have hreach : ((K.pathGraphOf a D).deleteVerts {c}).Reaches a w :=
      ⟨D, hD.pathGraphOf.isWalk.deleteVerts_singleton (by
        rw [Graph.walkVertices_pathGraphOf]
        exact hcnot)⟩
    exact (hreach.mono (Graph.deleteVerts_mono hPle _)).trans ih

/-- The part of an ambient plane graph supported on a 2-connected old graph is 2-connected.
No connectivity assumption on the ambient graph is needed. -/
theorem trace_isTwoConnected (h : IsPlaneSubdivisionExtension G Gdraw K Kdraw)
    (hG2 : G.IsTwoConnected) :
    (Graph.traceGraph K Kdraw (pointSet G Gdraw)).IsTwoConnected := by
  let T := Graph.traceGraph K Kdraw (pointSet G Gdraw)
  have hVold : V(G) ⊆ V(T) := fun _ hz => h.old_vertex_mem_trace hz
  have hthree : T.HasThreeVertices := by
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := hG2.hasThreeVertices
    exact ⟨a, hVold ha, b, hVold hb, c, hVold hc, hab, hac, hbc⟩
  refine {
    hasThreeVertices := hthree
    connected := ?_
    deleteVerts_connected := ?_
  }
  · obtain ⟨a, ha⟩ := hG2.connected.nonempty
    refine Graph.Connected.of_hub (h.old_vertex_mem_trace ha) ?_
    intro x hx
    obtain ⟨b, hb, hxb⟩ := h.exists_reaches_old_vertex hx
    exact (h.old_vertices_reach_trace hG2 ha hb).trans hxb.symm
  · intro c hcT
    obtain ⟨p, hpG, hpc, -⟩ := hG2.hasThreeVertices.exists_ne_ne c c
    have hpT : p ∈ V(T) := hVold hpG
    have hpDel : p ∈ V(T.deleteVerts {c}) :=
      Graph.mem_deleteVerts_singleton_of_ne hpT hpc
    refine Graph.Connected.of_hub hpDel ?_
    intro x hx
    rw [Graph.mem_deleteVerts_singleton] at hx
    obtain ⟨a, ha, hxa⟩ := h.exists_reaches_old_vertex_delete hx.1 hx.2
    obtain ⟨b, hb, hpb⟩ := h.exists_reaches_old_vertex_delete hpT hpc
    have habReach : (T.deleteVerts {c}).Reaches a b := by
      by_cases hcold : c ∈ V(G)
      · have haDel := hxa.right_mem
        have hbDel := hpb.right_mem
        rw [Graph.mem_deleteVerts_singleton] at haDel hbDel
        have hac : a ≠ c := haDel.2
        have hbc : b ≠ c := hbDel.2
        have haGdel : a ∈ V(G.deleteVerts {c}) :=
          Graph.mem_deleteVerts_singleton_of_ne ha hac
        have hbGdel : b ∈ V(G.deleteVerts {c}) :=
          Graph.mem_deleteVerts_singleton_of_ne hb hbc
        obtain ⟨W, hW⟩ := (hG2.deleteVerts_connected hcold).reaches haGdel hbGdel
        exact h.reaches_trace_delete_of_deleteVerts_isWalk hcold hW
      · have hcpoint : c ∈ pointSet G Gdraw := by
          rw [Graph.traceGraph_vertexSet] at hcT
          exact hcT.2
        rcases hcpoint with hcV | hcE
        · exact absurd hcV hcold
        · obtain ⟨e₀, he₀, hce₀⟩ := Set.mem_iUnion₂.1 hcE
          obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet he₀
          have hcyc : G.LiesOnCycle e₀ :=
            (Graph.liesOnCycle_iff_deleteEdges_reaches huv).2 (hG2.no_bridge huv)
          have hdel : (G.deleteEdges {e₀}).Connected :=
            hG2.connected.deleteEdges_singleton hcyc
          have haDel : a ∈ V(G.deleteEdges {e₀}) := by simpa using ha
          have hbDel : b ∈ V(G.deleteEdges {e₀}) := by simpa using hb
          obtain ⟨W, hW⟩ := hdel.reaches haDel hbDel
          exact h.reaches_trace_delete_of_deleteEdges_isWalk hcold he₀ hce₀ hW
    exact hpb.trans (habReach.symm.trans hxa.symm)

end IsPlaneSubdivisionExtension

end Schoenflies

namespace Schoenflies

namespace CellStructure

variable {γ : Type*} {S : CellStructure γ}

/-- Replace every occurrence of a distinguished edge in a walk by its two-edge subdivision. -/
theorem exists_substWalk_raw {edge left right newEdge₁ newEdge₂ u v : γ}
    {W : List γ} (hl : S.skel.IsLink edge left right)
    (h : S.skel.IsWalk u W v) :
    ∃ W', CellStructure.SubstWalk S edge left right newEdge₁ newEdge₂ u W W' := by
  induction h with
  | nil hx => exact ⟨[], .nil _⟩
  | @cons a w b f W hfw _ ih =>
    obtain ⟨W', hW'⟩ := ih
    by_cases hf : f = edge
    · subst hf
      rcases hl.eq_and_eq_or_eq_and_eq hfw with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · subst h₁; subst h₂; exact ⟨_, .forward hW'⟩
      · subst h₁; subst h₂; exact ⟨_, .backward hW'⟩
    · exact ⟨_, .other hfw hf hW'⟩

/-- Build subdivision data for an edge from three pairwise distinct fresh cell names. -/
theorem exists_subdivData (hcycles : S.BoundaryCycles)
    {edge left right newVertex newEdge₁ newEdge₂ : γ}
    (hl : S.skel.IsLink edge left right)
    (hv : newVertex ∉ S.cells) (he₁ : newEdge₁ ∉ S.cells)
    (he₂ : newEdge₂ ∉ S.cells) (hv₁ : newVertex ≠ newEdge₁)
    (hv₂ : newVertex ≠ newEdge₂) (he₁₂ : newEdge₁ ≠ newEdge₂) :
    ∃ d : S.SubdivData, d.edge = edge ∧ d.left = left ∧ d.right = right ∧
      d.newVertex = newVertex ∧ d.newEdge₁ = newEdge₁ ∧ d.newEdge₂ = newEdge₂ := by
  classical
  have hex : ∀ F : γ, ∃ W' : List γ, F ∈ S.faces → ∃ u,
      S.skel.IsWalk u (S.boundary F) u ∧
        CellStructure.SubstWalk S edge left right newEdge₁ newEdge₂ u
          (S.boundary F) W' := by
    intro F
    by_cases hF : F ∈ S.faces
    · let c := hcycles.faceCycle F hF
      obtain ⟨W', hW'⟩ := exists_substWalk_raw hl c.isWalk
      exact ⟨W', fun _ => ⟨c.target, c.isWalk, hW'⟩⟩
    · exact ⟨[], fun h => (hF h).elim⟩
  choose newBoundary hnewBoundary using hex
  let d : S.SubdivData := {
    edge := edge
    left := left
    right := right
    newVertex := newVertex
    newEdge₁ := newEdge₁
    newEdge₂ := newEdge₂
    isLink := hl
    newVertex_notMem := hv
    newEdge₁_notMem := he₁
    newEdge₂_notMem := he₂
    newVertex_ne₁ := hv₁
    newVertex_ne₂ := hv₂
    newEdge_ne := he₁₂
    newBoundary := newBoundary
    boundary_subst := by
      intro F hF
      exact hnewBoundary F hF
  }
  exact ⟨d, rfl, rfl, rfl, rfl, rfl, rfl⟩

namespace SubdivData

/-- Subdividing one edge of a 2-connected skeleton preserves 2-connectivity. -/
theorem skeleton_isTwoConnected {d : S.SubdivData}
    (hS2 : S.skel.IsTwoConnected) (hlr : d.left ≠ d.right) :
    d.skeleton.IsTwoConnected := by
  have htail : d.skeleton.IsPath d.newVertex [d.newEdge₂] d.right :=
    .single d.isLink_newEdge₂ (fun h => d.newVertex_notMem (h ▸ d.right_mem_cells))
  have hfresh : d.left ∉ d.skeleton.walkVertices d.newVertex [d.newEdge₂] := by
    intro h
    rw [Graph.walkVertices_cons d.isLink_newEdge₂, Graph.walkVertices_nil] at h
    rcases h with h | h
    · exact d.newVertex_notMem (h.symm ▸ d.left_mem_cells)
    · exact hlr (by simpa using h)
  have hpath : d.skeleton.IsPath d.left [d.newEdge₁, d.newEdge₂] d.right :=
    .cons d.isLink_newEdge₁ htail hfresh
  let P := d.skeleton.pathGraphOf d.left [d.newEdge₁, d.newEdge₂]
  have hP : P.IsPathGraph d.left [d.newEdge₁, d.newEdge₂] d.right :=
    hpath.isPathGraph_pathGraphOf
  have hdel : S.skel.deleteEdges {d.edge} ≤ d.skeleton := by
    refine ⟨?_, ?_⟩
    · rw [Graph.vertexSet_deleteEdges, d.skeleton_vertexSet]
      exact Set.subset_insert _ _
    · intro e x y hlink
      change S.skel.IsLink e x y ∧ e ∉ ({d.edge} : Set γ) at hlink
      exact d.skeleton_isLink_of_old (by simpa using hlink.2) hlink.1
  have hPle : P ≤ d.skeleton := Graph.pathGraphOf_le hpath.isWalk
  have hcompat : (S.skel.deleteEdges {d.edge}).Compatible P :=
    Graph.Compatible.of_le_le hdel hPle
  have hnew : ∀ x ∈ V(P), x ≠ d.left → x ≠ d.right → x ∉ V(S.skel) := by
    intro x hx hxl hxr hxS
    rw [Graph.pathGraphOf_vertexSet, Graph.walkVertices_cons d.isLink_newEdge₁,
      Graph.walkVertices_cons d.isLink_newEdge₂, Graph.walkVertices_nil] at hx
    rcases hx with rfl | rfl | hx
    · exact hxl rfl
    · exact d.newVertex_notMem (S.mem_cells_of_mem_vertexSet hxS)
    · exact hxr (by simpa using hx)
  have hB2 : ((S.skel.deleteEdges {d.edge}).union P).IsTwoConnected :=
    hS2.replace_edge_by_path d.isLink hlr hcompat hP hnew
  have hBle : (S.skel.deleteEdges {d.edge}).union P ≤ d.skeleton :=
    Graph.union_le hdel hPle
  apply hB2.spanning_mono hBle
  intro x hx
  rw [d.skeleton_vertexSet] at hx
  rcases hx with rfl | hx
  · apply Set.mem_union_right
    rw [Graph.pathGraphOf_vertexSet, Graph.walkVertices_cons d.isLink_newEdge₁,
      Graph.walkVertices_cons d.isLink_newEdge₂, Graph.walkVertices_nil]
    simp
  · exact Set.mem_union_left _ (by simpa using hx)

/-- A geometric edge subdivision leaves the realized outer set unchanged. -/
theorem outerSet_realize {d : S.SubdivData} {R : S.Realization}
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (d.realize R t ht).outerSet = R.outerSet := by
  by_cases he : d.edge ∈ E(S.outerGraph)
  · have hedge : (⋃ f ∈ E(S.outerGraph), Graph.edgeArc R.drawing f) =
        Graph.edgeArc R.drawing d.edge ∪
          ⋃ f ∈ E(S.outerGraph) \ {d.edge}, Graph.edgeArc R.drawing f := by
      rw [← Set.biUnion_insert, Set.insert_sdiff_singleton, Set.insert_eq_of_mem he]
    have hnew : (⋃ f ∈ E(d.outer), Graph.edgeArc (d.realizeDrawing R t) f) =
        Graph.edgeArc R.drawing d.edge ∪
          ⋃ f ∈ E(S.outerGraph) \ {d.edge}, Graph.edgeArc R.drawing f := by
      rw [d.outer_edgeSet_of_mem he, Set.biUnion_insert, Set.biUnion_insert,
        Set.iUnion₂_congr (fun f (hf : f ∈ E(S.outerGraph) \ {d.edge}) =>
          d.edgeArc_of_ne (R := R) (t := t)
            (d.ne_newEdge₁_of_mem_cells
              (S.mem_cells_of_mem_edgeSet (S.outerGraph_le.edgeSet_mono hf.1)))
            (d.ne_newEdge₂_of_mem_cells
              (S.mem_cells_of_mem_edgeSet (S.outerGraph_le.edgeSet_mono hf.1)))),
        ← Set.union_assoc, d.edgeArc_new_union ht]
    have hvertex : d.realizePos R t '' V(d.outer) =
        insert (R.drawing d.edge t) (R.pos '' V(S.outerGraph)) := by
      rw [CellStructure.SubdivData.outer, subdivGraph_vertexSet]
      simp only [d.outer_isLink he, and_true, Set.ofPred_eq_eq_singleton,
        Set.image_union, Set.image_singleton, d.realizePos_newVertex]
      rw [Set.union_comm, Set.singleton_union]
      congr 1
      apply Set.image_congr
      intro z hz
      exact d.realizePos_of_mem_vertexSet (S.outerGraph_le.vertexSet_mono hz)
    have hM : R.drawing d.edge t ∈ Graph.edgeArc R.drawing d.edge :=
      ⟨t, Set.Ioo_subset_Icc_self ht, rfl⟩
    change Graph.pointSet (d.outer.map (d.realizePos R t)) (d.realizeDrawing R t) =
      Graph.pointSet (S.outerGraph.map R.pos) R.drawing
    rw [Graph.pointSet, Graph.pointSet, Graph.vertexSet_map, Graph.vertexSet_map,
      Graph.edgeSet_map, Graph.edgeSet_map, hvertex, hnew, hedge, Set.insert_union,
      Set.insert_eq_of_mem (Set.mem_union_right _ (Set.mem_union_left _ hM))]
  · change Graph.pointSet (d.outer.map (d.realizePos R t)) (d.realizeDrawing R t) =
      Graph.pointSet (S.outerGraph.map R.pos) R.drawing
    rw [d.outer_eq he]
    have hgraph : S.outerGraph.map (d.realizePos R t) = S.outerGraph.map R.pos :=
      Graph.map_eq_of_eqOn fun z hz => d.realizePos_of_mem_vertexSet
        (S.outerGraph_le.vertexSet_mono hz)
    rw [hgraph]
    apply Graph.pointSet_congr
    intro f hf
    rw [Graph.edgeSet_map] at hf
    have hfc := S.mem_cells_of_mem_edgeSet (S.outerGraph_le.edgeSet_mono hf)
    exact d.edgeArc_of_ne (d.ne_newEdge₁_of_mem_cells hfc)
      (d.ne_newEdge₂_of_mem_cells hfc)

/-- An unchanged old edge is outer after subdivision only if it was outer before subdivision. -/
theorem old_notMem_outer {d : S.SubdivData} {f : γ}
    (hfe : f ≠ d.edge) (hnew : f ∉ E(d.outer)) :
    f ∉ E(S.outerGraph) := by
  intro hfO
  by_cases heO : d.edge ∈ E(S.outerGraph)
  · apply hnew
    rw [d.outer_edgeSet_of_mem heO]
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨hfO, hfe⟩)
  · rw [d.outer_eq heO] at hnew
    exact hnew hfO

/-- If the first half of the subdivided edge is not outer, neither was the original edge. -/
theorem edge_notMem_outer_of_newEdge₁ {d : S.SubdivData}
    (hnew : d.newEdge₁ ∉ E(d.outer)) : d.edge ∉ E(S.outerGraph) := by
  intro heO
  apply hnew
  rw [d.outer_edgeSet_of_mem heO]
  exact Set.mem_insert _ _

/-- If the second half of the subdivided edge is not outer, neither was the original edge. -/
theorem edge_notMem_outer_of_newEdge₂ {d : S.SubdivData}
    (hnew : d.newEdge₂ ∉ E(d.outer)) : d.edge ∉ E(S.outerGraph) := by
  intro heO
  apply hnew
  rw [d.outer_edgeSet_of_mem heO]
  exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)

/-- Realizing an interior edge subdivision preserves weak admissibility. -/
theorem isWeaklyAdmissible_realize {d : S.SubdivData} {R : S.Realization}
    {outer dom : Set Plane} {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hR : R.IsWeaklyAdmissible outer dom) :
    (d.realize R t ht).IsWeaklyAdmissible outer dom where
  isTwoConnected := by
    have hS2 : S.skel.IsTwoConnected :=
      (Graph.isTwoConnected_map_iff R.injOn_pos).1 hR.isTwoConnected
    have hlr : d.left ≠ d.right := fun h =>
      R.isDrawing.ne_of_isLink (d.isLink.map R.pos) (congrArg R.pos h)
    exact (d.skeleton_isTwoConnected hS2 hlr).map (d.realize R t ht).injOn_pos
  outerSet_eq := (d.outerSet_realize ht).trans hR.outerSet_eq
  isPolygonal := by
    intro e he houter
    change e ∈ E(d.skeleton) at he
    change e ∉ E(d.outer) at houter
    rw [d.skeleton_edgeSet] at he
    rcases he with rfl | rfl | ⟨heS, hee⟩
    · exact (d.isArcBetween_newEdge₁ ht).isPolygonal_of_subset_arc
        (R.isDrawing.edge_isArcBetween (d.isLink.map R.pos))
        (hR.isPolygonal d.edge_mem_edgeSet (d.edge_notMem_outer_of_newEdge₁ houter))
        (d.edgeArc_newEdge₁_subset ht)
    · exact (d.isArcBetween_newEdge₂ ht).isPolygonal_of_subset_arc
        (R.isDrawing.edge_isArcBetween (d.isLink.map R.pos))
        (hR.isPolygonal d.edge_mem_edgeSet (d.edge_notMem_outer_of_newEdge₂ houter))
        (d.edgeArc_newEdge₂_subset ht)
    · have hfc := S.mem_cells_of_mem_edgeSet heS
      simp only [CellStructure.SubdivData.realize_drawing]
      rw [d.edgeArc_of_ne (d.ne_newEdge₁_of_mem_cells hfc)
        (d.ne_newEdge₂_of_mem_cells hfc)]
      exact hR.isPolygonal heS (d.old_notMem_outer (by simpa using hee) houter)
  cell_subset := by
    intro e he houter
    change e ∈ E(d.skeleton) at he
    change e ∉ E(d.outer) at houter
    rw [d.skeleton_edgeSet] at he
    rcases he with rfl | rfl | ⟨heS, hee⟩
    · exact (d.isRefinement_realize ht).cell_subset_edge (Or.inr (Or.inl rfl)) |>.trans
        (hR.cell_subset d.edge_mem_edgeSet (d.edge_notMem_outer_of_newEdge₁ houter))
    · exact (d.isRefinement_realize ht).cell_subset_edge (Or.inr (Or.inr rfl)) |>.trans
        (hR.cell_subset d.edge_mem_edgeSet (d.edge_notMem_outer_of_newEdge₂ houter))
    · rw [CellStructure.SubdivData.realize_cell,
        d.realizeCell_of_mem_cells (S.mem_cells_of_mem_edgeSet heS)]
      exact hR.cell_subset heS
        (d.old_notMem_outer (by simpa using hee) houter)
  skeletonSet_subset := by
    rw [d.skeletonSet_realize ht]
    exact hR.skeletonSet_subset

end SubdivData

end CellStructure

end Schoenflies

namespace Schoenflies

namespace GeneratedPair

variable {γ : Type*} {S₀ : CellStructure γ}
  {srcOuter srcDom tgtOuter tgtDom : Set Plane}

/-- Subdivide a generated matched pair at corresponding source and target parameters. -/
noncomputable def subdivide
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (d : P.str.SubdivData) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom where
  str := P.str.subdivideEdge d
  generated := .subdivideEdge P.generated d
  str_combInvariants := d.combInvariants P.str_combInvariants
  str_boundaryCycles := d.boundaryCycles P.str_boundaryCycles P.str_combInvariants
  src := d.realize P.src t ht
  tgt := d.realize P.tgt (d.targetParam P.homeo t) (d.targetParam_mem_Ioo P.homeo ht)
  homeo := d.realizeHomeo P.homeo ht
  src_isCellDecomposition :=
    (d.realize_isCellDecomposition_and_isFaceJordan ht P.str_combInvariants
      P.src_isCellDecomposition P.src_isFaceJordan).1
  tgt_isCellDecomposition :=
    (d.realize_isCellDecomposition_and_isFaceJordan (d.targetParam_mem_Ioo P.homeo ht)
      P.str_combInvariants P.tgt_isCellDecomposition P.tgt_isFaceJordan).1
  src_isFaceJordan :=
    (d.realize_isCellDecomposition_and_isFaceJordan ht P.str_combInvariants
      P.src_isCellDecomposition P.src_isFaceJordan).2.1
  tgt_isFaceJordan :=
    (d.realize_isCellDecomposition_and_isFaceJordan (d.targetParam_mem_Ioo P.homeo ht)
      P.str_combInvariants P.tgt_isCellDecomposition P.tgt_isFaceJordan).2.1
  tgtInterior_isOpen := P.tgtInterior_isOpen
  tgtInterior_frontier_subset := by
    rw [d.skeletonSet_realize (d.targetParam_mem_Ioo P.homeo ht)]
    exact P.tgtInterior_frontier_subset
  tgt_isPolygonal := by
    intro e he
    change e ∈ E(d.skeleton) at he
    rw [d.skeleton_edgeSet] at he
    rcases he with rfl | rfl | ⟨heS, -⟩
    · exact (d.isArcBetween_newEdge₁ (d.targetParam_mem_Ioo P.homeo ht)).isPolygonal_of_subset_arc
        (P.tgt.isDrawing.edge_isArcBetween (d.isLink.map P.tgt.pos))
        (P.tgt_isPolygonal d.edge_mem_edgeSet)
        (d.edgeArc_newEdge₁_subset (d.targetParam_mem_Ioo P.homeo ht))
    · exact (d.isArcBetween_newEdge₂ (d.targetParam_mem_Ioo P.homeo ht)).isPolygonal_of_subset_arc
        (P.tgt.isDrawing.edge_isArcBetween (d.isLink.map P.tgt.pos))
        (P.tgt_isPolygonal d.edge_mem_edgeSet)
        (d.edgeArc_newEdge₂_subset (d.targetParam_mem_Ioo P.homeo ht))
    · have hfc := P.str.mem_cells_of_mem_edgeSet heS
      simp only [CellStructure.SubdivData.realize_drawing]
      rw [d.edgeArc_of_ne (d.ne_newEdge₁_of_mem_cells hfc)
        (d.ne_newEdge₂_of_mem_cells hfc)]
      exact P.tgt_isPolygonal heS
  src_isWeaklyAdmissible := d.isWeaklyAdmissible_realize ht P.src_isWeaklyAdmissible
  tgt_isWeaklyAdmissible := d.isWeaklyAdmissible_realize
    (d.targetParam_mem_Ioo P.homeo ht) P.tgt_isWeaklyAdmissible

/-- The source realization of a subdivided pair is the source subdivision. -/
@[simp] theorem subdivide_src
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (d : P.str.SubdivData) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (P.subdivide d ht).src = d.realize P.src t ht := rfl

/-- The target realization uses the parameter transported by the skeleton homeomorphism. -/
@[simp] theorem subdivide_tgt
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (d : P.str.SubdivData) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (P.subdivide d ht).tgt =
      d.realize P.tgt (d.targetParam P.homeo t) (d.targetParam_mem_Ioo P.homeo ht) := rfl

/-- The output of inserting one source skeleton point into a matched generated pair. -/
structure SubdivideAtData
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (p : Plane) where
  /-- The pair after the possible subdivision. -/
  pair : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom
  /-- The new-to-old cell parent map. -/
  parent : γ → γ
  /-- Source refinement along `parent`. -/
  refines_src : pair.src.Refines P.src parent
  /-- Target refinement along the same `parent`. -/
  refines_tgt : pair.tgt.Refines P.tgt parent
  /-- Subdivision does not change the occupied source skeleton. -/
  skeletonSet_eq : pair.src.skeletonSet = P.src.skeletonSet
  /-- Subdivision does not change the occupied target skeleton. -/
  targetSkeletonSet_eq : pair.tgt.skeletonSet = P.tgt.skeletonSet
  /-- The transported skeleton map is the old map as a point map. -/
  homeo_eqOn : Set.EqOn pair.homeo.toFun P.homeo.toFun P.src.skeletonSet
  /-- The requested point and every old vertex are vertices of the new source graph. -/
  vertexSet_eq : V(pair.src.graph) = insert p V(P.src.graph)
  /-- The corresponding target point and every old target vertex are vertices as well. -/
  targetVertexSet_eq :
    V(pair.tgt.graph) = insert (P.homeo.toFun p) V(P.tgt.graph)

/-- Every point of the source skeleton can be made a vertex by one matched subdivision. -/
theorem exists_subdivideAtData [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) {p : Plane}
    (hp : p ∈ P.src.skeletonSet) : Nonempty (SubdivideAtData P p) := by
  classical
  by_cases hpV : p ∈ V(P.src.graph)
  · exact ⟨{
      pair := P
      parent := id
      refines_src := CellStructure.Realization.Refines.refl P.src
      refines_tgt := CellStructure.Realization.Refines.refl P.tgt
      skeletonSet_eq := rfl
      targetSkeletonSet_eq := rfl
      homeo_eqOn := fun _ _ => rfl
      vertexSet_eq := (Set.insert_eq_of_mem hpV).symm
      targetVertexSet_eq := by
        rw [P.src.vertexSet_graph] at hpV
        obtain ⟨a, ha, rfl⟩ := hpV
        rw [P.homeo.pos_apply ha, P.tgt.vertexSet_graph]
        have hmem : P.tgt.pos a ∈ P.tgt.pos '' V(P.str.skel) := ⟨a, ha, rfl⟩
        exact (Set.insert_eq_of_mem hmem).symm
    }⟩
  · rcases hp with hpoldV | hpedge
    · exact absurd hpoldV hpV
    · obtain ⟨e, heR, t, ht, rfl⟩ := Set.mem_iUnion₂.1 hpedge
      have heS : e ∈ E(P.str.skel) := by rwa [P.src.edgeSet_graph] at heR
      obtain ⟨left, right, hlr⟩ := P.str.skel.exists_isLink_of_mem_edgeSet heS
      have ht0 : t ≠ 0 := by
        intro h
        apply hpV
        rw [h]
        exact (P.src.isDrawing.edge_param heR).2.2.left_mem
      have ht1 : t ≠ 1 := by
        intro h
        apply hpV
        rw [h]
        exact (P.src.isDrawing.edge_param heR).2.2.right_mem
      have htIoo : t ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
      let : Finite (Fin 3) := inferInstance
      obtain ⟨fresh, hfresh, havoid⟩ :=
        exists_injective_avoiding P.str.cells P.str.finite_cells (Fin 3)
      have h01 : fresh 0 ≠ fresh 1 := fun h => by
        have := hfresh h
        omega
      have h02 : fresh 0 ≠ fresh 2 := fun h => by
        have := hfresh h
        omega
      have h12 : fresh 1 ≠ fresh 2 := fun h => by
        have := hfresh h
        omega
      obtain ⟨d, hdedge, -, -, -, -, -⟩ :=
        CellStructure.exists_subdivData P.str_boundaryCycles hlr
          (havoid 0) (havoid 1) (havoid 2) h01 h02 h12
      let T := P.subdivide d htIoo
      exact ⟨{
        pair := T
        parent := d.parent
        refines_src :=
          (d.realize_isCellDecomposition_and_isFaceJordan htIoo P.str_combInvariants
            P.src_isCellDecomposition P.src_isFaceJordan).2.2
        refines_tgt :=
          (d.realize_isCellDecomposition_and_isFaceJordan
            (d.targetParam_mem_Ioo P.homeo htIoo) P.str_combInvariants
            P.tgt_isCellDecomposition P.tgt_isFaceJordan).2.2
        skeletonSet_eq := d.skeletonSet_realize htIoo
        targetSkeletonSet_eq :=
          d.skeletonSet_realize (d.targetParam_mem_Ioo P.homeo htIoo)
        homeo_eqOn := fun _ _ => rfl
        vertexSet_eq := by
          change V(d.realizeGraph P.src t) = _
          rw [d.realizeGraph_vertexSet, hdedge]
        targetVertexSet_eq := by
          change V(d.realizeGraph P.tgt (d.targetParam P.homeo t)) = _
          rw [d.realizeGraph_vertexSet,
            d.drawing_targetParam P.homeo (Set.Ioo_subset_Icc_self htIoo), hdedge]
      }⟩

/-- The output of inserting one target skeleton point into a matched generated pair. -/
structure SubdivideTargetAtData
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (p : Plane) where
  /-- The pair after the possible subdivision. -/
  pair : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom
  /-- The new-to-old cell parent map. -/
  parent : γ → γ
  /-- Source refinement along `parent`. -/
  refines_src : pair.src.Refines P.src parent
  /-- Target refinement along the same `parent`. -/
  refines_tgt : pair.tgt.Refines P.tgt parent
  /-- The occupied source skeleton is unchanged. -/
  sourceSkeletonSet_eq : pair.src.skeletonSet = P.src.skeletonSet
  /-- The occupied target skeleton is unchanged. -/
  skeletonSet_eq : pair.tgt.skeletonSet = P.tgt.skeletonSet
  /-- The transported skeleton map agrees with the old one. -/
  homeo_eqOn : Set.EqOn pair.homeo.toFun P.homeo.toFun P.src.skeletonSet
  /-- The requested point and every old vertex are target vertices of the new pair. -/
  vertexSet_eq : V(pair.tgt.graph) = insert p V(P.tgt.graph)

/-- Every target skeleton point can be made a vertex by one matched subdivision. -/
theorem exists_subdivideTargetAtData [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) {p : Plane}
    (hp : p ∈ P.tgt.skeletonSet) : Nonempty (SubdivideTargetAtData P p) := by
  let q := P.homeo.invFun p
  have hq : q ∈ P.src.skeletonSet := by
    rw [← P.homeo.symm.image_skeletonSet]
    exact ⟨p, hp, rfl⟩
  obtain ⟨w⟩ := exists_subdivideAtData P hq
  exact ⟨{
    pair := w.pair
    parent := w.parent
    refines_src := w.refines_src
    refines_tgt := w.refines_tgt
    sourceSkeletonSet_eq := w.skeletonSet_eq
    skeletonSet_eq := w.targetSkeletonSet_eq
    homeo_eqOn := w.homeo_eqOn
    vertexSet_eq := by
      rw [w.targetVertexSet_eq, P.homeo.rightInvOn hp]
  }⟩

/-- The output of inserting a finite set of source skeleton points. -/
structure SubdivideSetData
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (s : Set Plane) where
  /-- The pair after all subdivisions. -/
  pair : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom
  /-- The composite new-to-old cell parent map. -/
  parent : γ → γ
  /-- Source refinement along `parent`. -/
  refines_src : pair.src.Refines P.src parent
  /-- Target refinement along the same `parent`. -/
  refines_tgt : pair.tgt.Refines P.tgt parent
  /-- Subdivision does not change the occupied source skeleton. -/
  skeletonSet_eq : pair.src.skeletonSet = P.src.skeletonSet
  /-- The transported skeleton map agrees with the old one on that unchanged skeleton. -/
  homeo_eqOn : Set.EqOn pair.homeo.toFun P.homeo.toFun P.src.skeletonSet
  /-- Every requested point is a vertex of the final source graph. -/
  vertexSet_subset : s ⊆ V(pair.src.graph)

/-- Every finite set of source skeleton points can simultaneously be made vertices. -/
theorem exists_subdivideSetData [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) {s : Set Plane}
    (hs : s.Finite) (hsub : s ⊆ P.src.skeletonSet) :
    Nonempty (SubdivideSetData P s) := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty =>
      exact ⟨{
        pair := P
        parent := id
        refines_src := CellStructure.Realization.Refines.refl P.src
        refines_tgt := CellStructure.Realization.Refines.refl P.tgt
        skeletonSet_eq := rfl
        homeo_eqOn := fun _ _ => rfl
        vertexSet_subset := Set.empty_subset _
      }⟩
  | @insert a s ha hs ih =>
      have hskeleton : s ⊆ P.src.skeletonSet := fun x hx =>
        hsub (Set.mem_insert_of_mem a hx)
      obtain ⟨w⟩ := ih hskeleton
      have haSkeleton : a ∈ w.pair.src.skeletonSet := by
        rw [w.skeletonSet_eq]
        exact hsub (Set.mem_insert a s)
      obtain ⟨q⟩ := exists_subdivideAtData w.pair haSkeleton
      exact ⟨{
        pair := q.pair
        parent := w.parent ∘ q.parent
        refines_src := q.refines_src.trans w.refines_src
        refines_tgt := q.refines_tgt.trans w.refines_tgt
        skeletonSet_eq := q.skeletonSet_eq.trans w.skeletonSet_eq
        homeo_eqOn := by
          intro x hx
          calc
            q.pair.homeo.toFun x = w.pair.homeo.toFun x :=
              q.homeo_eqOn (by rwa [w.skeletonSet_eq])
            _ = P.homeo.toFun x := w.homeo_eqOn hx
        vertexSet_subset := by
          intro x hx
          rw [q.vertexSet_eq]
          rcases hx with rfl | hx
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ (w.vertexSet_subset hx)
      }⟩

/-- The output of inserting a finite set of target skeleton points. -/
structure SubdivideTargetSetData
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (s : Set Plane) where
  /-- The pair after all subdivisions. -/
  pair : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom
  /-- The composite new-to-old cell parent map. -/
  parent : γ → γ
  /-- Source refinement along `parent`. -/
  refines_src : pair.src.Refines P.src parent
  /-- Target refinement along the same `parent`. -/
  refines_tgt : pair.tgt.Refines P.tgt parent
  /-- The occupied source skeleton is unchanged. -/
  sourceSkeletonSet_eq : pair.src.skeletonSet = P.src.skeletonSet
  /-- The occupied target skeleton is unchanged. -/
  skeletonSet_eq : pair.tgt.skeletonSet = P.tgt.skeletonSet
  /-- The final skeleton map agrees with the original one on the original source skeleton. -/
  homeo_eqOn : Set.EqOn pair.homeo.toFun P.homeo.toFun P.src.skeletonSet
  /-- Every requested point is a vertex of the final target graph. -/
  vertexSet_subset : s ⊆ V(pair.tgt.graph)

/-- Every finite set of target skeleton points can simultaneously be made vertices. -/
theorem exists_subdivideTargetSetData [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) {s : Set Plane}
    (hs : s.Finite) (hsub : s ⊆ P.tgt.skeletonSet) :
    Nonempty (SubdivideTargetSetData P s) := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty =>
      exact ⟨{
        pair := P
        parent := id
        refines_src := CellStructure.Realization.Refines.refl P.src
        refines_tgt := CellStructure.Realization.Refines.refl P.tgt
        sourceSkeletonSet_eq := rfl
        skeletonSet_eq := rfl
        homeo_eqOn := fun _ _ => rfl
        vertexSet_subset := Set.empty_subset _
      }⟩
  | @insert a s ha hs ih =>
      have hskeleton : s ⊆ P.tgt.skeletonSet := fun x hx =>
        hsub (Set.mem_insert_of_mem a hx)
      obtain ⟨w⟩ := ih hskeleton
      have haSkeleton : a ∈ w.pair.tgt.skeletonSet := by
        rw [w.skeletonSet_eq]
        exact hsub (Set.mem_insert a s)
      obtain ⟨q⟩ := exists_subdivideTargetAtData w.pair haSkeleton
      exact ⟨{
        pair := q.pair
        parent := w.parent ∘ q.parent
        refines_src := q.refines_src.trans w.refines_src
        refines_tgt := q.refines_tgt.trans w.refines_tgt
        sourceSkeletonSet_eq := q.sourceSkeletonSet_eq.trans w.sourceSkeletonSet_eq
        skeletonSet_eq := q.skeletonSet_eq.trans w.skeletonSet_eq
        homeo_eqOn := by
          intro x hx
          calc
            q.pair.homeo.toFun x = w.pair.homeo.toFun x :=
              q.homeo_eqOn (by rwa [w.sourceSkeletonSet_eq])
            _ = P.homeo.toFun x := w.homeo_eqOn hx
        vertexSet_subset := by
          intro x hx
          rw [q.vertexSet_eq]
          rcases hx with rfl | hx
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ (w.vertexSet_subset hx)
      }⟩

end GeneratedPair

end Schoenflies

namespace Schoenflies

open Graph

variable {γ : Type*} {S₀ : CellStructure γ}
  {srcOuter srcDom tgtOuter tgtDom : Set Plane}

/-- Explicit output data for the common-subdivision construction. -/
structure CommonSubdivisionData
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane) where
  /-- The part of `H` supported on the old source skeleton. -/
  graph : Graph Plane γ
  /-- The matched pair after inserting every vertex of `graph`. -/
  pair : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom
  /-- The composite parent map from the subdivided pair to `P`. -/
  parent : γ → γ
  /-- The traced graph remains 2-connected. -/
  graph_isTwoConnected : graph.IsTwoConnected
  /-- The traced graph is a subgraph of the given extension. -/
  graph_le : graph ≤ H
  /-- The refined pair realizes the traced graph and contains all of its vertices. -/
  isPartialTransferOf : IsPartialTransferOf pair P graph Hdraw parent

/-- Construct the traced graph, matched subdivided pair, and their composite parent map. -/
noncomputable def commonSubdivisionData [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.src srcOuter srcDom H Hdraw) :
    CommonSubdivisionData P H Hdraw := by
  classical
  let K := Graph.traceGraph H Hdraw P.src.skeletonSet
  have hKle : K ≤ H := Graph.traceGraph_le _
  let : H.Finite := hH.finite
  let : K.Finite := Graph.Finite.of_le hKle
  have hK2 : K.IsTwoConnected :=
    trace_isTwoConnected hH P.src_isWeaklyAdmissible.isTwoConnected
  have hvertices : V(K) ⊆ P.src.skeletonSet := by
    intro x hx
    rw [Graph.traceGraph_vertexSet] at hx
    exact hx.2
  let w := Classical.choice (GeneratedPair.exists_subdivideSetData P
    (Graph.finite_vertexSet K) hvertices)
  exact {
    graph := K
    pair := w.pair
    parent := w.parent
    graph_isTwoConnected := hK2
    graph_le := hKle
    isPartialTransferOf := {
      refines_src := w.refines_src
      refines_tgt := w.refines_tgt
      sourceSkeletonSet_subset := by rw [w.skeletonSet_eq]
      homeo_eqOn := w.homeo_eqOn
      skeletonSet_eq := w.skeletonSet_eq.trans (trace_pointSet hH).symm
      vertexSet_subset := w.vertexSet_subset
    }
  }

/-- **Step 1 of finite transfer:** construct the common matched subdivision. -/
theorem commonSubdivision [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.src srcOuter srcDom H Hdraw) :
    CommonSubdivision P H Hdraw := by
  let w := commonSubdivisionData hH
  exact ⟨w.graph, w.pair, w.parent, w.graph_isTwoConnected, w.graph_le,
    w.isPartialTransferOf⟩

/-- Steps 1–3 of finite transfer, with the common subdivision and every ear constructed. -/
theorem transfer_of_ears [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.src srcOuter srcDom H Hdraw) :
    ∃ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsPartialTransferOf T P H Hdraw par :=
  transfer_of_ears_of_commonSubdivision hH (commonSubdivision hH)

/-- **`thm:finite-transfer`, direction (a).** -/
theorem finite_transfer_toward_square [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.src srcOuter srcDom H Hdraw) :
    ∃ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsTransferOf T P H Hdraw par :=
  finite_transfer_toward_square_of_commonSubdivision hH (commonSubdivision hH)

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/CommonSubdivision.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/FiniteTransferTarget.lean ======
section


/-!
# Finite transfer, direction (b): toward the Jordan domain

Direction (b) starts with an extension of the **target** realization and reproduces it on the
source side.  This module begins its construction with the target analogue of the common
subdivision from direction (a).  The graph-theoretic extension assumptions are exactly
`Schoenflies.IsSourceExtension`, applied to `P.tgt`: only the side on which the realization lives
changes.

The trace of the target extension supported on the old target skeleton is 2-connected.  Its
finitely many vertices are inserted by `GeneratedPair.exists_subdivideTargetSetData`; each target
point is transported backwards through the skeleton homeomorphism, and the resulting source
parameter is then carried forward by `SubdivData.realizeHomeo`.  Thus the same subdivision is
made on both sides and both refinement maps share one parent map.

The reverse ear bookkeeping is also completed here.  The ambient target path is injectively
renamed, realized as a target crosscut, and then matched to a polygonal source crosscut by
reversing `EarHomeo`.  Off the wild curve, endpoint accessibility is derived from
polygonal-side accessibility.  At a fresh anchor, this module constructs the compact carrier of
closed nonboundary edges and discharges compactness, cell absorption, and coverage before
applying `Schoenflies.polyAccessible_of_stronglyAccessible_in`.  `TargetBoundaryAnchored` and
the compatibility of the evolving skeleton map now supply strong accessibility automatically.
Consequently the only remaining input is `TargetEarFreshCombinatorics`: the prescribed ear
order must say that a wild-boundary endpoint is absent from the current nonboundary carrier and
incident with one unique current source face.

## Blueprint

* `Schoenflies.IsTargetPartialTransferOf`, `Schoenflies.TargetCommonSubdivision` — the
  target-to-source analogues of the direction-(a) transfer interfaces.
* `Schoenflies.targetCommonSubdivision` — step 1 of `thm:finite-transfer`(b).
* `Schoenflies.TargetEarStepData`, `Schoenflies.exists_targetSideEarStepData` — the complete
  target-path relabelling and split data for one reverse ear.
* `Schoenflies.TargetEarEndpointAccessibility`,
  `Schoenflies.targetEarStep_of_endpointAccessibility` — the reverse ear construction reduced
  to its exact source-side geometric invariant.
* `Schoenflies.GeneratedPair.sourceNonboundaryGraph`,
  `Schoenflies.GeneratedPair.source_polyAccessible_of_fresh` — the compact source carrier and
  the fresh-anchor accessibility theorem with all cellulation hypotheses discharged.
* `Schoenflies.TargetBoundaryAnchored`, `Schoenflies.TargetEarFreshCombinatorics`,
  `Schoenflies.targetEarFreshInvariant_of_boundaryAnchored` — the fixed anchor geometry split
  cleanly from the remaining prescribed-ear combinatorics.
* `Schoenflies.targetTransferOfEars`,
  `Schoenflies.finite_transfer_toward_source_of_freshInvariant` — the relative-ear induction
  and direction-(b) theorem assuming only that combinatorial invariant.
-/

open Set
open scoped Graph

namespace Schoenflies

open Graph

variable {γ : Type*} {S₀ : CellStructure γ}
  {srcOuter srcDom tgtOuter tgtDom : Set Plane}

/-- An intermediate target-to-source transfer: the target realization occupies the current
subgraph of the target extension, while both sides refine the original pair along one map. -/
structure IsTargetPartialTransferOf
    (T P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (B : Graph Plane γ) (Hdraw : γ → ℝ → Plane) (par : γ → γ) : Prop where
  /-- The new source realization refines the original source realization. -/
  refines_src : T.src.Refines P.src par
  /-- The new target realization refines the original target realization along the same map. -/
  refines_tgt : T.tgt.Refines P.tgt par
  /-- The evolving source skeleton contains the original source skeleton. -/
  sourceSkeletonSet_subset : P.src.skeletonSet ⊆ T.src.skeletonSet
  /-- On the original source skeleton, the evolving skeleton map is still the original map. -/
  homeo_eqOn : Set.EqOn T.homeo.toFun P.homeo.toFun P.src.skeletonSet
  /-- The new target skeleton occupies exactly the current target subgraph. -/
  skeletonSet_eq : T.tgt.skeletonSet = pointSet B Hdraw
  /-- Every current target-graph vertex is a 0-cell of the new pair. -/
  vertexSet_subset : V(B) ⊆ V(T.tgt.graph)

/-- The evolving target skeleton contains the original target skeleton.  This is transported
from the corresponding source inclusion through the two compatible skeleton homeomorphisms. -/
theorem IsTargetPartialTransferOf.targetSkeletonSet_subset
    {T P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {B : Graph Plane γ} {Hdraw : γ → ℝ → Plane} {par : γ → γ}
    (hT : IsTargetPartialTransferOf T P B Hdraw par) :
    P.tgt.skeletonSet ⊆ T.tgt.skeletonSet := by
  intro y hy
  rw [← P.homeo.image_skeletonSet] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hxT : x ∈ T.src.skeletonSet := hT.sourceSkeletonSet_subset hx
  have himage : T.homeo.toFun x ∈ T.tgt.skeletonSet := by
    rw [← T.homeo.image_skeletonSet]
    exact Set.mem_image_of_mem T.homeo.toFun hxT
  rwa [hT.homeo_eqOn hx] at himage

/-- A current abstract vertex lying over the original target skeleton has the original source
preimage.  This is the pointwise compatibility needed to recognize prescribed source anchors
after any number of reverse-ear insertions. -/
theorem IsTargetPartialTransferOf.source_pos_eq_invFun_target_pos
    {T P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {B : Graph Plane γ} {Hdraw : γ → ℝ → Plane} {par : γ → γ}
    (hT : IsTargetPartialTransferOf T P B Hdraw par) {v : γ}
    (hv : v ∈ V(T.str.skel)) (hvP : T.tgt.pos v ∈ P.tgt.skeletonSet) :
    T.src.pos v = P.homeo.invFun (T.tgt.pos v) := by
  have hinvP : P.homeo.invFun (T.tgt.pos v) ∈ P.src.skeletonSet := by
    rw [← P.homeo.symm.image_skeletonSet]
    exact ⟨T.tgt.pos v, hvP, rfl⟩
  apply T.homeo.injOn
  · exact T.src.pos_mem_skeletonSet hv
  · exact hT.sourceSkeletonSet_subset hinvP
  · rw [T.homeo.pos_apply hv, hT.homeo_eqOn hinvP,
      P.homeo.rightInvOn hvP]

/-- The final conclusion of direction (b): a target extension reproduced by an admissible
matched pair on both sides. -/
structure IsTargetTransferOf
    (T P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane) (par : γ → γ) : Prop
    extends IsTargetPartialTransferOf T P H Hdraw par where
  /-- The transferred source realization is admissible. -/
  src_isAdmissible : T.src.IsAdmissible srcOuter srcDom
  /-- The transferred target realization is admissible. -/
  tgt_isAdmissible : T.tgt.IsAdmissible tgtOuter tgtDom

/-- Step 1 of direction (b), as the interface consumed by its relative-ear induction. -/
def TargetCommonSubdivision
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane) : Prop :=
  ∃ (K : Graph Plane γ) (T₀ : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
      (par₀ : γ → γ),
    K.IsTwoConnected ∧ K ≤ H ∧ IsTargetPartialTransferOf T₀ P K Hdraw par₀

/-- One target ear insertion, expressed as the step consumed by relative-ear induction. -/
def TargetEarStep
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane) : Prop :=
  ∀ (B : Graph Plane γ) (a b : Plane) (D : List γ), B.IsTwoConnected → B ≤ H →
    H.IsPath a D b → a ≠ b → a ∈ V(B) → b ∈ V(B) →
    (∀ y ∈ H.walkVertices a D, y ≠ a → y ≠ b → y ∉ V(B)) →
    ∀ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsTargetPartialTransferOf T P B Hdraw par →
      ∃ (T' : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par' : γ → γ),
        IsTargetPartialTransferOf T' P (B.union (H.pathGraphOf a D)) Hdraw par'

/-- Complete constructor data for adjoining one target ear to a partial reverse transfer. -/
structure TargetEarStepData (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (B H : Graph Plane γ) (Hdraw : γ → ℝ → Plane) (a : Plane) (D : List γ) where
  /-- The common abstract face split. -/
  splitData : T.str.SplitData
  /-- The two realizations of its new ear. -/
  srcPos : γ → Plane
  srcDraw : γ → ℝ → Plane
  tgtPos : γ → Plane
  tgtDraw : γ → ℝ → Plane
  /-- Each realized ear is a crosscut of the corresponding old face. -/
  srcCrosscut : splitData.EarCrosscut T.src srcPos srcDraw
  tgtCrosscut : splitData.EarCrosscut T.tgt tgtPos tgtDraw
  /-- The source-to-target matching consumed by `GeneratedPair.split`. -/
  earHomeo : splitData.EarHomeo srcPos srcDraw tgtPos tgtDraw
  /-- Both realized ears have polygonal edges. -/
  srcEdgePolygonal : ∀ ⦃e⦄, e ∈ E(splitData.ear) →
    IsPolygonal (Graph.edgeArc srcDraw e)
  tgtEdgePolygonal : ∀ ⦃e⦄, e ∈ E(splitData.ear) →
    IsPolygonal (Graph.edgeArc tgtDraw e)
  /-- The target ear realizes exactly the ambient target path. -/
  tgtEarSet_eq : splitData.earSet tgtPos tgtDraw = Graph.edgesCover Hdraw D
  /-- All vertices of the enlarged target graph occur in the split realization. -/
  vertexSet_subset :
    V(B.union (H.pathGraphOf a D)) ⊆
      V((splitData.realize T.tgt tgtPos tgtDraw tgtCrosscut).graph)

namespace TargetEarStepData

variable {T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
  {B H : Graph Plane γ} {Hdraw : γ → ℝ → Plane} {a : Plane} {D : List γ}

/-- Assemble the generated pair exposed by one reverse-ear construction. -/
noncomputable def pair (w : TargetEarStepData T B H Hdraw a D) :
    GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom :=
  T.split T.str_combInvariants w.splitData w.srcPos w.srcDraw w.tgtPos w.tgtDraw
    w.srcCrosscut w.tgtCrosscut w.earHomeo w.srcEdgePolygonal w.tgtEdgePolygonal

@[simp] theorem pair_src (w : TargetEarStepData T B H Hdraw a D) :
    w.pair.src =
      w.splitData.realize T.src w.srcPos w.srcDraw w.srcCrosscut := rfl

@[simp] theorem pair_tgt (w : TargetEarStepData T B H Hdraw a D) :
    w.pair.tgt =
      w.splitData.realize T.tgt w.tgtPos w.tgtDraw w.tgtCrosscut := rfl

/-- The assembled pair realizes the enlarged target subgraph and refines the original pair. -/
theorem isTargetPartialTransferOf_pair
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom} {b : Plane}
    {par : γ → γ} (w : TargetEarStepData T B H Hdraw a D)
    (hdraw : H.IsDrawing Hdraw) (hpath : H.IsPath a D b) (hab : a ≠ b)
    (hT : IsTargetPartialTransferOf T P B Hdraw par) :
    IsTargetPartialTransferOf w.pair P (B.union (H.pathGraphOf a D)) Hdraw
      (par ∘ w.splitData.parent) where
  refines_src :=
    ((w.splitData.isCellDecomposition_and_isFaceJordan_realize w.srcCrosscut
      T.str_combInvariants T.src_isCellDecomposition T.src_isFaceJordan).2.2).trans
      hT.refines_src
  refines_tgt :=
    ((w.splitData.isCellDecomposition_and_isFaceJordan_realize w.tgtCrosscut
      T.str_combInvariants T.tgt_isCellDecomposition T.tgt_isFaceJordan).2.2).trans
      hT.refines_tgt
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
    change (w.splitData.realize T.tgt w.tgtPos w.tgtDraw w.tgtCrosscut).skeletonSet = _
    rw [w.splitData.skeletonSet_realize, hT.skeletonSet_eq, w.tgtEarSet_eq,
      Graph.pointSet_union, hdraw.pointSet_pathGraphOf hpath.isWalk (hpath.ne_nil hab)]
  vertexSet_subset := by
    change V(B.union (H.pathGraphOf a D)) ⊆
      V((w.splitData.realize T.tgt w.tgtPos w.tgtDraw w.tgtCrosscut).graph)
    exact w.vertexSet_subset

end TargetEarStepData

/-- The nontrivial reverse-ear constructor, before the already-present-edge branch is folded
back in. -/
def TargetEarStepConstruction
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane)
    (_hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw) : Prop :=
  ∀ (B : Graph Plane γ) (a b : Plane) (D : List γ), B.IsTwoConnected → B ≤ H →
    H.IsPath a D b → a ≠ b → a ∈ V(B) → b ∈ V(B) →
    (∀ y ∈ H.walkVertices a D, y ≠ a → y ≠ b → y ∉ V(B)) →
    (∀ g ∈ D, g ∉ E(B)) →
    ∀ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsTargetPartialTransferOf T P B Hdraw par →
      Nonempty (TargetEarStepData T B H Hdraw a D)

/-- Fold the explicit nontrivial reverse-ear constructor into the total `TargetEarStep`
interface. -/
theorem targetEarStep_of_data
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hbuild : TargetEarStepConstruction P H Hdraw hH) :
    TargetEarStep P H Hdraw := by
  intro B a b D hB hBH hpath hab haB hbB hint T par hT
  rcases Graph.ear_edges_notMem_or_union_eq hBH hpath hab haB hbB hint with hnew | hsame
  · obtain ⟨w⟩ := hbuild B a b D hB hBH hpath hab haB hbB hint hnew T par hT
    exact ⟨w.pair, par ∘ w.splitData.parent,
      w.isTargetPartialTransferOf_pair hH.isDrawing hpath hab hT⟩
  · refine ⟨T, par, ?_⟩
    rw [hsame]
    exact hT

/-! ### Locating and realizing the target half of a reverse ear -/

/-- A nontrivial target ear lies in one current target face and determines its two abstract
endpoint vertices. -/
theorem exists_target_face_of_ear
    {P T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {B H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    {a b : Plane} {D : List γ} {par : γ → γ}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hBH : B ≤ H) (hpath : H.IsPath a D b) (hab : a ≠ b)
    (haB : a ∈ V(B)) (hbB : b ∈ V(B))
    (hint : ∀ y ∈ H.walkVertices a D, y ≠ a → y ≠ b → y ∉ V(B))
    (hnew : ∀ g ∈ D, g ∉ E(B))
    (hT : IsTargetPartialTransferOf T P B Hdraw par) :
    ∃ u v F, u ∈ V(T.str.skel) ∧ v ∈ V(T.str.skel) ∧ u ≠ v ∧
      T.tgt.pos u = a ∧ T.tgt.pos v = b ∧ F ∈ T.str.faces ∧
      Graph.edgesCover Hdraw D \ {a, b} ⊆ T.tgt.cell F ∧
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
  have hND : N ⊆ tgtDom := by
    intro x hx
    exact hH.pointSet_subset
      (Graph.edgesCover_subset_pointSet (fun g hg => hpath.edge_mem hg) hx.1)
  have hNdisj : Disjoint N T.tgt.skeletonSet := by
    rw [hT.skeletonSet_eq]
    refine Set.disjoint_left.2 fun x hx hxB ↦ hx.2 ?_
    exact hH.isDrawing.edgesCover_inter_pointSet hBH hpath hint hnew ⟨hx.1, hxB⟩
  obtain ⟨F, hF, hNF, huF, hvF, -⟩ :=
    T.tgt_isCellDecomposition.exists_face_of_ear
      (T.tgt_isCellDecomposition.cellsAbsorb T.tgt_isFaceJordan)
      hNconn hNne hND hNdisj hu hv
      (hua ▸ harc.left_mem_closure_diff) (hvb ▸ harc.right_mem_closure_diff)
  exact ⟨u, v, F, hu, hv, huv, hua, hvb, hF, hNF, huF, hvF⟩

/-- No edge of a genuine target ear is contained in the outer curve.  Such an edge would lie
simultaneously in the old target skeleton and in the open current face. -/
theorem target_ear_edge_not_outer
    {P T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    {a b : Plane} {D : List γ} {F : γ}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hpath : H.IsPath a D b) (hF : F ∈ T.str.faces)
    (hinside : Graph.edgesCover Hdraw D \ {a, b} ⊆ T.tgt.cell F) :
    ∀ e ∈ D, ¬ Graph.edgeArc Hdraw e ⊆ tgtOuter := by
  intro e he houter
  have houterSkel : tgtOuter ⊆ T.tgt.skeletonSet := by
    intro z hz
    apply T.tgt.outerSet_subset_skeletonSet
    rw [T.tgt_isWeaklyAdmissible.outerSet_eq]
    exact hz
  have harcPair : edgeArc Hdraw e ⊆ ({a, b} : Set Plane) := by
    intro z hz
    by_contra hzpair
    have hzCell : z ∈ T.tgt.cell F :=
      hinside ⟨Graph.mem_edgesCover he hz, hzpair⟩
    have hzSkel : z ∈ T.tgt.skeletonSet := houterSkel (houter hz)
    exact Set.disjoint_left.1
      (T.tgt.disjoint_cell_skeletonSet T.tgt_isCellDecomposition hF) hzCell hzSkel
  obtain ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet (hpath.edge_mem he)
  have harc := hH.isDrawing.edge_isArcBetween hxy
  have hxyne := hH.isDrawing.ne_of_isLink hxy
  rcases harcPair harc.left_mem with rfl | rfl <;>
    rcases harcPair harc.right_mem with rfl | rfl
  · exact hxyne rfl
  · exact harc.not_subset_pair harcPair
  · exact harc.not_subset_pair (by simpa [Set.pair_comm] using harcPair)
  · exact hxyne rfl

/-- Every edge of a genuine target ear is polygonal. -/
theorem target_ear_edge_polygonal
    {P T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    {a b : Plane} {D : List γ} {F : γ}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hpath : H.IsPath a D b) (hF : F ∈ T.str.faces)
    (hinside : Graph.edgesCover Hdraw D \ {a, b} ⊆ T.tgt.cell F) :
    ∀ e ∈ D, IsPolygonal (Graph.edgeArc Hdraw e) := by
  intro e he
  rcases hH.edge_dichotomy (hpath.edge_mem he) with houter | hpoly
  · exact absurd houter (target_ear_edge_not_outer hH hpath hF hinside e he)
  · exact hpoly.1

/-- Every boundary endpoint of a nonouter ambient target edge comes from a strongly accessible
source anchor.  The stage construction will discharge this from the fresh-point list of its
anchored square mesh. -/
def TargetBoundaryAnchored {β : Type*}
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane β) (Hdraw : β → ℝ → Plane) : Prop :=
  ∀ {f : β} {y : Plane}, f ∈ E(H) → H.Inc f y → y ∈ tgtOuter →
    ¬ edgeArc Hdraw f ⊆ tgtOuter →
    StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun y)

/-- The relative anchoring condition used by reverse ear insertion.  Only genuinely new
ambient edges need to end at prescribed strongly accessible anchors; edges already covering
the original target skeleton are irrelevant to the next ear. -/
def NewTargetBoundaryAnchored {β : Type*}
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (base : Set Plane)
    (H : Graph Plane β) (Hdraw : β → ℝ → Plane) : Prop :=
  ∀ {B : Graph Plane β}, B ≤ H → base ⊆ pointSet B Hdraw →
    ∀ {f : β} {y : Plane}, f ∈ E(H) → f ∉ E(B) → H.Inc f y → y ∈ tgtOuter →
      ¬ edgeArc Hdraw f ⊆ tgtOuter →
      StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun y)

/-- Anchoring every nonouter boundary edge implies the relative new-edge condition. -/
theorem TargetBoundaryAnchored.new
    {β : Type*} {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane β} {Hdraw : β → ℝ → Plane}
    (h : TargetBoundaryAnchored P H Hdraw) (base : Set Plane) :
    NewTargetBoundaryAnchored P base H Hdraw := by
  intro B hBH _ f y hf _ hinc hy hnot
  exact h hf hinc hy hnot

/-- At a point of the distinguished boundary, there is at most one incident ambient edge not
contained in that boundary.  The ambient edge-name type is deliberately independent of the
cell-name type. -/
def NonouterIncidenceUniqueAtBoundary {β : Type*}
    (H : Graph Plane β) (Hdraw : β → ℝ → Plane) (outer : Set Plane) : Prop :=
  ∀ {z : Plane} {e f : β}, z ∈ outer → e ∈ E(H) → f ∈ E(H) →
    H.Inc e z → H.Inc f z →
    ¬ edgeArc Hdraw e ⊆ outer → ¬ edgeArc Hdraw f ⊆ outer → e = f

/-- The relative boundary-incidence condition actually used by reverse ear insertion.  A new
nonouter ambient edge cannot meet, at the distinguished boundary, a nonouter edge already in
the current trace.  Unlike `NonouterIncidenceUniqueAtBoundary`, this permits several old
nonouter edges at an old boundary vertex, which is essential for target-mesh overlays. -/
def NoNewNonouterIncidenceAtBoundary {β : Type*}
    (base : Set Plane) (H : Graph Plane β) (Hdraw : β → ℝ → Plane)
    (outer : Set Plane) : Prop :=
  ∀ {B : Graph Plane β}, B ≤ H → base ⊆ pointSet B Hdraw →
    ∀ {z : Plane} {e f : β}, z ∈ outer → e ∈ E(H) → f ∈ E(B) →
      H.Inc e z → B.Inc f z →
      ¬ edgeArc Hdraw e ⊆ outer → ¬ edgeArc Hdraw f ⊆ outer →
      e ∉ E(B) → False

/-- Global uniqueness implies the weaker relative no-new-incidence condition. -/
theorem NonouterIncidenceUniqueAtBoundary.noNew
    {β : Type*} {H : Graph Plane β} {Hdraw : β → ℝ → Plane} {outer : Set Plane}
    (h : NonouterIncidenceUniqueAtBoundary H Hdraw outer) (base : Set Plane) :
    NoNewNonouterIncidenceAtBoundary base H Hdraw outer := by
  intro B hBH _ z e f hz he hf heinc hfinc henot hfnot heNew
  have hfH : f ∈ E(H) := hBH.edgeSet_mono hf
  have hfincH : H.Inc f z := (hBH.inc_congr hf).1 hfinc
  have hef : e = f := h hz he hfH heinc hfincH henot hfnot
  exact heNew (hef ▸ hf)

/-- An edge of a plane graph whose whole carrier is already covered by a subgraph is itself an
edge of that subgraph.  An interior point of the arc cannot be a subgraph vertex, nor lie on a
different subgraph edge, by the drawing intersection axioms. -/
theorem edge_mem_of_edgeArc_subset_pointSet
    {β : Type*} {G B : Graph Plane β} {drawing : β → ℝ → Plane}
    (hdraw : G.IsDrawing drawing) (hBG : B ≤ G) {e : β} (he : e ∈ E(G))
    (hsub : edgeArc drawing e ⊆ pointSet B drawing) : e ∈ E(B) := by
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
  have harc := hdraw.edge_isArcBetween hxy
  obtain ⟨p, hpArc, hpEnds⟩ := not_subset.1 harc.not_subset_pair
  rcases hsub hpArc with hpV | hpE
  · rcases hdraw.vertex_mem_edgeArc hxy (hBG.vertexSet_mono hpV) hpArc with rfl | rfl
    · exact absurd (Or.inl rfl) hpEnds
    · exact absurd (Or.inr rfl) hpEnds
  · obtain ⟨f, hfB, hpf⟩ := Set.mem_iUnion₂.1 hpE
    by_cases hef : e = f
    · exact hef ▸ hfB
    · obtain ⟨hpV, -, -⟩ :=
        hdraw.edge_inter he (hBG.edgeSet_mono hfB) hef hpArc hpf
      rcases hdraw.vertex_mem_edgeArc hxy hpV hpArc with rfl | rfl
      · exact absurd (Or.inl rfl) hpEnds
      · exact absurd (Or.inr rfl) hpEnds

/-- In a plane drawing, an edge carrier cannot be contained in the carrier of a distinct
edge. -/
theorem eq_of_edgeArc_subset
    {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane}
    (hdraw : G.IsDrawing drawing) {e f : β} (he : e ∈ E(G)) (hf : f ∈ E(G))
    (hsub : edgeArc drawing e ⊆ edgeArc drawing f) : e = f := by
  by_contra hef
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
  have harc := hdraw.edge_isArcBetween hxy
  obtain ⟨p, hpArc, hpEnds⟩ := not_subset.1 harc.not_subset_pair
  obtain ⟨hpV, -, -⟩ := hdraw.edge_inter he hf hef hpArc (hsub hpArc)
  rcases hdraw.vertex_mem_edgeArc hxy hpV hpArc with rfl | rfl
  · exact hpEnds (Or.inl rfl)
  · exact hpEnds (Or.inr rfl)

/-- Boundary anchoring is geometric, hence survives an injective change of the ambient edge
names. -/
theorem TargetBoundaryAnchored.relabelEdges {β δ : Type*} [Nonempty β]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane β} {Hdraw : β → ℝ → Plane} {f : β → δ}
    (h : TargetBoundaryAnchored P H Hdraw) (hf : InjOn f E(H)) :
    TargetBoundaryAnchored P (H.relabelEdges f hf) (H.relabelDrawing f Hdraw) := by
  intro d y hd hinc hy hnot
  obtain ⟨e, he, rfl⟩ := hd
  obtain ⟨g, hg, hge, hginc⟩ :=
    (Graph.relabelEdges_inc H f hf (f e) y).1 hinc
  have hgeq : g = e := hf hg he hge
  subst g
  apply h he hginc hy
  intro hsub
  apply hnot
  rwa [Graph.edgeArc_relabelDrawing hf he]

/-- Uniqueness of the nonouter boundary edge is likewise invariant under injective edge
relabelling. -/
theorem NonouterIncidenceUniqueAtBoundary.relabelEdges {β δ : Type*} [Nonempty β]
    {H : Graph Plane β} {Hdraw : β → ℝ → Plane} {outer : Set Plane}
    {f : β → δ} (h : NonouterIncidenceUniqueAtBoundary H Hdraw outer)
    (hf : InjOn f E(H)) :
    NonouterIncidenceUniqueAtBoundary
      (H.relabelEdges f hf) (H.relabelDrawing f Hdraw) outer := by
  intro z d k hz hd hk hdinc hkinc hdnot hknot
  obtain ⟨e, he, rfl⟩ := hd
  obtain ⟨g, hg, rfl⟩ := hk
  obtain ⟨e', he', he'f, he'inc⟩ :=
    (Graph.relabelEdges_inc H f hf (f e) z).1 hdinc
  obtain ⟨g', hg', hg'f, hg'inc⟩ :=
    (Graph.relabelEdges_inc H f hf (f g) z).1 hkinc
  have he'e : e' = e := hf he' he he'f
  have hg'g : g' = g := hf hg' hg hg'f
  subst e'
  subst g'
  apply congrArg f
  apply h hz he hg he'inc hg'inc
  · intro hsub
    apply hdnot
    rwa [Graph.edgeArc_relabelDrawing hf he]
  · intro hsub
    apply hknot
    rwa [Graph.edgeArc_relabelDrawing hf hg]

/-- The one-sided constructor data obtained by realizing the ambient target path. -/
structure TargetSideEarStepData (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (B H : Graph Plane γ) (Hdraw : γ → ℝ → Plane) (a b : Plane) (D : List γ) where
  splitData : T.str.SplitData
  tgtPos : γ → Plane
  tgtDraw : γ → ℝ → Plane
  tgtCrosscut : splitData.EarCrosscut T.tgt tgtPos tgtDraw
  tgtEdgePolygonal : ∀ ⦃e⦄, e ∈ E(splitData.ear) →
    IsPolygonal (Graph.edgeArc tgtDraw e)
  /-- The two old abstract endpoints retain the orientation of the ambient target path. -/
  target_pos_source : T.tgt.pos splitData.source = a
  target_pos_target : T.tgt.pos splitData.target = b
  tgtEarSet_eq : splitData.earSet tgtPos tgtDraw = Graph.edgesCover Hdraw D
  vertexSet_subset :
    V(B.union (H.pathGraphOf a D)) ⊆
      V((splitData.realize T.tgt tgtPos tgtDraw tgtCrosscut).graph)

/-- Injectively rename a nontrivial ambient target ear with fresh abstract cells and realize it
as a crosscut of the target face that contains its open arc. -/
theorem exists_targetSideEarStepData [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane)
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw) :
    ∀ (B : Graph Plane γ) (a b : Plane) (D : List γ), B.IsTwoConnected → B ≤ H →
      H.IsPath a D b → a ≠ b → a ∈ V(B) → b ∈ V(B) →
      (∀ y ∈ H.walkVertices a D, y ≠ a → y ≠ b → y ∉ V(B)) →
      (∀ g ∈ D, g ∉ E(B)) →
      ∀ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
        IsTargetPartialTransferOf T P B Hdraw par →
        Nonempty (TargetSideEarStepData T B H Hdraw a b D) := by
  classical
  intro B a b D hB hBH hpath hab haB hbB hint hnew T par hT
  obtain ⟨u, v, F, hu, hv, huv, hua, hvb, hF, hinside, huF, hvF⟩ :=
    exists_target_face_of_ear hH hBH hpath hab haB hbB hint hnew hT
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
    exists_injective_pinned_avoiding T.str.finite_cells huCell hvCell huv hQfinV hab
  let newVertices : Set γ := vname '' (V(Q) \ {a, b})
  have hnewVertices_fin : newVertices.Finite := hQfinV.sdiff.image vname
  have hnewVertices_avoid : Disjoint newVertices T.str.cells := by
    rw [Set.disjoint_left]
    rintro z ⟨x, ⟨hxQ, hxab⟩, rfl⟩ hzCell
    exact vname_fresh x hxQ (fun h => hxab (Or.inl h)) (fun h => hxab (Or.inr h)) hzCell
  let edgeUsed : Set γ := T.str.cells ∪ newVertices
  have hedgeUsed_fin : edgeUsed.Finite := T.str.finite_cells.union hnewVertices_fin
  let : Finite E(Q) := Set.finite_coe_iff.mpr hQfinE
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
      exact vname_fresh x hxQ hxa hxb (T.str.mem_cells_of_mem_vertexSet hzOld)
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
  let tgtPos : γ → Plane := Function.invFunOn vname V(Q)
  let tgtDraw : γ → ℝ → Plane := Graph.relabelDrawing Q ename Hdraw
  have hQdraw : Graph.IsDrawing Q Hdraw := hH.isDrawing.mono hQle
  have hrelDraw : Graph.IsDrawing relabelled tgtDraw := hQdraw.relabelEdges ename_inj
  have hearGraph : d.earGraph tgtPos = relabelled := by
    change (relabelled.map vname).map tgtPos = relabelled
    simpa [tgtPos, relabelled] using
      (Graph.map_map_invFunOn (G := relabelled) (f := vname)
        (by simpa [relabelled] using vname_inj))
  have htgtSet : d.earSet tgtPos tgtDraw = Graph.edgesCover Hdraw D := by
    rw [CellStructure.SplitData.earSet, hearGraph, Graph.pointSet_relabelEdges ename_inj]
    simpa [Q] using hH.isDrawing.pointSet_pathGraphOf hpath.isWalk (hpath.ne_nil hab)
  have htgtEdgeOrig := target_ear_edge_polygonal hH hpath hF hinside
  have htgtEdgePoly : ∀ ⦃e⦄, e ∈ E(d.ear) →
      IsPolygonal (Graph.edgeArc tgtDraw e) := by
    intro e he
    change e ∈ E(ear) at he
    rw [hEear] at he
    obtain ⟨f, hfQ, rfl⟩ := he
    rw [Graph.edgeArc_relabelDrawing ename_inj hfQ]
    apply htgtEdgeOrig f
    rwa [Graph.pathGraphOf_edgeSet hpath.isWalk] at hfQ
  have htgtPoly : IsPolygonal (d.earSet tgtPos tgtDraw) := by
    rw [htgtSet]
    exact hQdraw.isPolygonal_edgesCover
      (fun f hfQ => htgtEdgeOrig f (by
        rwa [Graph.pathGraphOf_edgeSet hpath.isWalk] at hfQ))
      hpath.pathGraphOf.isWalk (hpath.ne_nil hab)
  have htgt : d.EarCrosscut T.tgt tgtPos tgtDraw := {
    pos_source := by
      change tgtPos u = T.tgt.pos u
      rw [hua]
      change Function.invFunOn vname V(Q) u = a
      rw [← vname_a, vname_inj.leftInvOn_invFunOn haQ]
    pos_target := by
      change tgtPos v = T.tgt.pos v
      rw [hvb]
      change Function.invFunOn vname V(Q) v = b
      rw [← vname_b, vname_inj.leftInvOn_invFunOn hbQ]
    injOn := by
      change InjOn (Function.invFunOn vname V(Q)) V(ear)
      rw [hVear]
      exact Function.invFunOn_injOn_image vname V(Q)
    isDrawing := by rw [hearGraph]; exact hrelDraw
    subset_face := by
      rw [htgtSet]
      simpa [d, hua, hvb] using hinside
    disjoint_skeleton := T.tgt.disjoint_cell_skeletonSet T.tgt_isCellDecomposition hF
    polygonal := htgtPoly
  }
  refine ⟨{
    splitData := d
    tgtPos := tgtPos
    tgtDraw := tgtDraw
    tgtCrosscut := htgt
    tgtEdgePolygonal := htgtEdgePoly
    target_pos_source := hua
    target_pos_target := hvb
    tgtEarSet_eq := htgtSet
    vertexSet_subset := ?_
  }⟩
  change V(B.union (H.pathGraphOf a D)) ⊆
    V((T.str.splitFace d).skel.map (d.splitPos T.tgt tgtPos))
  rw [htgt.splitGraph_eq]
  intro x hx
  rcases hx with hxB | hxQ
  · exact Or.inl (hT.vertexSet_subset hxB)
  · apply Or.inr
    rw [hearGraph, Graph.vertexSet_relabelEdges]
    exact hxQ

/-- The skeleton homeomorphism sends an abstract vertex on the source outer curve to the
corresponding abstract vertex on the target outer curve. -/
theorem GeneratedPair.target_pos_mem_outer_of_source_pos_mem_outer
    (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) {v : γ}
    (hv : v ∈ V(T.str.skel)) (hx : T.src.pos v ∈ srcOuter) :
    T.tgt.pos v ∈ tgtOuter := by
  have hxOuter : T.src.pos v ∈ T.src.outerSet :=
    T.src_isWeaklyAdmissible.outerSet_eq.symm ▸ hx
  have himage : T.homeo.toFun (T.src.pos v) ∈ T.tgt.outerSet := by
    rw [← T.homeo.image_outerSet]
    exact Set.mem_image_of_mem T.homeo.toFun hxOuter
  rw [T.homeo.pos_apply hv] at himage
  rwa [T.tgt_isWeaklyAdmissible.outerSet_eq] at himage

/-- The relative anchored-boundary condition supplies the strong-accessibility half of
readiness at both outer endpoints of a nontrivial target ear.  Compatibility of the evolving
skeleton map with the original one identifies those endpoints with the original inverse
images. -/
theorem targetEarEndpointStronglyAccessible_of_newBoundaryAnchored
    {P T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {B H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    {a b : Plane} {D : List γ} {par : γ → γ}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hanchor : NewTargetBoundaryAnchored P P.tgt.skeletonSet H Hdraw)
    (hBH : B ≤ H) (hnew : ∀ g ∈ D, g ∉ E(B))
    (hpath : H.IsPath a D b) (hab : a ≠ b)
    (hT : IsTargetPartialTransferOf T P B Hdraw par)
    (w : TargetSideEarStepData T B H Hdraw a b D) :
    (T.src.pos w.splitData.source ∈ srcOuter →
      StronglyAccessible (srcDom \ srcOuter) (T.src.pos w.splitData.source)) ∧
    (T.src.pos w.splitData.target ∈ srcOuter →
      StronglyAccessible (srcDom \ srcOuter) (T.src.pos w.splitData.target)) := by
  let d := w.splitData
  have hinside : Graph.edgesCover Hdraw D \ {a, b} ⊆ T.tgt.cell d.face := by
    intro x hx
    apply w.tgtCrosscut.subset_face
    refine ⟨?_, ?_⟩
    · rw [w.tgtEarSet_eq]
      exact hx.1
    · simpa only [w.target_pos_source, w.target_pos_target] using hx.2
  have hnotOuter := target_ear_edge_not_outer hH hpath d.face_mem hinside
  obtain ⟨eₛ, heₛ, hincₛ⟩ :=
    hpath.isWalk.exists_inc_source (hpath.ne_nil hab)
  obtain ⟨eₜ, heₜ, hincₜ⟩ :=
    hpath.reverse.isWalk.exists_inc_source (hpath.reverse.ne_nil (Ne.symm hab))
  have heₜD : eₜ ∈ D := by simpa using heₜ
  have target_mem_original : ∀ {v : γ}, T.tgt.pos v ∈ tgtOuter →
      T.tgt.pos v ∈ P.tgt.skeletonSet := by
    intro v hv
    apply P.tgt.outerSet_subset_skeletonSet
    exact (Set.ext_iff.mp P.tgt_isWeaklyAdmissible.outerSet_eq (T.tgt.pos v)).mpr hv
  constructor
  · intro hx
    have hy := T.target_pos_mem_outer_of_source_pos_mem_outer d.source_mem_skel hx
    have haOuter : a ∈ tgtOuter := by rwa [← w.target_pos_source]
    rw [hT.source_pos_eq_invFun_target_pos d.source_mem_skel
      (target_mem_original hy), w.target_pos_source]
    exact hanchor hBH (by rw [← hT.skeletonSet_eq]; exact hT.targetSkeletonSet_subset)
      (hpath.edge_mem heₛ) (hnew eₛ heₛ) hincₛ haOuter (hnotOuter eₛ heₛ)
  · intro hx
    have hy := T.target_pos_mem_outer_of_source_pos_mem_outer d.target_mem_skel hx
    have hbOuter : b ∈ tgtOuter := by rwa [← w.target_pos_target]
    rw [hT.source_pos_eq_invFun_target_pos d.target_mem_skel
      (target_mem_original hy), w.target_pos_target]
    exact hanchor hBH (by rw [← hT.skeletonSet_eq]; exact hT.targetSkeletonSet_subset)
      (hpath.edge_mem heₜD) (hnew eₜ heₜD) hincₜ hbOuter (hnotOuter eₜ heₜD)

/-! ### The exact geometric obligation on the source side -/

/-- An abstract skeleton vertex is outer-only when every current edge incident with it belongs
to the distinguished outer graph. -/
def CellStructure.OuterOnlyAt (S : CellStructure γ) (v : γ) : Prop :=
  ∀ {e : γ}, S.skel.Inc e v → e ∈ E(S.outerGraph)

/-- At most two distinct outer edges are incident with the vertex.  This is the exact local
consequence of "the distinguished outer graph is a cycle" used by reverse transfer. -/
def CellStructure.OuterIncidenceAtMostTwo (S : CellStructure γ) (v : γ) : Prop :=
  ∀ ⦃e f g : γ⦄, S.outerGraph.Inc e v → S.outerGraph.Inc f v →
    S.outerGraph.Inc g v → e = f ∨ e = g ∨ f = g

/-- The distinguished outer graph is locally at most two-branched at every vertex. -/
def CellStructure.OuterIncidenceAtMostTwoEverywhere (S : CellStructure γ) : Prop :=
  ∀ v, S.OuterIncidenceAtMostTwo v

/-- The edge set of the distinguished outer graph is exactly one simple cycle.  Isolated
vertices are intentionally irrelevant: reverse transfer only reads edge incidence. -/
def CellStructure.OuterEdgesFormCycle (S : CellStructure γ) : Prop :=
  ∃ e u v D, S.outerGraph.IsCycleThrough e u v D ∧
    E(S.outerGraph) = {f | f ∈ e :: D}

/-- A graph whose outer edges form one simple cycle is locally at most two-branched.  Rotate
the cycle to one incident edge; every other edge at that endpoint lies on the complementary
simple path, which has only one incident edge at either end. -/
theorem CellStructure.OuterEdgesFormCycle.outerIncidenceAtMostTwoEverywhere
    {S : CellStructure γ} (h : S.OuterEdgesFormCycle) :
    S.OuterIncidenceAtMostTwoEverywhere := by
  obtain ⟨e, u, v, D, hc, hE⟩ := h
  intro z f g k hf hg hk
  have hfC : f ∈ e :: D := by
    change f ∈ ({f | f ∈ e :: D} : Set γ)
    rw [← hE]
    exact hf.edge_mem
  have hgC : g ∈ e :: D := by
    change g ∈ ({f | f ∈ e :: D} : Set γ)
    rw [← hE]
    exact hg.edge_mem
  have hkC : k ∈ e :: D := by
    change k ∈ ({f | f ∈ e :: D} : Set γ)
    rw [← hE]
    exact hk.edge_mem
  obtain ⟨a, b, W, hrot, hperm⟩ := hc.rotate hfC
  have hg' : g = f ∨ g ∈ W := List.mem_cons.1 (hperm.mem_iff.2 hgC)
  have hk' : k = f ∨ k ∈ W := List.mem_cons.1 (hperm.mem_iff.2 hkC)
  rcases hf.eq_or_eq_of_isLink hrot.isLink with rfl | rfl
  · rcases hg' with rfl | hgW
    · exact Or.inl rfl
    rcases hk' with rfl | hkW
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr
        (hrot.isPath.inc_source_unique hgW hkW hg hk))
  · rcases hg' with rfl | hgW
    · exact Or.inl rfl
    rcases hk' with rfl | hkW
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (hrot.isPath.reverse.inc_source_unique
        (by simpa using hgW) (by simpa using hkW) hg hk))

namespace CellStructure.SubdivData

/-- Every abstract walk admits the orientation-aware edge substitution prescribed by a
subdivision. -/
theorem exists_substWalk_of_isWalk {S : CellStructure γ} (d : S.SubdivData)
    {u v : γ} {W : List γ} (hW : S.skel.IsWalk u W v) :
  ∃ W', d.SubstWalk u W W' := by
  induction hW with
  | nil _ =>
      refine ⟨[], ?_⟩
      exact CellStructure.SubstWalk.nil (S := S) (edge := d.edge)
        (left := d.left) (right := d.right) (newEdge₁ := d.newEdge₁)
        (newEdge₂ := d.newEdge₂) _
  | @cons u w v f W hl hW ih =>
      obtain ⟨W', hsub⟩ := ih
      by_cases hfe : f = d.edge
      · subst f
        rcases hl.eq_and_eq_or_eq_and_eq d.isLink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨d.newEdge₁ :: d.newEdge₂ :: W', .forward hsub⟩
        · exact ⟨d.newEdge₂ :: d.newEdge₁ :: W', .backward hsub⟩
      · exact ⟨f :: W', .other hl hfe hsub⟩

/-- If the subdivided edge occurs in the input, both replacement edges occur in the output. -/
theorem SubstWalk.newEdges_mem_output_of_mem_input {S : CellStructure γ}
    {d : S.SubdivData} {u : γ} {W W' : List γ}
    (hsub : d.SubstWalk u W W') (he : d.edge ∈ W) :
    d.newEdge₁ ∈ W' ∧ d.newEdge₂ ∈ W' := by
  induction hsub with
  | nil => simp at he
  | forward => simp
  | backward => simp
  | @other u w f W W' hl hne hs ih =>
      have heW : d.edge ∈ W := by
        rcases List.mem_cons.1 he with h | h
        · exact absurd h.symm hne
        · exact h
      exact ⟨List.mem_cons_of_mem _ (ih heW).1, List.mem_cons_of_mem _ (ih heW).2⟩

/-- With the subdivided edge present, the output edge names are exactly the two replacements
and the surviving input names. -/
theorem SubstWalk.mem_output_iff_of_mem_input {S : CellStructure γ}
    {d : S.SubdivData} {u x : γ} {W W' : List γ}
    (hsub : d.SubstWalk u W W') (he : d.edge ∈ W) :
    x ∈ W' ↔ x = d.newEdge₁ ∨ x = d.newEdge₂ ∨ (x ∈ W ∧ x ≠ d.edge) := by
  constructor
  · intro hx
    rcases hsub.mem_input_of_mem_output hx with rfl | rfl | hxW
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨hxW, fun h => hsub.edge_notMem_output (h ▸ hx)⟩)
  · rintro (rfl | rfl | ⟨hxW, hne⟩)
    · exact (hsub.newEdges_mem_output_of_mem_input he).1
    · exact (hsub.newEdges_mem_output_of_mem_input he).2
    · exact hsub.mem_output_of_mem_input_of_ne hxW hne

/-- Edge subdivision preserves the fact that the distinguished outer edges form one simple
cycle.  When the subdivided edge is outer, substitute it in the closed cycle walk and pull the
resulting cycle down from the new skeleton to the new outer graph. -/
theorem outerEdgesFormCycle {S : CellStructure γ} (d : S.SubdivData)
    (hcycle : S.OuterEdgesFormCycle) :
    (S.subdivideEdge d).OuterEdgesFormCycle := by
  by_cases heOuter : d.edge ∈ E(S.outerGraph)
  · obtain ⟨e, u, v, D, hc, hE⟩ := hcycle
    have heList : d.edge ∈ e :: D := by
      change d.edge ∈ ({f | f ∈ e :: D} : Set γ)
      rw [← hE]
      exact heOuter
    have hclosedOuter : S.outerGraph.IsWalk v (e :: D) v :=
      .cons hc.isLink.symm hc.isPath.isWalk
    have hclosed : S.skel.IsWalk v (e :: D) v := hclosedOuter.mono S.outerGraph_le
    obtain ⟨W', hsub⟩ := d.exists_substWalk_of_isWalk hclosed
    obtain ⟨e', u', D', hW', hc'⟩ :=
      SubstWalk.exists_isCycleThrough hsub hclosed (hc.mono S.outerGraph_le)
    have houtput : ∀ f ∈ W', f ∈ E(d.outer) := by
      intro f hf
      rw [d.outer_edgeSet_of_mem heOuter]
      rcases (hsub.mem_output_iff_of_mem_input heList).1 hf with rfl | rfl | ⟨hfC, hfe⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · have hfOld : f ∈ E(S.outerGraph) := by
          rw [hE]
          exact hfC
        have hfDiff : f ∈ E(S.outerGraph) \ {d.edge} := ⟨hfOld, by simpa using hfe⟩
        exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hfDiff)
    have hcOuter : d.outer.IsCycleThrough e' u' v D' := by
      apply hc'.anti d.outer_le_skeleton
      intro f hf
      exact houtput f (hW' ▸ hf)
    refine ⟨e', u', v, D', hcOuter, ?_⟩
    have hEdges : E(d.outer) = {f | f ∈ W'} := by
      ext f
      rw [d.outer_edgeSet_of_mem heOuter]
      change (f = d.newEdge₁ ∨ f = d.newEdge₂ ∨
          (f ∈ E(S.outerGraph) ∧ f ≠ d.edge)) ↔ f ∈ W'
      rw [hsub.mem_output_iff_of_mem_input heList]
      constructor
      · rintro (h | h | ⟨hf, hne⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨by
            change f ∈ ({f | f ∈ e :: D} : Set γ)
            rwa [← hE], hne⟩)
      · rintro (h | h | ⟨hf, hne⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨by
            rw [hE]
            exact hf, hne⟩)
    simpa only [CellStructure.subdivideEdge_outerGraph, hW'] using hEdges
  · unfold CellStructure.OuterEdgesFormCycle
    rw [CellStructure.subdivideEdge_outerGraph, d.outer_eq heOuter]
    exact hcycle

end CellStructure.SubdivData

/-- Splitting a face leaves the distinguished outer graph unchanged. -/
theorem CellStructure.SplitData.outerEdgesFormCycle {S : CellStructure γ}
    (d : S.SplitData) (hcycle : S.OuterEdgesFormCycle) :
    (S.splitFace d).OuterEdgesFormCycle := by
  unfold CellStructure.OuterEdgesFormCycle
  rw [CellStructure.splitFace_outerGraph]
  exact hcycle

/-- Every generated structure keeps one simple cycle as its distinguished outer edge set. -/
theorem GeneratedStructure.outerEdgesFormCycle {S₀ S : CellStructure γ}
    (h : GeneratedStructure S₀ S) (h₀ : S₀.OuterEdgesFormCycle) :
    S.OuterEdgesFormCycle := by
  induction h with
  | base => exact h₀
  | subdivideEdge _ d ih => exact d.outerEdgesFormCycle ih
  | splitFace _ d ih => exact d.outerEdgesFormCycle ih

/-- The local two-branch condition needed by square-mesh reverse transfer is therefore a
generated-structure invariant as soon as the base outer edges form a simple cycle. -/
theorem GeneratedStructure.outerIncidenceAtMostTwoEverywhere
    {S₀ S : CellStructure γ} (h : GeneratedStructure S₀ S)
    (h₀ : S₀.OuterEdgesFormCycle) : S.OuterIncidenceAtMostTwoEverywhere :=
  (h.outerEdgesFormCycle h₀).outerIncidenceAtMostTwoEverywhere

/-- A vertex on a nonloop simple cycle has two distinct incident cycle edges.  The face-cycle
application obtains nonloopness from either geometric realization. -/
theorem CellStructure.FaceCycle.exists_distinct_incident_edges
    {S : CellStructure γ} {F v : γ} (c : S.FaceCycle F)
    (hloopless : ∀ ⦃e x y : γ⦄, S.skel.IsLink e x y → x ≠ y)
    (hv : v ∈ V(S.skel)) (hvF : S.sub v F) :
    ∃ e f, e ≠ f ∧ e ∈ c.edge :: c.walk ∧ f ∈ c.edge :: c.walk ∧
      S.skel.Inc e v ∧ S.skel.Inc f v := by
  have hvW := c.mem_walk_of_vertex_sub hv hvF
  have huv : c.source ≠ c.target := hloopless c.isCycle.isLink
  by_cases hvu : v = c.source
  · subst hvu
    obtain ⟨f, hf, hfinc⟩ :=
      c.isCycle.isPath.isWalk.exists_inc_source (c.isCycle.isPath.ne_nil huv)
    exact ⟨c.edge, f, fun hef => c.isCycle.notMem (hef ▸ hf),
      List.mem_cons_self, List.mem_cons_of_mem _ hf, c.isCycle.isLink.inc_left, hfinc⟩
  by_cases hvq : v = c.target
  · subst hvq
    obtain ⟨f, hf, hfinc⟩ := c.isCycle.isPath.reverse.isWalk.exists_inc_source
      (c.isCycle.isPath.reverse.ne_nil (Ne.symm huv))
    have hfD : f ∈ c.walk := by simpa using hf
    exact ⟨c.edge, f, fun hef => c.isCycle.notMem (hef ▸ hfD),
      List.mem_cons_self, List.mem_cons_of_mem _ hfD, c.isCycle.isLink.inc_right, hfinc⟩
  obtain ⟨W₁, W₂, hwalk, h₁, h₂, -⟩ := c.isCycle.isPath.split hvW
  obtain ⟨e, he, heinc⟩ :=
    h₁.reverse.isWalk.exists_inc_source (h₁.reverse.ne_nil hvu)
  obtain ⟨f, hf, hfinc⟩ := h₂.isWalk.exists_inc_source (h₂.ne_nil hvq)
  have heW₁ : e ∈ W₁ := by simpa using he
  have hef : e ≠ f := by
    intro heq
    have hnodup : (W₁ ++ W₂).Nodup := hwalk ▸ c.isCycle.isPath.nodup
    apply List.disjoint_of_nodup_append hnodup heW₁
    rwa [heq]
  have heD : e ∈ c.walk := hwalk ▸ List.mem_append_left W₂ heW₁
  have hfD : f ∈ c.walk := hwalk ▸ List.mem_append_right W₁ hf
  exact ⟨e, f, hef, List.mem_cons_of_mem _ heD, List.mem_cons_of_mem _ hfD, heinc, hfinc⟩

/-- A nonouter edge of the evolving abstract skeleton incident at a current ambient vertex
produces a nonouter edge of the ambient graph incident at the same geometric point.  No edge
labels need to agree: a sufficiently small vertex square meets only ambient edges incident at
that vertex, while the open cell of the abstract edge accumulates at its endpoint. -/
theorem IsTargetPartialTransferOf.exists_ambient_nonouter_incident
    {P T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {B : Graph Plane γ} {Hdraw : γ → ℝ → Plane} {par : γ → γ}
    [B.Finite]
    (hT : IsTargetPartialTransferOf T P B Hdraw par)
    (hBdraw : B.IsDrawing Hdraw) {v e : γ}
    (hvB : T.tgt.pos v ∈ V(B)) (hvOuter : T.tgt.pos v ∈ tgtOuter)
    (hinc : T.str.skel.Inc e v) (heOuter : e ∉ E(T.str.outerGraph)) :
    ∃ f ∈ E(B), B.Inc f (T.tgt.pos v) ∧
      ¬ edgeArc Hdraw f ⊆ tgtOuter := by
  obtain ⟨w, hl⟩ := hinc
  have harc := T.tgt.isDrawing.edge_isArcBetween (hl.map T.tgt.pos)
  have hclosure : T.tgt.pos v ∈ closure (T.tgt.cell e) := by
    rw [T.tgt.cell_edge hl]
    exact harc.left_mem_closure_diff
  obtain ⟨r, hr, hvert, hedge⟩ := hBdraw.exists_square_at hvB
  obtain ⟨z, hzNear, hzCell⟩ := mem_closure_iff.1 hclosure
    (Plane.openSquare (T.tgt.pos v) r) (Plane.isOpen_openSquare _ _)
    (Plane.mem_openSquare_self hr)
  have hzClosed : z ∈ Plane.closedSquare (T.tgt.pos v) r :=
    Plane.openSquare_subset_closedSquare _ _ hzNear
  have hzOuter : z ∉ tgtOuter :=
    (T.tgt_isWeaklyAdmissible.cell_subset hl.edge_mem heOuter hzCell).2
  have hzSkel : z ∈ T.tgt.skeletonSet :=
    T.tgt.cell_subset_skeletonSet (Or.inr hl.edge_mem) hzCell
  have hzB : z ∈ pointSet B Hdraw := by
    rw [← hT.skeletonSet_eq]
    exact hzSkel
  rcases hzB with hzV | hzE
  · have hzv : z = T.tgt.pos v := by
      by_contra hne
      exact hvert z hzV hne hzClosed
    exact absurd (hzv ▸ hvOuter) hzOuter
  · obtain ⟨f, hf, hzf⟩ := Set.mem_iUnion₂.1 hzE
    have hfinc : B.Inc f (T.tgt.pos v) := by
      by_contra hninc
      exact Set.disjoint_left.1 (hedge f hf hninc) hzClosed hzf
    exact ⟨f, hf, hfinc, fun hsub => hzOuter (hsub hzf)⟩

/-- If no new nonouter ambient edge can coexist at the boundary with a nonouter edge of the
current trace, then both boundary endpoints of the next reverse ear are outer-only in the
current abstract skeleton.  Any current nonouter abstract edge would reflect to just such a
current ambient edge. -/
theorem targetEarEndpointsOuterOnly_of_noNewNonouterIncidence
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hnoNew : NoNewNonouterIncidenceAtBoundary
      P.tgt.skeletonSet H Hdraw tgtOuter)
    {B : Graph Plane γ} {a b : Plane} {D : List γ} {par : γ → γ}
    (hBH : B ≤ H) (hpath : H.IsPath a D b) (hab : a ≠ b)
    (haB : a ∈ V(B)) (hbB : b ∈ V(B))
    (hnew : ∀ g ∈ D, g ∉ E(B))
    {T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    (hT : IsTargetPartialTransferOf T P B Hdraw par)
    (w : TargetSideEarStepData T B H Hdraw a b D) :
    (T.src.pos w.splitData.source ∈ srcOuter →
      T.str.OuterOnlyAt w.splitData.source) ∧
    (T.src.pos w.splitData.target ∈ srcOuter →
      T.str.OuterOnlyAt w.splitData.target) := by
  let : H.Finite := hH.finite
  let : B.Finite := Graph.Finite.of_le hBH
  have hBdraw := hH.isDrawing.mono hBH
  have hinside : Graph.edgesCover Hdraw D \ {a, b} ⊆
      T.tgt.cell w.splitData.face := by
    intro x hx
    apply w.tgtCrosscut.subset_face
    refine ⟨?_, ?_⟩
    · rw [w.tgtEarSet_eq]
      exact hx.1
    · simpa only [w.target_pos_source, w.target_pos_target] using hx.2
  have hnotOuter := target_ear_edge_not_outer hH hpath w.splitData.face_mem hinside
  obtain ⟨eₛ, heₛ, hincₛ⟩ :=
    hpath.isWalk.exists_inc_source (hpath.ne_nil hab)
  obtain ⟨eₜ, heₜ, hincₜ⟩ :=
    hpath.reverse.isWalk.exists_inc_source (hpath.reverse.ne_nil (Ne.symm hab))
  have heₜD : eₜ ∈ D := by simpa using heₜ
  have endpoint_outerOnly : ∀ {v : γ} {y : Plane} {e : γ},
      v ∈ V(T.str.skel) → T.tgt.pos v = y → y ∈ V(B) →
      e ∈ D → H.Inc e y → ¬ edgeArc Hdraw e ⊆ tgtOuter →
      T.src.pos v ∈ srcOuter → T.str.OuterOnlyAt v := by
    intro v y e hv hpos hyB heD heinc henot hx
    have hyOuter : y ∈ tgtOuter := by
      rw [← hpos]
      exact T.target_pos_mem_outer_of_source_pos_mem_outer hv hx
    intro g hg
    by_contra hgOuter
    have hvB : T.tgt.pos v ∈ V(B) := by rwa [hpos]
    have hvOuter : T.tgt.pos v ∈ tgtOuter := by rwa [hpos]
    obtain ⟨f, hfB, hfincB, hfnot⟩ :=
      hT.exists_ambient_nonouter_incident hBdraw hvB hvOuter hg hgOuter
    exact hnoNew hBH (by rw [← hT.skeletonSet_eq]; exact hT.targetSkeletonSet_subset)
      hyOuter (hpath.edge_mem heD) hfB heinc
      (hpos ▸ hfincB) henot hfnot (hnew e heD)
  constructor
  · intro hx
    exact endpoint_outerOnly (v := w.splitData.source) (y := a) (e := eₛ)
      w.splitData.source_mem_skel w.target_pos_source haB
      heₛ hincₛ (hnotOuter eₛ heₛ) hx
  · intro hx
    exact endpoint_outerOnly (v := w.splitData.target) (y := b) (e := eₜ)
      w.splitData.target_mem_skel w.target_pos_target hbB
      heₜD hincₜ (hnotOuter eₜ heₜD) hx

/-- Global uniqueness of the nonouter ambient edge is a convenient sufficient condition for
the relative boundary-incidence hypothesis used above. -/
theorem targetEarEndpointsOuterOnly_of_nonouterIncidenceUnique
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hunique : NonouterIncidenceUniqueAtBoundary H Hdraw tgtOuter)
    {B : Graph Plane γ} {a b : Plane} {D : List γ} {par : γ → γ}
    (hBH : B ≤ H) (hpath : H.IsPath a D b) (hab : a ≠ b)
    (haB : a ∈ V(B)) (hbB : b ∈ V(B))
    (hnew : ∀ g ∈ D, g ∉ E(B))
    {T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    (hT : IsTargetPartialTransferOf T P B Hdraw par)
    (w : TargetSideEarStepData T B H Hdraw a b D) :
    (T.src.pos w.splitData.source ∈ srcOuter →
      T.str.OuterOnlyAt w.splitData.source) ∧
    (T.src.pos w.splitData.target ∈ srcOuter →
      T.str.OuterOnlyAt w.splitData.target) :=
  targetEarEndpointsOuterOnly_of_noNewNonouterIncidence
    P hH (hunique.noNew P.tgt.skeletonSet) hBH hpath hab haB hbB hnew hT w

/-- At an outer-only vertex with at most two outer branches, the selected incident face is the
only incident face.  Each simple face boundary contributes two distinct edges at the vertex;
the two-branch bound forces two such face boundaries to share an outer edge, and
`CombInvariants.outerEdge_unique` then identifies their face names. -/
theorem GeneratedPair.unique_source_face_of_outerOnly
    (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) {v F : γ}
    (hv : v ∈ V(T.str.skel)) (hF : F ∈ T.str.faces) (hvF : T.str.sub v F)
    (houter : T.str.OuterOnlyAt v) (htwo : T.str.OuterIncidenceAtMostTwo v) :
    ∀ R ∈ {A : Set Plane | ∃ Z ∈ T.str.faces, A = T.src.cell Z},
      T.src.pos v ∈ closure R → R = T.src.cell F := by
  have hloopless : ∀ ⦃e x y : γ⦄, T.str.skel.IsLink e x y → x ≠ y := by
    intro e x y hxy hxyEq
    exact T.tgt.isDrawing.ne_of_isLink (hxy.map T.tgt.pos) (congrArg T.tgt.pos hxyEq)
  have face_edges : ∀ {Z : γ}, Z ∈ T.str.faces → T.str.sub v Z →
      ∃ e f, e ≠ f ∧ T.str.outerGraph.Inc e v ∧ T.str.outerGraph.Inc f v ∧
        T.str.sub e Z ∧ T.str.sub f Z := by
    intro Z hZ hvZ
    let c := T.str_boundaryCycles.faceCycle Z hZ
    obtain ⟨e, f, hef, heC, hfC, heinc, hfinc⟩ :=
      c.exists_distinct_incident_edges hloopless hv hvZ
    have heOuter : e ∈ E(T.str.outerGraph) := houter heinc
    have hfOuter : f ∈ E(T.str.outerGraph) := houter hfinc
    exact ⟨e, f, hef, (T.str.outerGraph_le.inc_congr heOuter).2 heinc,
      (T.str.outerGraph_le.inc_congr hfOuter).2 hfinc,
      c.sub_of_mem_pathCells (Or.inl heC), c.sub_of_mem_pathCells (Or.inl hfC)⟩
  obtain ⟨e₁, e₂, he₁₂, he₁inc, he₂inc, he₁F, -⟩ := face_edges hF hvF
  intro R hR hvR
  obtain ⟨Z, hZ, rfl⟩ := hR
  have hvZ : T.str.sub v Z :=
    T.src_isCellDecomposition.sub_of_pos_mem_closure_cell hv hZ hvR
  obtain ⟨f₁, f₂, hf₁₂, hf₁inc, hf₂inc, hf₁Z, hf₂Z⟩ := face_edges hZ hvZ
  have hcommon : e₁ = f₁ ∨ e₁ = f₂ := by
    rcases htwo he₁inc he₂inc hf₁inc with hbad | h | h
    · exact absurd hbad he₁₂
    · exact Or.inl h
    · rcases htwo he₁inc he₂inc hf₂inc with hbad | h' | hbad'
      · exact absurd hbad he₁₂
      · exact Or.inr h'
      · exact absurd (h.symm.trans hbad') hf₁₂
  have he₁Outer : e₁ ∈ E(T.str.outerGraph) := he₁inc.edge_mem
  obtain ⟨Q, hQ, huniq⟩ := T.str_combInvariants.outerEdge_unique he₁Outer
  have he₁Z : T.str.sub e₁ Z := hcommon.elim
    (fun h => h ▸ hf₁Z) (fun h => h ▸ hf₂Z)
  exact congrArg T.src.cell
    ((huniq Z ⟨hZ, he₁Z⟩).trans (huniq F ⟨hF, he₁F⟩).symm)

/-- Source vertices incident with a nonboundary edge.  Outer-only vertices are deliberately
excluded: a fresh anchor must not enter the compact set merely because it is already a vertex
of the outer cycle. -/
def GeneratedPair.sourceNonboundaryVertices
    (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) : Set Plane :=
  {x | ∃ e, e ∈ E(T.src.graph) ∧ e ∉ E(T.str.outerGraph) ∧ T.src.graph.Inc e x}

/-- The current source graph with outer edges and outer-only vertices removed.  Its point set is
the compact union of the closed nonboundary edges used in the fresh-anchor argument. -/
def GeneratedPair.sourceNonboundaryGraph
    (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) : Graph Plane γ :=
  (T.src.graph.deleteEdges E(T.str.outerGraph)).induce T.sourceNonboundaryVertices

theorem GeneratedPair.sourceNonboundaryGraph_le
    (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) :
    T.sourceNonboundaryGraph ≤ T.src.graph := by
  apply (Graph.induce_le ?_).trans Graph.deleteEdges_le
  rintro x ⟨e, -, -, hinc⟩
  exact hinc.vertex_mem

instance GeneratedPair.sourceNonboundaryGraph_finite
    (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) :
    T.sourceNonboundaryGraph.Finite :=
  Graph.Finite.of_le T.sourceNonboundaryGraph_le

/-- An outer-only abstract vertex is absent from the compact nonboundary-edge carrier.  The
point-set statement includes the possible case where the vertex lies on the arc of an edge;
the drawing axiom turns that case back into incidence with the same edge. -/
theorem GeneratedPair.source_pos_notMem_nonboundaryGraph_of_outerOnlyAt
    (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) {v : γ}
    (hv : v ∈ V(T.str.skel)) (houter : T.str.OuterOnlyAt v) :
    T.src.pos v ∉ pointSet T.sourceNonboundaryGraph T.src.drawing := by
  have abstract_incident : ∀ {e : γ}, T.src.graph.Inc e (T.src.pos v) →
      T.str.skel.Inc e v := by
    intro e hinc
    change (T.str.skel.map T.src.pos).Inc e (T.src.pos v) at hinc
    rw [Graph.map_inc] at hinc
    obtain ⟨w, hincw, hvw⟩ := hinc
    have heq : v = w := T.src.injOn_pos hv hincw.vertex_mem hvw
    rwa [heq]
  intro hx
  rcases hx with hxV | hxE
  · change T.src.pos v ∈ T.sourceNonboundaryVertices at hxV
    obtain ⟨e, -, heOuter, hinc⟩ := hxV
    exact heOuter (houter (abstract_incident hinc))
  · obtain ⟨e, heCore, hxe⟩ := Set.mem_iUnion₂.1 hxE
    change e ∈ E((T.src.graph.deleteEdges E(T.str.outerGraph)).induce
      T.sourceNonboundaryVertices) at heCore
    obtain ⟨p, q, hpq⟩ :=
      (T.src.graph.deleteEdges E(T.str.outerGraph)).induce
        T.sourceNonboundaryVertices |>.exists_isLink_of_mem_edgeSet heCore
    have heDeleted : e ∈ E(T.src.graph.deleteEdges E(T.str.outerGraph)) := hpq.1.edge_mem
    obtain ⟨heSrc, heOuter⟩ := Graph.mem_edgeSet_deleteEdges_iff.1 heDeleted
    obtain ⟨x, y, hxy⟩ := T.src.graph.exists_isLink_of_mem_edgeSet heSrc
    have hvSrc : T.src.pos v ∈ V(T.src.graph) := by
      rw [CellStructure.Realization.vertexSet_graph]
      exact ⟨v, hv, rfl⟩
    have hinc : T.src.graph.Inc e (T.src.pos v) := by
      rcases T.src.isDrawing.vertex_mem_edgeArc hxy hvSrc hxe with h | h
      · exact h ▸ hxy.inc_left
      · exact h ▸ hxy.inc_right
    exact heOuter (houter (abstract_incident hinc))

/-- The source skeleton is the union of its compact nonboundary-edge carrier and its outer
curve. -/
theorem GeneratedPair.skeletonSet_eq_sourceNonboundaryGraph_union
    (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) :
    T.src.skeletonSet = pointSet T.sourceNonboundaryGraph T.src.drawing ∪ srcOuter := by
  have hdecomp : T.src.skeletonSet =
      pointSet T.sourceNonboundaryGraph T.src.drawing ∪ T.src.outerSet := by
    apply Set.Subset.antisymm
    · intro x hx
      change x ∈ pointSet T.src.graph T.src.drawing at hx
      rcases hx with hxV | hxE
      · obtain ⟨e, he, hinc⟩ : ∃ e, e ∈ E(T.src.graph) ∧ T.src.graph.Inc e x := by
          obtain ⟨z, hz, hzx, -⟩ :=
            T.src_isWeaklyAdmissible.isTwoConnected.hasThreeVertices.exists_ne_ne x x
          obtain ⟨D, hD⟩ :=
            T.src_isWeaklyAdmissible.isTwoConnected.connected.exists_isPath hxV hz
          obtain ⟨e, heD, hinc⟩ :=
            hD.isWalk.exists_inc_source (hD.ne_nil (Ne.symm hzx))
          exact ⟨e, hD.edge_mem heD, hinc⟩
        by_cases heOuter : e ∈ E(T.str.outerGraph)
        · apply Or.inr
          apply Graph.vertexSet_subset_pointSet
          have hOle : T.str.outerGraph.map T.src.pos ≤ T.src.graph :=
            T.str.outerGraph_le.map T.src.pos
          exact ((hOle.inc_congr (by rwa [Graph.edgeSet_map])).2 hinc).vertex_mem
        · apply Or.inl
          apply Graph.vertexSet_subset_pointSet
          exact ⟨e, he, heOuter, hinc⟩
      · obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.1 hxE
        by_cases heOuter : e ∈ E(T.str.outerGraph)
        · exact Or.inr (Graph.edgeArc_subset_pointSet (by
            rw [Graph.edgeSet_map]
            exact heOuter) hxe)
        · apply Or.inl
          exact Graph.edgeArc_subset_pointSet (by
            obtain ⟨u, v, huv⟩ := T.src.graph.exists_isLink_of_mem_edgeSet he
            exact ⟨u, v, ⟨⟨huv, heOuter⟩,
              ⟨e, he, heOuter, huv.inc_left⟩, ⟨e, he, heOuter, huv.inc_right⟩⟩⟩) hxe
    · exact Set.union_subset
        (Graph.pointSet_mono T.sourceNonboundaryGraph_le)
        T.src.outerSet_subset_skeletonSet
  exact hdecomp.trans (congrArg (pointSet T.sourceNonboundaryGraph T.src.drawing ∪ ·)
    T.src_isWeaklyAdmissible.outerSet_eq)

theorem GeneratedPair.isCompact_sourceNonboundaryGraph
    (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) :
    IsCompact (pointSet T.sourceNonboundaryGraph T.src.drawing) :=
  (T.src.isDrawing.mono T.sourceNonboundaryGraph_le).isCompact_pointSet

/-- Inside the open Jordan domain, avoiding the compact nonboundary-edge carrier is equivalent
to avoiding the whole current skeleton; the remaining part of the latter is the outer curve. -/
theorem GeneratedPair.source_cellsAbsorbIn_nonboundary
    (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) :
    CellsAbsorbIn (srcDom \ srcOuter)
      (pointSet T.sourceNonboundaryGraph T.src.drawing)
      {A | ∃ F ∈ T.str.faces, A = T.src.cell F} := by
  intro N hND hN hNdisj R hR hmeet
  apply (T.src_isCellDecomposition.cellsAbsorb T.src_isFaceJordan)
    N hN ?_ R hR hmeet
  rw [Set.disjoint_left]
  intro x hxN hxSkel
  rw [T.skeletonSet_eq_sourceNonboundaryGraph_union] at hxSkel
  rcases hxSkel with hxCore | hxOuter
  · exact Set.disjoint_left.1 hNdisj hxN hxCore
  · exact (hND hxN).2 hxOuter

/-- Every point of the open source domain outside the compact nonboundary-edge carrier lies in
one current source face. -/
theorem GeneratedPair.exists_source_face_of_mem_interior_notMem_nonboundary
    (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) {x : Plane}
    (hx : x ∈ srcDom \ srcOuter)
    (hxCore : x ∉ pointSet T.sourceNonboundaryGraph T.src.drawing) :
    ∃ R ∈ {A : Set Plane | ∃ F ∈ T.str.faces, A = T.src.cell F}, x ∈ R := by
  have hxSkel : x ∉ T.src.skeletonSet := by
    rw [T.skeletonSet_eq_sourceNonboundaryGraph_union]
    rintro (hcore | houter)
    · exact hxCore hcore
    · exact hx.2 houter
  have hxDom : x ∈ ⋃ σ ∈ T.str.cells, T.src.cell σ := by
    rw [T.src_isCellDecomposition.iUnion_eq]
    exact hx.1
  obtain ⟨σ, hσ, hxσ⟩ := Set.mem_iUnion₂.1 hxDom
  have hσFace : σ ∈ T.str.faces := by
    rcases hσ with (hv | he) | hface
    · exact absurd (T.src.cell_subset_skeletonSet (Or.inl hv) hxσ) hxSkel
    · exact absurd (T.src.cell_subset_skeletonSet (Or.inr he) hxσ) hxSkel
    · exact hface
  exact ⟨T.src.cell σ, ⟨σ, hσFace, rfl⟩, hxσ⟩

/-- A fresh strongly accessible boundary anchor is accessible from its unique incident current
source face.  Compactness, absorption, and coverage are all discharged from the generated-pair
invariants; the three hypotheses are exactly the data maintained by the prescribed ear order. -/
theorem GeneratedPair.source_polyAccessible_of_fresh
    (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    {F : γ} {x : Plane}
    (hstrong : StronglyAccessible (srcDom \ srcOuter) x)
    (hfresh : x ∉ pointSet T.sourceNonboundaryGraph T.src.drawing)
    (hunique : ∀ R ∈ {A : Set Plane | ∃ Z ∈ T.str.faces, A = T.src.cell Z},
      x ∈ closure R → R = T.src.cell F) :
    PolyAccessible (T.src.cell F) x := by
  exact polyAccessible_of_stronglyAccessible_in hstrong
    T.isCompact_sourceNonboundaryGraph hfresh T.source_cellsAbsorbIn_nonboundary
    (fun _ hy hycore =>
      T.exists_source_face_of_mem_interior_notMem_nonboundary hy hycore) hunique

/-- A point in the closure of a current source face is polygonally accessible whenever it is
off the wild outer curve.  The polygonal graph used by `polygonal_side_accessibility` is the
current skeleton with its outer edges deleted; adjoining the compact outer curve recovers the
whole source skeleton. -/
theorem GeneratedPair.source_polyAccessible_of_notMem_outer
    (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    {F : γ} {x : Plane} (hF : F ∈ T.str.faces) (hx : x ∈ closure (T.src.cell F))
    (hxOuter : x ∉ srcOuter) : PolyAccessible (T.src.cell F) x := by
  let G := T.src.graph.deleteEdges E(T.str.outerGraph)
  let O := T.str.outerGraph.map T.src.pos
  have hOle : O ≤ T.src.graph := T.str.outerGraph_le.map T.src.pos
  have hGunion : G.union O = T.src.graph := by
    apply Graph.eq_of_le_of_subset_subset (Graph.union_le Graph.deleteEdges_le hOle)
    · intro z hz
      exact Or.inl (by rwa [Graph.vertexSet_deleteEdges])
    · intro e he
      by_cases heOuter : e ∈ E(T.str.outerGraph)
      · exact Or.inr (by rwa [Graph.edgeSet_map])
      · exact Or.inl (Graph.mem_edgeSet_deleteEdges_iff.2 ⟨he, heOuter⟩)
  have hK : T.src.skeletonSet = pointSet G T.src.drawing ∪ srcOuter := by
    change pointSet T.src.graph T.src.drawing = _
    rw [← hGunion, Graph.pointSet_union]
    change pointSet G T.src.drawing ∪ T.src.outerSet = _
    rw [T.src_isWeaklyAdmissible.outerSet_eq]
  let : G.Finite := Graph.Finite.of_le Graph.deleteEdges_le
  have hGdraw : G.IsDrawing T.src.drawing := T.src.isDrawing.mono Graph.deleteEdges_le
  have hGpoly : ∀ e ∈ E(G), IsPolygonal (edgeArc T.src.drawing e) := by
    intro e he
    rw [Graph.mem_edgeSet_deleteEdges_iff] at he
    exact T.src_isWeaklyAdmissible.isPolygonal he.1 he.2
  let cells : Set (Set Plane) := {A | ∃ Z ∈ T.str.faces, A = T.src.cell Z}
  have hFcells : T.src.cell F ∈ cells := ⟨F, hF, rfl⟩
  have hdisj : Disjoint (T.src.cell F) T.src.skeletonSet :=
    T.src.disjoint_cell_skeletonSet T.src_isCellDecomposition hF
  let : O.Finite := Graph.Finite.of_le hOle
  have houterCompact : IsCompact srcOuter := by
    rw [← T.src_isWeaklyAdmissible.outerSet_eq]
    exact T.src.isCompact_skeletonSet.of_isClosed_subset
      (T.src.isDrawing.mono hOle).isClosed_pointSet T.src.outerSet_subset_skeletonSet
  exact Graph.polygonal_side_accessibility hGdraw hGpoly
    houterCompact hK (T.src_isCellDecomposition.cellsAbsorb T.src_isFaceJordan)
    hFcells hdisj hx hxOuter

/-- The two ways a source endpoint is ready for a reverse ear: it is off the wild curve, or it
is a fresh strongly accessible anchor incident with one prescribed current face. -/
def GeneratedPair.SourceEndpointReady
    (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (F : γ) (x : Plane) : Prop :=
  x ∉ srcOuter ∨
    StronglyAccessible (srcDom \ srcOuter) x ∧
      x ∉ pointSet T.sourceNonboundaryGraph T.src.drawing ∧
      ∀ R ∈ {A : Set Plane | ∃ Z ∈ T.str.faces, A = T.src.cell Z},
        x ∈ closure R → R = T.src.cell F

/-- The two genuinely evolving obligations at a wild-boundary endpoint: no nonboundary edge
has reached it yet, and the next ear's face is its unique incident current source face. -/
def GeneratedPair.SourceEndpointFreshCombinatorics
    (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (F : γ) (x : Plane) : Prop :=
  x ∈ srcOuter →
    x ∉ pointSet T.sourceNonboundaryGraph T.src.drawing ∧
      ∀ R ∈ {A : Set Plane | ∃ Z ∈ T.str.faces, A = T.src.cell Z},
        x ∈ closure R → R = T.src.cell F

/-- The remaining prescribed-ear combinatorics after boundary anchoring has supplied strong
accessibility: both outer endpoints are fresh and incident with the selected face alone. -/
def TargetEarFreshCombinatorics
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane) : Prop :=
  ∀ (B : Graph Plane γ) (a b : Plane) (D : List γ), B.IsTwoConnected → B ≤ H →
    H.IsPath a D b → a ≠ b → a ∈ V(B) → b ∈ V(B) →
    (∀ y ∈ H.walkVertices a D, y ≠ a → y ≠ b → y ∉ V(B)) →
    (∀ g ∈ D, g ∉ E(B)) →
    ∀ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsTargetPartialTransferOf T P B Hdraw par →
      ∀ w : TargetSideEarStepData T B H Hdraw a b D,
        T.SourceEndpointFreshCombinatorics w.splitData.face
            (T.src.pos w.splitData.source) ∧
        T.SourceEndpointFreshCombinatorics w.splitData.face
            (T.src.pos w.splitData.target)

/-- The relative no-new-incidence boundary condition, together with the static two-branch
invariant of generated outer graphs, supplies all reverse-ear fresh combinatorics. -/
theorem targetEarFreshCombinatorics_of_noNewNonouterIncidence_of_outerIncidenceAtMostTwo
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hnoNew : NoNewNonouterIncidenceAtBoundary
      P.tgt.skeletonSet H Hdraw tgtOuter)
    (htwo : ∀ (S : CellStructure γ), GeneratedStructure S₀ S →
      S.OuterIncidenceAtMostTwoEverywhere) :
    TargetEarFreshCombinatorics P H Hdraw := by
  intro B a b D hB hBH hpath hab haB hbB hint hnew T par hT w
  obtain ⟨hsourceOuterOnly, htargetOuterOnly⟩ :=
    targetEarEndpointsOuterOnly_of_noNewNonouterIncidence P hH hnoNew hBH hpath hab
      haB hbB hnew hT w
  let d := w.splitData
  have hsourceSub : T.str.sub d.source d.face :=
    d.sub_face.2 (Or.inr (Or.inl d.source_mem_cells₁))
  have htargetSub : T.str.sub d.target d.face :=
    d.sub_face.2 (Or.inr (Or.inl d.target_mem_cells₁))
  have htwoT := htwo T.str T.generated
  constructor
  · intro hx
    have houter : T.str.OuterOnlyAt d.source := hsourceOuterOnly hx
    exact ⟨T.source_pos_notMem_nonboundaryGraph_of_outerOnlyAt d.source_mem_skel houter,
      T.unique_source_face_of_outerOnly d.source_mem_skel d.face_mem hsourceSub
        houter (htwoT d.source)⟩
  · intro hx
    have houter : T.str.OuterOnlyAt d.target := htargetOuterOnly hx
    exact ⟨T.source_pos_notMem_nonboundaryGraph_of_outerOnlyAt d.target_mem_skel houter,
      T.unique_source_face_of_outerOnly d.target_mem_skel d.face_mem htargetSub
        houter (htwoT d.target)⟩

/-- Global uniqueness is a sufficient special case of the relative no-new-incidence
condition. -/
theorem targetEarFreshCombinatorics_of_nonouterIncidenceUnique_of_outerIncidenceAtMostTwo
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hunique : NonouterIncidenceUniqueAtBoundary H Hdraw tgtOuter)
    (htwo : ∀ (S : CellStructure γ), GeneratedStructure S₀ S →
      S.OuterIncidenceAtMostTwoEverywhere) :
    TargetEarFreshCombinatorics P H Hdraw :=
  targetEarFreshCombinatorics_of_noNewNonouterIncidence_of_outerIncidenceAtMostTwo
    P hH (hunique.noNew P.tgt.skeletonSet) htwo

/-- The relative no-new-incidence condition and an outer cycle on the base structure supply
the reverse-ear fresh combinatorics. -/
theorem targetEarFreshCombinatorics_of_noNewNonouterIncidence_of_outerCycle
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hnoNew : NoNewNonouterIncidenceAtBoundary
      P.tgt.skeletonSet H Hdraw tgtOuter)
    (hcycle : S₀.OuterEdgesFormCycle) :
    TargetEarFreshCombinatorics P H Hdraw :=
  targetEarFreshCombinatorics_of_noNewNonouterIncidence_of_outerIncidenceAtMostTwo
    P hH hnoNew fun _ h => h.outerIncidenceAtMostTwoEverywhere hcycle

/-- The preceding reverse-ear combinatorics follows from the natural base invariant that the
distinguished outer edges form one simple cycle. -/
theorem targetEarFreshCombinatorics_of_nonouterIncidenceUnique_of_outerCycle
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hunique : NonouterIncidenceUniqueAtBoundary H Hdraw tgtOuter)
    (hcycle : S₀.OuterEdgesFormCycle) :
    TargetEarFreshCombinatorics P H Hdraw :=
  targetEarFreshCombinatorics_of_noNewNonouterIncidence_of_outerCycle
    P hH (hunique.noNew P.tgt.skeletonSet) hcycle

/-- The combinatorial/anchoring invariant still required from the prescribed target ear order:
both source endpoints selected by every nontrivial target ear are ready in the preceding sense. -/
def TargetEarFreshInvariant
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane) : Prop :=
  ∀ (B : Graph Plane γ) (a b : Plane) (D : List γ), B.IsTwoConnected → B ≤ H →
    H.IsPath a D b → a ≠ b → a ∈ V(B) → b ∈ V(B) →
    (∀ y ∈ H.walkVertices a D, y ≠ a → y ≠ b → y ∉ V(B)) →
    (∀ g ∈ D, g ∉ E(B)) →
    ∀ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsTargetPartialTransferOf T P B Hdraw par →
      ∀ w : TargetSideEarStepData T B H Hdraw a b D,
        T.SourceEndpointReady w.splitData.face (T.src.pos w.splitData.source) ∧
        T.SourceEndpointReady w.splitData.face (T.src.pos w.splitData.target)

/-- Relative anchoring of new ambient boundary edges and the remaining fresh-incidence
combinatorics together give the complete reverse-ear readiness invariant. -/
theorem targetEarFreshInvariant_of_newBoundaryAnchored
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane)
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hanchor : NewTargetBoundaryAnchored P P.tgt.skeletonSet H Hdraw)
    (hcomb : TargetEarFreshCombinatorics P H Hdraw) :
    TargetEarFreshInvariant P H Hdraw := by
  intro B a b D hB hBH hpath hab haB hbB hint hnew T par hT w
  obtain ⟨hstrongₛ, hstrongₜ⟩ :=
    targetEarEndpointStronglyAccessible_of_newBoundaryAnchored
      hH hanchor hBH hnew hpath hab hT w
  obtain ⟨hcombₛ, hcombₜ⟩ :=
    hcomb B a b D hB hBH hpath hab haB hbB hint hnew T par hT w
  constructor
  · by_cases hx : T.src.pos w.splitData.source ∈ srcOuter
    · obtain ⟨hfresh, hunique⟩ := hcombₛ hx
      exact Or.inr ⟨hstrongₛ hx, hfresh, hunique⟩
    · exact Or.inl hx
  · by_cases hx : T.src.pos w.splitData.target ∈ srcOuter
    · obtain ⟨hfresh, hunique⟩ := hcombₜ hx
      exact Or.inr ⟨hstrongₜ hx, hfresh, hunique⟩
    · exact Or.inl hx

/-- Anchoring every nonouter boundary edge is a sufficient special case of relative
new-edge anchoring. -/
theorem targetEarFreshInvariant_of_boundaryAnchored
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane)
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hanchor : TargetBoundaryAnchored P H Hdraw)
    (hcomb : TargetEarFreshCombinatorics P H Hdraw) :
    TargetEarFreshInvariant P H Hdraw :=
  targetEarFreshInvariant_of_newBoundaryAnchored
    P H Hdraw hH (hanchor.new P.tgt.skeletonSet) hcomb

/-- Both source endpoints of every nontrivial target ear are polygonally accessible from the
source face selected by that ear.  This is the geometric invariant direction (b) must maintain:
off the wild curve it follows from polygonal-side accessibility, while a fresh wild-boundary
endpoint is supplied by `polyAccessible_of_stronglyAccessible`. -/
def TargetEarEndpointAccessibility
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane) : Prop :=
  ∀ (B : Graph Plane γ) (a b : Plane) (D : List γ), B.IsTwoConnected → B ≤ H →
    H.IsPath a D b → a ≠ b → a ∈ V(B) → b ∈ V(B) →
    (∀ y ∈ H.walkVertices a D, y ≠ a → y ≠ b → y ∉ V(B)) →
    (∀ g ∈ D, g ∉ E(B)) →
    ∀ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsTargetPartialTransferOf T P B Hdraw par →
      ∀ w : TargetSideEarStepData T B H Hdraw a b D,
        PolyAccessible (T.src.cell w.splitData.face) (T.src.pos w.splitData.source) ∧
        PolyAccessible (T.src.cell w.splitData.face) (T.src.pos w.splitData.target)

/-- The fresh-anchor invariant implies the endpoint-accessibility invariant: the off-curve
branch uses polygonal-side accessibility, and the fresh branch uses the compact carrier and
unique-face theorem above. -/
theorem targetEarEndpointAccessibility_of_freshInvariant
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane)
    (hfresh : TargetEarFreshInvariant P H Hdraw) :
    TargetEarEndpointAccessibility P H Hdraw := by
  intro B a b D hB hBH hpath hab haB hbB hint hnew T par hT w
  obtain ⟨hsourceReady, htargetReady⟩ :=
    hfresh B a b D hB hBH hpath hab haB hbB hint hnew T par hT w
  let d := w.splitData
  have hsourceSub : T.str.sub d.source d.face :=
    d.sub_face.2 (Or.inr (Or.inl d.source_mem_cells₁))
  have htargetSub : T.str.sub d.target d.face :=
    d.sub_face.2 (Or.inr (Or.inl d.target_mem_cells₁))
  have hsourceClosure : T.src.pos d.source ∈ closure (T.src.cell d.face) := by
    have hsub := T.src_isCellDecomposition.subset_closure
      (T.str.mem_cells_of_mem_vertexSet d.source_mem_skel)
      (T.str.mem_cells_of_mem_faces d.face_mem) hsourceSub
    rw [T.src.cell_vertex d.source_mem_skel] at hsub
    exact hsub (Set.mem_singleton _)
  have htargetClosure : T.src.pos d.target ∈ closure (T.src.cell d.face) := by
    have hsub := T.src_isCellDecomposition.subset_closure
      (T.str.mem_cells_of_mem_vertexSet d.target_mem_skel)
      (T.str.mem_cells_of_mem_faces d.face_mem) htargetSub
    rw [T.src.cell_vertex d.target_mem_skel] at hsub
    exact hsub (Set.mem_singleton _)
  constructor
  · rcases hsourceReady with houter | ⟨hstrong, hnew, hunique⟩
    · exact T.source_polyAccessible_of_notMem_outer d.face_mem hsourceClosure houter
    · exact T.source_polyAccessible_of_fresh hstrong hnew hunique
  · rcases htargetReady with houter | ⟨hstrong, hnew, hunique⟩
    · exact T.source_polyAccessible_of_notMem_outer d.face_mem htargetClosure houter
    · exact T.source_polyAccessible_of_fresh hstrong hnew hunique

/-- Endpoint accessibility supplies the missing source crosscut, after which the already-proved
arc matching and split constructor complete one nontrivial reverse ear. -/
theorem targetEarStepConstruction_of_endpointAccessibility [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane)
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (haccess : TargetEarEndpointAccessibility P H Hdraw) :
    TargetEarStepConstruction P H Hdraw hH := by
  intro B a b D hB hBH hpath hab haB hbB hint hnew T par hT
  obtain ⟨w⟩ := exists_targetSideEarStepData P H Hdraw hH
    B a b D hB hBH hpath hab haB hbB hint hnew T par hT
  obtain ⟨hsource, htarget⟩ :=
    haccess B a b D hB hBH hpath hab haB hbB hint hnew T par hT w
  let d := w.splitData
  have hends : T.src.pos d.source ≠ T.src.pos d.target := fun h =>
    d.source_ne_target (T.src.injOn_pos d.source_mem_skel d.target_mem_skel h)
  obtain ⟨A, hApoly, hAarc, hAsub⟩ :=
    exists_simple_arc_of_polyAccessible
      (T.src_isFaceJordan.isOpen d.face_mem)
      (T.src_isFaceJordan.isConnected d.face_mem).isPreconnected
      hends hsource htarget
  obtain ⟨srcPos, srcDraw, reverseHomeo, hsrc, hsrcEdgePoly⟩ :=
    w.tgtCrosscut.exists_matched_target hApoly hAarc hAsub
      (T.src.disjoint_cell_skeletonSet T.src_isCellDecomposition d.face_mem)
  exact ⟨{
    splitData := d
    srcPos := srcPos
    srcDraw := srcDraw
    tgtPos := w.tgtPos
    tgtDraw := w.tgtDraw
    srcCrosscut := hsrc
    tgtCrosscut := w.tgtCrosscut
    earHomeo := reverseHomeo.symm
    srcEdgePolygonal := hsrcEdgePoly
    tgtEdgePolygonal := w.tgtEdgePolygonal
    tgtEarSet_eq := w.tgtEarSet_eq
    vertexSet_subset := w.vertexSet_subset
  }⟩

/-- One reverse ear follows from the endpoint-accessibility invariant. -/
theorem targetEarStep_of_endpointAccessibility [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane)
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (haccess : TargetEarEndpointAccessibility P H Hdraw) :
    TargetEarStep P H Hdraw :=
  targetEarStep_of_data hH
    (targetEarStepConstruction_of_endpointAccessibility P H Hdraw hH haccess)

/-- One reverse ear follows from the concrete fresh-anchor/unique-face invariant. -/
theorem targetEarStep_of_freshInvariant [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane)
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hfresh : TargetEarFreshInvariant P H Hdraw) :
    TargetEarStep P H Hdraw :=
  targetEarStep_of_endpointAccessibility P H Hdraw hH
    (targetEarEndpointAccessibility_of_freshInvariant P H Hdraw hfresh)

/-- Explicit output data for the target common-subdivision construction. -/
structure TargetCommonSubdivisionData
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane) where
  /-- The part of `H` supported on the old target skeleton. -/
  graph : Graph Plane γ
  /-- The matched pair after inserting every vertex of `graph`. -/
  pair : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom
  /-- The composite parent map from the subdivided pair to `P`. -/
  parent : γ → γ
  /-- The traced graph remains 2-connected. -/
  graph_isTwoConnected : graph.IsTwoConnected
  /-- The traced graph is a subgraph of the given target extension. -/
  graph_le : graph ≤ H
  /-- The refined pair realizes the traced target graph. -/
  isTargetPartialTransferOf : IsTargetPartialTransferOf pair P graph Hdraw parent

/-- Construct the target trace, its matched subdivision, and the composite parent map. -/
noncomputable def targetCommonSubdivisionData [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw) :
    TargetCommonSubdivisionData P H Hdraw := by
  classical
  let K := Graph.traceGraph H Hdraw P.tgt.skeletonSet
  have hKle : K ≤ H := Graph.traceGraph_le _
  let : H.Finite := hH.finite
  let : K.Finite := Graph.Finite.of_le hKle
  have hK2 : K.IsTwoConnected :=
    trace_isTwoConnected hH P.tgt_isWeaklyAdmissible.isTwoConnected
  have hvertices : V(K) ⊆ P.tgt.skeletonSet := by
    intro x hx
    rw [Graph.traceGraph_vertexSet] at hx
    exact hx.2
  let w := Classical.choice (GeneratedPair.exists_subdivideTargetSetData P
    (Graph.finite_vertexSet K) hvertices)
  exact {
    graph := K
    pair := w.pair
    parent := w.parent
    graph_isTwoConnected := hK2
    graph_le := hKle
    isTargetPartialTransferOf := {
      refines_src := w.refines_src
      refines_tgt := w.refines_tgt
      sourceSkeletonSet_subset := by
        rw [w.sourceSkeletonSet_eq]
      homeo_eqOn := w.homeo_eqOn
      skeletonSet_eq := w.skeletonSet_eq.trans (trace_pointSet hH).symm
      vertexSet_subset := w.vertexSet_subset
    }
  }

/-- **Step 1 of finite transfer, direction (b): construct the target common subdivision.** -/
theorem targetCommonSubdivision [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw) :
    TargetCommonSubdivision P H Hdraw := by
  let w := targetCommonSubdivisionData hH
  exact ⟨w.graph, w.pair, w.parent, w.graph_isTwoConnected, w.graph_le,
    w.isTargetPartialTransferOf⟩

/-- Iterate a target ear step from a common subdivision through the whole extension graph. -/
theorem targetTransferOfEars
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hsub : TargetCommonSubdivision P H Hdraw) (hstep : TargetEarStep P H Hdraw) :
    ∃ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsTargetPartialTransferOf T P H Hdraw par := by
  have := hH.finite
  obtain ⟨K, T₀, par₀, hK, hKH, hbase⟩ := hsub
  refine hH.isTwoConnected.ear_decomposition
    (motive := fun B => ∃ T par, IsTargetPartialTransferOf T P B Hdraw par)
    (fun g x => hH.isDrawing.not_isLoopAt g x) hK hKH ⟨T₀, par₀, hbase⟩ ?_
  rintro B a b D hB - hBH ⟨T, par, hT⟩ hpath hab haB hbB hint
  exact hstep B a b D hB hBH hpath hab haB hbB hint T par hT

/-- Direction (b), assuming only the target ear step. -/
theorem finite_transfer_toward_source_of_targetEarStep [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hstep : TargetEarStep P H Hdraw) :
    ∃ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsTargetTransferOf T P H Hdraw par := by
  obtain ⟨T, par, hT⟩ :=
    targetTransferOfEars hH (targetCommonSubdivision hH) hstep
  have hconnTgt : IsConnected T.tgt.nonboundary := by
    rw [CellStructure.Realization.nonboundary,
      T.tgt_isWeaklyAdmissible.outerSet_eq, hT.skeletonSet_eq]
    exact hH.isConnected
  have hconnSrc : IsConnected T.src.nonboundary :=
    T.homeo.isConnected_nonboundary_iff.2 hconnTgt
  exact ⟨T, par, hT, T.src_isAdmissible hconnSrc, T.tgt_isAdmissible hconnSrc⟩

/-- Direction (b), reduced to the precise geometric endpoint-accessibility invariant maintained
by the prescribed outer-cycle ear order. -/
theorem finite_transfer_toward_source_of_endpointAccessibility [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (haccess : TargetEarEndpointAccessibility P H Hdraw) :
    ∃ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsTargetTransferOf T P H Hdraw par :=
  finite_transfer_toward_source_of_targetEarStep hH
    (targetEarStep_of_endpointAccessibility P H Hdraw hH haccess)

/-- Direction (b), reduced to the prescribed ear order's concrete fresh-anchor and
unique-incident-face invariant.  All geometric accessibility and reverse-split construction is
discharged. -/
theorem finite_transfer_toward_source_of_freshInvariant [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hfresh : TargetEarFreshInvariant P H Hdraw) :
    ∃ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsTargetTransferOf T P H Hdraw par :=
  finite_transfer_toward_source_of_endpointAccessibility hH
    (targetEarEndpointAccessibility_of_freshInvariant P H Hdraw hfresh)

/-- Direction (b), with strong accessibility discharged by relative anchoring of new target
boundary edges.  The only remaining hypothesis is the fresh-carrier and unique-face
combinatorics of the ear order. -/
theorem finite_transfer_toward_source_of_newBoundaryAnchored [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hanchor : NewTargetBoundaryAnchored P P.tgt.skeletonSet H Hdraw)
    (hcomb : TargetEarFreshCombinatorics P H Hdraw) :
    ∃ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsTargetTransferOf T P H Hdraw par :=
  finite_transfer_toward_source_of_freshInvariant hH
    (targetEarFreshInvariant_of_newBoundaryAnchored P H Hdraw hH hanchor hcomb)

/-- Anchoring every nonouter target-boundary edge is a sufficient special case. -/
theorem finite_transfer_toward_source_of_boundaryAnchored [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hanchor : TargetBoundaryAnchored P H Hdraw)
    (hcomb : TargetEarFreshCombinatorics P H Hdraw) :
    ∃ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsTargetTransferOf T P H Hdraw par :=
  finite_transfer_toward_source_of_newBoundaryAnchored
    hH (hanchor.new P.tgt.skeletonSet) hcomb

/-- **Finite transfer, direction (b), from relative ambient boundary geometry.**  Boundary
endpoints must be anchored, and a genuinely new nonouter edge must not coexist there with a
nonouter edge already in the current trace.  The abstract base needs one distinguished outer
cycle. -/
theorem finite_transfer_toward_source_of_relativeBoundaryGeometry [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hanchor : NewTargetBoundaryAnchored P P.tgt.skeletonSet H Hdraw)
    (hnoNew : NoNewNonouterIncidenceAtBoundary
      P.tgt.skeletonSet H Hdraw tgtOuter)
    (hcycle : S₀.OuterEdgesFormCycle) :
    ∃ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsTargetTransferOf T P H Hdraw par :=
  finite_transfer_toward_source_of_newBoundaryAnchored hH hanchor
    (targetEarFreshCombinatorics_of_noNewNonouterIncidence_of_outerCycle
      P hH hnoNew hcycle)

/-- **Finite transfer, direction (b), from name-independent ambient boundary geometry.**
Global uniqueness of the incident nonouter edge implies the relative condition used by reverse
ear insertion. -/
theorem finite_transfer_toward_source_of_boundaryGeometry [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hanchor : TargetBoundaryAnchored P H Hdraw)
    (hunique : NonouterIncidenceUniqueAtBoundary H Hdraw tgtOuter)
    (hcycle : S₀.OuterEdgesFormCycle) :
    ∃ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsTargetTransferOf T P H Hdraw par :=
  finite_transfer_toward_source_of_relativeBoundaryGeometry
    hH (hanchor.new P.tgt.skeletonSet)
      (hunique.noNew P.tgt.skeletonSet) hcycle

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/FiniteTransferTarget.lean ======
